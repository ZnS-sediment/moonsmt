///|
/// Outcome of a Linear Integer / Mixed-Integer Arithmetic (QF_LIA / QF_LIRA) check.
#derive(Eq, Debug)
pub(all) enum LiaResult {
  Feasible(Array[@arith.Rational])
  Infeasible(Array[Int32])
  Unknown(String)
}

///|
/// Recorded linear constraint for GCD checking, Gomory cuts, and conflict reporting.
pub(all) struct LiaConstraint {
  expr : @arith.LinearExpr
  kind : @lra.BoundKind
  tag : Int32
}

///|
/// Linear Integer & Mixed-Integer Arithmetic solver built atop `@lra.Simplex`.
///
/// Combines:
/// 1. Exact integer bound tightening (`<` / `>` converted to `<= c - 1` / `>= c + 1`);
/// 2. GCD divisibility infeasibility checks (`2x + 4y = 5` rejected immediately);
/// 3. Gomory fractional cutting planes derived from non-integer basic Simplex rows;
/// 4. Branch-and-Bound search over fractional integer variables.
pub struct LiaSolver {
  priv mut num_vars : Int32
  priv is_int : Array[Bool]
  priv constraints : Array[LiaConstraint]
}

///|
pub fn LiaSolver::new() -> LiaSolver {
  { num_vars: 0, is_int: [], constraints: [], }
}

///|
/// Allocates an integer variable (`is_integer = true`) or real variable (`false`).
pub fn LiaSolver::new_var(self : LiaSolver, is_integer : Bool) -> Int32 {
  let id = self.num_vars
  self.num_vars += 1
  self.is_int.push(is_integer)
  id
}

///|
pub fn LiaSolver::assert_constraint(
  self : LiaSolver,
  expr : @arith.LinearExpr,
  kind : @lra.BoundKind,
  tag : Int32,
) -> Unit {
  self.constraints.push({ expr, kind, tag, })
}

///|
fn LiaSolver::all_vars_int(self : LiaSolver, expr : @arith.LinearExpr) -> Bool {
  let mut ok = true
  expr.terms.each(fn(v, _c) {
    if v < self.is_int.length() && !self.is_int[v] {
      ok = false
    }
  })
  ok
}

///|
/// Tightens pure-integer strict inequalities `a·x + c < 0` into `a·x + c + 1 <= 0`
/// after clearing denominators, and checks GCD divisibility on equalities.
fn LiaSolver::normalize_constraint(
  self : LiaSolver,
  c : LiaConstraint,
) -> (LiaConstraint, Bool) {
  if !self.all_vars_int(c.expr) {
    return (c, true)
  }
  let cleared = c.expr.clear_denominators()
  if c.kind == @lra.BoundKind::Eq && cleared.is_integer_eq_infeasible() {
    return (c, false)
  }
  // If all variable coefficients have common divisor g > 1, tighten inequalities:
  // g * (sum a_i x_i) + const <= 0  ==>  sum a_i x_i + ceil(const / g) <= 0
  let g = cleared.var_coeff_gcd()
  let mut expr = cleared
  let mut kind = c.kind
  if g > 1N {
    let inv_g = @arith.Rational::new(1N, g)
    let scaled_terms : Map[Int32, @arith.Rational] = Map([])
    cleared.terms.each(fn(v, coef) { scaled_terms.set(v, coef * inv_g) })
    let k = cleared.constant.num
    match kind {
      @lra.BoundKind::Le => {
        // g*S + k <= 0 <=> S <= floor(-k/g) <=> S - floor(-k/g) <= 0
        let rhs = @arith.bigint_floor_div(-k, g)
        expr = {
          constant: @arith.Rational::from_bigint(-rhs),
          terms: scaled_terms,
        }
      }
      @lra.BoundKind::Lt => {
        // g*S + k < 0 <=> g*S <= -k - 1 <=> S <= floor((-k - 1)/g)
        let rhs = @arith.bigint_floor_div(-k - 1N, g)
        expr = {
          constant: @arith.Rational::from_bigint(-rhs),
          terms: scaled_terms,
        }
        kind = @lra.BoundKind::Le
      }
      @lra.BoundKind::Ge => {
        // g*S + k >= 0 <=> S >= ceil(-k/g) <=> S - ceil(-k/g) >= 0
        let rhs = @arith.bigint_ceil_div(-k, g)
        expr = {
          constant: @arith.Rational::from_bigint(-rhs),
          terms: scaled_terms,
        }
      }
      @lra.BoundKind::Gt => {
        // g*S + k > 0 <=> g*S >= -k + 1 <=> S >= ceil((-k + 1)/g)
        let rhs = @arith.bigint_ceil_div(-k + 1N, g)
        expr = {
          constant: @arith.Rational::from_bigint(-rhs),
          terms: scaled_terms,
        }
        kind = @lra.BoundKind::Ge
      }
      @lra.BoundKind::Eq => {
        let rhs = -k / g
        expr = {
          constant: @arith.Rational::from_bigint(-rhs),
          terms: scaled_terms,
        }
      }
    }
  } else {
    match kind {
      @lra.BoundKind::Lt => {
        expr = cleared.add_const(@arith.Rational::one())
        kind = @lra.BoundKind::Le
      }
      @lra.BoundKind::Gt => {
        expr = cleared.add_const(@arith.Rational::neg_one())
        kind = @lra.BoundKind::Ge
      }
      _ => ()
    }
  }
  ({ expr, kind, tag: c.tag, }, true)
}

///|
/// Attempts to generate a Gomory fractional cutting plane from a basic integer
/// variable `bi` whose Simplex value has a non-zero fractional part.
fn LiaSolver::try_gomory_cut(
  self : LiaSolver,
  simp : @lra.Simplex,
  bi : Int32,
) -> @arith.LinearExpr? {
  if !simp.is_var_basic(bi) {
    return None
  }
  let beta_bi = simp.beta_of(bi)
  if !beta_bi.eps.is_zero() || beta_bi.real.is_int() {
    return None
  }
  let f0 = beta_bi.real.frac()
  if f0.is_zero() {
    return None
  }
  let row = match simp.basic_row_terms(bi) {
    Some(r) => r
    None => return None
  }
  // Every non-basic variable in the row must be at an exact integer bound
  // (either its lower bound or its upper bound) for a standard Gomory cut.
  let mut cut = @arith.LinearExpr::from_const(@arith.Rational::neg_one())
  let mut valid = true
  let one_minus_f0 = @arith.Rational::one() - f0
  row.each(fn(nb, a_ij) {
    if !valid {
      return
    }
    // Skip non-integer non-basic variables only if they are at bound;
    // for simplicity, restrict Gomory cut generation to rows whose non-basics are integer variables.
    if nb >= self.is_int.length() || !self.is_int[nb] {
      valid = false
      return
    }
    let val_nb = simp.beta_of(nb)
    if !val_nb.eps.is_zero() || !val_nb.real.is_int() {
      valid = false
      return
    }
    let at_lower = match simp.lower_bound(nb) {
      Some(lb) => lb == val_nb
      None => false
    }
    let at_upper = match simp.upper_bound(nb) {
      Some(ub) => ub == val_nb
      None => false
    }
    if at_lower {
      // x_i = β_i + Σ a_ij (x_j - l_j)
      let fj = (-a_ij).frac()
      if !fj.is_zero() {
        let coeff = if fj <= f0 {
          fj / f0
        } else {
          (@arith.Rational::one() - fj) / one_minus_f0
        }
        // Add coeff * (x_j - l_j)
        cut = cut.add_term(nb, coeff).add_const(-(coeff * val_nb.real))
      }
    } else if at_upper {
      let fj = a_ij.frac()
      if !fj.is_zero() {
        let coeff = if fj <= f0 {
          fj / f0
        } else {
          (@arith.Rational::one() - fj) / one_minus_f0
        }
        // Add coeff * (u_j - x_j)
        cut = cut.add_term(nb, -coeff).add_const(coeff * val_nb.real)
      }
    } else {
      valid = false
    }
  })
  if valid && !cut.is_constant() {
    Some(cut)
  } else {
    None
  }
}

///|
/// Solves the mixed-integer linear constraint system.
pub fn LiaSolver::check(self : LiaSolver) -> LiaResult {
  let simp = @lra.Simplex::new()
  for _ in 0..<self.num_vars {
    let _ = simp.new_var()
  }
  let all_tags_set : Set[Int32] = Set([])
  for c in self.constraints {
    all_tags_set.insert(c.tag)
    let (norm_c, feasible) = self.normalize_constraint(c)
    if !feasible {
      return LiaResult::Infeasible([c.tag])
    }
    simp.assert_constraint(norm_c.expr, norm_c.kind, norm_c.tag)
  }
  // First check continuous LRA relaxation; if already infeasible, return exact minimal Simplex conflict!
  match simp.check() {
    @lra.SimplexResult::Infeasible(tags) => return LiaResult::Infeasible(tags)
    @lra.SimplexResult::Feasible => ()
  }
  // Apply up to 8 rounds of Gomory cuts at root node to tighten polytope
  for _ in 0..<8 {
    let mut added_cut = false
    for v in 0..<self.num_vars {
      if self.is_int[v] {
        match self.try_gomory_cut(simp, v) {
          Some(cut_expr) => {
            simp.assert_constraint(cut_expr, @lra.BoundKind::Ge, -1)
            added_cut = true
            break
          }
          None => ()
        }
      }
    }
    if !added_cut {
      break
    }
    match simp.check() {
      @lra.SimplexResult::Infeasible(_) => {
        let all_tags : Array[Int32] = []
        all_tags_set.each(fn(t) { all_tags.push(t) })
        all_tags.sort()
        return LiaResult::Infeasible(all_tags)
      }
      @lra.SimplexResult::Feasible => ()
    }
  }
  // Branch-and-Bound search over fractional integer variables (BFS/DFS queue with node cap)
  let stack : Array[@lra.Simplex] = [simp]
  let max_nodes = 8000
  let mut visited = 0
  while stack.length() > 0 {
    if visited >= max_nodes {
      return LiaResult::Unknown("LIA branch-and-bound node limit exceeded")
    }
    visited += 1
    let cur = stack.pop().unwrap()
    match cur.check() {
      @lra.SimplexResult::Infeasible(_) => continue
      @lra.SimplexResult::Feasible => ()
    }
    let model = cur.extract_model()
    // Find an integer variable with fractional value (pick most fractional: closest to 0.5)
    let mut branch_var = -1
    let mut best_dist = @arith.Rational::one()
    let half = @arith.Rational::from_ints(1, 2)
    for v in 0..<self.num_vars {
      if self.is_int[v] && !model[v].is_int() {
        let f = model[v].frac()
        let dist = (f - half).abs()
        if branch_var < 0 || dist < best_dist {
          branch_var = v
          best_dist = dist
        }
      }
    }
    if branch_var < 0 {
      // All integer variables have exact integer values!
      return LiaResult::Feasible(model)
    }
    let fl = model[branch_var].floor()
    let ce = model[branch_var].ceil()
    // Left branch: x <= floor(v)
    let left = cur.clone()
    left.assert_upper(
      branch_var,
      @arith.DeltaRational::from_rational(@arith.Rational::from_bigint(fl)),
      -1,
    )
    // Right branch: x >= ceil(v)
    let right = cur.clone()
    right.assert_lower(
      branch_var,
      @arith.DeltaRational::from_rational(@arith.Rational::from_bigint(ce)),
      -1,
    )
    // Push both branches (try closer branch first)
    if model[branch_var].frac() < half {
      stack.push(right)
      stack.push(left)
    } else {
      stack.push(left)
      stack.push(right)
    }
  }
  let all_tags : Array[Int32] = []
  all_tags_set.each(fn(t) { all_tags.push(t) })
  all_tags.sort()
  LiaResult::Infeasible(all_tags)
}
