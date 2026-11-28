///|
/// Comparison operator for linear arithmetic atoms.
#derive(Eq, Debug)
pub(all) enum BoundKind {
  Le
  Lt
  Ge
  Gt
  Eq
}

///|
/// Outcome of a Dual Simplex feasibility check.
#derive(Eq, Debug)
pub(all) enum SimplexResult {
  Feasible
  Infeasible(Array[Int32]) // minimal set of conflicting assertion tags
}

///|
/// Bound with provenance tag for minimal conflict explanation.
priv struct TaggedBound {
  val : @arith.DeltaRational
  tag : Int32
}

///|
/// Dutertre–de Moura General Dual Simplex solver for Linear Real Arithmetic.
///
/// Maintains the tableau invariant:
///   for every basic variable `x_i`:   x_i = Σ_{j ∈ N} a_{ij} * x_j
///   for every non-basic variable `x_j`: l_j <= β(x_j) <= u_j
/// Uses exact arbitrary-precision `Rational` coefficients and `DeltaRational`
/// bounds (`r + k·ε`) to solve strict and non-strict linear inequalities with
/// Bland's anti-cycling rule and minimal infeasible-row conflict extraction.
pub struct Simplex {
  priv mut num_vars : Int32
  priv is_basic : Array[Bool]
  priv basic_rows : Map[Int32, Map[Int32, @arith.Rational]] // basic var -> { nonbasic var -> coeff }
  priv col_rows : Array[Array[Int32]] // nonbasic var -> basic vars whose row contains it
  priv beta : Array[@arith.DeltaRational] // current assignment β(x_i)
  priv lower : Array[TaggedBound?]
  priv upper : Array[TaggedBound?]
  // Direct bound conflict detected before pivoting
  priv mut immediate_conflict : Array[Int32]?
}

///|
pub fn Simplex::new() -> Simplex {
  {
    num_vars: 0,
    is_basic: [],
    basic_rows: Map([]),
    col_rows: [],
    beta: [],
    lower: [],
    upper: [],
    immediate_conflict: None,
  }
}

///|
/// Clones the entire Simplex state (used for LIA Branch-and-Bound branching).
pub fn Simplex::clone(self : Simplex) -> Simplex {
  let rows_copy : Map[Int32, Map[Int32, @arith.Rational]] = Map([])
  self.basic_rows.each(fn(bi, row) {
    let rcopy : Map[Int32, @arith.Rational] = Map([])
    row.each(fn(nj, c) { rcopy.set(nj, c) })
    rows_copy.set(bi, rcopy)
  })
  let cols_copy : Array[Array[Int32]] = []
  for col in self.col_rows {
    cols_copy.push(col.copy())
  }
  {
    num_vars: self.num_vars,
    is_basic: self.is_basic.copy(),
    basic_rows: rows_copy,
    col_rows: cols_copy,
    beta: self.beta.copy(),
    lower: self.lower.copy(),
    upper: self.upper.copy(),
    immediate_conflict: match self.immediate_conflict {
      Some(c) => Some(c.copy())
      None => None
    },
  }
}

///|
/// Allocates a new non-basic problem variable (initialized to β = 0) and returns its ID.
pub fn Simplex::new_var(self : Simplex) -> Int32 {
  let id = self.num_vars
  self.num_vars += 1
  self.is_basic.push(false)
  self.col_rows.push([])
  self.beta.push(@arith.DeltaRational::zero())
  self.lower.push(None)
  self.upper.push(None)
  id
}

///|
pub fn Simplex::num_vars(self : Simplex) -> Int32 {
  self.num_vars
}

///|
pub fn Simplex::is_var_basic(self : Simplex, v : Int32) -> Bool {
  self.is_basic[v]
}

///|
pub fn Simplex::beta_of(self : Simplex, v : Int32) -> @arith.DeltaRational {
  self.beta[v]
}

///|
pub fn Simplex::basic_row_terms(
  self : Simplex,
  basic_var : Int32,
) -> Map[Int32, @arith.Rational]? {
  self.basic_rows.get(basic_var)
}

///|
pub fn Simplex::lower_bound(self : Simplex, v : Int32) -> @arith.DeltaRational? {
  match self.lower[v] {
    Some(tb) => Some(tb.val)
    None => None
  }
}

///|
pub fn Simplex::upper_bound(self : Simplex, v : Int32) -> @arith.DeltaRational? {
  match self.upper[v] {
    Some(tb) => Some(tb.val)
    None => None
  }
}

///|
/// Introduces a basic slack variable `s = Σ c_j x_j` (expressed in terms of
/// current non-basic variables by substituting any currently basic `x_k`).
pub fn Simplex::add_row(self : Simplex, expr : @arith.LinearExpr) -> Int32 {
  let slack = self.num_vars
  self.num_vars += 1
  self.is_basic.push(true)
  self.col_rows.push([])
  self.lower.push(None)
  self.upper.push(None)
  // Expand any basic variables appearing in `expr` so row only mentions non-basic vars
  let row : Map[Int32, @arith.Rational] = Map([])
  expr.terms.each(fn(v, c) {
    if !c.is_zero() {
      if self.is_basic[v] {
        match self.basic_rows.get(v) {
          Some(brow) =>
            brow.each(fn(nb, bc) {
              let prev = match row.get(nb) {
                Some(p) => p
                None => @arith.Rational::zero()
              }
              let next = prev + c * bc
              if next.is_zero() {
                row.remove(nb)
              } else {
                row.set(nb, next)
              }
            })
          None => ()
        }
      } else {
        let prev = match row.get(v) {
          Some(p) => p
          None => @arith.Rational::zero()
        }
        let next = prev + c
        if next.is_zero() {
          row.remove(v)
        } else {
          row.set(v, next)
        }
      }
    }
  })
  // Compute β(slack) = Σ row[nb] * β(nb)
  let mut val = @arith.DeltaRational::zero()
  row.each(fn(nb, c) {
    val = val + self.beta[nb].scale(c)
    self.col_rows[nb].push(slack)
  })
  self.beta.push(val)
  self.basic_rows.set(slack, row)
  slack
}

///|
/// Updates a non-basic variable `x_j` to `new_val` and adjusts every dependent basic variable.
fn Simplex::update_nonbasic(
  self : Simplex,
  j : Int32,
  new_val : @arith.DeltaRational,
) -> Unit {
  let diff = new_val - self.beta[j]
  if diff.is_zero() {
    return
  }
  self.beta[j] = new_val
  for bi in self.col_rows[j] {
    match self.basic_rows.get(bi) {
      Some(row) =>
        match row.get(j) {
          Some(a_ij) => self.beta[bi] = self.beta[bi] + diff.scale(a_ij)
          None => ()
        }
      None => ()
    }
  }
}

///|
/// Asserts lower bound `v >= bound` with provenance `tag`.
pub fn Simplex::assert_lower(
  self : Simplex,
  v : Int32,
  bound : @arith.DeltaRational,
  tag : Int32,
) -> Unit {
  if self.immediate_conflict is Some(_) {
    return
  }
  match self.lower[v] {
    Some(existing) => if bound <= existing.val { return }
    None => ()
  }
  match self.upper[v] {
    Some(ub) =>
      if bound > ub.val {
        let tags : Array[Int32] = if tag == ub.tag {
          [tag]
        } else if tag < ub.tag {
          [tag, ub.tag]
        } else {
          [ub.tag, tag]
        }
        self.immediate_conflict = Some(tags)
        return
      }
    None => ()
  }
  self.lower[v] = Some({ val: bound, tag, })
  if !self.is_basic[v] && self.beta[v] < bound {
    self.update_nonbasic(v, bound)
  }
}

///|
/// Asserts upper bound `v <= bound` with provenance `tag`.
pub fn Simplex::assert_upper(
  self : Simplex,
  v : Int32,
  bound : @arith.DeltaRational,
  tag : Int32,
) -> Unit {
  if self.immediate_conflict is Some(_) {
    return
  }
  match self.upper[v] {
    Some(existing) => if bound >= existing.val { return }
    None => ()
  }
  match self.lower[v] {
    Some(lb) =>
      if bound < lb.val {
        let tags : Array[Int32] = if tag == lb.tag {
          [tag]
        } else if tag < lb.tag {
          [tag, lb.tag]
        } else {
          [lb.tag, tag]
        }
        self.immediate_conflict = Some(tags)
        return
      }
    None => ()
  }
  self.upper[v] = Some({ val: bound, tag, })
  if !self.is_basic[v] && self.beta[v] > bound {
    self.update_nonbasic(v, bound)
  }
}

///|
/// Asserts a linear constraint `expr <op> 0` (i.e. `Σ c_i x_i + constant <op> 0`)
/// justified by `tag`.
pub fn Simplex::assert_constraint(
  self : Simplex,
  expr : @arith.LinearExpr,
  kind : BoundKind,
  tag : Int32,
) -> Unit {
  if self.immediate_conflict is Some(_) {
    return
  }
  // Handle purely constant constraint `c <op> 0`
  if expr.is_constant() {
    let c = expr.constant
    let sat = match kind {
      Le => c <= @arith.Rational::zero()
      Lt => c < @arith.Rational::zero()
      Ge => c >= @arith.Rational::zero()
      Gt => c > @arith.Rational::zero()
      Eq => c.is_zero()
    }
    if !sat {
      self.immediate_conflict = Some([tag])
    }
    return
  }
  // Constraint is `sum_terms <op> -constant`
  let rhs = -expr.constant
  // Fast path: single variable `a * x <op> rhs`
  if expr.terms.length() == 1 {
    let mut single_v = 0
    let mut single_c = @arith.Rational::one()
    expr.terms.each(fn(v, c) {
      single_v = v
      single_c = c
    })
    let bound_r = rhs / single_c
    let flip = single_c.is_neg()
    let eff_kind = if flip {
      match kind {
        Le => BoundKind::Ge
        Lt => BoundKind::Gt
        Ge => BoundKind::Le
        Gt => BoundKind::Lt
        Eq => BoundKind::Eq
      }
    } else {
      kind
    }
    self.apply_var_bound(single_v, bound_r, eff_kind, tag)
    return
  }
  // General linear combination: introduce basic slack s = Σ c_i x_i
  let pure_linear = { ..expr, constant: @arith.Rational::zero(), }
  let slack = self.add_row(pure_linear)
  self.apply_var_bound(slack, rhs, kind, tag)
}

///|
fn Simplex::apply_var_bound(
  self : Simplex,
  v : Int32,
  rhs : @arith.Rational,
  kind : BoundKind,
  tag : Int32,
) -> Unit {
  match kind {
    Le => self.assert_upper(v, @arith.DeltaRational::from_rational(rhs), tag)
    Lt => self.assert_upper(v, @arith.DeltaRational::strict_below(rhs), tag)
    Ge => self.assert_lower(v, @arith.DeltaRational::from_rational(rhs), tag)
    Gt => self.assert_lower(v, @arith.DeltaRational::strict_above(rhs), tag)
    Eq => {
      let dr = @arith.DeltaRational::from_rational(rhs)
      self.assert_lower(v, dr, tag)
      self.assert_upper(v, dr, tag)
    }
  }
}

///|
/// Performs a Simplex pivot swapping basic variable `i` and non-basic variable `j`,
/// and sets `x_i` to `target_val`.
fn Simplex::pivot_and_update(
  self : Simplex,
  i : Int32,
  j : Int32,
  target_val : @arith.DeltaRational,
) -> Unit {
  let old_row = self.basic_rows.get(i).unwrap()
  let a_ij = old_row.get(j).unwrap()
  let theta = (target_val - self.beta[i]).div_rational(a_ij)
  self.beta[i] = target_val
  self.beta[j] = self.beta[j] + theta
  // Update all other basic variables whose row mentions j
  for bk in self.col_rows[j] {
    if bk != i {
      match self.basic_rows.get(bk) {
        Some(krow) =>
          match krow.get(j) {
            Some(a_kj) => self.beta[bk] = self.beta[bk] + theta.scale(a_kj)
            None => ()
          }
        None => ()
      }
    }
  }
  // Express j = (1/a_ij) * i - Σ_{k != j} (a_ik / a_ij) * k
  let new_row_j : Map[Int32, @arith.Rational] = Map([])
  let inv_a = a_ij.inv()
  new_row_j.set(i, inv_a)
  old_row.each(fn(k, a_ik) { if k != j { new_row_j.set(k, -(a_ik * inv_a)) } })
  // Remove i from basic_rows and detach old col_rows references to i
  self.basic_rows.remove(i)
  old_row.each(fn(k, _c) { remove_from_vec(self.col_rows[k], i) })
  // Substitute j's new row into every other basic row that contains j
  let dependent_rows = self.col_rows[j].copy()
  self.col_rows[j].clear()
  for bk in dependent_rows {
    if bk == i {
      continue
    }
    match self.basic_rows.get(bk) {
      Some(krow) =>
        match krow.get(j) {
          Some(a_kj) => {
            krow.remove(j)
            new_row_j.each(fn(col_var, coeff_j) {
              let had = krow.contains(col_var)
              let prev = match krow.get(col_var) {
                Some(p) => p
                None => @arith.Rational::zero()
              }
              let next = prev + a_kj * coeff_j
              if next.is_zero() {
                if had {
                  krow.remove(col_var)
                  remove_from_vec(self.col_rows[col_var], bk)
                }
              } else {
                krow.set(col_var, next)
                if !had {
                  self.col_rows[col_var].push(bk)
                }
              }
            })
          }
          None => ()
        }
      None => ()
    }
  }
  // Install j as basic and i as non-basic
  self.is_basic[i] = false
  self.is_basic[j] = true
  self.basic_rows.set(j, new_row_j)
  new_row_j.each(fn(col_var, _c) { self.col_rows[col_var].push(j) })
}

///|
fn remove_from_vec(arr : Array[Int32], target : Int32) -> Unit {
  let mut idx = 0
  while idx < arr.length() {
    if arr[idx] == target {
      let last = arr.pop().unwrap()
      if idx < arr.length() {
        arr[idx] = last
      }
      return
    }
    idx += 1
  }
}

///|
/// Runs the Dutertre–de Moura Dual Simplex feasibility loop using Bland's rule.
pub fn Simplex::check(self : Simplex) -> SimplexResult {
  match self.immediate_conflict {
    Some(tags) => return SimplexResult::Infeasible(tags)
    None => ()
  }
  // Guarantee non-basic invariant before pivoting
  for v in 0..<self.num_vars {
    if !self.is_basic[v] {
      match self.lower[v] {
        Some(lb) if self.beta[v] < lb.val => self.update_nonbasic(v, lb.val)
        _ => ()
      }
      match self.upper[v] {
        Some(ub) if self.beta[v] > ub.val => self.update_nonbasic(v, ub.val)
        _ => ()
      }
    }
  }
  let max_pivots = 50000
  let mut pivots = 0
  while pivots < max_pivots {
    // Bland's rule: select lowest-index basic variable violating its bounds
    let mut violated_basic = -1
    let mut below_lower = false
    for i in 0..<self.num_vars {
      if self.is_basic[i] {
        match self.lower[i] {
          Some(lb) if self.beta[i] < lb.val => {
            violated_basic = i
            below_lower = true
            break
          }
          _ => ()
        }
        match self.upper[i] {
          Some(ub) if self.beta[i] > ub.val => {
            violated_basic = i
            below_lower = false
            break
          }
          _ => ()
        }
      }
    }
    if violated_basic < 0 {
      return SimplexResult::Feasible
    }
    let row = self.basic_rows.get(violated_basic).unwrap()
    // Collect row non-basic variables in ascending order (Bland's rule)
    let nb_vars : Array[Int32] = []
    row.each(fn(j, _c) { nb_vars.push(j) })
    nb_vars.sort()
    let mut pivot_j = -1
    for j in nb_vars {
      let a_ij = row.get(j).unwrap()
      if below_lower {
        // Need to INCREASE x_i: either a_ij > 0 & β(j) < u_j, or a_ij < 0 & β(j) > l_j
        let can_inc = a_ij.is_pos() &&
          (match self.upper[j] {
            None => true
            Some(ub) => self.beta[j] < ub.val
          })
        let can_dec = a_ij.is_neg() &&
          (match self.lower[j] {
            None => true
            Some(lb) => self.beta[j] > lb.val
          })
        if can_inc || can_dec {
          pivot_j = j
          break
        }
      } else {
        // Need to DECREASE x_i: either a_ij > 0 & β(j) > l_j, or a_ij < 0 & β(j) < u_j
        let can_dec = a_ij.is_pos() &&
          (match self.lower[j] {
            None => true
            Some(lb) => self.beta[j] > lb.val
          })
        let can_inc = a_ij.is_neg() &&
          (match self.upper[j] {
            None => true
            Some(ub) => self.beta[j] < ub.val
          })
        if can_inc || can_dec {
          pivot_j = j
          break
        }
      }
    }
    if pivot_j < 0 {
      // Unsatisfiable! Extract minimal conflicting set of bound tags from row
      let tags_set : Set[Int32] = Set([])
      if below_lower {
        match self.lower[violated_basic] {
          Some(lb) => if lb.tag >= 0 { tags_set.insert(lb.tag) }
          None => ()
        }
        row.each(fn(j, a_ij) {
          if a_ij.is_pos() {
            match self.upper[j] {
              Some(ub) => if ub.tag >= 0 { tags_set.insert(ub.tag) }
              None => ()
            }
          } else if a_ij.is_neg() {
            match self.lower[j] {
              Some(lb) => if lb.tag >= 0 { tags_set.insert(lb.tag) }
              None => ()
            }
          }
        })
      } else {
        match self.upper[violated_basic] {
          Some(ub) => if ub.tag >= 0 { tags_set.insert(ub.tag) }
          None => ()
        }
        row.each(fn(j, a_ij) {
          if a_ij.is_pos() {
            match self.lower[j] {
              Some(lb) => if lb.tag >= 0 { tags_set.insert(lb.tag) }
              None => ()
            }
          } else if a_ij.is_neg() {
            match self.upper[j] {
              Some(ub) => if ub.tag >= 0 { tags_set.insert(ub.tag) }
              None => ()
            }
          }
        })
      }
      let out : Array[Int32] = []
      tags_set.each(fn(t) { out.push(t) })
      out.sort()
      return SimplexResult::Infeasible(out)
    }
    let target = if below_lower {
      self.lower[violated_basic].unwrap().val
    } else {
      self.upper[violated_basic].unwrap().val
    }
    self.pivot_and_update(violated_basic, pivot_j, target)
    pivots += 1
  }
  SimplexResult::Infeasible([])
}

///|
/// Extracts an exact concrete `Rational` assignment for all variables `0..<num_vars`
/// satisfying both strict (`<`, `>`) and non-strict (`<=`, `>=`, `=`) constraints.
pub fn Simplex::extract_model(self : Simplex) -> Array[@arith.Rational] {
  let pairs : Array[(@arith.DeltaRational, @arith.DeltaRational)] = []
  for v in 0..<self.num_vars {
    match self.lower[v] {
      Some(lb) => pairs.push((lb.val, self.beta[v]))
      None => ()
    }
    match self.upper[v] {
      Some(ub) => pairs.push((self.beta[v], ub.val))
      None => ()
    }
  }
  let delta = @arith.choose_safe_delta(pairs)
  let vals : Array[@arith.Rational] = []
  for v in 0..<self.num_vars {
    vals.push(self.beta[v].evaluate(delta))
  }
  vals
}
