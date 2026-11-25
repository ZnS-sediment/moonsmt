///|
/// Polarity-aware Tseitin CNF clausifier & bidirectional theory atom registry.
///
/// Transforms arbitrary multi-sorted SMT boolean formulas into CNF clauses in
/// `@sat.SatSolver`, while:
/// - Lifting non-boolean `ite`, `abs`, and constant-divisor `div`/`mod` terms
///   into fresh proxy variables with defining side constraints;
/// - Caching subformulas (`expr_to_lit`) for linear encoding size;
/// - Maintaining bidirectional mapping between theory atoms and SAT variables.
pub struct Clausifier {
  priv expr_to_lit : Map[@ast.Expr, @sat.Lit]
  priv atom_to_var : Map[@ast.Expr, Int32]
  priv var_to_atom : Map[Int32, @ast.Expr]
  priv bool_var_to_sat : Map[String, Int32]
  priv sat_to_bool_var : Map[Int32, String]
  priv lifted_cache : Map[@ast.Expr, @ast.Expr]
  priv mut fresh_counter : Int32
}

///|
pub fn Clausifier::new() -> Clausifier {
  {
    expr_to_lit: Map([]),
    atom_to_var: Map([]),
    var_to_atom: Map([]),
    bool_var_to_sat: Map([]),
    sat_to_bool_var: Map([]),
    lifted_cache: Map([]),
    fresh_counter: 0,
  }
}

///|
fn Clausifier::fresh_proxy_name(self : Clausifier, prefix : String) -> String {
  let id = self.fresh_counter
  self.fresh_counter += 1
  "__moonsmt_" + prefix + "_" + id.to_string()
}

///|
pub fn Clausifier::get_atom(self : Clausifier, var_id : Int32) -> @ast.Expr? {
  self.var_to_atom.get(var_id)
}

///|
pub fn Clausifier::get_atom_var(self : Clausifier, atom : @ast.Expr) -> Int32? {
  self.atom_to_var.get(atom)
}

///|
pub fn Clausifier::all_atoms(self : Clausifier) -> Array[(Int32, @ast.Expr)] {
  let out : Array[(Int32, @ast.Expr)] = []
  self.var_to_atom.each(fn(v, a) { out.push((v, a)) })
  out
}

///|
pub fn Clausifier::bool_vars(self : Clausifier) -> Map[String, Int32] {
  self.bool_var_to_sat
}

///|
/// Registers or retrieves the SAT literal corresponding to a theory atom.
pub fn Clausifier::intern_atom(
  self : Clausifier,
  atom : @ast.Expr,
  sat : @sat.SatSolver,
) -> @sat.Lit {
  let norm = @ast.simplify(atom)
  match norm {
    @ast.Expr::BoolConst(true) => {
      let v = self.get_true_var(sat)
      @sat.Lit::pos(v)
    }
    @ast.Expr::BoolConst(false) => {
      let v = self.get_true_var(sat)
      @sat.Lit::neg(v)
    }
    @ast.Expr::Not(inner) => self.intern_atom(inner, sat).not_lit()
    _ =>
      match self.atom_to_var.get(norm) {
        Some(v) => @sat.Lit::pos(v)
        None => {
          let v = sat.new_var()
          self.atom_to_var.set(norm, v)
          self.var_to_atom.set(v, norm)
          self.expr_to_lit.set(norm, @sat.Lit::pos(v))
          @sat.Lit::pos(v)
        }
      }
  }
}

///|
fn Clausifier::get_true_var(self : Clausifier, sat : @sat.SatSolver) -> Int32 {
  let key = @ast.Expr::BoolConst(true)
  match self.expr_to_lit.get(key) {
    Some(l) => l.var_id()
    None => {
      let v = sat.new_var()
      let _ = sat.add_permanent_clause([@sat.Lit::pos(v)])
      self.expr_to_lit.set(key, @sat.Lit::pos(v))
      v
    }
  }
}

///|
/// Lifts non-Boolean `Ite`, `Abs`, and constant-divisor `IntDiv`/`IntMod`
/// terms into fresh proxy variables, emitting their defining axioms into `side`.
pub fn Clausifier::lift_terms(
  self : Clausifier,
  expr : @ast.Expr,
  side : Array[@ast.Expr],
) -> @ast.Expr {
  match expr {
    @ast.Expr::Ite(c, t, e) if expr.sort() != @ast.Sort::Bool => {
      let lc = self.lift_terms(c, side)
      let lt = self.lift_terms(t, side)
      let le = self.lift_terms(e, side)
      let key = @ast.Expr::Ite(lc, lt, le)
      match self.lifted_cache.get(key) {
        Some(proxy) => proxy
        None => {
          let proxy = @ast.Expr::Var(self.fresh_proxy_name("ite"), lt.sort())
          self.lifted_cache.set(key, proxy)
          side.push(@ast.Expr::Implies(lc, @ast.Expr::Eq(proxy, lt)))
          side.push(
            @ast.Expr::Implies(@ast.Expr::Not(lc), @ast.Expr::Eq(proxy, le)),
          )
          proxy
        }
      }
    }
    @ast.Expr::Abs(a) => {
      let la = self.lift_terms(a, side)
      let zero = if la.sort() == @ast.Sort::Real {
        @ast.Expr::RealConst(@arith.Rational::zero())
      } else {
        @ast.Expr::int_val(0)
      }
      self.lift_terms(
        @ast.Expr::Ite(@ast.Expr::Ge(la, zero), la, @ast.Expr::Neg(la)),
        side,
      )
    }
    @ast.Expr::IntDiv(a, @ast.Expr::IntConst(d)) if d != 0N => {
      let la = self.lift_terms(a, side)
      let key = @ast.Expr::IntDiv(la, @ast.Expr::IntConst(d))
      match self.lifted_cache.get(key) {
        Some(proxy) => proxy
        None => {
          let q = @ast.Expr::Var(self.fresh_proxy_name("divq"), @ast.Sort::Int)
          let r = @ast.Expr::Var(self.fresh_proxy_name("divr"), @ast.Sort::Int)
          self.lifted_cache.set(key, q)
          let abs_d = @arith.bigint_abs(d)
          // Euclidean division semantics: la = d * q + r /\ 0 <= r < |d|
          side.push(
            @ast.Expr::Eq(
              la,
              @ast.Expr::Add([@ast.Expr::Mul(@ast.Expr::IntConst(d), q), r]),
            ),
          )
          side.push(@ast.Expr::Ge(r, @ast.Expr::int_val(0)))
          side.push(@ast.Expr::Lt(r, @ast.Expr::IntConst(abs_d)))
          q
        }
      }
    }
    @ast.Expr::IntMod(a, @ast.Expr::IntConst(d)) if d != 0N => {
      let la = self.lift_terms(a, side)
      let key = @ast.Expr::IntMod(la, @ast.Expr::IntConst(d))
      match self.lifted_cache.get(key) {
        Some(proxy) => proxy
        None => {
          let q = @ast.Expr::Var(self.fresh_proxy_name("modq"), @ast.Sort::Int)
          let r = @ast.Expr::Var(self.fresh_proxy_name("modr"), @ast.Sort::Int)
          self.lifted_cache.set(key, r)
          let abs_d = @arith.bigint_abs(d)
          side.push(
            @ast.Expr::Eq(
              la,
              @ast.Expr::Add([@ast.Expr::Mul(@ast.Expr::IntConst(d), q), r]),
            ),
          )
          side.push(@ast.Expr::Ge(r, @ast.Expr::int_val(0)))
          side.push(@ast.Expr::Lt(r, @ast.Expr::IntConst(abs_d)))
          r
        }
      }
    }
    _ => expr.map_children(fn(ch) { self.lift_terms(ch, side) })
  }
}

///|
/// Encodes a boolean formula into CNF clauses and returns its representing SAT literal.
/// The Tseitin definition clauses are added permanently (they are definitional
/// equivalences valid across all push/pop scopes).
pub fn Clausifier::encode_expr(
  self : Clausifier,
  raw_expr : @ast.Expr,
  sat : @sat.SatSolver,
) -> @sat.Lit {
  let side : Array[@ast.Expr] = []
  let expanded = @ast.expand_distinct(@ast.simplify(raw_expr))
  let lifted = self.lift_terms(expanded, side)
  // Emit lifted side-condition definitions permanently
  for ax in side {
    let ax_lit = self.encode_lifted(ax, sat)
    let _ = sat.add_permanent_clause([ax_lit])
  }
  self.encode_lifted(lifted, sat)
}

///|
/// Asserts a boolean formula as true in the current scope of `sat`.
/// Returns `false` if immediately unsatisfiable at level 0.
pub fn Clausifier::assert_formula(
  self : Clausifier,
  raw_expr : @ast.Expr,
  sat : @sat.SatSolver,
) -> Bool {
  let side : Array[@ast.Expr] = []
  let expanded = @ast.expand_distinct(@ast.simplify(raw_expr))
  let lifted = self.lift_terms(expanded, side)
  for ax in side {
    if !self.assert_top_lifted(ax, sat, true) {
      return false
    }
  }
  self.assert_top_lifted(lifted, sat, false)
}

///|
fn Clausifier::assert_top_lifted(
  self : Clausifier,
  expr : @ast.Expr,
  sat : @sat.SatSolver,
  permanent : Bool,
) -> Bool {
  match expr {
    @ast.Expr::BoolConst(true) => true
    @ast.Expr::BoolConst(false) =>
      if permanent {
        sat.add_permanent_clause([])
      } else {
        sat.add_clause([])
      }
    @ast.Expr::And(args) => {
      for a in args {
        if !self.assert_top_lifted(a, sat, permanent) {
          return false
        }
      }
      true
    }
    @ast.Expr::Or(args) => {
      let cl : Array[@sat.Lit] = []
      for a in args {
        cl.push(self.encode_lifted(a, sat))
      }
      if permanent {
        sat.add_permanent_clause(cl)
      } else {
        sat.add_clause(cl)
      }
    }
    _ => {
      let lit = self.encode_lifted(expr, sat)
      if permanent {
        sat.add_permanent_clause([lit])
      } else {
        sat.add_clause([lit])
      }
    }
  }
}

///|
fn Clausifier::encode_lifted(
  self : Clausifier,
  expr : @ast.Expr,
  sat : @sat.SatSolver,
) -> @sat.Lit {
  let norm = @ast.simplify(expr)
  match norm {
    @ast.Expr::BoolConst(true) => return @sat.Lit::pos(self.get_true_var(sat))
    @ast.Expr::BoolConst(false) => return @sat.Lit::neg(self.get_true_var(sat))
    @ast.Expr::Not(inner) => return self.encode_lifted(inner, sat).not_lit()
    _ => ()
  }
  match self.expr_to_lit.get(norm) {
    Some(l) => return l
    None => ()
  }
  match norm {
    @ast.Expr::Var(name, @ast.Sort::Bool) => {
      let v = match self.bool_var_to_sat.get(name) {
        Some(existing) => existing
        None => {
          let nv = sat.new_var()
          self.bool_var_to_sat.set(name, nv)
          self.sat_to_bool_var.set(nv, name)
          nv
        }
      }
      let l = @sat.Lit::pos(v)
      self.expr_to_lit.set(norm, l)
      l
    }
    @ast.Expr::And(args) => {
      let lits = args.map(fn(a) { self.encode_lifted(a, sat) })
      let out = @sat.Lit::pos(sat.new_var())
      // out => l_i  <=>  (~out \/ l_i)
      // (/\ l_i) => out  <=>  (out \/ ~l_0 \/ ... \/ ~l_k)
      let big : Array[@sat.Lit] = [out]
      for l in lits {
        let _ = sat.add_permanent_clause([out.not_lit(), l])
        big.push(l.not_lit())
      }
      let _ = sat.add_permanent_clause(big)
      self.expr_to_lit.set(norm, out)
      out
    }
    @ast.Expr::Or(args) => {
      let lits = args.map(fn(a) { self.encode_lifted(a, sat) })
      let out = @sat.Lit::pos(sat.new_var())
      // l_i => out  <=>  (~l_i \/ out)
      // out => (\/ l_i)  <=>  (~out \/ l_0 \/ ... \/ l_k)
      let big : Array[@sat.Lit] = [out.not_lit()]
      for l in lits {
        let _ = sat.add_permanent_clause([l.not_lit(), out])
        big.push(l)
      }
      let _ = sat.add_permanent_clause(big)
      self.expr_to_lit.set(norm, out)
      out
    }
    @ast.Expr::Implies(a, b) => {
      let la = self.encode_lifted(a, sat)
      let lb = self.encode_lifted(b, sat)
      let out = @sat.Lit::pos(sat.new_var())
      // out <=> (~la \/ lb)
      let _ = sat.add_permanent_clause([out.not_lit(), la.not_lit(), lb])
      let _ = sat.add_permanent_clause([la, out])
      let _ = sat.add_permanent_clause([lb.not_lit(), out])
      self.expr_to_lit.set(norm, out)
      out
    }
    @ast.Expr::Xor(a, b) => {
      let la = self.encode_lifted(a, sat)
      let lb = self.encode_lifted(b, sat)
      let out = @sat.Lit::pos(sat.new_var())
      // out <=> (la != lb)
      let _ = sat.add_permanent_clause([out.not_lit(), la, lb])
      let _ = sat.add_permanent_clause([
        out.not_lit(),
        la.not_lit(),
        lb.not_lit(),
      ])
      let _ = sat.add_permanent_clause([out, la.not_lit(), lb])
      let _ = sat.add_permanent_clause([out, la, lb.not_lit()])
      self.expr_to_lit.set(norm, out)
      out
    }
    @ast.Expr::Eq(a, b) if a.sort() == @ast.Sort::Bool &&
      b.sort() == @ast.Sort::Bool => {
      let la = self.encode_lifted(a, sat)
      let lb = self.encode_lifted(b, sat)
      let out = @sat.Lit::pos(sat.new_var())
      // out <=> (la == lb)
      let _ = sat.add_permanent_clause([out.not_lit(), la.not_lit(), lb])
      let _ = sat.add_permanent_clause([out.not_lit(), la, lb.not_lit()])
      let _ = sat.add_permanent_clause([out, la, lb])
      let _ = sat.add_permanent_clause([out, la.not_lit(), lb.not_lit()])
      self.expr_to_lit.set(norm, out)
      out
    }
    @ast.Expr::Ite(c, t, e) if t.sort() == @ast.Sort::Bool => {
      let lc = self.encode_lifted(c, sat)
      let lt = self.encode_lifted(t, sat)
      let le = self.encode_lifted(e, sat)
      let out = @sat.Lit::pos(sat.new_var())
      // c => (out <=> t) and ~c => (out <=> e)
      let _ = sat.add_permanent_clause([lc.not_lit(), out.not_lit(), lt])
      let _ = sat.add_permanent_clause([lc.not_lit(), lt.not_lit(), out])
      let _ = sat.add_permanent_clause([lc, out.not_lit(), le])
      let _ = sat.add_permanent_clause([lc, le.not_lit(), out])
      self.expr_to_lit.set(norm, out)
      out
    }
    // Theory atom (arith inequality, equality on non-Bool, BV comparison, UF predicate)
    _ => self.intern_atom(norm, sat)
  }
}
