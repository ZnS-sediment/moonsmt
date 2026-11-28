///|
/// Recorded user assertion with optional `:named` label and activation literal
/// for minimal UNSAT core extraction.
priv struct RecordedAssertion {
  expr : @ast.Expr
  name : String?
  act_lit : @sat.Lit?
}

///|
/// Unified CDCL(T) + Delayed Theory Combination (Nelson–Oppen) SMT Solver.
///
/// Coordinates:
/// - `@sat.SatSolver` (CDCL with 2WL, VSIDS, 1-UIP, Luby restarts, scopes, assumptions)
/// - `@clausify.Clausifier` (Tseitin CNF, ITE/Abs/Div/Mod lifting, atom registry)
/// - `@bv.BitBlaster` (eager arbitrary-width bit-vector circuits)
/// - `@arrays.ArrayTheory` (lazy McCarthy read-over-write & extensionality axioms)
/// - `@euf.EufSolver` (proof-producing congruence closure)
/// - `@lia.LiaSolver` / `@lra.Simplex` (exact Dual Simplex + Gomory + Branch-and-Bound)
/// - `@validator.validate_model` (optional always-on independent model validator)
pub struct SmtSolver {
  priv mut sat : @sat.SatSolver
  priv mut clausifier : @clausify.Clausifier
  priv mut bv_blaster : @bv.BitBlaster
  priv mut array_theory : @arrays.ArrayTheory
  priv blasted_atoms : Set[Int32]
  priv assertions : Array[RecordedAssertion]
  priv scope_marks : Array[Int32] // assertion stack height at each push()
  priv mut last_model : @ast.Model?
  priv mut last_unsat_core : Array[String]
  priv mut produce_unsat_cores : Bool
  priv mut validate_models : Bool
  priv mut theory_conflicts : Int32
  priv mut theory_lemmas : Int32
}

///|
pub fn SmtSolver::new() -> SmtSolver {
  {
    sat: @sat.SatSolver::new(),
    clausifier: @clausify.Clausifier::new(),
    bv_blaster: @bv.BitBlaster::new(),
    array_theory: @arrays.ArrayTheory::new(),
    blasted_atoms: Set([]),
    assertions: [],
    scope_marks: [],
    last_model: None,
    last_unsat_core: [],
    produce_unsat_cores: true,
    validate_models: true,
    theory_conflicts: 0,
    theory_lemmas: 0,
  }
}

///|
pub fn SmtSolver::set_validate_models(self : SmtSolver, enabled : Bool) -> Unit {
  self.validate_models = enabled
}

///|
pub fn SmtSolver::set_produce_unsat_cores(
  self : SmtSolver,
  enabled : Bool,
) -> Unit {
  self.produce_unsat_cores = enabled
}

///|
pub fn SmtSolver::reset(self : SmtSolver) -> Unit {
  self.sat = @sat.SatSolver::new()
  self.clausifier = @clausify.Clausifier::new()
  self.bv_blaster = @bv.BitBlaster::new()
  self.array_theory = @arrays.ArrayTheory::new()
  self.blasted_atoms.clear()
  self.assertions.clear()
  self.scope_marks.clear()
  self.last_model = None
  self.last_unsat_core = []
  self.theory_conflicts = 0
  self.theory_lemmas = 0
}

///|
pub fn SmtSolver::push(self : SmtSolver) -> Unit {
  self.sat.push()
  self.scope_marks.push(self.assertions.length())
}

///|
pub fn SmtSolver::pop(self : SmtSolver) -> Unit {
  self.sat.pop()
  match self.scope_marks.pop() {
    Some(mark) => self.assertions.truncate(mark)
    None => ()
  }
  self.last_model = None
}

///|
pub fn SmtSolver::get_assertions(self : SmtSolver) -> Array[@ast.Expr] {
  self.assertions.map(fn(a) { a.expr })
}

///|
pub fn SmtSolver::get_model(self : SmtSolver) -> @ast.Model? {
  self.last_model
}

///|
pub fn SmtSolver::get_unsat_core(self : SmtSolver) -> Array[String] {
  self.last_unsat_core.copy()
}

///|
pub fn SmtSolver::theory_conflict_count(self : SmtSolver) -> Int32 {
  self.theory_conflicts
}

///|
pub fn SmtSolver::theory_lemma_count(self : SmtSolver) -> Int32 {
  self.theory_lemmas
}

///|
pub fn SmtSolver::sat_stats(self : SmtSolver) -> @sat.SatStats {
  self.sat.get_stats()
}

///|
/// Bit-blasts any newly interned Bit-Vector atoms inside `clausifier`.
fn SmtSolver::sync_bv_atoms(self : SmtSolver) -> Unit {
  // Loop because blasting ITE conditions may intern additional atoms
  let mut progress = true
  while progress {
    progress = false
    let atoms = self.clausifier.all_atoms()
    for pair in atoms {
      let (vid, atom) = pair
      if !self.blasted_atoms.contains(vid) && @bv.is_bv_atom(atom) {
        self.blasted_atoms.insert(vid)
        progress = true
        self.bv_blaster.link_atom(atom, @sat.Lit::pos(vid), self.sat, fn(cond) {
          self.clausifier.encode_expr(cond, self.sat)
        })
      }
    }
  }
}

///|
/// Asserts a boolean formula into the current scope, optionally tagged with `:named`.
pub fn SmtSolver::assert_expr(
  self : SmtSolver,
  expr : @ast.Expr,
  name~ : String? = None,
) -> Unit {
  self.last_model = None
  match (self.produce_unsat_cores, name) {
    (true, Some(label)) => {
      // Guard named assertion by a fresh assumption literal so SAT extracts exact UNSAT cores
      let act = @sat.Lit::pos(self.sat.new_var())
      let body_lit = self.clausifier.encode_expr(expr, self.sat)
      let _ = self.sat.add_clause([act.not_lit(), body_lit])
      self.assertions.push({ expr, name: Some(label), act_lit: Some(act), })
    }
    _ => {
      let _ = self.clausifier.assert_formula(expr, self.sat)
      self.assertions.push({ expr, name, act_lit: None, })
    }
  }
  self.sync_bv_atoms()
}

///|
/// Checks satisfiability of all currently asserted formulas.
pub fn SmtSolver::check_sat(self : SmtSolver) -> @ast.SolveResult {
  self.check_sat_assuming([])
}

///|
/// Checks satisfiability under additional temporary assumptions.
pub fn SmtSolver::check_sat_assuming(
  self : SmtSolver,
  assumptions : Array[@ast.Expr],
) -> @ast.SolveResult {
  self.last_model = None
  self.last_unsat_core = []
  let assump_lits : Array[@sat.Lit] = []
  let lit_to_name : Map[Int32, String] = Map([])
  for rec in self.assertions {
    match (rec.act_lit, rec.name) {
      (Some(al), Some(nm)) => {
        assump_lits.push(al)
        lit_to_name.set(al.code, nm)
        lit_to_name.set(al.not_lit().code, nm)
      }
      _ => ()
    }
  }
  for a in assumptions {
    let al = self.clausifier.encode_expr(a, self.sat)
    assump_lits.push(al)
  }
  self.sync_bv_atoms()
  let max_rounds = 4000
  let mut round = 0
  while round < max_rounds {
    round += 1
    match self.sat.solve_with_assumptions(assump_lits) {
      @sat.SatResult::Unsat => {
        let core_lits = self.sat.unsat_core()
        let core_names : Array[String] = []
        let seen_names : Set[String] = Set([])
        for cl in core_lits {
          match lit_to_name.get(cl.code) {
            Some(nm) =>
              if !seen_names.contains(nm) {
                seen_names.insert(nm)
                core_names.push(nm)
              }
            None => ()
          }
        }
        core_names.sort()
        self.last_unsat_core = core_names
        return @ast.SolveResult::Unsat
      }
      @sat.SatResult::Sat => ()
    }
    // Collect active theory atoms with their current SAT truth assignment
    let atoms = self.clausifier.all_atoms()
    let active_atoms : Array[(Int32, @ast.Expr, Bool)] = []
    let active_pairs : Array[(@ast.Expr, Bool)] = []
    for pair in atoms {
      let (vid, atom) = pair
      let truth = self.sat.model_value(vid)
      active_atoms.push((vid, atom, truth))
      active_pairs.push((atom, truth))
    }
    // 1. Lazy Array Theory axioms (McCarthy ROW + Extensionality)
    let arr_lemmas = self.array_theory.generate_lemmas(active_pairs)
    if arr_lemmas.length() > 0 {
      for lemma in arr_lemmas {
        self.theory_lemmas += 1
        let lit = self.clausifier.encode_expr(lemma, self.sat)
        let _ = self.sat.add_permanent_clause([lit])
      }
      self.sync_bv_atoms()
      continue
    }
    // 2. EUF Congruence Closure check
    let euf = @euf.EufSolver::new()
    let tag_to_lit : Map[Int32, @sat.Lit] = Map([])
    for entry in active_atoms {
      let (vid, atom, truth) = entry
      let lit = @sat.Lit::from_var(vid, !truth) // currently true literal
      tag_to_lit.set(vid, lit)
      match atom {
        @ast.Expr::Eq(a, b) =>
          if truth {
            euf.assert_eq(a, b, vid)
          } else {
            euf.assert_neq(a, b, vid)
          }
        @ast.Expr::App(_, _, @ast.Sort::Bool) =>
          euf.assert_eq(atom, @ast.Expr::BoolConst(truth), vid)
        _ => {
          // Intern any subterms containing uninterpreted functions or array selects
          let _ = euf.intern(atom)
        }
      }
    }
    // Ensure true != false in EUF when Bool predicates appear
    let t_id = euf.intern(@ast.Expr::BoolConst(true))
    let f_id = euf.intern(@ast.Expr::BoolConst(false))
    if euf.are_equal(t_id, f_id) {
      let reasons = euf.explain(t_id, f_id)
      self.add_blocking_clause(reasons, tag_to_lit)
      continue
    }
    match euf.check() {
      @euf.EufResult::Conflict(tags) => {
        self.add_blocking_clause(tags, tag_to_lit)
        continue
      }
      @euf.EufResult::Consistent => ()
    }
    // 3. Linear Arithmetic (LRA / LIA / LIRA) check
    let arith_res = self.check_arithmetic(active_atoms, tag_to_lit)
    match arith_res {
      ArithCheck::SplitOrConflict => {
        self.sync_bv_atoms()
        continue
      }
      ArithCheck::Unknown(msg) => return @ast.SolveResult::Unknown(msg)
      ArithCheck::Feasible(arith_vals) => {
        // 4. Delayed Theory Combination (Nelson–Oppen interface equality sharing)
        let bv_vals = self.bv_blaster.extract_term_values(self.sat)
        let combined_vals : Map[@ast.Expr, @ast.Value] = Map([])
        arith_vals.each(fn(k, v) { combined_vals.set(k, v) })
        bv_vals.each(fn(k, v) { combined_vals.set(k, v) })
        if self.check_nelson_oppen_sharing(euf, combined_vals, tag_to_lit) {
          self.sync_bv_atoms()
          continue
        }
        // 5. Build unified Model across all theories
        let model = self.build_model(euf, combined_vals)
        // 6. Optional always-on Independent Model Validation
        if self.validate_models {
          let user_exprs = self.get_assertions()
          match @validator.validate_model(user_exprs, model) {
            @validator.ValidationResult::Valid => ()
            @validator.ValidationResult::Invalid(_, msg) => {
              // Check if a missing shared-term equality split resolves it; otherwise report Unknown
              if !self.emit_missing_interface_splits(euf, combined_vals) {
                return @ast.SolveResult::Unknown(
                  "model validation failed: " + msg,
                )
              }
              self.sync_bv_atoms()
              continue
            }
          }
        }
        self.last_model = Some(model)
        return @ast.SolveResult::Sat
      }
    }
  }
  @ast.SolveResult::Unknown("CDCL(T) refinement round limit exceeded")
}

///|
fn SmtSolver::add_blocking_clause(
  self : SmtSolver,
  tags : Array[Int32],
  tag_to_lit : Map[Int32, @sat.Lit],
) -> Unit {
  self.theory_conflicts += 1
  let clause : Array[@sat.Lit] = []
  for t in tags {
    match tag_to_lit.get(t) {
      Some(l) => clause.push(l.not_lit())
      None => ()
    }
  }
  let _ = self.sat.add_permanent_clause(clause)
}

///|
priv enum ArithCheck {
  Feasible(Map[@ast.Expr, @ast.Value])
  SplitOrConflict
  Unknown(String)
}

///|
/// Linearizes an arithmetic expression into an `@arith.LinearExpr` over solver
/// variable IDs. Non-linear or alien subterms (e.g. `f(x)`, `select(a, i)`)
/// are abstracted as Nelson–Oppen interface variables!
fn linearize(
  expr : @ast.Expr,
  var_map : Map[@ast.Expr, Int32],
  var_exprs : Array[@ast.Expr],
  lia : @lia.LiaSolver,
) -> @arith.LinearExpr? {
  match expr {
    @ast.Expr::IntConst(n) =>
      Some(@arith.LinearExpr::from_const(@arith.Rational::from_bigint(n)))
    @ast.Expr::RealConst(r) => Some(@arith.LinearExpr::from_const(r))
    @ast.Expr::ToReal(a) => linearize(a, var_map, var_exprs, lia)
    @ast.Expr::Neg(a) =>
      match linearize(a, var_map, var_exprs, lia) {
        Some(la) => Some(la.neg())
        None => None
      }
    @ast.Expr::Add(args) => {
      let mut acc = @arith.LinearExpr::zero()
      for a in args {
        match linearize(a, var_map, var_exprs, lia) {
          Some(la) => acc = acc.add(la)
          None => return None
        }
      }
      Some(acc)
    }
    @ast.Expr::Sub(a, b) =>
      match
        (
          linearize(a, var_map, var_exprs, lia),
          linearize(b, var_map, var_exprs, lia),
        ) {
        (Some(la), Some(lb)) => Some(la.sub(lb))
        _ => None
      }
    @ast.Expr::Mul(a, b) =>
      match
        (
          linearize(a, var_map, var_exprs, lia),
          linearize(b, var_map, var_exprs, lia),
        ) {
        (Some(la), Some(lb)) =>
          if la.is_constant() {
            Some(lb.scale(la.constant))
          } else if lb.is_constant() {
            Some(la.scale(lb.constant))
          } else {
            None // non-linear product
          }
        _ => None
      }
    @ast.Expr::RealDiv(a, b) =>
      match
        (
          linearize(a, var_map, var_exprs, lia),
          linearize(b, var_map, var_exprs, lia),
        ) {
        (Some(la), Some(lb)) if lb.is_constant() && !lb.constant.is_zero() =>
          Some(la.scale(lb.constant.inv()))
        _ => None
      }
    _ => {
      // Variable or alien interface term (e.g. f(x), select(a, i))
      let vid = match var_map.get(expr) {
        Some(id) => id
        None => {
          let is_int = expr.sort() == @ast.Sort::Int
          let id = lia.new_var(is_int)
          var_map.set(expr, id)
          var_exprs.push(expr)
          id
        }
      }
      Some(@arith.LinearExpr::from_var(vid))
    }
  }
}

///|
fn SmtSolver::check_arithmetic(
  self : SmtSolver,
  active_atoms : Array[(Int32, @ast.Expr, Bool)],
  tag_to_lit : Map[Int32, @sat.Lit],
) -> ArithCheck {
  let lia = @lia.LiaSolver::new()
  let var_map : Map[@ast.Expr, Int32] = Map([])
  let var_exprs : Array[@ast.Expr] = []
  let mut has_arith = false
  // Check for negated arithmetic equality `not (= a b)` which requires trichotomy split
  for entry in active_atoms {
    let (vid, atom, truth) = entry
    match atom {
      @ast.Expr::Eq(a, b) if !truth && a.sort().is_numeric() => {
        // Emit trichotomy lemma: (= a b) \/ (< a b) \/ (> a b)
        let lt_lit = self.clausifier.intern_atom(@ast.Expr::Lt(a, b), self.sat)
        let gt_lit = self.clausifier.intern_atom(@ast.Expr::Gt(a, b), self.sat)
        let eq_lit = @sat.Lit::pos(vid)
        // Only split if neither (< a b) nor (> a b) is already true in current SAT model
        let lt_true = self.sat.model_lit_value(lt_lit)
        let gt_true = self.sat.model_lit_value(gt_lit)
        if !lt_true && !gt_true {
          self.theory_lemmas += 1
          let _ = self.sat.add_permanent_clause([eq_lit, lt_lit, gt_lit])
          return ArithCheck::SplitOrConflict
        }
      }
      _ => ()
    }
  }
  for entry in active_atoms {
    let (vid, atom, truth) = entry
    let parsed : (@ast.Expr, @ast.Expr, @lra.BoundKind)? = match atom {
      @ast.Expr::Lt(a, b) =>
        Some(
          (a, b, if truth { @lra.BoundKind::Lt } else { @lra.BoundKind::Ge }),
        )
      @ast.Expr::Le(a, b) =>
        Some(
          (a, b, if truth { @lra.BoundKind::Le } else { @lra.BoundKind::Gt }),
        )
      @ast.Expr::Gt(a, b) =>
        Some(
          (a, b, if truth { @lra.BoundKind::Gt } else { @lra.BoundKind::Le }),
        )
      @ast.Expr::Ge(a, b) =>
        Some(
          (a, b, if truth { @lra.BoundKind::Ge } else { @lra.BoundKind::Lt }),
        )
      @ast.Expr::Eq(a, b) if truth && a.sort().is_numeric() =>
        Some((a, b, @lra.BoundKind::Eq))
      _ => None
    }
    match parsed {
      Some((a, b, kind)) => {
        has_arith = true
        match
          (
            linearize(a, var_map, var_exprs, lia),
            linearize(b, var_map, var_exprs, lia),
          ) {
          (Some(la), Some(lb)) => lia.assert_constraint(la.sub(lb), kind, vid)
          _ => return ArithCheck::Unknown("non-linear arithmetic term")
        }
      }
      None => ()
    }
  }
  if !has_arith {
    return ArithCheck::Feasible(Map([]))
  }
  match lia.check() {
    @lia.LiaResult::Infeasible(tags) => {
      if tags.length() == 0 {
        // Fallback: block all arithmetic atoms
        let all : Array[Int32] = []
        for entry in active_atoms {
          all.push(entry.0)
        }
        self.add_blocking_clause(all, tag_to_lit)
      } else {
        self.add_blocking_clause(tags, tag_to_lit)
      }
      ArithCheck::SplitOrConflict
    }
    @lia.LiaResult::Unknown(msg) => ArithCheck::Unknown(msg)
    @lia.LiaResult::Feasible(vals) => {
      let out : Map[@ast.Expr, @ast.Value] = Map([])
      for i in 0..<var_exprs.length() {
        let e = var_exprs[i]
        let v = vals[i]
        if e.sort() == @ast.Sort::Int {
          out.set(e, @ast.Value::VInt(v.floor()))
        } else {
          out.set(e, @ast.Value::VReal(v))
        }
      }
      ArithCheck::Feasible(out)
    }
  }
}

///|
/// Delayed Theory Combination (Nelson–Oppen) equality propagation & arrangement
/// splitting between EUF and Arith/BV theories.
/// Returns `true` if a new equality propagation lemma or split was added.
fn SmtSolver::check_nelson_oppen_sharing(
  self : SmtSolver,
  euf : @euf.EufSolver,
  theory_vals : Map[@ast.Expr, @ast.Value],
  tag_to_lit : Map[Int32, @sat.Lit],
) -> Bool {
  // Collect all terms present in BOTH EUF and Arith/BV
  let shared : Array[(Int32, @ast.Expr, @ast.Value)] = []
  let n = euf.num_terms()
  for id in 0..<n {
    let e = euf.expr_of(id)
    match theory_vals.get(e) {
      Some(v) => shared.push((id, e, v))
      None =>
        match e {
          @ast.Expr::IntConst(k) => shared.push((id, e, @ast.Value::VInt(k)))
          @ast.Expr::RealConst(r) => shared.push((id, e, @ast.Value::VReal(r)))
          @ast.Expr::BvConst(b, w) =>
            shared.push((id, e, @ast.Value::VBv(b, w)))
          _ => ()
        }
    }
  }
  for i in 0..<shared.length() {
    let (id1, e1, v1) = shared[i]
    for j in (i + 1)..<shared.length() {
      let (id2, e2, v2) = shared[j]
      if e1.sort() != e2.sort() {
        continue
      }
      let euf_eq = euf.are_equal(id1, id2)
      let val_eq = @validator.values_equal(v1, v2)
      if euf_eq && !val_eq {
        // EUF entails e1 = e2, but Arith/BV assigned different values!
        // Emit Nelson–Oppen interface propagation: explain(e1, e2) => (= e1 e2)
        let reasons = euf.explain(id1, id2)
        let eq_lit = self.clausifier.intern_atom(
          @ast.Expr::Eq(e1, e2),
          self.sat,
        )
        let clause : Array[@sat.Lit] = [eq_lit]
        for t in reasons {
          match tag_to_lit.get(t) {
            Some(l) => clause.push(l.not_lit())
            None => ()
          }
        }
        self.theory_lemmas += 1
        let _ = self.sat.add_permanent_clause(clause)
        return true
      }
      if !euf_eq && val_eq {
        // Arith/BV assigned equal values to e1 and e2, while EUF keeps them apart.
        // Check whether asserting `e1 = e2` is not yet an atom, or force DTC arrangement split!
        let eq_expr = @ast.Expr::Eq(e1, e2)
        match self.clausifier.get_atom_var(eq_expr) {
          Some(eq_vid) =>
            if !self.sat.model_value(eq_vid) {
              // Already false in SAT, which means Arith/BV should have enforced e1 != e2
              // (handled on next check or via trichotomy)
              continue
            }
          None => {
            // Intern interface equality atom so SAT explores e1 = e2 vs e1 != e2
            let eq_lit = self.clausifier.intern_atom(eq_expr, self.sat)
            self.theory_lemmas += 1
            // Add tautological splitting clause (triggers SAT assignment on eq_lit)
            let _ = self.sat.add_permanent_clause([eq_lit, eq_lit.not_lit()])
            // Force immediate consideration by registering the fresh atom; also add
            // implication: if e1 and e2 are numeric, tie to trichotomy right away
            if e1.sort().is_numeric() {
              let lt_l = self.clausifier.intern_atom(
                @ast.Expr::Lt(e1, e2),
                self.sat,
              )
              let gt_l = self.clausifier.intern_atom(
                @ast.Expr::Gt(e1, e2),
                self.sat,
              )
              let _ = self.sat.add_permanent_clause([eq_lit, lt_l, gt_l])
            }
            return true
          }
        }
      }
    }
  }
  false
}

///|
fn SmtSolver::emit_missing_interface_splits(
  self : SmtSolver,
  euf : @euf.EufSolver,
  theory_vals : Map[@ast.Expr, @ast.Value],
) -> Bool {
  let n = euf.num_terms()
  for i in 0..<n {
    let e1 = euf.expr_of(i)
    for j in (i + 1)..<n {
      let e2 = euf.expr_of(j)
      if e1.sort() == e2.sort() && !euf.are_equal(i, j) {
        match (theory_vals.get(e1), theory_vals.get(e2)) {
          (Some(v1), Some(v2)) if @validator.values_equal(v1, v2) => {
            let eq_expr = @ast.Expr::Eq(e1, e2)
            if self.clausifier.get_atom_var(eq_expr) is None {
              let eq_lit = self.clausifier.intern_atom(eq_expr, self.sat)
              if e1.sort().is_numeric() {
                let lt_l = self.clausifier.intern_atom(
                  @ast.Expr::Lt(e1, e2),
                  self.sat,
                )
                let gt_l = self.clausifier.intern_atom(
                  @ast.Expr::Gt(e1, e2),
                  self.sat,
                )
                let _ = self.sat.add_permanent_clause([eq_lit, lt_l, gt_l])
                return true
              }
            }
          }
          _ => ()
        }
      }
    }
  }
  false
}

///|
fn SmtSolver::build_model(
  self : SmtSolver,
  euf : @euf.EufSolver,
  theory_vals : Map[@ast.Expr, @ast.Value],
) -> @ast.Model {
  let model = @ast.Model::empty()
  // 1. Boolean variables from SAT
  self.clausifier
  .bool_vars()
  .each(fn(name, vid) {
    if !name.has_prefix("__moonsmt_") {
      model.set_const(name, @ast.Value::VBool(self.sat.model_value(vid)))
    }
  })
  // 2. Bit-vector variables from BitBlaster
  self.bv_blaster.populate_model(self.sat, model)
  // 3. Arithmetic variables from LRA / LIA
  theory_vals.each(fn(expr, val) {
    match expr {
      @ast.Expr::Var(name, _) if !name.has_prefix("__moonsmt_") =>
        model.set_const(name, val)
      _ => ()
    }
  })
  // 4. EUF uninterpreted constants and function tables
  euf.populate_model(model, theory_vals)
  // 5. Array models from Select observations
  let all_term_vals : Map[@ast.Expr, @ast.Value] = Map([])
  theory_vals.each(fn(k, v) { all_term_vals.set(k, v) })
  // Also evaluate any terms known in EUF
  for id in 0..<euf.num_terms() {
    let e = euf.expr_of(id)
    if !all_term_vals.contains(e) {
      let ev = @validator.eval_expr(e, model)
      all_term_vals.set(e, ev)
    }
  }
  @arrays.populate_array_models(model, all_term_vals)
  // 6. Ensure every free variable in user assertions has a defined entry
  for rec in self.assertions {
    rec.expr
    .free_vars()
    .each(fn(name, sort) {
      if !model.consts.contains(name) {
        model.set_const(name, @ast.Value::default_for_sort(sort))
      }
    })
  }
  // Remove internal temporary variables from public model
  let to_remove : Array[String] = []
  model.consts.each(fn(name, _v) {
    if name.has_prefix("__moonsmt_") || name.has_prefix("__arr_ext_") {
      to_remove.push(name)
    }
  })
  for name in to_remove {
    model.consts.remove(name)
  }
  model
}
