///|
test "clausifier proves De Morgan and Peirce's Law tautologies" {
  let p = @ast.Expr::Var("p", @ast.Sort::Bool)
  let q = @ast.Expr::Var("q", @ast.Sort::Bool)
  // Peirce's law: ((p => q) => p) => p
  let peirce = @ast.Expr::Implies(
    @ast.Expr::Implies(@ast.Expr::Implies(p, q), p),
    p,
  )
  let sat = @sat.SatSolver::new()
  let cl = @clausify.Clausifier::new()
  let _ = cl.assert_formula(@ast.Expr::Not(peirce), sat)
  assert_eq(sat.solve(), @sat.SatResult::Unsat)
  // De Morgan equivalence: ~(p /\ q) <=> (~p \/ ~q)
  let dm = @ast.Expr::Eq(
    @ast.Expr::Not(@ast.Expr::And([p, q])),
    @ast.Expr::Or([@ast.Expr::Not(p), @ast.Expr::Not(q)]),
  )
  let sat2 = @sat.SatSolver::new()
  let cl2 = @clausify.Clausifier::new()
  let _ = cl2.assert_formula(@ast.Expr::Not(dm), sat2)
  assert_eq(sat2.solve(), @sat.SatResult::Unsat)
}

///|
test "clausifier lifts non-boolean ITE and registers theory atoms" {
  let c = @ast.Expr::Var("c", @ast.Sort::Bool)
  let x = @ast.Expr::Var("x", @ast.Sort::Int)
  let f = @ast.Expr::Eq(
    @ast.Expr::Ite(c, x, @ast.Expr::int_val(0)),
    @ast.Expr::int_val(5),
  )
  let sat = @sat.SatSolver::new()
  let cl = @clausify.Clausifier::new()
  assert_true(cl.assert_formula(f, sat))
  assert_true(cl.all_atoms().length() >= 3)
  assert_eq(sat.solve(), @sat.SatResult::Sat)
}
