///|
test "congruence closure propagates nested unary and binary functions" {
  let u = @ast.Sort::Uninterpreted("U")
  let a = @ast.Expr::Var("a", u)
  let b = @ast.Expr::Var("b", u)
  let c = @ast.Expr::Var("c", u)
  let f = fn(x : @ast.Expr) { @ast.Expr::App("f", [x], u) }
  let g = fn(x : @ast.Expr, y : @ast.Expr) { @ast.Expr::App("g", [x, y], u) }
  let solver = @euf.EufSolver::new()
  solver.assert_eq(a, b, 1)
  solver.assert_eq(f(f(a)), c, 2)
  // Irrelevant equality to ensure explanation minimality
  solver.assert_eq(g(c, c), g(c, c), 99)
  solver.assert_neq(f(f(b)), c, 3)
  match solver.check() {
    @euf.EufResult::Conflict(tags) => {
      assert_eq(tags, [1, 2, 3])
      assert_false(tags.contains(99))
    }
    @euf.EufResult::Consistent => fail("expected congruence conflict")
  }
}

///|
test "congruence closure diamond and model extraction" {
  let u = @ast.Sort::Uninterpreted("U")
  let a = @ast.Expr::Var("a", u)
  let b = @ast.Expr::Var("b", u)
  let c = @ast.Expr::Var("c", u)
  let fa = @ast.Expr::App("f", [a], u)
  let fb = @ast.Expr::App("f", [b], u)
  let solver = @euf.EufSolver::new()
  solver.assert_eq(a, b, 1)
  solver.assert_neq(fa, c, 2)
  let _ = solver.intern(fb)
  assert_eq(solver.check(), @euf.EufResult::Consistent)
  let m = @ast.Model::empty()
  solver.populate_model(m, Map([]))
  assert_eq(m.get_const("a"), m.get_const("b"))
  assert_not_eq(m.get_const("a"), None)
  let f_interp = m.get_func("f").unwrap()
  let va = m.get_const("a").unwrap()
  let vc = m.get_const("c").unwrap()
  assert_not_eq(f_interp.eval([va]), vc)
}
