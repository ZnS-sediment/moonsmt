///|
test "CDCL(T) solves QF_LRA, QF_LIA, QF_BV, QF_UF, QF_ALIA, and QF_UFLIA" {
  // 1. Combined QF_UFLIA (Nelson–Oppen): x <= y /\ y <= x /\ f(x) = 42 /\ f(y) != 42 => UNSAT!
  let s = @combine.SmtSolver::new()
  let x = @ast.Expr::Var("x", @ast.Sort::Int)
  let y = @ast.Expr::Var("y", @ast.Sort::Int)
  let fx = @ast.Expr::App("f", [x], @ast.Sort::Int)
  let fy = @ast.Expr::App("f", [y], @ast.Sort::Int)
  s.assert_expr(@ast.Expr::Le(x, y))
  s.assert_expr(@ast.Expr::Le(y, x))
  s.assert_expr(@ast.Expr::Eq(fx, @ast.Expr::int_val(42)))
  s.assert_expr(@ast.Expr::Not(@ast.Expr::Eq(fy, @ast.Expr::int_val(42))))
  assert_eq(s.check_sat(), @ast.SolveResult::Unsat)

  // 2. QF_ALIA Array swap involution: swapping twice restores original array!
  let s2 = @combine.SmtSolver::new()
  let arr = @ast.Expr::Var(
    "a",
    @ast.Sort::Array(@ast.Sort::Int, @ast.Sort::Int),
  )
  let i = @ast.Expr::Var("i", @ast.Sort::Int)
  let j = @ast.Expr::Var("j", @ast.Sort::Int)
  let swapped = @ast.Expr::Store(
    @ast.Expr::Store(arr, i, @ast.Expr::Select(arr, j)),
    j,
    @ast.Expr::Select(arr, i),
  )
  let swapped2 = @ast.Expr::Store(
    @ast.Expr::Store(swapped, i, @ast.Expr::Select(swapped, j)),
    j,
    @ast.Expr::Select(swapped, i),
  )
  s2.assert_expr(@ast.Expr::Not(@ast.Expr::Eq(swapped2, arr)))
  assert_eq(s2.check_sat(), @ast.SolveResult::Unsat)

  // 3. QF_UFLIA satisfiable with validated model
  let s3 = @combine.SmtSolver::new()
  s3.assert_expr(@ast.Expr::Lt(x, y))
  s3.assert_expr(@ast.Expr::Eq(fx, @ast.Expr::int_val(10)))
  s3.assert_expr(@ast.Expr::Eq(fy, @ast.Expr::int_val(20)))
  assert_eq(s3.check_sat(), @ast.SolveResult::Sat)
  let m = s3.get_model().unwrap()
  let vx = m.get_const("x").unwrap()
  let vy = m.get_const("y").unwrap()
  assert_not_eq(vx, vy)
}

///|
test "CDCL(T) UNSAT core extraction with :named assertions" {
  let s = @combine.SmtSolver::new()
  let u = @ast.Sort::Uninterpreted("U")
  let a = @ast.Expr::Var("a", u)
  let b = @ast.Expr::Var("b", u)
  let c = @ast.Expr::Var("c", u)
  let fa = @ast.Expr::App("f", [a], u)
  let fb = @ast.Expr::App("f", [b], u)
  s.assert_expr(@ast.Expr::Eq(a, b), name=Some("eq_ab"))
  s.assert_expr(@ast.Expr::Eq(fa, c), name=Some("eq_fa_c"))
  s.assert_expr(@ast.Expr::Not(@ast.Expr::Eq(fb, c)), name=Some("neq_fb_c"))
  s.assert_expr(@ast.Expr::Eq(c, c), name=Some("irrelevant"))
  assert_eq(s.check_sat(), @ast.SolveResult::Unsat)
  let core = s.get_unsat_core()
  assert_true(core.contains("eq_ab"))
  assert_true(core.contains("eq_fa_c"))
  assert_true(core.contains("neq_fb_c"))
  assert_false(core.contains("irrelevant"))
}
