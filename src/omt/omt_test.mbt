///|
test "OMT maximizes integer knapsack profit exactly" {
  // Maximize 5*a + 8*b subject to a >= 0, b >= 0, 2*a + 3*b <= 17, a + b <= 7
  // Best integer points: b=5, a=1 => 2+15=17, profit=45; b=4, a=2 => 4+12=16, profit=42; b=3, a=4 => 8+9=17, profit=44
  // Global optimum: a = 1, b = 5, profit = 45!
  let s = @combine.SmtSolver::new()
  let a = @ast.Expr::Var("a", @ast.Sort::Int)
  let b = @ast.Expr::Var("b", @ast.Sort::Int)
  s.assert_expr(@ast.Expr::Ge(a, @ast.Expr::int_val(0)))
  s.assert_expr(@ast.Expr::Ge(b, @ast.Expr::int_val(0)))
  s.assert_expr(
    @ast.Expr::Le(
      @ast.Expr::Add([
        @ast.Expr::Mul(@ast.Expr::int_val(2), a),
        @ast.Expr::Mul(@ast.Expr::int_val(3), b),
      ]),
      @ast.Expr::int_val(17),
    ),
  )
  s.assert_expr(@ast.Expr::Le(@ast.Expr::Add([a, b]), @ast.Expr::int_val(7)))
  let obj = @ast.Expr::Add([
    @ast.Expr::Mul(@ast.Expr::int_val(5), a),
    @ast.Expr::Mul(@ast.Expr::int_val(8), b),
  ])
  match @omt.optimize(s, obj, @omt.OptDirection::Maximize) {
    @omt.OptResult::Optimal(val, model) => {
      assert_eq(val, @ast.Value::VInt(45N))
      assert_eq(model.get_const("a"), Some(@ast.Value::VInt(1N)))
      assert_eq(model.get_const("b"), Some(@ast.Value::VInt(5N)))
    }
    _ => fail("expected optimal value 45")
  }
}

///|
test "OMT minimizes 8-bit bit-vector objective subject to constraints" {
  let s = @combine.SmtSolver::new()
  let x = @ast.Expr::Var("x", @ast.Sort::BitVec(8))
  // Find minimum unsigned x >= 20 with (x & 7) == 5 => x = 21 (0b00010101)
  s.assert_expr(@ast.Expr::BvUGe(x, @ast.Expr::bv_int(20, 8)))
  s.assert_expr(
    @ast.Expr::Eq(
      @ast.Expr::BvAnd(x, @ast.Expr::bv_int(7, 8)),
      @ast.Expr::bv_int(5, 8),
    ),
  )
  match @omt.optimize(s, x, @omt.OptDirection::Minimize) {
    @omt.OptResult::Optimal(val, _) => assert_eq(val, @ast.Value::VBv(21N, 8))
    _ => fail("expected minimum bitvector value 21")
  }
}
