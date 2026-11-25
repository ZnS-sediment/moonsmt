///|
test "fluent MoonBit DSL solves linear integer scheduling and optimization" {
  let s = @dsl.Solver::new()
  let a = @dsl.int_var("a")
  let b = @dsl.int_var("b")
  let c = @dsl.int_var("c")
  // All distinct in [1, 3], a < b < c
  s.assert_true(a.ge(@dsl.int_const(1)))
  s.assert_true(c.le(@dsl.int_const(3)))
  s.assert_true(a.lt(b))
  s.assert_true(b.lt(c))
  s.assert_true(@dsl.int_distinct([a, b, c]))
  assert_eq(s.check(), @ast.SolveResult::Sat)
  assert_eq(s.eval_in_model(a.expr), Some(@ast.Value::VInt(1N)))
  assert_eq(s.eval_in_model(b.expr), Some(@ast.Value::VInt(2N)))
  assert_eq(s.eval_in_model(c.expr), Some(@ast.Value::VInt(3N)))
}
