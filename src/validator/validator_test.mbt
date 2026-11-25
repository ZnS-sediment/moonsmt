///|
test "validator verifies multi-theory models and catches invalid assignments" {
  let x = @ast.Expr::Var("x", @ast.Sort::Int)
  let y = @ast.Expr::Var("y", @ast.Sort::Int)
  let b = @ast.Expr::Var("b", @ast.Sort::BitVec(8))
  let arr = @ast.Expr::Var(
    "a",
    @ast.Sort::Array(@ast.Sort::Int, @ast.Sort::Int),
  )
  let assertions = [
    @ast.Expr::Eq(@ast.Expr::Add([x, y]), @ast.Expr::int_val(10)),
    @ast.Expr::Lt(x, y),
    @ast.Expr::Eq(
      @ast.Expr::BvAdd(b, @ast.Expr::bv_int(1, 8)),
      @ast.Expr::bv_int(0, 8),
    ),
    @ast.Expr::Eq(
      @ast.Expr::Select(
        @ast.Expr::Store(arr, @ast.Expr::int_val(3), @ast.Expr::int_val(99)),
        @ast.Expr::int_val(3),
      ),
      @ast.Expr::int_val(99),
    ),
  ]
  let m = @ast.Model::empty()
  m.set_const("x", @ast.Value::VInt(4N))
  m.set_const("y", @ast.Value::VInt(6N))
  m.set_const("b", @ast.Value::VBv(255N, 8))
  assert_eq(
    @validator.validate_model(assertions, m),
    @validator.ValidationResult::Valid,
  )
  // Corrupt x=5, y=5 -> keeps x + y == 10 (assertion 0) valid, breaks x < y (assertion 1)
  m.set_const("x", @ast.Value::VInt(5N))
  m.set_const("y", @ast.Value::VInt(5N))
  match @validator.validate_model(assertions, m) {
    @validator.ValidationResult::Invalid(idx, _) => assert_eq(idx, 1)
    @validator.ValidationResult::Valid => fail("expected validation failure")
  }
}
