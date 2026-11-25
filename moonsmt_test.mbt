///|
test "top-level moonsmt facade API smoke tests" {
  assert_true(@moonsmt.version().contains("MoonSMT"))
  assert_eq(
    @moonsmt.run_smt2(
      "(declare-const x Int)(assert (= (+ x x) 14))(check-sat)(get-value (x))",
    ),
    "sat\n((x 7))",
  )
  let s = @moonsmt.new_solver()
  let x = @dsl.int_var("x")
  s.assert_true(x.ge(@dsl.int_const(10)))
  s.assert_true(x.le(@dsl.int_const(10)))
  assert_eq(s.check(), @ast.SolveResult::Sat)
  assert_eq(@moonsmt.solve_nqueens(4).unwrap().length(), 4)
  match
    @moonsmt.verify_program(
      "fn inc_pos(x: int) -> int requires x >= 0 ensures result > 0 { return x + 1; }",
    ) {
    @verify.VerifyResult::Verified(_, 1) => ()
    other => fail("expected verified, got " + other.format_report())
  }
}
