///|
test "wasm_bridge exports work end-to-end" {
  assert_true(@wasm_bridge.version().contains("MoonSMT"))
  assert_eq(
    @wasm_bridge.run_smt2("(declare-const x Int)(assert (= x 7))(check-sat)"),
    "sat",
  )
  assert_true(@wasm_bridge.solve_nqueens(4).contains("SAT (N=4)"))
  let res = @wasm_bridge.verify_program(
    "fn id(x: int) -> int ensures result == x { return x; }",
  )
  assert_true(res.contains("VERIFIED"))
}
