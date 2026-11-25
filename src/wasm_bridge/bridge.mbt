///|
/// Browser & JavaScript/ESM Bridge exports for MoonSMT Interactive Playground.

///|
pub fn version() -> String {
  "MoonSMT v0.1.0 · Pure MoonBit"
}

///|
pub fn run_smt2(script : String) -> String {
  @session.run_smt2(script)
}

///|
pub fn verify_program(src : String) -> String {
  @verify.verify_source(src).format_report()
}

///|
pub fn solve_nqueens(n : Int32) -> String {
  @bench.solve_nqueens_report(n)
}

///|
pub fn solve_sudoku(puzzle : String) -> String {
  @bench.solve_sudoku_report(puzzle)
}

///|
pub fn run_showcase() -> String {
  @bench.run_showcase_suite()
}
