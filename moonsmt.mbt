///|
/// MoonSMT — Pure MoonBit Multi-Target SMT-LIB 2.6 Solver, Optimizer (OMT),
/// and Bounded Program Verifier.
///
/// Top-level facade package exposing high-level entrypoints for library users.

///|
pub fn version() -> String {
  "MoonSMT v0.1.0 (Pure MoonBit CDCL(T) SMT-LIB 2.6)"
}

///|
/// Creates a new high-level fluent DSL solver context.
pub fn new_solver() -> @dsl.Solver {
  @dsl.Solver::new()
}

///|
/// Creates a new low-level CDCL(T) + Nelson–Oppen SMT solver.
pub fn new_smt_solver() -> @combine.SmtSolver {
  @combine.SmtSolver::new()
}

///|
/// Creates a new stateful SMT-LIB 2.6 script execution session.
pub fn new_session() -> @session.Session {
  @session.Session::new()
}

///|
/// Executes an SMT-LIB 2.6 script string and returns formatted solver output.
pub fn run_smt2(script : String) -> String {
  @session.run_smt2(script)
}

///|
/// Verifies a contract-annotated imperative function (`requires`/`ensures`/`assert`).
pub fn verify_program(
  src : String,
  unroll_bound~ : Int32 = 6,
) -> @verify.VerifyResult {
  @verify.verify_source(src, unroll_bound~)
}

///|
/// Optimizes an objective expression over the assertions in `solver`.
pub fn optimize(
  solver : @combine.SmtSolver,
  objective : @ast.Expr,
  dir : @omt.OptDirection,
) -> @omt.OptResult {
  @omt.optimize(solver, objective, dir)
}

///|
/// Solves N-Queens using MoonSMT's CDCL core.
pub fn solve_nqueens(n : Int32) -> Array[Int32]? {
  @bench.solve_nqueens(n)
}

///|
/// Solves a 9x9 Sudoku puzzle encoded as an 81-character string.
pub fn solve_sudoku(puzzle : String) -> String? {
  @bench.solve_sudoku(puzzle)
}
