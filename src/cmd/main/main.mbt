///|
/// MoonSMT CLI Entrypoint (runs across Native, JS, and WasmGC via `moon run src/cmd/main`).
fn main {
  println(@bench.run_showcase_suite())
  // Demonstrate live SMT-LIB 2.6 LRA strict-inequality execution
  let lra_demo =
    #|(set-logic QF_LRA)
    #|(declare-const x Real)
    #|(declare-const y Real)
    #|(assert (> (+ (* 2 x) y) 5))
    #|(assert (< (+ x (* 3 y)) 10))
    #|(assert (>= x 0))
    #|(assert (>= y 0))
    #|(check-sat)
    #|(get-value (x y))
  println("[6] Live Exact Dual Simplex (QF_LRA):")
  println(@session.run_smt2(lra_demo))
  println("")
  let safe_abs =
    #|fn abs_val(x: int) -> int
    #|  ensures result >= 0
    #|  ensures result == x || result == -x
    #|{
    #|  let mut r: int = x;
    #|  if x < 0 {
    #|    r = -x;
    #|  }
    #|  return r;
    #|}
  println("[7] Live Program Proof (abs_val):")
  println(@verify.verify_source(safe_abs).format_report())
}
