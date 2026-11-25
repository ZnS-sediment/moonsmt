///|
test "SMT-LIB 2.6 pretty printer round-trip fidelity" {
  let script =
    #|(set-logic QF_AUFLIA)
    #|(set-option :produce-unsat-cores true)
    #|(declare-sort Elem 0)
    #|(declare-const x Int)
    #|(declare-fun f (Int) Int)
    #|(assert (! (and (> x 0) (= (f x) 42)) :named prop1))
    #|(push 1)
    #|(assert (< x 10))
    #|(maximize x)
    #|(check-sat)
    #|(get-value (x (f x)))
    #|(pop 1)
    #|(check-sat)
    #|(get-unsat-core)
  let cmds1 = @smtlib.parse_script(script)
  let printed = @smtlib.format_script(cmds1)
  let cmds2 = @smtlib.parse_script(printed)
  assert_eq(cmds1, cmds2)
}
