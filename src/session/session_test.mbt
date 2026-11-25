///|
test "session executes end-to-end SMT-LIB 2.6 scripts across all logics" {
  // 1. QF_LIA + OMT
  let omt_script =
    #|(set-logic QF_LIA)
    #|(declare-const a Int)
    #|(declare-const b Int)
    #|(assert (>= a 0))
    #|(assert (>= b 0))
    #|(assert (<= (+ (* 2 a) (* 3 b)) 17))
    #|(assert (<= (+ a b) 7))
    #|(maximize (+ (* 5 a) (* 8 b)))
    #|(check-sat)
    #|(get-value (a b))
  let out1 = @session.run_smt2(omt_script)
  assert_true(out1.contains("sat"))
  assert_true(out1.contains("optimal objective = 45"))
  assert_true(out1.contains("(a 1) (b 5)"))

  // 2. QF_UF + UNSAT Core
  let uf_script =
    #|(set-logic QF_UF)
    #|(set-option :produce-unsat-cores true)
    #|(declare-sort U 0)
    #|(declare-fun f (U) U)
    #|(declare-const a U)
    #|(declare-const b U)
    #|(declare-const c U)
    #|(assert (! (= a b) :named eq_ab))
    #|(assert (! (= (f (f a)) c) :named eq_ffa_c))
    #|(assert (! (not (= (f (f b)) c)) :named neq_ffb_c))
    #|(assert (! (= (f c) (f c)) :named trivial_eq))
    #|(check-sat)
    #|(get-unsat-core)
  let out2 = @session.run_smt2(uf_script)
  assert_true(out2.contains("unsat"))
  assert_true(out2.contains("eq_ab"))
  assert_true(out2.contains("eq_ffa_c"))
  assert_true(out2.contains("neq_ffb_c"))
  assert_false(out2.contains("trivial_eq"))

  // 3. QF_BV 32-bit midpoint overflow bug
  let bv_script =
    #|(set-logic QF_BV)
    #|(declare-const lo (_ BitVec 32))
    #|(declare-const hi (_ BitVec 32))
    #|(assert (bvsle #x00000000 lo))
    #|(assert (bvsle lo hi))
    #|(assert (bvslt (bvadd lo hi) #x00000000))
    #|(check-sat)
    #|(get-model)
  let out3 = @session.run_smt2(bv_script)
  assert_true(out3.contains("sat"))
  assert_true(out3.contains("define-fun lo"))
  assert_true(out3.contains("define-fun hi"))

  // 4. QF_ALIA Array swap involution
  let arr_script =
    #|(set-logic QF_ALIA)
    #|(declare-const arr (Array Int Int))
    #|(declare-const i Int)
    #|(declare-const j Int)
    #|(define-fun swapped () (Array Int Int)
    #|  (store (store arr i (select arr j)) j (select arr i)))
    #|(define-fun swapped_twice () (Array Int Int)
    #|  (store (store swapped i (select swapped j)) j (select swapped i)))
    #|(assert (not (= swapped_twice arr)))
    #|(check-sat)
  assert_eq(@session.run_smt2(arr_script), "unsat")
}
