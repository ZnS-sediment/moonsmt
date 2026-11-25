; Classic 32-bit Signed Binary Search Midpoint Overflow Detection (QF_BV)
; Demonstrates how MoonSMT catches real-world fixed-width integer overflow bugs
; that are invisible under unbounded mathematical integers.
(set-logic QF_BV)
(declare-const lo (_ BitVec 32))
(declare-const hi (_ BitVec 32))
(assert (bvsle #x00000000 lo))
(assert (bvsle lo hi))
(assert (bvslt (bvadd lo hi) #x00000000))
(check-sat)
(get-model)
