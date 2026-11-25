///|
test "bounded verifier catches famous 32-bit binary search midpoint overflow bug" {
  let buggy =
    #|fn midpoint_buggy(lo: i32, hi: i32) -> i32
    #|  requires lo >= 0
    #|  requires lo <= hi
    #|  ensures result >= lo && result <= hi
    #|{
    #|  let sum: i32 = lo + hi;
    #|  let mid: i32 = sum / 2;
    #|  return mid;
    #|}
  match @verify.verify_source(buggy) {
    @verify.VerifyResult::Counterexample(fname, _, inputs, _) => {
      assert_eq(fname, "midpoint_buggy")
      assert_eq(inputs.length(), 2)
    }
    other => fail("expected counterexample, got: " + other.format_report())
  }
}

///|
test "bounded verifier proves safe i8 midpoint, abs, and clamp mathematically" {
  let safe_mid =
    #|fn midpoint_safe(lo: i8, hi: i8) -> i8
    #|  requires lo >= 0
    #|  requires lo <= hi
    #|  ensures result >= lo && result <= hi
    #|{
    #|  let diff: i8 = hi - lo;
    #|  let half: i8 = diff / 2;
    #|  let mid: i8 = lo + half;
    #|  return mid;
    #|}
  match @verify.verify_source(safe_mid) {
    @verify.VerifyResult::Verified(fname, n) => {
      assert_eq(fname, "midpoint_safe")
      assert_eq(n, 1)
    }
    other => fail("expected verified, got: " + other.format_report())
  }

  let abs_prog =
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
  match @verify.verify_source(abs_prog) {
    @verify.VerifyResult::Verified(_, n) => assert_eq(n, 2)
    other => fail("expected verified abs, got: " + other.format_report())
  }

  let clamp_prog =
    #|fn clamp(x: int, lo: int, hi: int) -> int
    #|  requires lo <= hi
    #|  ensures result >= lo && result <= hi
    #|{
    #|  let mut r: int = x;
    #|  if r < lo {
    #|    r = lo;
    #|  } else {
    #|    if r > hi {
    #|      r = hi;
    #|    }
    #|  }
    #|  return r;
    #|}
  match @verify.verify_source(clamp_prog) {
    @verify.VerifyResult::Verified(_, 1) => ()
    other => fail("expected verified clamp, got: " + other.format_report())
  }
}

///|
test "bounded verifier catches subtle max3 bug with exact counterexample" {
  let max3_buggy =
    #|fn max3_buggy(a: int, b: int, c: int) -> int
    #|  ensures result >= a && result >= b && result >= c
    #|{
    #|  let mut m: int = a;
    #|  if b > m {
    #|    m = b;
    #|    if c > m {
    #|      m = c;
    #|    }
    #|  }
    #|  return m;
    #|}
  match @verify.verify_source(max3_buggy) {
    @verify.VerifyResult::Counterexample(fname, _, inputs, _) => {
      assert_eq(fname, "max3_buggy")
      assert_eq(inputs.length(), 3)
    }
    other =>
      fail(
        "expected counterexample for max3_buggy, got: " + other.format_report(),
      )
  }
}
