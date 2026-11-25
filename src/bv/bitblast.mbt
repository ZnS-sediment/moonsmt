///|
/// Arbitrary-width SMT-LIB 2.6 Bit-Vector (`QF_BV`) bit-blasting engine.
///
/// Compiles fixed-width bit-vector terms and predicates into Tseitin CNF
/// circuits inside `@sat.SatSolver`, with full support for:
/// - Bitwise ops (`bvnot`, `bvand`, `bvor`, `bvxor`)
/// - Modular arithmetic (`bvneg`, `bvadd`, `bvsub`, `bvmul`)
/// - Total unsigned & signed division/remainder (`bvudiv`, `bvurem`, `bvsdiv`, `bvsrem`)
/// - Logarithmic barrel shifts (`bvshl`, `bvlshr`, `bvashr`)
/// - Structural ops (`concat`, `extract`, `zero_extend`, `sign_extend`)
/// - Unsigned & signed comparators (`bvult..bvuge`, `bvslt..bvsge`, `=`)
pub struct BitBlaster {
  priv term_bits : Map[@ast.Expr, Array[@sat.Lit]]
  priv var_bits : Map[String, (Int32, Array[@sat.Lit])]
  priv mut true_lit : @sat.Lit?
}

///|
pub fn BitBlaster::new() -> BitBlaster {
  { term_bits: Map([]), var_bits: Map([]), true_lit: None, }
}

///|
pub fn BitBlaster::get_true(
  self : BitBlaster,
  sat : @sat.SatSolver,
) -> @sat.Lit {
  match self.true_lit {
    Some(l) => l
    None => {
      let v = sat.new_var()
      let l = @sat.Lit::pos(v)
      let _ = sat.add_permanent_clause([l])
      self.true_lit = Some(l)
      l
    }
  }
}

///|
pub fn BitBlaster::get_false(
  self : BitBlaster,
  sat : @sat.SatSolver,
) -> @sat.Lit {
  self.get_true(sat).not_lit()
}

///|
fn BitBlaster::const_lit(
  self : BitBlaster,
  b : Bool,
  sat : @sat.SatSolver,
) -> @sat.Lit {
  if b {
    self.get_true(sat)
  } else {
    self.get_false(sat)
  }
}

///|
fn BitBlaster::is_const_true(self : BitBlaster, l : @sat.Lit) -> Bool {
  match self.true_lit {
    Some(t) => l == t
    None => false
  }
}

///|
fn BitBlaster::is_const_false(self : BitBlaster, l : @sat.Lit) -> Bool {
  match self.true_lit {
    Some(t) => l == t.not_lit()
    None => false
  }
}

///|
/// Tseitin AND gate with constant-folding.
pub fn BitBlaster::mk_and(
  self : BitBlaster,
  a : @sat.Lit,
  b : @sat.Lit,
  sat : @sat.SatSolver,
) -> @sat.Lit {
  if self.is_const_false(a) || self.is_const_false(b) || a == b.not_lit() {
    return self.get_false(sat)
  }
  if self.is_const_true(a) || a == b {
    return b
  }
  if self.is_const_true(b) {
    return a
  }
  let out = @sat.Lit::pos(sat.new_var())
  let _ = sat.add_permanent_clause([out.not_lit(), a])
  let _ = sat.add_permanent_clause([out.not_lit(), b])
  let _ = sat.add_permanent_clause([a.not_lit(), b.not_lit(), out])
  out
}

///|
/// Tseitin OR gate with constant-folding.
pub fn BitBlaster::mk_or(
  self : BitBlaster,
  a : @sat.Lit,
  b : @sat.Lit,
  sat : @sat.SatSolver,
) -> @sat.Lit {
  if self.is_const_true(a) || self.is_const_true(b) || a == b.not_lit() {
    return self.get_true(sat)
  }
  if self.is_const_false(a) || a == b {
    return b
  }
  if self.is_const_false(b) {
    return a
  }
  let out = @sat.Lit::pos(sat.new_var())
  let _ = sat.add_permanent_clause([a.not_lit(), out])
  let _ = sat.add_permanent_clause([b.not_lit(), out])
  let _ = sat.add_permanent_clause([out.not_lit(), a, b])
  out
}

///|
/// Tseitin XOR gate with constant-folding.
pub fn BitBlaster::mk_xor(
  self : BitBlaster,
  a : @sat.Lit,
  b : @sat.Lit,
  sat : @sat.SatSolver,
) -> @sat.Lit {
  if self.is_const_false(a) {
    return b
  }
  if self.is_const_false(b) {
    return a
  }
  if self.is_const_true(a) {
    return b.not_lit()
  }
  if self.is_const_true(b) {
    return a.not_lit()
  }
  if a == b {
    return self.get_false(sat)
  }
  if a == b.not_lit() {
    return self.get_true(sat)
  }
  let out = @sat.Lit::pos(sat.new_var())
  let _ = sat.add_permanent_clause([out.not_lit(), a, b])
  let _ = sat.add_permanent_clause([out.not_lit(), a.not_lit(), b.not_lit()])
  let _ = sat.add_permanent_clause([out, a.not_lit(), b])
  let _ = sat.add_permanent_clause([out, a, b.not_lit()])
  out
}

///|
/// Tseitin 2-to-1 multiplexer `if sel then t else e`.
pub fn BitBlaster::mk_ite(
  self : BitBlaster,
  sel : @sat.Lit,
  t : @sat.Lit,
  e : @sat.Lit,
  sat : @sat.SatSolver,
) -> @sat.Lit {
  if self.is_const_true(sel) {
    return t
  }
  if self.is_const_false(sel) {
    return e
  }
  if t == e {
    return t
  }
  let out = @sat.Lit::pos(sat.new_var())
  let _ = sat.add_permanent_clause([sel.not_lit(), out.not_lit(), t])
  let _ = sat.add_permanent_clause([sel.not_lit(), t.not_lit(), out])
  let _ = sat.add_permanent_clause([sel, out.not_lit(), e])
  let _ = sat.add_permanent_clause([sel, e.not_lit(), out])
  out
}

///|
fn BitBlaster::mk_full_adder(
  self : BitBlaster,
  a : @sat.Lit,
  b : @sat.Lit,
  cin : @sat.Lit,
  sat : @sat.SatSolver,
) -> (@sat.Lit, @sat.Lit) {
  let axb = self.mk_xor(a, b, sat)
  let sum = self.mk_xor(axb, cin, sat)
  let c1 = self.mk_and(a, b, sat)
  let c2 = self.mk_and(axb, cin, sat)
  let cout = self.mk_or(c1, c2, sat)
  (sum, cout)
}

///|
fn BitBlaster::bits_const(
  self : BitBlaster,
  v : BigInt,
  width : Int32,
  sat : @sat.SatSolver,
) -> Array[@sat.Lit] {
  let masked = @arith.bigint_mask_bits(v, width)
  let bits : Array[@sat.Lit] = []
  for i in 0..<width {
    bits.push(self.const_lit(@arith.bigint_bit_at(masked, i), sat))
  }
  bits
}

///|
fn BitBlaster::bits_add_with_carry(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  cin_init : @sat.Lit,
  sat : @sat.SatSolver,
) -> (Array[@sat.Lit], @sat.Lit) {
  let w = a.length()
  let out : Array[@sat.Lit] = []
  let mut carry = cin_init
  for i in 0..<w {
    let (s, c) = self.mk_full_adder(a[i], b[i], carry, sat)
    out.push(s)
    carry = c
  }
  (out, carry)
}

///|
fn BitBlaster::bits_add(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> Array[@sat.Lit] {
  let (sum, _) = self.bits_add_with_carry(a, b, self.get_false(sat), sat)
  sum
}

///|
fn BitBlaster::bits_not(a : Array[@sat.Lit]) -> Array[@sat.Lit] {
  a.map(fn(l) { l.not_lit() })
}

///|
fn BitBlaster::bits_neg(
  self : BitBlaster,
  a : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> Array[@sat.Lit] {
  let inv = BitBlaster::bits_not(a)
  let zeros = self.bits_const(0N, a.length(), sat)
  let (res, _) = self.bits_add_with_carry(inv, zeros, self.get_true(sat), sat)
  res
}

///|
fn BitBlaster::bits_sub(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> Array[@sat.Lit] {
  let inv_b = BitBlaster::bits_not(b)
  let (res, _) = self.bits_add_with_carry(a, inv_b, self.get_true(sat), sat)
  res
}

///|
fn BitBlaster::bits_ite(
  self : BitBlaster,
  sel : @sat.Lit,
  t : Array[@sat.Lit],
  e : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> Array[@sat.Lit] {
  let out : Array[@sat.Lit] = []
  for i in 0..<t.length() {
    out.push(self.mk_ite(sel, t[i], e[i], sat))
  }
  out
}

///|
fn BitBlaster::bits_eq(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> @sat.Lit {
  let mut acc = self.get_true(sat)
  for i in 0..<a.length() {
    let eq_i = self.mk_xor(a[i], b[i], sat).not_lit()
    acc = self.mk_and(acc, eq_i, sat)
  }
  acc
}

///|
fn BitBlaster::bits_is_zero(
  self : BitBlaster,
  a : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> @sat.Lit {
  let mut any_one = self.get_false(sat)
  for l in a {
    any_one = self.mk_or(any_one, l, sat)
  }
  any_one.not_lit()
}

///|
/// Unsigned `<` comparator: `a < b` iff `a + ~b + 1` does NOT carry out (`cout == 0`).
fn BitBlaster::bits_ult(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> @sat.Lit {
  let inv_b = BitBlaster::bits_not(b)
  let (_, cout) = self.bits_add_with_carry(a, inv_b, self.get_true(sat), sat)
  cout.not_lit()
}

///|
fn BitBlaster::bits_ule(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> @sat.Lit {
  // a <= b <=> !(b < a)
  self.bits_ult(b, a, sat).not_lit()
}

///|
/// Signed `<`: flip MSBs of both operands, then run unsigned `<`.
fn BitBlaster::bits_slt(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> @sat.Lit {
  let w = a.length()
  if w == 0 {
    return self.get_false(sat)
  }
  let fa = a.copy()
  let fb = b.copy()
  fa[w - 1] = fa[w - 1].not_lit()
  fb[w - 1] = fb[w - 1].not_lit()
  self.bits_ult(fa, fb, sat)
}

///|
fn BitBlaster::bits_sle(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> @sat.Lit {
  self.bits_slt(b, a, sat).not_lit()
}

///|
/// Shift-and-add binary multiplier modulo `2^w`.
fn BitBlaster::bits_mul(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> Array[@sat.Lit] {
  let w = a.length()
  let mut acc = self.bits_const(0N, w, sat)
  let zero = self.get_false(sat)
  for i in 0..<w {
    if self.is_const_false(b[i]) {
      continue
    }
    // Partial product: (a << i) masked by b[i]
    let partial : Array[@sat.Lit] = []
    for k in 0..<w {
      if k < i {
        partial.push(zero)
      } else {
        partial.push(self.mk_and(a[k - i], b[i], sat))
      }
    }
    acc = self.bits_add(acc, partial, sat)
  }
  acc
}

///|
/// Restoring binary division producing `(quotient, remainder)` with exact
/// SMT-LIB 2.6 total division-by-zero semantics:
/// - `bvudiv(x, 0) = all-1s`
/// - `bvurem(x, 0) = x`
fn BitBlaster::bits_udiv_urem(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> (Array[@sat.Lit], Array[@sat.Lit]) {
  let w = a.length()
  let zero = self.get_false(sat)
  let mut rem = self.bits_const(0N, w, sat)
  let quot = Array::make(w, zero)
  let mut i = w - 1
  while i >= 0 {
    // Shift rem left by 1, bringing in a[i] at LSB (in w+1 bits so MSB isn't lost)
    let rem_ext : Array[@sat.Lit] = [a[i]]
    for k in 0..<w {
      rem_ext.push(rem[k])
    }
    let b_ext = b.copy()
    b_ext.push(zero)
    // Check if rem_ext >= b_ext  <=>  !(rem_ext < b_ext)
    let lt = self.bits_ult(rem_ext, b_ext, sat)
    let ge = lt.not_lit()
    let diff_ext = self.bits_sub(rem_ext, b_ext, sat)
    // If ge, rem = diff_ext[0..w], quot[i] = 1; else rem = rem_ext[0..w], quot[i] = 0
    quot[i] = ge
    let next_rem : Array[@sat.Lit] = []
    for k in 0..<w {
      next_rem.push(self.mk_ite(ge, diff_ext[k], rem_ext[k], sat))
    }
    rem = next_rem
    i -= 1
  }
  // Enforce SMT-LIB 2.6 div-by-zero semantics
  let div_zero = self.bits_is_zero(b, sat)
  let all_ones = Array::make(w, self.get_true(sat))
  let final_q = self.bits_ite(div_zero, all_ones, quot, sat)
  let final_r = self.bits_ite(div_zero, a, rem, sat)
  (final_q, final_r)
}

///|
/// Signed two's complement division & remainder matching SMT-LIB 2.6 `bvsdiv` / `bvsrem`.
fn BitBlaster::bits_sdiv_srem(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> (Array[@sat.Lit], Array[@sat.Lit]) {
  let w = a.length()
  let sign_a = a[w - 1]
  let sign_b = b[w - 1]
  let abs_a = self.bits_ite(sign_a, self.bits_neg(a, sat), a, sat)
  let abs_b = self.bits_ite(sign_b, self.bits_neg(b, sat), b, sat)
  let (uq, ur) = self.bits_udiv_urem(abs_a, abs_b, sat)
  let diff_sign = self.mk_xor(sign_a, sign_b, sat)
  let sq_nonzero = self.bits_ite(diff_sign, self.bits_neg(uq, sat), uq, sat)
  let sr_nonzero = self.bits_ite(sign_a, self.bits_neg(ur, sat), ur, sat)
  // SMT-LIB 2.6 bvsdiv by zero: if sign_a == 0 then all-1s else 1
  let div_zero = self.bits_is_zero(b, sat)
  let all_ones = Array::make(w, self.get_true(sat))
  let one = self.bits_const(1N, w, sat)
  let zero_q = self.bits_ite(sign_a, one, all_ones, sat)
  let final_q = self.bits_ite(div_zero, zero_q, sq_nonzero, sat)
  let final_r = self.bits_ite(div_zero, a, sr_nonzero, sat)
  (final_q, final_r)
}

///|
/// Barrel shifter supporting left shift, logical right shift, and arithmetic right shift.
fn BitBlaster::bits_shift(
  self : BitBlaster,
  a : Array[@sat.Lit],
  b : Array[@sat.Lit],
  left : Bool,
  arith_right : Bool,
  sat : @sat.SatSolver,
) -> Array[@sat.Lit] {
  let w = a.length()
  if w == 0 {
    return []
  }
  let fill = if !left && arith_right { a[w - 1] } else { self.get_false(sat) }
  let mut cur = a.copy()
  let mut shift = 1
  let mut bit_idx = 0
  while bit_idx < w && shift < w {
    let sb = b[bit_idx]
    let shifted : Array[@sat.Lit] = []
    for k in 0..<w {
      let src = if left {
        if k >= shift {
          cur[k - shift]
        } else {
          fill
        }
      } else if k + shift < w {
        cur[k + shift]
      } else {
        fill
      }
      shifted.push(self.mk_ite(sb, src, cur[k], sat))
    }
    cur = shifted
    shift = shift << 1
    bit_idx += 1
  }
  // If any higher shift bit (bit_idx >= log2(w)) is 1, shift >= w -> all `fill`
  let mut overflow = self.get_false(sat)
  while bit_idx < w {
    overflow = self.mk_or(overflow, b[bit_idx], sat)
    bit_idx += 1
  }
  let all_fill = Array::make(w, fill)
  self.bits_ite(overflow, all_fill, cur, sat)
}

///|
/// Bit-blasts any bit-vector `@ast.Expr` into its cached array of `width` SAT literals.
pub fn BitBlaster::blast_term(
  self : BitBlaster,
  expr : @ast.Expr,
  sat : @sat.SatSolver,
  encode_bool : (@ast.Expr) -> @sat.Lit,
) -> Array[@sat.Lit] {
  match self.term_bits.get(expr) {
    Some(bits) => return bits
    None => ()
  }
  let res : Array[@sat.Lit] = match expr {
    @ast.Expr::BvConst(v, w) => self.bits_const(v, w, sat)
    @ast.Expr::Var(name, @ast.Sort::BitVec(w)) =>
      match self.var_bits.get(name) {
        Some((_, bits)) => bits
        None => {
          let bits : Array[@sat.Lit] = []
          for _ in 0..<w {
            bits.push(@sat.Lit::pos(sat.new_var()))
          }
          self.var_bits.set(name, (w, bits))
          bits
        }
      }
    @ast.Expr::BvNot(a) =>
      BitBlaster::bits_not(self.blast_term(a, sat, encode_bool))
    @ast.Expr::BvNeg(a) =>
      self.bits_neg(self.blast_term(a, sat, encode_bool), sat)
    @ast.Expr::BvAnd(a, b) => {
      let ba = self.blast_term(a, sat, encode_bool)
      let bb = self.blast_term(b, sat, encode_bool)
      let out : Array[@sat.Lit] = []
      for i in 0..<ba.length() {
        out.push(self.mk_and(ba[i], bb[i], sat))
      }
      out
    }
    @ast.Expr::BvOr(a, b) => {
      let ba = self.blast_term(a, sat, encode_bool)
      let bb = self.blast_term(b, sat, encode_bool)
      let out : Array[@sat.Lit] = []
      for i in 0..<ba.length() {
        out.push(self.mk_or(ba[i], bb[i], sat))
      }
      out
    }
    @ast.Expr::BvXor(a, b) => {
      let ba = self.blast_term(a, sat, encode_bool)
      let bb = self.blast_term(b, sat, encode_bool)
      let out : Array[@sat.Lit] = []
      for i in 0..<ba.length() {
        out.push(self.mk_xor(ba[i], bb[i], sat))
      }
      out
    }
    @ast.Expr::BvAdd(a, b) =>
      self.bits_add(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvSub(a, b) =>
      self.bits_sub(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvMul(a, b) =>
      self.bits_mul(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvUDiv(a, b) => {
      let (q, _) = self.bits_udiv_urem(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
      q
    }
    @ast.Expr::BvURem(a, b) => {
      let (_, r) = self.bits_udiv_urem(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
      r
    }
    @ast.Expr::BvSDiv(a, b) => {
      let (q, _) = self.bits_sdiv_srem(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
      q
    }
    @ast.Expr::BvSRem(a, b) => {
      let (_, r) = self.bits_sdiv_srem(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
      r
    }
    @ast.Expr::BvShl(a, b) =>
      self.bits_shift(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        true,
        false,
        sat,
      )
    @ast.Expr::BvLShr(a, b) =>
      self.bits_shift(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        false,
        false,
        sat,
      )
    @ast.Expr::BvAShr(a, b) =>
      self.bits_shift(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        false,
        true,
        sat,
      )
    @ast.Expr::BvConcat(hi_e, lo_e) => {
      // LSB-first: lo bits come first, then hi bits
      let blo = self.blast_term(lo_e, sat, encode_bool)
      let bhi = self.blast_term(hi_e, sat, encode_bool)
      let out = blo.copy()
      for l in bhi {
        out.push(l)
      }
      out
    }
    @ast.Expr::BvExtract(e, hi, lo) => {
      let bits = self.blast_term(e, sat, encode_bool)
      let out : Array[@sat.Lit] = []
      for i in lo..<=hi {
        out.push(bits[i])
      }
      out
    }
    @ast.Expr::BvZeroExtend(e, extra) => {
      let bits = self.blast_term(e, sat, encode_bool)
      let out = bits.copy()
      let zero = self.get_false(sat)
      for _ in 0..<extra {
        out.push(zero)
      }
      out
    }
    @ast.Expr::BvSignExtend(e, extra) => {
      let bits = self.blast_term(e, sat, encode_bool)
      let out = bits.copy()
      let sign = bits[bits.length() - 1]
      for _ in 0..<extra {
        out.push(sign)
      }
      out
    }
    @ast.Expr::Ite(c, t, e) => {
      let cond_lit = encode_bool(c)
      let bt = self.blast_term(t, sat, encode_bool)
      let be = self.blast_term(e, sat, encode_bool)
      self.bits_ite(cond_lit, bt, be, sat)
    }
    _ => {
      // Uninterpreted / array select term returning BitVec(w): allocate fresh bitvector interface
      let w = match expr.sort().bv_width() {
        Some(n) => n
        None => 0
      }
      let bits : Array[@sat.Lit] = []
      for _ in 0..<w {
        bits.push(@sat.Lit::pos(sat.new_var()))
      }
      bits
    }
  }
  self.term_bits.set(expr, res)
  res
}

///|
/// Checks whether an atomic boolean expression is a Bit-Vector predicate.
pub fn is_bv_atom(atom : @ast.Expr) -> Bool {
  match atom {
    @ast.Expr::BvULt(_, _)
    | @ast.Expr::BvULe(_, _)
    | @ast.Expr::BvUGt(_, _)
    | @ast.Expr::BvUGe(_, _)
    | @ast.Expr::BvSLt(_, _)
    | @ast.Expr::BvSLe(_, _)
    | @ast.Expr::BvSGt(_, _)
    | @ast.Expr::BvSGe(_, _) => true
    @ast.Expr::Eq(a, b) => a.sort().is_bv() && b.sort().is_bv()
    _ => false
  }
}

///|
/// Bit-blasts a Bit-Vector predicate atom and links it bidirectionally to `atom_lit`.
pub fn BitBlaster::link_atom(
  self : BitBlaster,
  atom : @ast.Expr,
  atom_lit : @sat.Lit,
  sat : @sat.SatSolver,
  encode_bool : (@ast.Expr) -> @sat.Lit,
) -> Unit {
  let pred_lit : @sat.Lit = match atom {
    @ast.Expr::Eq(a, b) if a.sort().is_bv() =>
      self.bits_eq(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvULt(a, b) =>
      self.bits_ult(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvULe(a, b) =>
      self.bits_ule(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvUGt(a, b) =>
      self.bits_ult(
        self.blast_term(b, sat, encode_bool),
        self.blast_term(a, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvUGe(a, b) =>
      self.bits_ule(
        self.blast_term(b, sat, encode_bool),
        self.blast_term(a, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvSLt(a, b) =>
      self.bits_slt(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvSLe(a, b) =>
      self.bits_sle(
        self.blast_term(a, sat, encode_bool),
        self.blast_term(b, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvSGt(a, b) =>
      self.bits_slt(
        self.blast_term(b, sat, encode_bool),
        self.blast_term(a, sat, encode_bool),
        sat,
      )
    @ast.Expr::BvSGe(a, b) =>
      self.bits_sle(
        self.blast_term(b, sat, encode_bool),
        self.blast_term(a, sat, encode_bool),
        sat,
      )
    _ => return
  }
  // Enforce atom_lit <=> pred_lit permanently
  let _ = sat.add_permanent_clause([atom_lit.not_lit(), pred_lit])
  let _ = sat.add_permanent_clause([pred_lit.not_lit(), atom_lit])
}

///|
/// Reads the concrete `BigInt` value of a blasted bit-vector from `sat`'s model.
pub fn BitBlaster::read_bits_value(
  bits : Array[@sat.Lit],
  sat : @sat.SatSolver,
) -> BigInt {
  let mut acc = 0N
  let mut i = bits.length() - 1
  while i >= 0 {
    acc = acc << 1
    if sat.model_lit_value(bits[i]) {
      acc = acc | 1N
    }
    i -= 1
  }
  acc
}

///|
/// Populates concrete `Value::VBv` entries for all bit-vector variables in `model`.
pub fn BitBlaster::populate_model(
  self : BitBlaster,
  sat : @sat.SatSolver,
  model : @ast.Model,
) -> Unit {
  self.var_bits.each(fn(name, info) {
    let (w, bits) = info
    let v = BitBlaster::read_bits_value(bits, sat)
    model.set_const(name, @ast.Value::VBv(v, w))
  })
}

///|
/// Evaluates all blasted BV terms under the current SAT model (for Nelson–Oppen sharing).
pub fn BitBlaster::extract_term_values(
  self : BitBlaster,
  sat : @sat.SatSolver,
) -> Map[@ast.Expr, @ast.Value] {
  let out : Map[@ast.Expr, @ast.Value] = Map([])
  self.term_bits.each(fn(expr, bits) {
    let v = BitBlaster::read_bits_value(bits, sat)
    out.set(expr, @ast.Value::VBv(v, bits.length()))
  })
  out
}
