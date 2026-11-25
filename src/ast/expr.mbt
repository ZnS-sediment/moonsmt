///|
/// Complete multi-sorted SMT-LIB 2.6 term and formula AST.
#derive(Eq, Hash, Debug)
pub(all) enum Expr {
  // Constants
  BoolConst(Bool)
  IntConst(BigInt)
  RealConst(@arith.Rational)
  BvConst(BigInt, Int32) // (unsigned value in [0, 2^width - 1], width)
  // Variables & Uninterpreted Functions
  Var(String, Sort)
  App(String, Array[Expr], Sort)
  // Core Boolean Logic
  Not(Expr)
  And(Array[Expr])
  Or(Array[Expr])
  Xor(Expr, Expr)
  Implies(Expr, Expr)
  Eq(Expr, Expr)
  Distinct(Array[Expr])
  Ite(Expr, Expr, Expr)
  // Arithmetic (Int / Real)
  Neg(Expr)
  Add(Array[Expr])
  Sub(Expr, Expr)
  Mul(Expr, Expr)
  RealDiv(Expr, Expr)
  IntDiv(Expr, Expr)
  IntMod(Expr, Expr)
  Abs(Expr)
  ToReal(Expr)
  ToInt(Expr)
  Lt(Expr, Expr)
  Le(Expr, Expr)
  Gt(Expr, Expr)
  Ge(Expr, Expr)
  // Bit-Vectors (QF_BV)
  BvNot(Expr)
  BvNeg(Expr)
  BvAnd(Expr, Expr)
  BvOr(Expr, Expr)
  BvXor(Expr, Expr)
  BvAdd(Expr, Expr)
  BvSub(Expr, Expr)
  BvMul(Expr, Expr)
  BvUDiv(Expr, Expr)
  BvURem(Expr, Expr)
  BvSDiv(Expr, Expr)
  BvSRem(Expr, Expr)
  BvShl(Expr, Expr)
  BvLShr(Expr, Expr)
  BvAShr(Expr, Expr)
  BvConcat(Expr, Expr)
  BvExtract(Expr, Int32, Int32) // (expr, hi, lo) inclusive
  BvZeroExtend(Expr, Int32) // extra zero bits
  BvSignExtend(Expr, Int32) // extra sign bits
  BvULt(Expr, Expr)
  BvULe(Expr, Expr)
  BvUGt(Expr, Expr)
  BvUGe(Expr, Expr)
  BvSLt(Expr, Expr)
  BvSLe(Expr, Expr)
  BvSGt(Expr, Expr)
  BvSGe(Expr, Expr)
  // Extensional Arrays (QF_AX / QF_ALIA)
  Select(Expr, Expr)
  Store(Expr, Expr, Expr)
  ConstArray(Sort, Expr) // Array(index_sort, elem_sort) with default elem
}

///|
/// Computes the sort of any well-typed `Expr`.
pub fn Expr::sort(self : Expr) -> Sort {
  match self {
    BoolConst(_)
    | Not(_)
    | And(_)
    | Or(_)
    | Xor(_, _)
    | Implies(_, _)
    | Eq(_, _)
    | Distinct(_)
    | Lt(_, _)
    | Le(_, _)
    | Gt(_, _)
    | Ge(_, _)
    | BvULt(_, _)
    | BvULe(_, _)
    | BvUGt(_, _)
    | BvUGe(_, _)
    | BvSLt(_, _)
    | BvSLe(_, _)
    | BvSGt(_, _)
    | BvSGe(_, _) => Sort::Bool
    IntConst(_) | IntDiv(_, _) | IntMod(_, _) | ToInt(_) => Sort::Int
    RealConst(_) | RealDiv(_, _) | ToReal(_) => Sort::Real
    BvConst(_, w) => Sort::BitVec(w)
    Var(_, s) => s
    App(_, _, s) => s
    Ite(_, t, _) => t.sort()
    Neg(a) | Abs(a) => a.sort()
    Add(args) =>
      if args.length() == 0 {
        Sort::Int
      } else {
        let mut is_real = false
        for a in args {
          if a.sort() == Sort::Real {
            is_real = true
          }
        }
        if is_real {
          Sort::Real
        } else {
          Sort::Int
        }
      }
    Sub(a, b) | Mul(a, b) =>
      if a.sort() == Sort::Real || b.sort() == Sort::Real {
        Sort::Real
      } else {
        Sort::Int
      }
    BvNot(a)
    | BvNeg(a)
    | BvAnd(a, _)
    | BvOr(a, _)
    | BvXor(a, _)
    | BvAdd(a, _)
    | BvSub(a, _)
    | BvMul(a, _)
    | BvUDiv(a, _)
    | BvURem(a, _)
    | BvSDiv(a, _)
    | BvSRem(a, _)
    | BvShl(a, _)
    | BvLShr(a, _)
    | BvAShr(a, _) => a.sort()
    BvConcat(a, b) =>
      match (a.sort(), b.sort()) {
        (BitVec(w1), BitVec(w2)) => Sort::BitVec(w1 + w2)
        _ => Sort::BitVec(0)
      }
    BvExtract(_, hi, lo) => Sort::BitVec(hi - lo + 1)
    BvZeroExtend(a, extra) | BvSignExtend(a, extra) =>
      match a.sort() {
        BitVec(w) => Sort::BitVec(w + extra)
        _ => Sort::BitVec(extra)
      }
    Select(arr, _) =>
      match arr.sort() {
        Array(_, elem) => elem
        _ => Sort::Int
      }
    Store(arr, _, _) => arr.sort()
    ConstArray(idx_sort, val) => Sort::Array(idx_sort, val.sort())
  }
}

///|
/// Smart constructors for clean ergonomic AST construction.
pub fn Expr::bool_val(b : Bool) -> Expr {
  BoolConst(b)
}

///|
pub fn Expr::int_val(n : Int32) -> Expr {
  IntConst(BigInt::from_int(n))
}

///|
pub fn Expr::bigint_val(n : BigInt) -> Expr {
  IntConst(n)
}

///|
pub fn Expr::real_val(r : @arith.Rational) -> Expr {
  RealConst(r)
}

///|
pub fn Expr::bv_val(v : BigInt, width : Int32) -> Expr {
  BvConst(@arith.bigint_mask_bits(v, width), width)
}

///|
pub fn Expr::bv_int(v : Int32, width : Int32) -> Expr {
  Expr::bv_val(BigInt::from_int(v), width)
}

///|
/// Formats a bit-vector literal in canonical SMT-LIB 2.6 hex or binary notation.
pub fn format_bv_literal(v : BigInt, width : Int32) -> String {
  let masked = @arith.bigint_mask_bits(v, width)
  if width > 0 && width % 4 == 0 {
    let hex_digits = width / 4
    let raw = masked.to_string(radix=16)
    let sb = StringBuilder()
    sb.write_string("#x")
    let pad = hex_digits - raw.length()
    for _ in 0..<pad {
      sb.write_char('0')
    }
    sb.write_string(raw)
    sb.to_string()
  } else {
    let sb = StringBuilder()
    sb.write_string("#b")
    for i in 0..<width {
      let bit_idx = width - 1 - i
      if @arith.bigint_bit_at(masked, bit_idx) {
        sb.write_char('1')
      } else {
        sb.write_char('0')
      }
    }
    sb.to_string()
  }
}

///|
fn write_sexpr_list(
  op : String,
  args : Array[Expr],
  sb : StringBuilder,
) -> Unit {
  sb.write_char('(')
  sb.write_string(op)
  for a in args {
    sb.write_char(' ')
    a.write_smtlib(sb)
  }
  sb.write_char(')')
}

///|
fn write_sexpr_bin(op : String, a : Expr, b : Expr, sb : StringBuilder) -> Unit {
  sb.write_char('(')
  sb.write_string(op)
  sb.write_char(' ')
  a.write_smtlib(sb)
  sb.write_char(' ')
  b.write_smtlib(sb)
  sb.write_char(')')
}

///|
fn write_sexpr_un(op : String, a : Expr, sb : StringBuilder) -> Unit {
  sb.write_char('(')
  sb.write_string(op)
  sb.write_char(' ')
  a.write_smtlib(sb)
  sb.write_char(')')
}

///|
pub fn Expr::write_smtlib(self : Expr, sb : StringBuilder) -> Unit {
  match self {
    BoolConst(true) => sb.write_string("true")
    BoolConst(false) => sb.write_string("false")
    IntConst(n) =>
      if n < 0N {
        sb.write_string("(- ")
        sb.write_string((-n).to_string())
        sb.write_char(')')
      } else {
        sb.write_string(n.to_string())
      }
    RealConst(r) => sb.write_string(r.to_smtlib())
    BvConst(v, w) => sb.write_string(format_bv_literal(v, w))
    Var(name, _) => sb.write_string(name)
    App(name, args, _) =>
      if args.length() == 0 {
        sb.write_string(name)
      } else {
        write_sexpr_list(name, args, sb)
      }
    Not(a) => write_sexpr_un("not", a, sb)
    And(args) =>
      if args.length() == 0 {
        sb.write_string("true")
      } else {
        write_sexpr_list("and", args, sb)
      }
    Or(args) =>
      if args.length() == 0 {
        sb.write_string("false")
      } else {
        write_sexpr_list("or", args, sb)
      }
    Xor(a, b) => write_sexpr_bin("xor", a, b, sb)
    Implies(a, b) => write_sexpr_bin("=>", a, b, sb)
    Eq(a, b) => write_sexpr_bin("=", a, b, sb)
    Distinct(args) => write_sexpr_list("distinct", args, sb)
    Ite(c, t, e) => write_sexpr_list("ite", [c, t, e], sb)
    Neg(a) => write_sexpr_un("-", a, sb)
    Add(args) => write_sexpr_list("+", args, sb)
    Sub(a, b) => write_sexpr_bin("-", a, b, sb)
    Mul(a, b) => write_sexpr_bin("*", a, b, sb)
    RealDiv(a, b) => write_sexpr_bin("/", a, b, sb)
    IntDiv(a, b) => write_sexpr_bin("div", a, b, sb)
    IntMod(a, b) => write_sexpr_bin("mod", a, b, sb)
    Abs(a) => write_sexpr_un("abs", a, sb)
    ToReal(a) => write_sexpr_un("to_real", a, sb)
    ToInt(a) => write_sexpr_un("to_int", a, sb)
    Lt(a, b) => write_sexpr_bin("<", a, b, sb)
    Le(a, b) => write_sexpr_bin("<=", a, b, sb)
    Gt(a, b) => write_sexpr_bin(">", a, b, sb)
    Ge(a, b) => write_sexpr_bin(">=", a, b, sb)
    BvNot(a) => write_sexpr_un("bvnot", a, sb)
    BvNeg(a) => write_sexpr_un("bvneg", a, sb)
    BvAnd(a, b) => write_sexpr_bin("bvand", a, b, sb)
    BvOr(a, b) => write_sexpr_bin("bvor", a, b, sb)
    BvXor(a, b) => write_sexpr_bin("bvxor", a, b, sb)
    BvAdd(a, b) => write_sexpr_bin("bvadd", a, b, sb)
    BvSub(a, b) => write_sexpr_bin("bvsub", a, b, sb)
    BvMul(a, b) => write_sexpr_bin("bvmul", a, b, sb)
    BvUDiv(a, b) => write_sexpr_bin("bvudiv", a, b, sb)
    BvURem(a, b) => write_sexpr_bin("bvurem", a, b, sb)
    BvSDiv(a, b) => write_sexpr_bin("bvsdiv", a, b, sb)
    BvSRem(a, b) => write_sexpr_bin("bvsrem", a, b, sb)
    BvShl(a, b) => write_sexpr_bin("bvshl", a, b, sb)
    BvLShr(a, b) => write_sexpr_bin("bvlshr", a, b, sb)
    BvAShr(a, b) => write_sexpr_bin("bvashr", a, b, sb)
    BvConcat(a, b) => write_sexpr_bin("concat", a, b, sb)
    BvExtract(a, hi, lo) =>
      write_sexpr_un(
        "(_ extract " + hi.to_string() + " " + lo.to_string() + ")",
        a,
        sb,
      )
    BvZeroExtend(a, n) =>
      write_sexpr_un("(_ zero_extend " + n.to_string() + ")", a, sb)
    BvSignExtend(a, n) =>
      write_sexpr_un("(_ sign_extend " + n.to_string() + ")", a, sb)
    BvULt(a, b) => write_sexpr_bin("bvult", a, b, sb)
    BvULe(a, b) => write_sexpr_bin("bvule", a, b, sb)
    BvUGt(a, b) => write_sexpr_bin("bvugt", a, b, sb)
    BvUGe(a, b) => write_sexpr_bin("bvuge", a, b, sb)
    BvSLt(a, b) => write_sexpr_bin("bvslt", a, b, sb)
    BvSLe(a, b) => write_sexpr_bin("bvsle", a, b, sb)
    BvSGt(a, b) => write_sexpr_bin("bvsgt", a, b, sb)
    BvSGe(a, b) => write_sexpr_bin("bvsge", a, b, sb)
    Select(a, i) => write_sexpr_bin("select", a, i, sb)
    Store(a, i, v) => write_sexpr_list("store", [a, i, v], sb)
    ConstArray(idx_s, v) => {
      let arr_s = Sort::Array(idx_s, v.sort())
      write_sexpr_un("(as const " + arr_s.to_smtlib() + ")", v, sb)
    }
  }
}

///|
pub fn Expr::to_smtlib(self : Expr) -> String {
  let sb = StringBuilder()
  self.write_smtlib(sb)
  sb.to_string()
}

///|
pub impl Show for Expr with fn output(self : Expr, logger : &Logger) -> Unit {
  logger.write_string(self.to_smtlib())
}

///|
pub fn Expr::to_string(self : Expr) -> String {
  self.to_smtlib()
}

///|
/// Returns the immediate children of an expression node.
pub fn Expr::children(self : Expr) -> Array[Expr] {
  match self {
    BoolConst(_) | IntConst(_) | RealConst(_) | BvConst(_, _) | Var(_, _) => []
    App(_, args, _) | And(args) | Or(args) | Distinct(args) | Add(args) => args
    Not(a)
    | Neg(a)
    | Abs(a)
    | ToReal(a)
    | ToInt(a)
    | BvNot(a)
    | BvNeg(a)
    | BvExtract(a, _, _)
    | BvZeroExtend(a, _)
    | BvSignExtend(a, _)
    | ConstArray(_, a) => [a]
    Xor(a, b)
    | Implies(a, b)
    | Eq(a, b)
    | Sub(a, b)
    | Mul(a, b)
    | RealDiv(a, b)
    | IntDiv(a, b)
    | IntMod(a, b)
    | Lt(a, b)
    | Le(a, b)
    | Gt(a, b)
    | Ge(a, b)
    | BvAnd(a, b)
    | BvOr(a, b)
    | BvXor(a, b)
    | BvAdd(a, b)
    | BvSub(a, b)
    | BvMul(a, b)
    | BvUDiv(a, b)
    | BvURem(a, b)
    | BvSDiv(a, b)
    | BvSRem(a, b)
    | BvShl(a, b)
    | BvLShr(a, b)
    | BvAShr(a, b)
    | BvConcat(a, b)
    | BvULt(a, b)
    | BvULe(a, b)
    | BvUGt(a, b)
    | BvUGe(a, b)
    | BvSLt(a, b)
    | BvSLe(a, b)
    | BvSGt(a, b)
    | BvSGe(a, b)
    | Select(a, b) => [a, b]
    Ite(a, b, c) | Store(a, b, c) => [a, b, c]
  }
}

///|
/// Rebuilds `self` with transformed children.
pub fn Expr::map_children(self : Expr, f : (Expr) -> Expr) -> Expr {
  match self {
    BoolConst(_) | IntConst(_) | RealConst(_) | BvConst(_, _) | Var(_, _) =>
      self
    App(name, args, s) => App(name, args.map(f), s)
    Not(a) => Not(f(a))
    And(args) => And(args.map(f))
    Or(args) => Or(args.map(f))
    Xor(a, b) => Xor(f(a), f(b))
    Implies(a, b) => Implies(f(a), f(b))
    Eq(a, b) => Eq(f(a), f(b))
    Distinct(args) => Distinct(args.map(f))
    Ite(c, t, e) => Ite(f(c), f(t), f(e))
    Neg(a) => Neg(f(a))
    Add(args) => Add(args.map(f))
    Sub(a, b) => Sub(f(a), f(b))
    Mul(a, b) => Mul(f(a), f(b))
    RealDiv(a, b) => RealDiv(f(a), f(b))
    IntDiv(a, b) => IntDiv(f(a), f(b))
    IntMod(a, b) => IntMod(f(a), f(b))
    Abs(a) => Abs(f(a))
    ToReal(a) => ToReal(f(a))
    ToInt(a) => ToInt(f(a))
    Lt(a, b) => Lt(f(a), f(b))
    Le(a, b) => Le(f(a), f(b))
    Gt(a, b) => Gt(f(a), f(b))
    Ge(a, b) => Ge(f(a), f(b))
    BvNot(a) => BvNot(f(a))
    BvNeg(a) => BvNeg(f(a))
    BvAnd(a, b) => BvAnd(f(a), f(b))
    BvOr(a, b) => BvOr(f(a), f(b))
    BvXor(a, b) => BvXor(f(a), f(b))
    BvAdd(a, b) => BvAdd(f(a), f(b))
    BvSub(a, b) => BvSub(f(a), f(b))
    BvMul(a, b) => BvMul(f(a), f(b))
    BvUDiv(a, b) => BvUDiv(f(a), f(b))
    BvURem(a, b) => BvURem(f(a), f(b))
    BvSDiv(a, b) => BvSDiv(f(a), f(b))
    BvSRem(a, b) => BvSRem(f(a), f(b))
    BvShl(a, b) => BvShl(f(a), f(b))
    BvLShr(a, b) => BvLShr(f(a), f(b))
    BvAShr(a, b) => BvAShr(f(a), f(b))
    BvConcat(a, b) => BvConcat(f(a), f(b))
    BvExtract(a, hi, lo) => BvExtract(f(a), hi, lo)
    BvZeroExtend(a, n) => BvZeroExtend(f(a), n)
    BvSignExtend(a, n) => BvSignExtend(f(a), n)
    BvULt(a, b) => BvULt(f(a), f(b))
    BvULe(a, b) => BvULe(f(a), f(b))
    BvUGt(a, b) => BvUGt(f(a), f(b))
    BvUGe(a, b) => BvUGe(f(a), f(b))
    BvSLt(a, b) => BvSLt(f(a), f(b))
    BvSLe(a, b) => BvSLe(f(a), f(b))
    BvSGt(a, b) => BvSGt(f(a), f(b))
    BvSGe(a, b) => BvSGe(f(a), f(b))
    Select(a, i) => Select(f(a), f(i))
    Store(a, i, v) => Store(f(a), f(i), f(v))
    ConstArray(idx_s, v) => ConstArray(idx_s, f(v))
  }
}

///|
/// Substitutes free variables according to `env`.
pub fn Expr::substitute(self : Expr, env : Map[String, Expr]) -> Expr {
  match self {
    Var(name, _) =>
      match env.get(name) {
        Some(replacement) => replacement
        None => self
      }
    _ => self.map_children(fn(c) { c.substitute(env) })
  }
}

///|
/// Collects all distinct free variables `(name, sort)` occurring in `self`.
pub fn Expr::free_vars(self : Expr) -> Map[String, Sort] {
  let out : Map[String, Sort] = Map([])
  fn go(e : Expr) -> Unit {
    match e {
      Var(name, s) => out.set(name, s)
      _ =>
        for c in e.children() {
          go(c)
        }
    }
  }
  go(self)
  out
}

///|
/// Computes AST node count (tree size).
pub fn Expr::node_count(self : Expr) -> Int32 {
  let mut total = 1
  for c in self.children() {
    total += c.node_count()
  }
  total
}
