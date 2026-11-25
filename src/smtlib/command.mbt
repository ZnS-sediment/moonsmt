///|
/// High-level typed SMT-LIB 2.6 command representation (with OMT extensions).
#derive(Eq, Debug)
pub(all) enum Command {
  SetLogic(String)
  SetOption(String, String)
  SetInfo(String, String)
  DeclareSort(String, Int32)
  DefineSort(String, Array[String], @ast.Sort)
  DeclareConst(String, @ast.Sort)
  DeclareFun(String, Array[@ast.Sort], @ast.Sort)
  DefineFun(String, Array[(String, @ast.Sort)], @ast.Sort, @ast.Expr)
  Assert(@ast.Expr, String?)
  Push(Int32)
  Pop(Int32)
  CheckSat
  CheckSatAssuming(Array[@ast.Expr])
  GetModel
  GetValue(Array[@ast.Expr])
  GetUnsatCore
  GetAssertions
  Maximize(@ast.Expr)
  Minimize(@ast.Expr)
  Echo(String)
  Reset
  ResetAssertions
  Exit
}

///|
priv struct DefinedFun {
  params : Array[(String, @ast.Sort)]
  body : @ast.Expr
}

///|
priv struct ScopeSnapshot {
  sorts : Map[String, Int32]
  sort_aliases : Map[String, (Array[String], SExpr)]
  funcs : Map[String, @ast.FuncDecl]
  defined_funs : Map[String, DefinedFun]
}

///|
/// Stateful SMT-LIB 2.6 elaborator & type-checker supporting `push`/`pop`,
/// `let` bindings, `define-fun`, indexed identifiers, and `:named` annotations.
pub struct Elaborator {
  priv mut sorts : Map[String, Int32]
  priv mut sort_aliases : Map[String, (Array[String], SExpr)]
  priv mut funcs : Map[String, @ast.FuncDecl]
  priv mut defined_funs : Map[String, DefinedFun]
  priv scopes : Array[ScopeSnapshot]
}

///|
pub fn Elaborator::new() -> Elaborator {
  {
    sorts: Map([]),
    sort_aliases: Map([]),
    funcs: Map([]),
    defined_funs: Map([]),
    scopes: [],
  }
}

///|
pub fn Elaborator::reset(self : Elaborator) -> Unit {
  self.sorts = Map([])
  self.sort_aliases = Map([])
  self.funcs = Map([])
  self.defined_funs = Map([])
  self.scopes.clear()
}

///|
fn clone_sorts(m : Map[String, Int32]) -> Map[String, Int32] {
  let c : Map[String, Int32] = Map([])
  m.each(fn(k, v) { c.set(k, v) })
  c
}

///|
fn clone_aliases(
  m : Map[String, (Array[String], SExpr)],
) -> Map[String, (Array[String], SExpr)] {
  let c : Map[String, (Array[String], SExpr)] = Map([])
  m.each(fn(k, v) { c.set(k, v) })
  c
}

///|
fn clone_funcs(m : Map[String, @ast.FuncDecl]) -> Map[String, @ast.FuncDecl] {
  let c : Map[String, @ast.FuncDecl] = Map([])
  m.each(fn(k, v) { c.set(k, v) })
  c
}

///|
fn clone_defined(m : Map[String, DefinedFun]) -> Map[String, DefinedFun] {
  let c : Map[String, DefinedFun] = Map([])
  m.each(fn(k, v) { c.set(k, v) })
  c
}

///|
pub fn Elaborator::push_scope(self : Elaborator) -> Unit {
  self.scopes.push({
    sorts: clone_sorts(self.sorts),
    sort_aliases: clone_aliases(self.sort_aliases),
    funcs: clone_funcs(self.funcs),
    defined_funs: clone_defined(self.defined_funs),
  })
}

///|
pub fn Elaborator::pop_scope(self : Elaborator) -> Unit raise SmtLibError {
  match self.scopes.pop() {
    Some(snap) => {
      self.sorts = snap.sorts
      self.sort_aliases = snap.sort_aliases
      self.funcs = snap.funcs
      self.defined_funs = snap.defined_funs
    }
    None => raise TypeError("cannot pop beyond top-level scope")
  }
}

///|
fn expect_sym(sexpr : SExpr) -> String raise SmtLibError {
  match sexpr {
    Sym(s, _) => s
    _ => raise ParseError(sexpr.span(), "expected symbol")
  }
}

///|
fn expect_int(sexpr : SExpr) -> Int32 raise SmtLibError {
  match sexpr {
    Num(s, sp) =>
      match @arith.bigint_parse_decimal(s) {
        Some(b) => b.to_int()
        None => raise ParseError(sp, "invalid integer numeral: " + s)
      }
    _ => raise ParseError(sexpr.span(), "expected numeral")
  }
}

///|
fn sexpr_to_option_value(sexpr : SExpr) -> String {
  match sexpr {
    Sym(s, _) | Num(s, _) | Dec(s, _) | Str(s, _) => s
    Kw(k, _) => ":" + k
    Hex(h, _) => "#x" + h
    Bin(b, _) => "#b" + b
    List(items, _) => {
      let sb = StringBuilder()
      sb.write_char('(')
      for i in 0..<items.length() {
        if i > 0 {
          sb.write_char(' ')
        }
        sb.write_string(sexpr_to_option_value(items[i]))
      }
      sb.write_char(')')
      sb.to_string()
    }
  }
}

///|
pub fn Elaborator::elab_sort(
  self : Elaborator,
  sexpr : SExpr,
) -> @ast.Sort raise SmtLibError {
  self.elab_sort_with_env(sexpr, Map([]))
}

///|
fn Elaborator::elab_sort_with_env(
  self : Elaborator,
  sexpr : SExpr,
  params : Map[String, @ast.Sort],
) -> @ast.Sort raise SmtLibError {
  match sexpr {
    Sym("Bool", _) => @ast.Sort::Bool
    Sym("Int", _) => @ast.Sort::Int
    Sym("Real", _) => @ast.Sort::Real
    Sym(name, sp) =>
      match params.get(name) {
        Some(s) => s
        None =>
          match self.sort_aliases.get(name) {
            Some((alias_params, body)) =>
              if alias_params.length() == 0 {
                self.elab_sort_with_env(body, Map([]))
              } else {
                raise ParseError(
                  sp,
                  "sort alias '" + name + "' expects arguments",
                )
              }
            None => @ast.Sort::Uninterpreted(name)
          }
      }
    List(items, sp) => {
      if items.length() == 0 {
        raise ParseError(sp, "empty sort expression")
      }
      match items[0] {
        Sym("_", _) =>
          if items.length() == 3 && items[1] is Sym("BitVec", _) {
            let w = expect_int(items[2])
            if w <= 0 {
              raise TypeError("BitVec width must be positive")
            }
            @ast.Sort::BitVec(w)
          } else {
            raise ParseError(sp, "unsupported indexed sort")
          }
        Sym("Array", _) =>
          if items.length() == 3 {
            let idx = self.elab_sort_with_env(items[1], params)
            let elem = self.elab_sort_with_env(items[2], params)
            @ast.Sort::Array(idx, elem)
          } else {
            raise ParseError(sp, "Array sort expects 2 arguments")
          }
        Sym(name, _) =>
          match self.sort_aliases.get(name) {
            Some((alias_params, body)) => {
              if alias_params.length() != items.length() - 1 {
                raise TypeError("wrong arity for sort alias '" + name + "'")
              }
              let sub_env : Map[String, @ast.Sort] = Map([])
              for i in 0..<alias_params.length() {
                sub_env.set(
                  alias_params[i],
                  self.elab_sort_with_env(items[i + 1], params),
                )
              }
              self.elab_sort_with_env(body, sub_env)
            }
            None => raise TypeError("unknown parametric sort '" + name + "'")
          }
        _ => raise ParseError(sp, "invalid sort expression")
      }
    }
    _ => raise ParseError(sexpr.span(), "invalid sort")
  }
}

///|
fn coerce_numeric_pair(a : @ast.Expr, b : @ast.Expr) -> (@ast.Expr, @ast.Expr) {
  let sa = a.sort()
  let sb = b.sort()
  if sa == @ast.Sort::Real && sb == @ast.Sort::Int {
    (a, @ast.Expr::ToReal(b))
  } else if sa == @ast.Sort::Int && sb == @ast.Sort::Real {
    (@ast.Expr::ToReal(a), b)
  } else {
    (a, b)
  }
}

///|
fn chain_binary(
  args : Array[@ast.Expr],
  make : (@ast.Expr, @ast.Expr) -> @ast.Expr,
) -> @ast.Expr {
  if args.length() == 2 {
    return make(args[0], args[1])
  }
  let pairs : Array[@ast.Expr] = []
  for i in 0..<(args.length() - 1) {
    pairs.push(make(args[i], args[i + 1]))
  }
  @ast.Expr::And(pairs)
}

///|
/// Elaborates an S-expression into a typed `@ast.Expr`, returning any optional
/// `:named` annotation attached at the top level.
pub fn Elaborator::elab_term_annotated(
  self : Elaborator,
  sexpr : SExpr,
  locals : Map[String, @ast.Expr],
) -> (@ast.Expr, String?) raise SmtLibError {
  match sexpr {
    List(items, sp) if items.length() >= 3 && items[0] is Sym("!", _) => {
      let (inner, _) = self.elab_term_annotated(items[1], locals)
      let mut named : String? = None
      let mut idx = 2
      while idx < items.length() {
        match items[idx] {
          Kw("named", _) =>
            if idx + 1 < items.length() {
              named = Some(expect_sym(items[idx + 1]))
              idx += 2
            } else {
              raise ParseError(sp, ":named expects a symbol")
            }
          Kw(_, _) => idx += 2
          _ => idx += 1
        }
      }
      (inner, named)
    }
    _ => (self.elab_term(sexpr, locals), None)
  }
}

///|
pub fn Elaborator::elab_term(
  self : Elaborator,
  sexpr : SExpr,
  locals : Map[String, @ast.Expr],
) -> @ast.Expr raise SmtLibError {
  match sexpr {
    Sym("true", _) => @ast.Expr::BoolConst(true)
    Sym("false", _) => @ast.Expr::BoolConst(false)
    Num(s, sp) =>
      match @arith.bigint_parse_decimal(s) {
        Some(n) => @ast.Expr::IntConst(n)
        None => raise ParseError(sp, "invalid numeral: " + s)
      }
    Dec(s, sp) =>
      match @arith.Rational::parse_decimal(s) {
        Some(r) => @ast.Expr::RealConst(r)
        None => raise ParseError(sp, "invalid decimal: " + s)
      }
    Hex(h, sp) =>
      match @arith.bigint_parse_radix(h, 16) {
        Some(v) => @ast.Expr::bv_val(v, h.length() * 4)
        None => raise ParseError(sp, "invalid hex literal: #x" + h)
      }
    Bin(b, sp) =>
      match @arith.bigint_parse_radix(b, 2) {
        Some(v) => @ast.Expr::bv_val(v, b.length())
        None => raise ParseError(sp, "invalid binary literal: #b" + b)
      }
    Sym(name, _) =>
      match locals.get(name) {
        Some(e) => e
        None =>
          match self.defined_funs.get(name) {
            Some(df) if df.params.length() == 0 => df.body
            _ =>
              match self.funcs.get(name) {
                Some(fd) if fd.params.length() == 0 =>
                  @ast.Expr::Var(name, fd.ret)
                Some(_) =>
                  raise TypeError("function '" + name + "' requires arguments")
                None => raise TypeError("undeclared symbol '" + name + "'")
              }
          }
      }
    List(items, sp) => {
      if items.length() == 0 {
        raise ParseError(sp, "empty term application")
      }
      // Handle annotation `(! term :attr val ...)` inside subterms
      if items[0] is Sym("!", _) {
        let (inner, _) = self.elab_term_annotated(sexpr, locals)
        return inner
      }
      // Handle `let` binding
      if items[0] is Sym("let", _) {
        if items.length() != 3 {
          raise ParseError(sp, "let expects bindings list and body")
        }
        let bindings = match items[1] {
          List(bs, _) => bs
          _ => raise ParseError(items[1].span(), "let bindings must be a list")
        }
        let next_locals : Map[String, @ast.Expr] = Map([])
        locals.each(fn(k, v) { next_locals.set(k, v) })
        // Parallel let semantics: evaluate all RHS under original `locals`
        let evaluated : Array[(String, @ast.Expr)] = []
        for b in bindings {
          match b {
            List(pair, _) if pair.length() == 2 => {
              let vname = expect_sym(pair[0])
              let val = self.elab_term(pair[1], locals)
              evaluated.push((vname, val))
            }
            _ => raise ParseError(b.span(), "invalid let binding pair")
          }
        }
        for pair in evaluated {
          let (k, v) = pair
          next_locals.set(k, v)
        }
        return self.elab_term(items[2], next_locals)
      }
      // Handle indexed constant `(_ bvN W)`
      if items[0] is Sym("_", _) && items.length() == 3 {
        let head = expect_sym(items[1])
        if head.has_prefix("bv") {
          let digits = head.unsafe_substring(start=2, end=head.length())
          let w = expect_int(items[2])
          match @arith.bigint_parse_decimal(digits) {
            Some(v) => return @ast.Expr::bv_val(v, w)
            None => raise ParseError(sp, "invalid bv constant: " + head)
          }
        }
        raise ParseError(sp, "unsupported indexed constant: " + head)
      }
      // Handle indexed operator application `((_ op i1 ...) arg...)`
      match items[0] {
        List(op_items, osp) => {
          if op_items.length() >= 2 && op_items[0] is Sym("_", _) {
            let op_name = expect_sym(op_items[1])
            let args : Array[@ast.Expr] = []
            for i in 1..<items.length() {
              args.push(self.elab_term(items[i], locals))
            }
            return elab_indexed_op(op_name, op_items, args, osp)
          }
          if op_items.length() == 3 &&
            op_items[0] is Sym("as", _) &&
            op_items[1] is Sym("const", _) {
            let arr_sort = self.elab_sort(op_items[2])
            if items.length() != 2 {
              raise ParseError(sp, "(as const ...) expects 1 argument")
            }
            let val = self.elab_term(items[1], locals)
            match arr_sort {
              @ast.Sort::Array(idx_s, _) =>
                return @ast.Expr::ConstArray(idx_s, val)
              _ => raise TypeError("(as const ...) requires an Array sort")
            }
          }
          raise ParseError(osp, "unsupported compound operator")
        }
        Sym(op, _) => {
          let args : Array[@ast.Expr] = []
          for i in 1..<items.length() {
            args.push(self.elab_term(items[i], locals))
          }
          self.elab_app(op, args, sp)
        }
        _ => raise ParseError(sp, "invalid operator position")
      }
    }
    _ => raise ParseError(sexpr.span(), "unexpected token in term position")
  }
}

///|
fn elab_indexed_op(
  op_name : String,
  op_items : Array[SExpr],
  args : Array[@ast.Expr],
  sp : Span,
) -> @ast.Expr raise SmtLibError {
  match op_name {
    "extract" =>
      if op_items.length() == 4 && args.length() == 1 {
        let hi = expect_int(op_items[2])
        let lo = expect_int(op_items[3])
        if lo < 0 || hi < lo {
          raise TypeError("invalid extract bounds")
        }
        @ast.Expr::BvExtract(args[0], hi, lo)
      } else {
        raise ParseError(sp, "extract expects 2 indices and 1 argument")
      }
    "zero_extend" =>
      if op_items.length() == 3 && args.length() == 1 {
        let n = expect_int(op_items[2])
        @ast.Expr::BvZeroExtend(args[0], n)
      } else {
        raise ParseError(sp, "zero_extend expects 1 index and 1 argument")
      }
    "sign_extend" =>
      if op_items.length() == 3 && args.length() == 1 {
        let n = expect_int(op_items[2])
        @ast.Expr::BvSignExtend(args[0], n)
      } else {
        raise ParseError(sp, "sign_extend expects 1 index and 1 argument")
      }
    "repeat" =>
      if op_items.length() == 3 && args.length() == 1 {
        let n = expect_int(op_items[2])
        if n <= 0 {
          raise TypeError("repeat count must be positive")
        }
        let mut acc = args[0]
        for _ in 1..<n {
          acc = @ast.Expr::BvConcat(acc, args[0])
        }
        acc
      } else {
        raise ParseError(sp, "repeat expects 1 index and 1 argument")
      }
    "rotate_left" =>
      if op_items.length() == 3 && args.length() == 1 {
        let k = expect_int(op_items[2])
        match args[0].sort().bv_width() {
          Some(w) if w > 0 => {
            let r = k % w
            if r == 0 {
              args[0]
            } else {
              @ast.Expr::BvConcat(
                @ast.Expr::BvExtract(args[0], w - 1 - r, 0),
                @ast.Expr::BvExtract(args[0], w - 1, w - r),
              )
            }
          }
          _ => raise TypeError("rotate_left requires BitVec argument")
        }
      } else {
        raise ParseError(sp, "rotate_left expects 1 index and 1 argument")
      }
    "rotate_right" =>
      if op_items.length() == 3 && args.length() == 1 {
        let k = expect_int(op_items[2])
        match args[0].sort().bv_width() {
          Some(w) if w > 0 => {
            let r = k % w
            if r == 0 {
              args[0]
            } else {
              @ast.Expr::BvConcat(
                @ast.Expr::BvExtract(args[0], r - 1, 0),
                @ast.Expr::BvExtract(args[0], w - 1, r),
              )
            }
          }
          _ => raise TypeError("rotate_right requires BitVec argument")
        }
      } else {
        raise ParseError(sp, "rotate_right expects 1 index and 1 argument")
      }
    _ => raise ParseError(sp, "unsupported indexed operator: " + op_name)
  }
}

///|
fn Elaborator::elab_app(
  self : Elaborator,
  op : String,
  args : Array[@ast.Expr],
  sp : Span,
) -> @ast.Expr raise SmtLibError {
  match op {
    "not" => {
      if args.length() != 1 {
        raise TypeError("not expects 1 argument")
      }
      @ast.Expr::Not(args[0])
    }
    "and" =>
      if args.length() == 0 {
        @ast.Expr::BoolConst(true)
      } else if args.length() == 1 {
        args[0]
      } else {
        @ast.Expr::And(args)
      }
    "or" =>
      if args.length() == 0 {
        @ast.Expr::BoolConst(false)
      } else if args.length() == 1 {
        args[0]
      } else {
        @ast.Expr::Or(args)
      }
    "xor" => {
      if args.length() < 2 {
        raise TypeError("xor expects at least 2 arguments")
      }
      let mut acc = args[0]
      for i in 1..<args.length() {
        acc = @ast.Expr::Xor(acc, args[i])
      }
      acc
    }
    "=>" => {
      if args.length() < 2 {
        raise TypeError("=> expects at least 2 arguments")
      }
      // Right-associative per SMT-LIB 2.6
      let mut acc = args[args.length() - 1]
      let mut i = args.length() - 2
      while i >= 0 {
        acc = @ast.Expr::Implies(args[i], acc)
        i -= 1
      }
      acc
    }
    "=" => {
      if args.length() < 2 {
        raise TypeError("= expects at least 2 arguments")
      }
      chain_binary(args, fn(a, b) {
        let (ca, cb) = coerce_numeric_pair(a, b)
        @ast.Expr::Eq(ca, cb)
      })
    }
    "distinct" => @ast.Expr::Distinct(args)
    "ite" => {
      if args.length() != 3 {
        raise TypeError("ite expects 3 arguments")
      }
      let (t, e) = coerce_numeric_pair(args[1], args[2])
      @ast.Expr::Ite(args[0], t, e)
    }
    "+" => {
      if args.length() == 0 {
        return @ast.Expr::int_val(0)
      }
      if args.length() == 1 {
        return args[0]
      }
      let any_real = args.iter().any(fn(a) { a.sort() == @ast.Sort::Real })
      if any_real {
        @ast.Expr::Add(
          args.map(fn(a) {
            if a.sort() == @ast.Sort::Int {
              @ast.Expr::ToReal(a)
            } else {
              a
            }
          }),
        )
      } else {
        @ast.Expr::Add(args)
      }
    }
    "-" =>
      if args.length() == 1 {
        @ast.Expr::Neg(args[0])
      } else if args.length() >= 2 {
        let mut acc = args[0]
        for i in 1..<args.length() {
          let (ca, cb) = coerce_numeric_pair(acc, args[i])
          acc = @ast.Expr::Sub(ca, cb)
        }
        acc
      } else {
        raise TypeError("- expects at least 1 argument")
      }
    "*" => {
      if args.length() < 2 {
        raise TypeError("* expects at least 2 arguments")
      }
      let mut acc = args[0]
      for i in 1..<args.length() {
        let (ca, cb) = coerce_numeric_pair(acc, args[i])
        acc = @ast.Expr::Mul(ca, cb)
      }
      acc
    }
    "/" => {
      if args.length() < 2 {
        raise TypeError("/ expects at least 2 arguments")
      }
      let to_r = fn(e : @ast.Expr) {
        if e.sort() == @ast.Sort::Int {
          @ast.Expr::ToReal(e)
        } else {
          e
        }
      }
      let mut acc = to_r(args[0])
      for i in 1..<args.length() {
        acc = @ast.Expr::RealDiv(acc, to_r(args[i]))
      }
      acc
    }
    "div" => {
      if args.length() != 2 {
        raise TypeError("div expects 2 arguments")
      }
      @ast.Expr::IntDiv(args[0], args[1])
    }
    "mod" => {
      if args.length() != 2 {
        raise TypeError("mod expects 2 arguments")
      }
      @ast.Expr::IntMod(args[0], args[1])
    }
    "abs" => {
      if args.length() != 1 {
        raise TypeError("abs expects 1 argument")
      }
      @ast.Expr::Abs(args[0])
    }
    "to_real" => {
      if args.length() != 1 {
        raise TypeError("to_real expects 1 argument")
      }
      @ast.Expr::ToReal(args[0])
    }
    "to_int" => {
      if args.length() != 1 {
        raise TypeError("to_int expects 1 argument")
      }
      @ast.Expr::ToInt(args[0])
    }
    "<" => {
      if args.length() < 2 {
        raise TypeError("< expects at least 2 arguments")
      }
      chain_binary(args, fn(a, b) {
        let (ca, cb) = coerce_numeric_pair(a, b)
        @ast.Expr::Lt(ca, cb)
      })
    }
    "<=" => {
      if args.length() < 2 {
        raise TypeError("<= expects at least 2 arguments")
      }
      chain_binary(args, fn(a, b) {
        let (ca, cb) = coerce_numeric_pair(a, b)
        @ast.Expr::Le(ca, cb)
      })
    }
    ">" => {
      if args.length() < 2 {
        raise TypeError("> expects at least 2 arguments")
      }
      chain_binary(args, fn(a, b) {
        let (ca, cb) = coerce_numeric_pair(a, b)
        @ast.Expr::Gt(ca, cb)
      })
    }
    ">=" => {
      if args.length() < 2 {
        raise TypeError(">= expects at least 2 arguments")
      }
      chain_binary(args, fn(a, b) {
        let (ca, cb) = coerce_numeric_pair(a, b)
        @ast.Expr::Ge(ca, cb)
      })
    }
    // Bit-vector ops
    "bvnot" => @ast.Expr::BvNot(args[0])
    "bvneg" => @ast.Expr::BvNeg(args[0])
    "bvand" => fold_left(args, fn(a, b) { @ast.Expr::BvAnd(a, b) })
    "bvor" => fold_left(args, fn(a, b) { @ast.Expr::BvOr(a, b) })
    "bvxor" => fold_left(args, fn(a, b) { @ast.Expr::BvXor(a, b) })
    "bvnand" => @ast.Expr::BvNot(@ast.Expr::BvAnd(args[0], args[1]))
    "bvnor" => @ast.Expr::BvNot(@ast.Expr::BvOr(args[0], args[1]))
    "bvxnor" => @ast.Expr::BvNot(@ast.Expr::BvXor(args[0], args[1]))
    "bvcomp" =>
      @ast.Expr::Ite(
        @ast.Expr::Eq(args[0], args[1]),
        @ast.Expr::bv_int(1, 1),
        @ast.Expr::bv_int(0, 1),
      )
    "bvadd" => fold_left(args, fn(a, b) { @ast.Expr::BvAdd(a, b) })
    "bvsub" => fold_left(args, fn(a, b) { @ast.Expr::BvSub(a, b) })
    "bvmul" => fold_left(args, fn(a, b) { @ast.Expr::BvMul(a, b) })
    "bvudiv" => @ast.Expr::BvUDiv(args[0], args[1])
    "bvurem" => @ast.Expr::BvURem(args[0], args[1])
    "bvsdiv" => @ast.Expr::BvSDiv(args[0], args[1])
    "bvsrem" => @ast.Expr::BvSRem(args[0], args[1])
    "bvshl" => @ast.Expr::BvShl(args[0], args[1])
    "bvlshr" => @ast.Expr::BvLShr(args[0], args[1])
    "bvashr" => @ast.Expr::BvAShr(args[0], args[1])
    "concat" => fold_left(args, fn(a, b) { @ast.Expr::BvConcat(a, b) })
    "bvult" => @ast.Expr::BvULt(args[0], args[1])
    "bvule" => @ast.Expr::BvULe(args[0], args[1])
    "bvugt" => @ast.Expr::BvUGt(args[0], args[1])
    "bvuge" => @ast.Expr::BvUGe(args[0], args[1])
    "bvslt" => @ast.Expr::BvSLt(args[0], args[1])
    "bvsle" => @ast.Expr::BvSLe(args[0], args[1])
    "bvsgt" => @ast.Expr::BvSGt(args[0], args[1])
    "bvsge" => @ast.Expr::BvSGe(args[0], args[1])
    // Array ops
    "select" => {
      if args.length() != 2 {
        raise TypeError("select expects 2 arguments")
      }
      @ast.Expr::Select(args[0], args[1])
    }
    "store" => {
      if args.length() != 3 {
        raise TypeError("store expects 3 arguments")
      }
      @ast.Expr::Store(args[0], args[1], args[2])
    }
    _ =>
      // User-defined macro (`define-fun`) or uninterpreted function (`declare-fun`)
      match self.defined_funs.get(op) {
        Some(df) => {
          if df.params.length() != args.length() {
            raise TypeError("wrong arity for defined function '" + op + "'")
          }
          let sub : Map[String, @ast.Expr] = Map([])
          for i in 0..<df.params.length() {
            let (pname, _) = df.params[i]
            sub.set(pname, args[i])
          }
          df.body.substitute(sub)
        }
        None =>
          match self.funcs.get(op) {
            Some(fd) => {
              if fd.params.length() != args.length() {
                raise TypeError("wrong arity for function '" + op + "'")
              }
              if args.length() == 0 {
                @ast.Expr::Var(op, fd.ret)
              } else {
                @ast.Expr::App(op, args, fd.ret)
              }
            }
            None =>
              raise ParseError(sp, "unknown operator or function '" + op + "'")
          }
      }
  }
}

///|
fn fold_left(
  args : Array[@ast.Expr],
  f : (@ast.Expr, @ast.Expr) -> @ast.Expr,
) -> @ast.Expr raise SmtLibError {
  if args.length() < 2 {
    raise TypeError("binary/n-ary bitvector operator expects >= 2 arguments")
  }
  let mut acc = args[0]
  for i in 1..<args.length() {
    acc = f(acc, args[i])
  }
  acc
}

///|
/// Elaborates a single top-level SMT-LIB 2.6 command S-expression.
pub fn Elaborator::elab_command(
  self : Elaborator,
  sexpr : SExpr,
) -> Command raise SmtLibError {
  let items = match sexpr {
    List(xs, _) if xs.length() > 0 => xs
    _ => raise ParseError(sexpr.span(), "command must be a non-empty list")
  }
  let cmd = expect_sym(items[0])
  match cmd {
    "set-logic" => {
      if items.length() != 2 {
        raise ParseError(sexpr.span(), "set-logic expects 1 argument")
      }
      SetLogic(expect_sym(items[1]))
    }
    "set-option" => {
      if items.length() != 3 {
        raise ParseError(sexpr.span(), "set-option expects keyword and value")
      }
      let key = match items[1] {
        Kw(k, _) => k
        _ => raise ParseError(items[1].span(), "expected option keyword")
      }
      SetOption(key, sexpr_to_option_value(items[2]))
    }
    "set-info" => {
      if items.length() != 3 {
        raise ParseError(sexpr.span(), "set-info expects keyword and value")
      }
      let key = match items[1] {
        Kw(k, _) => k
        _ => raise ParseError(items[1].span(), "expected info keyword")
      }
      SetInfo(key, sexpr_to_option_value(items[2]))
    }
    "declare-sort" => {
      let name = expect_sym(items[1])
      let arity = if items.length() >= 3 { expect_int(items[2]) } else { 0 }
      self.sorts.set(name, arity)
      DeclareSort(name, arity)
    }
    "define-sort" => {
      if items.length() != 4 {
        raise ParseError(sexpr.span(), "define-sort expects name, params, body")
      }
      let name = expect_sym(items[1])
      let params : Array[String] = []
      match items[2] {
        List(ps, _) =>
          for p in ps {
            params.push(expect_sym(p))
          }
        _ => raise ParseError(items[2].span(), "expected sort parameter list")
      }
      self.sort_aliases.set(name, (params, items[3]))
      let resolved = if params.length() == 0 {
        self.elab_sort(items[3])
      } else {
        @ast.Sort::Uninterpreted(name)
      }
      DefineSort(name, params, resolved)
    }
    "declare-const" => {
      if items.length() != 3 {
        raise ParseError(sexpr.span(), "declare-const expects name and sort")
      }
      let name = expect_sym(items[1])
      let sort = self.elab_sort(items[2])
      self.funcs.set(name, @ast.FuncDecl::new(name, [], sort))
      DeclareConst(name, sort)
    }
    "declare-fun" => {
      if items.length() != 4 {
        raise ParseError(
          sexpr.span(),
          "declare-fun expects name, param sorts, and return sort",
        )
      }
      let name = expect_sym(items[1])
      let param_sorts : Array[@ast.Sort] = []
      match items[2] {
        List(ps, _) =>
          for p in ps {
            param_sorts.push(self.elab_sort(p))
          }
        _ => raise ParseError(items[2].span(), "expected param sort list")
      }
      let ret = self.elab_sort(items[3])
      self.funcs.set(name, @ast.FuncDecl::new(name, param_sorts, ret))
      DeclareFun(name, param_sorts, ret)
    }
    "define-fun" => {
      if items.length() != 5 {
        raise ParseError(
          sexpr.span(),
          "define-fun expects name, params, sort, and body",
        )
      }
      let name = expect_sym(items[1])
      let params : Array[(String, @ast.Sort)] = []
      let locals : Map[String, @ast.Expr] = Map([])
      match items[2] {
        List(ps, _) =>
          for p in ps {
            match p {
              List(pair, _) if pair.length() == 2 => {
                let pname = expect_sym(pair[0])
                let psort = self.elab_sort(pair[1])
                params.push((pname, psort))
                locals.set(pname, @ast.Expr::Var(pname, psort))
              }
              _ => raise ParseError(p.span(), "invalid define-fun parameter")
            }
          }
        _ => raise ParseError(items[2].span(), "expected parameter list")
      }
      let ret = self.elab_sort(items[3])
      let body = self.elab_term(items[4], locals)
      self.defined_funs.set(name, { params, body, })
      DefineFun(name, params, ret, body)
    }
    "assert" => {
      if items.length() != 2 {
        raise ParseError(sexpr.span(), "assert expects 1 formula")
      }
      let (expr, named) = self.elab_term_annotated(items[1], Map([]))
      Assert(expr, named)
    }
    "push" => {
      let n = if items.length() >= 2 { expect_int(items[1]) } else { 1 }
      for _ in 0..<n {
        self.push_scope()
      }
      Push(n)
    }
    "pop" => {
      let n = if items.length() >= 2 { expect_int(items[1]) } else { 1 }
      for _ in 0..<n {
        self.pop_scope()
      }
      Pop(n)
    }
    "check-sat" => CheckSat
    "check-sat-assuming" => {
      if items.length() != 2 {
        raise ParseError(sexpr.span(), "check-sat-assuming expects a list")
      }
      let assms : Array[@ast.Expr] = []
      match items[1] {
        List(xs, _) =>
          for x in xs {
            assms.push(self.elab_term(x, Map([])))
          }
        _ => raise ParseError(items[1].span(), "expected assumption list")
      }
      CheckSatAssuming(assms)
    }
    "get-model" => GetModel
    "get-value" => {
      if items.length() != 2 {
        raise ParseError(sexpr.span(), "get-value expects a term list")
      }
      let terms : Array[@ast.Expr] = []
      match items[1] {
        List(xs, _) =>
          for x in xs {
            terms.push(self.elab_term(x, Map([])))
          }
        _ => raise ParseError(items[1].span(), "expected term list")
      }
      GetValue(terms)
    }
    "get-unsat-core" => GetUnsatCore
    "get-assertions" => GetAssertions
    "maximize" => {
      if items.length() != 2 {
        raise ParseError(
          sexpr.span(),
          "maximize expects 1 objective expression",
        )
      }
      Maximize(self.elab_term(items[1], Map([])))
    }
    "minimize" => {
      if items.length() != 2 {
        raise ParseError(
          sexpr.span(),
          "minimize expects 1 objective expression",
        )
      }
      Minimize(self.elab_term(items[1], Map([])))
    }
    "echo" => {
      if items.length() != 2 {
        raise ParseError(sexpr.span(), "echo expects 1 string")
      }
      match items[1] {
        Str(s, _) => Echo(s)
        _ => raise ParseError(items[1].span(), "echo expects a string literal")
      }
    }
    "reset" => {
      self.reset()
      Reset
    }
    "reset-assertions" => ResetAssertions
    "exit" => Exit
    _ => raise ParseError(sexpr.span(), "unsupported command: " + cmd)
  }
}

///|
/// Parses and elaborates a full SMT-LIB 2.6 script into typed commands.
pub fn parse_script(input : String) -> Array[Command] raise SmtLibError {
  let sexprs = parse_sexprs(input)
  let elab = Elaborator::new()
  let cmds : Array[Command] = []
  for s in sexprs {
    cmds.push(elab.elab_command(s))
  }
  cmds
}
