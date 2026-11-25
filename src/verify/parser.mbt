///|
/// Bounded Imperative Contract Language AST & Parser for `src/verify`.
///
/// Supports MoonBit/Rust-inspired syntax with `requires`, `ensures`, `assert`,
/// `let [mut]`, `if/else`, bounded `while`, `return`, and both exact
/// mathematical `int` and fixed-width two's-complement `i32`/`u32`/`i8`/`u8`
/// bit-vector semantics!

///|
#derive(Eq, Debug)
pub(all) enum ProgType {
  TInt
  TI32
  TU32
  TI8
  TU8
  TBool
}

///|
pub fn ProgType::to_sort(self : ProgType) -> @ast.Sort {
  match self {
    TInt => @ast.Sort::Int
    TI32 | TU32 => @ast.Sort::BitVec(32)
    TI8 | TU8 => @ast.Sort::BitVec(8)
    TBool => @ast.Sort::Bool
  }
}

///|
pub fn ProgType::is_signed_bv(self : ProgType) -> Bool {
  match self {
    TI32 | TI8 => true
    _ => false
  }
}

///|
pub fn ProgType::bv_width(self : ProgType) -> Int32? {
  match self {
    TI32 | TU32 => Some(32)
    TI8 | TU8 => Some(8)
    _ => None
  }
}

///|
#derive(Eq, Debug)
pub(all) enum BinOp {
  Add
  Sub
  Mul
  Div
  Mod
  BitAnd
  BitOr
  BitXor
  Shl
  Shr
  Eq
  Ne
  Lt
  Le
  Gt
  Ge
  And
  Or
}

///|
#derive(Eq, Debug)
pub(all) enum UnOp {
  Neg
  Not
}

///|
#derive(Eq, Debug)
pub(all) enum PExpr {
  IntLit(BigInt)
  BoolLit(Bool)
  Ident(String)
  Unary(UnOp, PExpr)
  Binary(BinOp, PExpr, PExpr)
}

///|
#derive(Eq, Debug)
pub(all) enum Stmt {
  Let(String, ProgType, PExpr)
  Assign(String, PExpr)
  Assert(PExpr)
  If(PExpr, Array[Stmt], Array[Stmt])
  While(PExpr, Array[Stmt])
  Return(PExpr)
}

///|
#derive(Eq, Debug)
pub(all) struct FunctionDef {
  name : String
  params : Array[(String, ProgType)]
  ret_type : ProgType
  requires : Array[PExpr]
  ensures : Array[PExpr]
  body : Array[Stmt]
}

///|
#derive(Eq, Debug)
pub suberror VerifyParseError {
  VerifyParseError(String)
}

///|
pub impl Show for VerifyParseError with fn output(
  self : VerifyParseError,
  logger : &Logger,
) -> Unit {
  match self {
    VerifyParseError(msg) => logger.write_string("ParseError: " + msg)
  }
}

///|
pub fn VerifyParseError::to_string(self : VerifyParseError) -> String {
  Show::to_string(self)
}

///|
#derive(Eq)
priv enum PTok {
  Ident(String)
  Num(BigInt)
  LParen
  RParen
  LBrace
  RBrace
  Comma
  Colon
  Semi
  Arrow // ->
  Assign // =
  EqEq
  BangEq
  Lt
  Le
  Gt
  Ge
  AndAnd
  OrOr
  Bang
  Plus
  Minus
  Star
  Slash
  Percent
  Amp
  Pipe
  Caret
  Shl
  Shr
  Eof
}

///|
fn is_ident_start(c : Char) -> Bool {
  let code = c.to_int()
  (code >= 65 && code <= 90) || (code >= 97 && code <= 122) || c == '_'
}

///|
fn is_ident_cont(c : Char) -> Bool {
  let code = c.to_int()
  is_ident_start(c) || (code >= 48 && code <= 57)
}

///|
fn lex_prog(src : String) -> Array[PTok] raise VerifyParseError {
  let chars = src.to_array()
  let n = chars.length()
  let toks : Array[PTok] = []
  let mut i = 0
  while i < n {
    let c = chars[i]
    if c == ' ' || c == '\t' || c == '\r' || c == '\n' {
      i += 1
      continue
    }
    if c == '/' && i + 1 < n && chars[i + 1] == '/' {
      while i < n && chars[i] != '\n' {
        i += 1
      }
      continue
    }
    if c == '-' && i + 1 < n && chars[i + 1] == '>' {
      toks.push(Arrow)
      i += 2
      continue
    }
    if c == '=' && i + 1 < n && chars[i + 1] == '=' {
      toks.push(EqEq)
      i += 2
      continue
    }
    if c == '!' && i + 1 < n && chars[i + 1] == '=' {
      toks.push(BangEq)
      i += 2
      continue
    }
    if c == '<' && i + 1 < n && chars[i + 1] == '=' {
      toks.push(Le)
      i += 2
      continue
    }
    if c == '>' && i + 1 < n && chars[i + 1] == '=' {
      toks.push(Ge)
      i += 2
      continue
    }
    if c == '<' && i + 1 < n && chars[i + 1] == '<' {
      toks.push(Shl)
      i += 2
      continue
    }
    if c == '>' && i + 1 < n && chars[i + 1] == '>' {
      toks.push(Shr)
      i += 2
      continue
    }
    if c == '&' && i + 1 < n && chars[i + 1] == '&' {
      toks.push(AndAnd)
      i += 2
      continue
    }
    if c == '|' && i + 1 < n && chars[i + 1] == '|' {
      toks.push(OrOr)
      i += 2
      continue
    }
    match c {
      '(' => {
        toks.push(LParen)
        i += 1
      }
      ')' => {
        toks.push(RParen)
        i += 1
      }
      '{' => {
        toks.push(LBrace)
        i += 1
      }
      '}' => {
        toks.push(RBrace)
        i += 1
      }
      ',' => {
        toks.push(Comma)
        i += 1
      }
      ':' => {
        toks.push(Colon)
        i += 1
      }
      ';' => {
        toks.push(Semi)
        i += 1
      }
      '=' => {
        toks.push(Assign)
        i += 1
      }
      '<' => {
        toks.push(Lt)
        i += 1
      }
      '>' => {
        toks.push(Gt)
        i += 1
      }
      '!' => {
        toks.push(Bang)
        i += 1
      }
      '+' => {
        toks.push(Plus)
        i += 1
      }
      '-' => {
        toks.push(Minus)
        i += 1
      }
      '*' => {
        toks.push(Star)
        i += 1
      }
      '/' => {
        toks.push(Slash)
        i += 1
      }
      '%' => {
        toks.push(Percent)
        i += 1
      }
      '&' => {
        toks.push(Amp)
        i += 1
      }
      '|' => {
        toks.push(Pipe)
        i += 1
      }
      '^' => {
        toks.push(Caret)
        i += 1
      }
      _ if c.to_int() >= 48 && c.to_int() <= 57 => {
        let mut acc = 0N
        while i < n && chars[i].to_int() >= 48 && chars[i].to_int() <= 57 {
          acc = acc * 10N + BigInt::from_int(chars[i].to_int() - 48)
          i += 1
        }
        toks.push(Num(acc))
      }
      _ if is_ident_start(c) => {
        let sb = StringBuilder()
        while i < n && is_ident_cont(chars[i]) {
          sb.write_char(chars[i])
          i += 1
        }
        toks.push(Ident(sb.to_string()))
      }
      _ =>
        raise VerifyParseError("unexpected character '" + c.to_string() + "'")
    }
  }
  toks.push(Eof)
  toks
}

///|
priv struct ProgParser {
  toks : Array[PTok]
  mut pos : Int32
}

///|
fn ProgParser::peek(self : ProgParser) -> PTok {
  self.toks[self.pos]
}

///|
fn ProgParser::advance(self : ProgParser) -> PTok {
  let t = self.toks[self.pos]
  if self.pos + 1 < self.toks.length() {
    self.pos += 1
  }
  t
}

///|
fn ProgParser::expect(
  self : ProgParser,
  expected : PTok,
  msg : String,
) -> Unit raise VerifyParseError {
  if self.peek() == expected {
    let _ = self.advance()
  } else {
    raise VerifyParseError("expected " + msg)
  }
}

///|
fn ProgParser::expect_ident(self : ProgParser) -> String raise VerifyParseError {
  match self.advance() {
    Ident(s) => s
    _ => raise VerifyParseError("expected identifier")
  }
}

///|
fn ProgParser::parse_type(self : ProgParser) -> ProgType raise VerifyParseError {
  match self.expect_ident() {
    "int" | "Int" => ProgType::TInt
    "i32" | "Int32" => ProgType::TI32
    "u32" | "UInt32" => ProgType::TU32
    "i8" => ProgType::TI8
    "u8" => ProgType::TU8
    "bool" | "Bool" => ProgType::TBool
    other => raise VerifyParseError("unknown type '" + other + "'")
  }
}

///|
fn ProgParser::parse_expr(self : ProgParser) -> PExpr raise VerifyParseError {
  self.parse_or()
}

///|
fn ProgParser::parse_or(self : ProgParser) -> PExpr raise VerifyParseError {
  let mut lhs = self.parse_and()
  while self.peek() == OrOr {
    let _ = self.advance()
    lhs = Binary(Or, lhs, self.parse_and())
  }
  lhs
}

///|
fn ProgParser::parse_and(self : ProgParser) -> PExpr raise VerifyParseError {
  let mut lhs = self.parse_eq()
  while self.peek() == AndAnd {
    let _ = self.advance()
    lhs = Binary(And, lhs, self.parse_eq())
  }
  lhs
}

///|
fn ProgParser::parse_eq(self : ProgParser) -> PExpr raise VerifyParseError {
  let mut lhs = self.parse_cmp()
  while true {
    match self.peek() {
      EqEq => {
        let _ = self.advance()
        lhs = Binary(Eq, lhs, self.parse_cmp())
      }
      BangEq => {
        let _ = self.advance()
        lhs = Binary(Ne, lhs, self.parse_cmp())
      }
      _ => break
    }
  }
  lhs
}

///|
fn ProgParser::parse_cmp(self : ProgParser) -> PExpr raise VerifyParseError {
  let mut lhs = self.parse_bitor()
  while true {
    match self.peek() {
      Lt => {
        let _ = self.advance()
        lhs = Binary(Lt, lhs, self.parse_bitor())
      }
      Le => {
        let _ = self.advance()
        lhs = Binary(Le, lhs, self.parse_bitor())
      }
      Gt => {
        let _ = self.advance()
        lhs = Binary(Gt, lhs, self.parse_bitor())
      }
      Ge => {
        let _ = self.advance()
        lhs = Binary(Ge, lhs, self.parse_bitor())
      }
      _ => break
    }
  }
  lhs
}

///|
fn ProgParser::parse_bitor(self : ProgParser) -> PExpr raise VerifyParseError {
  let mut lhs = self.parse_bitxor()
  while self.peek() == Pipe {
    let _ = self.advance()
    lhs = Binary(BitOr, lhs, self.parse_bitxor())
  }
  lhs
}

///|
fn ProgParser::parse_bitxor(self : ProgParser) -> PExpr raise VerifyParseError {
  let mut lhs = self.parse_bitand()
  while self.peek() == Caret {
    let _ = self.advance()
    lhs = Binary(BitXor, lhs, self.parse_bitand())
  }
  lhs
}

///|
fn ProgParser::parse_bitand(self : ProgParser) -> PExpr raise VerifyParseError {
  let mut lhs = self.parse_shift()
  while self.peek() == Amp {
    let _ = self.advance()
    lhs = Binary(BitAnd, lhs, self.parse_shift())
  }
  lhs
}

///|
fn ProgParser::parse_shift(self : ProgParser) -> PExpr raise VerifyParseError {
  let mut lhs = self.parse_add()
  while true {
    match self.peek() {
      Shl => {
        let _ = self.advance()
        lhs = Binary(Shl, lhs, self.parse_add())
      }
      Shr => {
        let _ = self.advance()
        lhs = Binary(Shr, lhs, self.parse_add())
      }
      _ => break
    }
  }
  lhs
}

///|
fn ProgParser::parse_add(self : ProgParser) -> PExpr raise VerifyParseError {
  let mut lhs = self.parse_mul()
  while true {
    match self.peek() {
      Plus => {
        let _ = self.advance()
        lhs = Binary(Add, lhs, self.parse_mul())
      }
      Minus => {
        let _ = self.advance()
        lhs = Binary(Sub, lhs, self.parse_mul())
      }
      _ => break
    }
  }
  lhs
}

///|
fn ProgParser::parse_mul(self : ProgParser) -> PExpr raise VerifyParseError {
  let mut lhs = self.parse_unary()
  while true {
    match self.peek() {
      Star => {
        let _ = self.advance()
        lhs = Binary(Mul, lhs, self.parse_unary())
      }
      Slash => {
        let _ = self.advance()
        lhs = Binary(Div, lhs, self.parse_unary())
      }
      Percent => {
        let _ = self.advance()
        lhs = Binary(Mod, lhs, self.parse_unary())
      }
      _ => break
    }
  }
  lhs
}

///|
fn ProgParser::parse_unary(self : ProgParser) -> PExpr raise VerifyParseError {
  match self.peek() {
    Minus => {
      let _ = self.advance()
      Unary(Neg, self.parse_unary())
    }
    Bang => {
      let _ = self.advance()
      Unary(Not, self.parse_unary())
    }
    _ => self.parse_primary()
  }
}

///|
fn ProgParser::parse_primary(self : ProgParser) -> PExpr raise VerifyParseError {
  match self.advance() {
    Num(n) => IntLit(n)
    Ident("true") => BoolLit(true)
    Ident("false") => BoolLit(false)
    Ident(s) => Ident(s)
    LParen => {
      let inner = self.parse_expr()
      self.expect(RParen, "')'")
      inner
    }
    _ => raise VerifyParseError("unexpected token in expression")
  }
}

///|
fn ProgParser::parse_block(
  self : ProgParser,
) -> Array[Stmt] raise VerifyParseError {
  self.expect(LBrace, "'{'")
  let stmts : Array[Stmt] = []
  while self.peek() != RBrace && self.peek() != Eof {
    stmts.push(self.parse_stmt())
  }
  self.expect(RBrace, "'}'")
  stmts
}

///|
fn ProgParser::parse_stmt(self : ProgParser) -> Stmt raise VerifyParseError {
  match self.peek() {
    Ident("let") => {
      let _ = self.advance()
      if self.peek() == Ident("mut") {
        let _ = self.advance()
      }
      let name = self.expect_ident()
      self.expect(Colon, "':'")
      let ty = self.parse_type()
      self.expect(Assign, "'='")
      let init = self.parse_expr()
      if self.peek() == Semi {
        let _ = self.advance()
      }
      Stmt::Let(name, ty, init)
    }
    Ident("assert") => {
      let _ = self.advance()
      let cond = self.parse_expr()
      if self.peek() == Semi {
        let _ = self.advance()
      }
      Stmt::Assert(cond)
    }
    Ident("return") => {
      let _ = self.advance()
      let val = self.parse_expr()
      if self.peek() == Semi {
        let _ = self.advance()
      }
      Stmt::Return(val)
    }
    Ident("if") => {
      let _ = self.advance()
      let cond = self.parse_expr()
      let then_b = self.parse_block()
      let else_b = if self.peek() == Ident("else") {
        let _ = self.advance()
        if self.peek() == Ident("if") {
          [self.parse_stmt()]
        } else {
          self.parse_block()
        }
      } else {
        []
      }
      Stmt::If(cond, then_b, else_b)
    }
    Ident("while") => {
      let _ = self.advance()
      let cond = self.parse_expr()
      let body = self.parse_block()
      Stmt::While(cond, body)
    }
    Ident(name) => {
      let _ = self.advance()
      self.expect(Assign, "'='")
      let rhs = self.parse_expr()
      if self.peek() == Semi {
        let _ = self.advance()
      }
      Stmt::Assign(name, rhs)
    }
    _ => raise VerifyParseError("unexpected token at start of statement")
  }
}

///|
/// Parses a contract-annotated imperative function definition.
pub fn parse_function(src : String) -> FunctionDef raise VerifyParseError {
  let toks = lex_prog(src)
  let p : ProgParser = { toks, pos: 0, }
  let fn_kw = p.expect_ident()
  if fn_kw != "fn" {
    raise VerifyParseError("expected 'fn' keyword")
  }
  let name = p.expect_ident()
  p.expect(LParen, "'('")
  let params : Array[(String, ProgType)] = []
  while p.peek() != RParen && p.peek() != Eof {
    let pname = p.expect_ident()
    p.expect(Colon, "':'")
    let pty = p.parse_type()
    params.push((pname, pty))
    if p.peek() == Comma {
      let _ = p.advance()
    } else {
      break
    }
  }
  p.expect(RParen, "')'")
  p.expect(Arrow, "'->'")
  let ret_type = p.parse_type()
  let requires : Array[PExpr] = []
  let ensures : Array[PExpr] = []
  while true {
    match p.peek() {
      Ident("requires") => {
        let _ = p.advance()
        requires.push(p.parse_expr())
      }
      Ident("ensures") => {
        let _ = p.advance()
        ensures.push(p.parse_expr())
      }
      _ => break
    }
  }
  let body = p.parse_block()
  { name, params, ret_type, requires, ensures, body, }
}
