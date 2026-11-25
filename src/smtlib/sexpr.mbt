///|
/// Positioned S-Expression tree produced by the SMT-LIB 2.6 parser.
#derive(Eq, Debug)
pub(all) enum SExpr {
  Sym(String, Span)
  Kw(String, Span)
  Num(String, Span)
  Dec(String, Span)
  Hex(String, Span)
  Bin(String, Span)
  Str(String, Span)
  List(Array[SExpr], Span)
}

///|
pub fn SExpr::span(self : SExpr) -> Span {
  match self {
    Sym(_, s)
    | Kw(_, s)
    | Num(_, s)
    | Dec(_, s)
    | Hex(_, s)
    | Bin(_, s)
    | Str(_, s)
    | List(_, s) => s
  }
}

///|
priv struct Parser {
  tokens : Array[Token]
  mut pos : Int32
}

///|
fn Parser::parse_one(self : Parser) -> SExpr raise SmtLibError {
  if self.pos >= self.tokens.length() {
    raise ParseError(Span::new(0, 0), "unexpected end of input")
  }
  let tok = self.tokens[self.pos]
  self.pos += 1
  match tok.kind {
    LParen => {
      let items : Array[SExpr] = []
      while true {
        if self.pos >= self.tokens.length() {
          raise ParseError(tok.span, "unclosed '('")
        }
        if self.tokens[self.pos].kind == RParen {
          self.pos += 1
          break
        }
        items.push(self.parse_one())
      }
      List(items, tok.span)
    }
    RParen => raise ParseError(tok.span, "unexpected ')'")
    Symbol(s) => Sym(s, tok.span)
    Keyword(k) => Kw(k, tok.span)
    Numeral(n) => Num(n, tok.span)
    Decimal(d) => Dec(d, tok.span)
    Hex(h) => Hex(h, tok.span)
    Binary(b) => Bin(b, tok.span)
    Str(s) => Str(s, tok.span)
  }
}

///|
/// Parses a complete SMT-LIB 2.6 script into a sequence of top-level S-expressions.
pub fn parse_sexprs(input : String) -> Array[SExpr] raise SmtLibError {
  let tokens = tokenize(input)
  let parser : Parser = { tokens, pos: 0, }
  let out : Array[SExpr] = []
  while parser.pos < parser.tokens.length() {
    out.push(parser.parse_one())
  }
  out
}
