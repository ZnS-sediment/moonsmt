///|
/// Source location for SMT-LIB 2.6 lexer and parser diagnostics.
#derive(Eq, Debug)
pub struct Span {
  line : Int32
  col : Int32
}

///|
pub fn Span::new(line : Int32, col : Int32) -> Span {
  { line, col, }
}

///|
/// SMT-LIB 2.6 lexical token kinds.
#derive(Eq, Debug)
pub(all) enum TokenKind {
  LParen
  RParen
  Symbol(String)
  Keyword(String)
  Numeral(String)
  Decimal(String)
  Hex(String)
  Binary(String)
  Str(String)
}

///|
#derive(Eq, Debug)
pub struct Token {
  kind : TokenKind
  span : Span
}

///|
/// Error raised during SMT-LIB 2.6 lexing, parsing, or elaboration.
#derive(Eq, Debug)
pub suberror SmtLibError {
  LexError(Span, String)
  ParseError(Span, String)
  TypeError(String)
}

///|
pub impl Show for SmtLibError with fn output(
  self : SmtLibError,
  logger : &Logger,
) -> Unit {
  match self {
    LexError(sp, msg) =>
      logger.write_string(
        "LexError at " +
        sp.line.to_string() +
        ":" +
        sp.col.to_string() +
        ": " +
        msg,
      )
    ParseError(sp, msg) =>
      logger.write_string(
        "ParseError at " +
        sp.line.to_string() +
        ":" +
        sp.col.to_string() +
        ": " +
        msg,
      )
    TypeError(msg) => logger.write_string("TypeError: " + msg)
  }
}

///|
pub fn SmtLibError::to_string(self : SmtLibError) -> String {
  Show::to_string(self)
}

///|
fn is_whitespace(c : Char) -> Bool {
  c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

///|
fn is_digit(c : Char) -> Bool {
  let code = c.to_int()
  code >= 48 && code <= 57
}

///|
fn is_hex_digit(c : Char) -> Bool {
  let code = c.to_int()
  (code >= 48 && code <= 57) ||
  (code >= 65 && code <= 70) ||
  (code >= 97 && code <= 102)
}

///|
fn is_symbol_char(c : Char) -> Bool {
  let code = c.to_int()
  if (code >= 65 && code <= 90) ||
    (code >= 97 && code <= 122) ||
    (code >= 48 && code <= 57) {
    return true
  }
  match c {
    '~'
    | '!'
    | '@'
    | '$'
    | '%'
    | '^'
    | '&'
    | '*'
    | '_'
    | '-'
    | '+'
    | '='
    | '<'
    | '>'
    | '.'
    | '?'
    | '/' => true
    _ => false
  }
}

///|
/// Tokenizes an SMT-LIB 2.6 input string into a stream of positioned tokens.
pub fn tokenize(input : String) -> Array[Token] raise SmtLibError {
  let chars = input.to_array()
  let n = chars.length()
  let tokens : Array[Token] = []
  let mut i = 0
  let mut line = 1
  let mut col = 1
  while i < n {
    let c = chars[i]
    // Whitespace
    if is_whitespace(c) {
      if c == '\n' {
        line += 1
        col = 1
      } else {
        col += 1
      }
      i += 1
      continue
    }
    // Line comment ;...
    if c == ';' {
      while i < n && chars[i] != '\n' {
        i += 1
        col += 1
      }
      continue
    }
    let start_span = Span::new(line, col)
    // Parentheses
    if c == '(' {
      tokens.push({ kind: LParen, span: start_span, })
      i += 1
      col += 1
      continue
    }
    if c == ')' {
      tokens.push({ kind: RParen, span: start_span, })
      i += 1
      col += 1
      continue
    }
    // String literal "..." (SMT-LIB 2.6 escapes quote via "")
    if c == '"' {
      i += 1
      col += 1
      let sb = StringBuilder()
      let mut closed = false
      while i < n {
        let ch = chars[i]
        if ch == '"' {
          if i + 1 < n && chars[i + 1] == '"' {
            sb.write_char('"')
            i += 2
            col += 2
          } else {
            i += 1
            col += 1
            closed = true
            break
          }
        } else {
          sb.write_char(ch)
          if ch == '\n' {
            line += 1
            col = 1
          } else {
            col += 1
          }
          i += 1
        }
      }
      if !closed {
        raise LexError(start_span, "unterminated string literal")
      }
      tokens.push({ kind: Str(sb.to_string()), span: start_span, })
      continue
    }
    // Quoted symbol |...|
    if c == '|' {
      i += 1
      col += 1
      let sb = StringBuilder()
      let mut closed = false
      while i < n {
        let ch = chars[i]
        if ch == '|' {
          i += 1
          col += 1
          closed = true
          break
        }
        sb.write_char(ch)
        if ch == '\n' {
          line += 1
          col = 1
        } else {
          col += 1
        }
        i += 1
      }
      if !closed {
        raise LexError(start_span, "unterminated quoted symbol")
      }
      tokens.push({ kind: Symbol(sb.to_string()), span: start_span, })
      continue
    }
    // Bit-vector hex/binary literals: #x... / #b...
    if c == '#' {
      if i + 1 >= n {
        raise LexError(start_span, "unexpected '#' at end of input")
      }
      let next = chars[i + 1]
      if next == 'x' || next == 'X' {
        i += 2
        col += 2
        let sb = StringBuilder()
        while i < n && is_hex_digit(chars[i]) {
          sb.write_char(chars[i])
          i += 1
          col += 1
        }
        let hex = sb.to_string()
        if hex.length() == 0 {
          raise LexError(start_span, "empty hex bit-vector literal")
        }
        tokens.push({ kind: Hex(hex), span: start_span, })
        continue
      } else if next == 'b' || next == 'B' {
        i += 2
        col += 2
        let sb = StringBuilder()
        while i < n && (chars[i] == '0' || chars[i] == '1') {
          sb.write_char(chars[i])
          i += 1
          col += 1
        }
        let bin = sb.to_string()
        if bin.length() == 0 {
          raise LexError(start_span, "empty binary bit-vector literal")
        }
        tokens.push({ kind: Binary(bin), span: start_span, })
        continue
      } else {
        raise LexError(start_span, "invalid '#' literal prefix")
      }
    }
    // Keyword :foo
    if c == ':' {
      i += 1
      col += 1
      let sb = StringBuilder()
      while i < n && is_symbol_char(chars[i]) {
        sb.write_char(chars[i])
        i += 1
        col += 1
      }
      let kw = sb.to_string()
      if kw.length() == 0 {
        raise LexError(start_span, "empty keyword after ':'")
      }
      tokens.push({ kind: Keyword(kw), span: start_span, })
      continue
    }
    // Numeral or Decimal
    if is_digit(c) {
      let sb = StringBuilder()
      while i < n && is_digit(chars[i]) {
        sb.write_char(chars[i])
        i += 1
        col += 1
      }
      if i < n && chars[i] == '.' && i + 1 < n && is_digit(chars[i + 1]) {
        sb.write_char('.')
        i += 1
        col += 1
        while i < n && is_digit(chars[i]) {
          sb.write_char(chars[i])
          i += 1
          col += 1
        }
        tokens.push({ kind: Decimal(sb.to_string()), span: start_span, })
      } else {
        tokens.push({ kind: Numeral(sb.to_string()), span: start_span, })
      }
      continue
    }
    // Simple symbol
    if is_symbol_char(c) {
      let sb = StringBuilder()
      while i < n && is_symbol_char(chars[i]) {
        sb.write_char(chars[i])
        i += 1
        col += 1
      }
      tokens.push({ kind: Symbol(sb.to_string()), span: start_span, })
      continue
    }
    raise LexError(start_span, "unexpected character '" + c.to_string() + "'")
  }
  tokens
}
