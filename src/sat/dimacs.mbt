///|
/// Standard DIMACS CNF parser and serializer for SAT Competition `.cnf` benchmarks.
///
/// Format:
/// - Comment lines begin with `c`
/// - Header line `p cnf <num_vars> <num_clauses>`
/// - Clauses are whitespace-separated signed integers terminated by `0`
///   (`+k` maps to `Lit::pos(k - 1)`, `-k` maps to `Lit::neg(k - 1)`).

///|
#derive(Eq, Debug)
pub(all) struct DimacsCnf {
  num_vars : Int32
  clauses : Array[Array[Lit]]
}

///|
#derive(Eq, Debug)
pub suberror DimacsError {
  DimacsError(String)
}

///|
fn parse_signed_int(s : String) -> Int32? {
  let cs = s.to_array()
  if cs.length() == 0 {
    return None
  }
  let mut idx = 0
  let mut neg = false
  if cs[0] == '-' {
    neg = true
    idx = 1
  } else if cs[0] == '+' {
    idx = 1
  }
  if idx >= cs.length() {
    return None
  }
  let mut acc = 0
  while idx < cs.length() {
    let d = cs[idx].to_int() - 48
    if d < 0 || d > 9 {
      return None
    }
    acc = acc * 10 + d
    idx += 1
  }
  Some(if neg { -acc } else { acc })
}

///|
fn split_ws(line : String) -> Array[String] {
  let out : Array[String] = []
  let sb = StringBuilder()
  let mut has = false
  for ch in line {
    if ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n' {
      if has {
        out.push(sb.to_string())
        sb.reset()
        has = false
      }
    } else {
      sb.write_char(ch)
      has = true
    }
  }
  if has {
    out.push(sb.to_string())
  }
  out
}

///|
/// Parses a DIMACS CNF formatted string into `DimacsCnf`.
pub fn parse_dimacs(src : String) -> DimacsCnf raise DimacsError {
  let mut num_vars = 0
  let clauses : Array[Array[Lit]] = []
  let mut cur : Array[Lit] = []
  for raw_line in src.split("\n") {
    let line = raw_line.to_owned()
    let toks = split_ws(line)
    if toks.length() == 0 {
      continue
    }
    if toks[0] == "c" || (toks[0].has_prefix("c") && toks[0] == "c") {
      continue
    }
    if toks[0] == "%" {
      break
    }
    if toks[0] == "p" {
      if toks.length() < 4 || toks[1] != "cnf" {
        raise DimacsError("malformed DIMACS header: " + line)
      }
      match parse_signed_int(toks[2]) {
        Some(nv) if nv >= 0 => num_vars = nv
        _ => raise DimacsError("invalid variable count in DIMACS header")
      }
      continue
    }
    for tok in toks {
      match parse_signed_int(tok) {
        Some(0) => {
          clauses.push(cur)
          cur = []
        }
        Some(v) => {
          let abs_v = if v < 0 { -v } else { v }
          if abs_v > num_vars {
            num_vars = abs_v
          }
          let lit = if v < 0 {
            Lit::neg(abs_v - 1)
          } else {
            Lit::pos(abs_v - 1)
          }
          cur.push(lit)
        }
        None => raise DimacsError("invalid integer token '" + tok + "'")
      }
    }
  }
  if cur.length() > 0 {
    clauses.push(cur)
  }
  { num_vars, clauses, }
}

///|
/// Serializes a `DimacsCnf` instance into canonical DIMACS CNF text.
pub fn DimacsCnf::to_dimacs(self : DimacsCnf) -> String {
  let sb = StringBuilder()
  sb.write_string("p cnf ")
  sb.write_string(self.num_vars.to_string())
  sb.write_char(' ')
  sb.write_string(self.clauses.length().to_string())
  sb.write_char('\n')
  for cl in self.clauses {
    for lit in cl {
      let id = lit.var_id() + 1
      if lit.is_neg() {
        sb.write_char('-')
      }
      sb.write_string(id.to_string())
      sb.write_char(' ')
    }
    sb.write_string("0\n")
  }
  sb.to_string()
}

///|
/// Loads and solves a DIMACS CNF instance directly, returning `(result, assignment)`.
pub fn solve_dimacs(src : String) -> (SatResult, Array[Bool]) raise DimacsError {
  let cnf = parse_dimacs(src)
  let s = SatSolver::new()
  for _ in 0..<cnf.num_vars {
    let _ = s.new_var()
  }
  for cl in cnf.clauses {
    if !s.add_clause(cl) {
      return (SatResult::Unsat, [])
    }
  }
  match s.solve() {
    SatResult::Unsat => (SatResult::Unsat, [])
    SatResult::Sat => {
      let model : Array[Bool] = []
      for i in 0..<cnf.num_vars {
        model.push(s.model_value(i))
      }
      (SatResult::Sat, model)
    }
  }
}
