///|
/// Ergonomic, type-safe embedded MoonBit DSL for building SMT constraints,
/// running satisfiability queries, optimization (OMT), and model inspection.

///|
#derive(Eq, Debug)
pub struct BoolTerm {
  expr : @ast.Expr
}

///|
#derive(Eq, Debug)
pub struct IntTerm {
  expr : @ast.Expr
}

///|
#derive(Eq, Debug)
pub struct RealTerm {
  expr : @ast.Expr
}

///|
#derive(Eq, Debug)
pub struct BvTerm {
  expr : @ast.Expr
  width : Int32
}

///|
#derive(Eq, Debug)
pub struct ArrayTerm {
  expr : @ast.Expr
  idx_sort : @ast.Sort
  elem_sort : @ast.Sort
}

///|
// --- Constructors ---
pub fn bool_const(b : Bool) -> BoolTerm {
  { expr: @ast.Expr::BoolConst(b), }
}

///|
pub fn bool_var(name : String) -> BoolTerm {
  { expr: @ast.Expr::Var(name, @ast.Sort::Bool), }
}

///|
pub fn int_const(n : Int32) -> IntTerm {
  { expr: @ast.Expr::int_val(n), }
}

///|
pub fn bigint_const(n : BigInt) -> IntTerm {
  { expr: @ast.Expr::IntConst(n), }
}

///|
pub fn int_var(name : String) -> IntTerm {
  { expr: @ast.Expr::Var(name, @ast.Sort::Int), }
}

///|
pub fn real_const(num : Int32, den : Int32) -> RealTerm {
  { expr: @ast.Expr::RealConst(@arith.Rational::from_ints(num, den)), }
}

///|
pub fn real_var(name : String) -> RealTerm {
  { expr: @ast.Expr::Var(name, @ast.Sort::Real), }
}

///|
pub fn bv_const(v : BigInt, width : Int32) -> BvTerm {
  { expr: @ast.Expr::bv_val(v, width), width, }
}

///|
pub fn bv_int(v : Int32, width : Int32) -> BvTerm {
  { expr: @ast.Expr::bv_int(v, width), width, }
}

///|
pub fn bv_var(name : String, width : Int32) -> BvTerm {
  { expr: @ast.Expr::Var(name, @ast.Sort::BitVec(width)), width, }
}

///|
pub fn array_var(
  name : String,
  idx_sort : @ast.Sort,
  elem_sort : @ast.Sort,
) -> ArrayTerm {
  {
    expr: @ast.Expr::Var(name, @ast.Sort::Array(idx_sort, elem_sort)),
    idx_sort,
    elem_sort,
  }
}

///|
// --- Boolean Operations ---
pub fn BoolTerm::lnot(self : BoolTerm) -> BoolTerm {
  { expr: @ast.Expr::Not(self.expr), }
}

///|
pub fn BoolTerm::land(self : BoolTerm, other : BoolTerm) -> BoolTerm {
  { expr: @ast.Expr::And([self.expr, other.expr]), }
}

///|
pub fn BoolTerm::lor(self : BoolTerm, other : BoolTerm) -> BoolTerm {
  { expr: @ast.Expr::Or([self.expr, other.expr]), }
}

///|
pub fn BoolTerm::lxor(self : BoolTerm, other : BoolTerm) -> BoolTerm {
  { expr: @ast.Expr::Xor(self.expr, other.expr), }
}

///|
pub fn BoolTerm::implies(self : BoolTerm, other : BoolTerm) -> BoolTerm {
  { expr: @ast.Expr::Implies(self.expr, other.expr), }
}

///|
pub fn BoolTerm::iff(self : BoolTerm, other : BoolTerm) -> BoolTerm {
  { expr: @ast.Expr::Eq(self.expr, other.expr), }
}

///|
pub fn and_all(terms : Array[BoolTerm]) -> BoolTerm {
  { expr: @ast.Expr::And(terms.map(fn(t) { t.expr })), }
}

///|
pub fn or_all(terms : Array[BoolTerm]) -> BoolTerm {
  { expr: @ast.Expr::Or(terms.map(fn(t) { t.expr })), }
}

///|
// --- Integer Operations ---
pub fn IntTerm::neg(self : IntTerm) -> IntTerm {
  { expr: @ast.Expr::Neg(self.expr), }
}

///|
pub fn IntTerm::add(self : IntTerm, other : IntTerm) -> IntTerm {
  { expr: @ast.Expr::Add([self.expr, other.expr]), }
}

///|
pub fn IntTerm::sub(self : IntTerm, other : IntTerm) -> IntTerm {
  { expr: @ast.Expr::Sub(self.expr, other.expr), }
}

///|
pub fn IntTerm::mul(self : IntTerm, other : IntTerm) -> IntTerm {
  { expr: @ast.Expr::Mul(self.expr, other.expr), }
}

///|
pub fn IntTerm::scale(self : IntTerm, coeff : Int32) -> IntTerm {
  { expr: @ast.Expr::Mul(@ast.Expr::int_val(coeff), self.expr), }
}

///|
pub fn IntTerm::abs(self : IntTerm) -> IntTerm {
  { expr: @ast.Expr::Abs(self.expr), }
}

///|
pub fn IntTerm::eq(self : IntTerm, other : IntTerm) -> BoolTerm {
  { expr: @ast.Expr::Eq(self.expr, other.expr), }
}

///|
pub fn IntTerm::ne(self : IntTerm, other : IntTerm) -> BoolTerm {
  { expr: @ast.Expr::Not(@ast.Expr::Eq(self.expr, other.expr)), }
}

///|
pub fn IntTerm::lt(self : IntTerm, other : IntTerm) -> BoolTerm {
  { expr: @ast.Expr::Lt(self.expr, other.expr), }
}

///|
pub fn IntTerm::le(self : IntTerm, other : IntTerm) -> BoolTerm {
  { expr: @ast.Expr::Le(self.expr, other.expr), }
}

///|
pub fn IntTerm::gt(self : IntTerm, other : IntTerm) -> BoolTerm {
  { expr: @ast.Expr::Gt(self.expr, other.expr), }
}

///|
pub fn IntTerm::ge(self : IntTerm, other : IntTerm) -> BoolTerm {
  { expr: @ast.Expr::Ge(self.expr, other.expr), }
}

///|
pub fn int_distinct(terms : Array[IntTerm]) -> BoolTerm {
  { expr: @ast.Expr::Distinct(terms.map(fn(t) { t.expr })), }
}

///|
pub fn int_ite(cond : BoolTerm, t : IntTerm, e : IntTerm) -> IntTerm {
  { expr: @ast.Expr::Ite(cond.expr, t.expr, e.expr), }
}

///|
// --- Real Operations ---
pub fn RealTerm::add(self : RealTerm, other : RealTerm) -> RealTerm {
  { expr: @ast.Expr::Add([self.expr, other.expr]), }
}

///|
pub fn RealTerm::sub(self : RealTerm, other : RealTerm) -> RealTerm {
  { expr: @ast.Expr::Sub(self.expr, other.expr), }
}

///|
pub fn RealTerm::scale(self : RealTerm, num : Int32, den : Int32) -> RealTerm {
  {
    expr: @ast.Expr::Mul(
      @ast.Expr::RealConst(@arith.Rational::from_ints(num, den)),
      self.expr,
    ),
  }
}

///|
pub fn RealTerm::lt(self : RealTerm, other : RealTerm) -> BoolTerm {
  { expr: @ast.Expr::Lt(self.expr, other.expr), }
}

///|
pub fn RealTerm::le(self : RealTerm, other : RealTerm) -> BoolTerm {
  { expr: @ast.Expr::Le(self.expr, other.expr), }
}

///|
pub fn RealTerm::gt(self : RealTerm, other : RealTerm) -> BoolTerm {
  { expr: @ast.Expr::Gt(self.expr, other.expr), }
}

///|
pub fn RealTerm::ge(self : RealTerm, other : RealTerm) -> BoolTerm {
  { expr: @ast.Expr::Ge(self.expr, other.expr), }
}

///|
pub fn RealTerm::eq(self : RealTerm, other : RealTerm) -> BoolTerm {
  { expr: @ast.Expr::Eq(self.expr, other.expr), }
}

///|
// --- Bit-Vector Operations ---
pub fn BvTerm::add(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvAdd(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::sub(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvSub(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::mul(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvMul(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::udiv(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvUDiv(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::sdiv(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvSDiv(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::bit_and(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvAnd(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::bit_or(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvOr(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::bit_xor(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvXor(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::shl(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvShl(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::lshr(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvLShr(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::ashr(self : BvTerm, other : BvTerm) -> BvTerm {
  { expr: @ast.Expr::BvAShr(self.expr, other.expr), width: self.width, }
}

///|
pub fn BvTerm::eq(self : BvTerm, other : BvTerm) -> BoolTerm {
  { expr: @ast.Expr::Eq(self.expr, other.expr), }
}

///|
pub fn BvTerm::ult(self : BvTerm, other : BvTerm) -> BoolTerm {
  { expr: @ast.Expr::BvULt(self.expr, other.expr), }
}

///|
pub fn BvTerm::ule(self : BvTerm, other : BvTerm) -> BoolTerm {
  { expr: @ast.Expr::BvULe(self.expr, other.expr), }
}

///|
pub fn BvTerm::slt(self : BvTerm, other : BvTerm) -> BoolTerm {
  { expr: @ast.Expr::BvSLt(self.expr, other.expr), }
}

///|
pub fn BvTerm::sle(self : BvTerm, other : BvTerm) -> BoolTerm {
  { expr: @ast.Expr::BvSLe(self.expr, other.expr), }
}

///|
pub fn BvTerm::sgt(self : BvTerm, other : BvTerm) -> BoolTerm {
  { expr: @ast.Expr::BvSGt(self.expr, other.expr), }
}

///|
pub fn BvTerm::sge(self : BvTerm, other : BvTerm) -> BoolTerm {
  { expr: @ast.Expr::BvSGe(self.expr, other.expr), }
}

///|
// --- Array Operations ---
pub fn ArrayTerm::select(self : ArrayTerm, idx : @ast.Expr) -> @ast.Expr {
  @ast.Expr::Select(self.expr, idx)
}

///|
pub fn ArrayTerm::store(
  self : ArrayTerm,
  idx : @ast.Expr,
  val : @ast.Expr,
) -> ArrayTerm {
  {
    expr: @ast.Expr::Store(self.expr, idx, val),
    idx_sort: self.idx_sort,
    elem_sort: self.elem_sort,
  }
}

///|
pub fn ArrayTerm::eq(self : ArrayTerm, other : ArrayTerm) -> BoolTerm {
  { expr: @ast.Expr::Eq(self.expr, other.expr), }
}

///|
// --- High-level Solver Wrapper ---
pub struct Solver {
  inner : @combine.SmtSolver
}

///|
pub fn Solver::new() -> Solver {
  { inner: @combine.SmtSolver::new(), }
}

///|
pub fn Solver::assert_true(
  self : Solver,
  cond : BoolTerm,
  name~ : String? = None,
) -> Unit {
  self.inner.assert_expr(cond.expr, name~)
}

///|
pub fn Solver::push(self : Solver) -> Unit {
  self.inner.push()
}

///|
pub fn Solver::pop(self : Solver) -> Unit {
  self.inner.pop()
}

///|
pub fn Solver::check(self : Solver) -> @ast.SolveResult {
  self.inner.check_sat()
}

///|
pub fn Solver::model(self : Solver) -> @ast.Model? {
  self.inner.get_model()
}

///|
pub fn Solver::unsat_core(self : Solver) -> Array[String] {
  self.inner.get_unsat_core()
}

///|
pub fn Solver::eval_in_model(self : Solver, expr : @ast.Expr) -> @ast.Value? {
  match self.inner.get_model() {
    Some(m) => Some(@validator.eval_expr(expr, m))
    None => None
  }
}

///|
pub fn Solver::maximize_int(self : Solver, obj : IntTerm) -> @omt.OptResult {
  @omt.optimize(self.inner, obj.expr, @omt.OptDirection::Maximize)
}

///|
pub fn Solver::minimize_int(self : Solver, obj : IntTerm) -> @omt.OptResult {
  @omt.optimize(self.inner, obj.expr, @omt.OptDirection::Minimize)
}

///|
pub fn Solver::minimize_bv(self : Solver, obj : BvTerm) -> @omt.OptResult {
  @omt.optimize(self.inner, obj.expr, @omt.OptDirection::Minimize)
}

///|
pub fn Solver::maximize_bv(self : Solver, obj : BvTerm) -> @omt.OptResult {
  @omt.optimize(self.inner, obj.expr, @omt.OptDirection::Maximize)
}
