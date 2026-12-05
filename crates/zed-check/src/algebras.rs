//! Hurwitz normed division algebras (`T`, `complex(T)`, `quat(T)`, `oct(T)`),
//! exact algebraic property flags (`AlgebraFlags`), same-carrier upward
//! embedding, non-commutative division and non-associative reduction guards,
//! whole-algebra physical unit grading, real-vs-complex elementary function
//! separation, exact integer domain checking, and Cayley–Dickson exact
//! reference evaluation (`R6-02a/div-alg`, `design/04-05 §8.1`).

#![forbid(unsafe_code)]

mod ast_check;
mod ast_check_calls;
mod ast_check_expr;
mod ast_check_ops;
mod ast_check_walk;
mod elem_ops;
mod eval;
mod eval_rat;
mod int_ops;
mod laws;
mod model;
mod ops;

pub use self::ast_check::{AstAlgebraCheckReport, AstBindingType, check_ast_algebras};
pub use self::elem_ops::{ElementaryCallResult, ElementaryFn, check_elementary_call};
pub use self::eval::{CdInt, exact_ilog, exact_ilog2, exact_iroot, exact_isqrt};
pub use self::eval_rat::{
    CdRat, HurwitzCheck, is_alternative_pair_int, is_alternative_pair_rat,
    is_associative_triple_int, is_associative_triple_rat, is_commutative_pair_int,
    is_commutative_pair_rat, is_power_associative_int, is_power_associative_rat,
    verify_hurwitz_int, verify_hurwitz_rat,
};
pub use self::int_ops::{ExactIntOp, check_exact_int_domain_call};
pub use self::laws::{check_reassociation_allowed, check_reduction_op, embed_same_carrier};
pub use self::model::{
    AlgebraBinOp, AlgebraFlags, AlgebraType, AlgebraUnaryOp, DivisionAlgebraKind,
    ReductionDecision, ReductionKind, ReductionOp, ScalarCarrier, algebra_flags,
};
pub use self::ops::{check_algebra_binary, check_algebra_unary, check_component_units};

/// Permanent diagnostic code for mismatched scalar carriers across mixed division-algebra operations (`§8.1`).
pub const E_ALG_CARRIER_MISMATCH: &str = "E_ALG_CARRIER_MISMATCH";
/// Permanent diagnostic code for `/` on non-commutative `quat(T)` or `oct(T)` (`§8.1`).
pub const E_ALG_NONCOMMUTATIVE_DIV: &str = "E_ALG_NONCOMMUTATIVE_DIV";
/// Permanent diagnostic code for order-independent `>< (*)` or reassociation on non-associative `oct(T)` (`§8.1`).
pub const E_ALG_NONASSOC_REDUCTION: &str = "E_ALG_NONASSOC_REDUCTION";
/// Permanent diagnostic code for unlicensed algebraic reassociation on IEEE float carriers (`§8.1`).
pub const E_ALG_FLOAT_LAW_REASSOC: &str = "E_ALG_FLOAT_LAW_REASSOC";
/// Permanent diagnostic code for mismatched or non-linear physical units on division algebras (`§8.1`).
pub const E_ALG_UNIT_MISMATCH: &str = "E_ALG_UNIT_MISMATCH";
/// Permanent diagnostic code for complex arguments or implicit complex promotion on real elementary functions (`§8.1`).
pub const E_ALG_REAL_DOMAIN_NO_COMPLEX: &str = "E_ALG_REAL_DOMAIN_NO_COMPLEX";
/// Permanent diagnostic code for out-of-domain static integer arguments to `isqrt`/`iroot`/`ilog2`/`ilog` (`§8.1`).
pub const E_ALG_INT_DOMAIN: &str = "E_ALG_INT_DOMAIN";
/// Permanent diagnostic code for unsupported operations or component arity on a division algebra (`§8.1`).
pub const E_ALG_INVALID_OP: &str = "E_ALG_INVALID_OP";
