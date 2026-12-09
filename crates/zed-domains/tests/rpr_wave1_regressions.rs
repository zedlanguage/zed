//! Regression tests for Rust Parity Repair Wave 1 (`RPR-2` & `RPR-3`).

#![forbid(unsafe_code)]

use zed_domains::constraint::CmpOp;
use zed_domains::shapes::{ShapeError, ShapeUnifier, SizeExpr, SizeVarId};
use zed_domains::units::{UnitDef, UnitError, UnitRegistry};

#[test]
fn shape_unifier_fails_closed_on_unsat_coupled_utvpi_linear_system() {
    let mut u = ShapeUnifier::new();
    let x = u.fresh_var();
    let y = u.fresh_var();
    // x + y == 10000 and 2x + 3y == 19999 -> y == -1 (UNSAT over int[0..]).
    // Alternating UTVPI & linear narrowing exhausts max_iters without fixpoint:
    // solver MUST fail closed (Err), never silently return Ok(ShapeSolution).
    let lhs1 = SizeExpr::var(x).add_expr(&SizeExpr::var(y));
    let rhs1 = SizeExpr::from_usize(10_000);
    u.unify_size(0, &lhs1, &rhs1).unwrap();

    let two_x = SizeExpr::from_usize(2).mul_expr(&SizeExpr::var(x));
    let three_y = SizeExpr::from_usize(3).mul_expr(&SizeExpr::var(y));
    let lhs2 = two_x.add_expr(&three_y);
    let rhs2 = SizeExpr::from_usize(19_999);
    u.unify_size(1, &lhs2, &rhs2).unwrap();

    assert!(matches!(
        u.solve(),
        Err(ShapeError::StructuralRefusal { .. })
    ));
}

#[test]
fn shape_unifier_rejects_out_of_range_size_vars_in_unify_and_add_cmp() {
    let mut u = ShapeUnifier::new();
    let x = u.fresh_var();
    let bogus = SizeVarId(99);
    assert!(matches!(
        u.unify_size(0, &SizeExpr::var(x), &SizeExpr::var(bogus)),
        Err(ShapeError::UnsatConstraints { .. })
    ));
    assert!(matches!(
        u.add_cmp(&SizeExpr::var(bogus), CmpOp::Le, &SizeExpr::var(x)),
        Err(ShapeError::UnsatConstraints { .. })
    ));
}

#[test]
fn unit_registry_rejects_duplicate_and_alias_prefixes_atomically() {
    let mut reg = UnitRegistry::new();
    let mut dup = UnitDef::base("foo");
    dup.prefixes = vec!["k".to_owned(), "k".to_owned()];
    assert!(matches!(
        reg.register_def(dup),
        Err(UnitError::ConflictingDeclaration { ref name }) if name == "kfoo"
    ));
    assert_eq!(reg.decl_count(), 0);
    assert_eq!(reg.axis_count(), 0);

    let mut alias_dup = UnitDef::base("bar");
    alias_dup.prefixes = vec!["μ".to_owned(), "u".to_owned()];
    assert!(matches!(
        reg.register_def(alias_dup),
        Err(UnitError::ConflictingDeclaration { ref name }) if name == "μbar"
    ));
    assert_eq!(reg.decl_count(), 0);
    assert_eq!(reg.axis_count(), 0);
}
