//! Pre-v0.0.1 L0-L1 foundation audit regression tests for `zed-domains`.

use zed_domains::constraint::{CmpOp, LinearConstraint, LinearTerm, VarId};
use zed_domains::interval::Interval;
use zed_domains::preimage::{Guard, PreimageOutcome, narrow_guard, narrow_guards};
use zed_domains::product::ScalarDomain;
use zed_domains::shapes::{AffineSize, ShapeError, ShapeUnifier, SizeExpr, SizeVarId};
use zed_domains::units::{UnitDef, build_prelude_registry, check_unit_cmp};
use zed_domains::units_affine::{CmpKind, CmpStrategy, NumericKind, plan_cross_unit_cmp};
use zed_intern::Interner;
use zed_num::{Int, Rat};

#[test]
fn shape_solution_handles_foreign_size_var_without_panicking() {
    let unifier = ShapeUnifier::new();
    let sol = unifier.solve().unwrap();
    let foreign = SizeExpr::var(SizeVarId(0));
    assert_eq!(sol.canonical_expr(&foreign), foreign);
    assert_eq!(sol.resolved_const(&foreign), None);
    assert!(sol.are_provably_equal(&foreign, &foreign).unwrap());
    assert!(
        !sol.are_provably_equal(&foreign, &SizeExpr::var(SizeVarId(99)))
            .unwrap()
    );
}

#[test]
fn shape_unifier_rejects_direct_multivar_eq_ne_contradiction() {
    let mut u = ShapeUnifier::new();
    let x = u.fresh_var();
    let y = u.fresh_var();
    let sum = SizeExpr::Affine(AffineSize::var(x).add(&AffineSize::var(y)));
    let five = SizeExpr::from_usize(5);
    u.unify_size(0, &sum, &five).unwrap();
    u.add_cmp(&sum, CmpOp::Ne, &five).unwrap();
    assert!(matches!(
        u.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // Scaled contradiction: x + y == 5 && 2*x + 2*y != 10
    let mut u2 = ShapeUnifier::new();
    let a = u2.fresh_var();
    let b = u2.fresh_var();
    let ab_aff = AffineSize::var(a).add(&AffineSize::var(b));
    let ab = SizeExpr::Affine(ab_aff.clone());
    let two_ab = SizeExpr::Affine(ab_aff.scale(&Int::from(2)));
    u2.unify_size(0, &ab, &SizeExpr::from_usize(5)).unwrap();
    u2.add_cmp(&two_ab, CmpOp::Ne, &SizeExpr::from_usize(10))
        .unwrap();
    assert!(matches!(
        u2.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));
}

#[test]
fn plan_point_cmp_accepts_rationally_related_point_units_over_irrational_base() {
    let mut interner = Interner::new();
    let (mut reg, _) = build_prelude_registry(&mut interner).unwrap();

    let mut ca_def = UnitDef::derived("CompassA", "°");
    ca_def.offset = Rat::from_int(Int::from(45));
    let _ = reg.register_def(ca_def).unwrap();

    let mut cb_def = UnitDef::derived("CompassB", "°");
    cb_def.offset = Rat::from_int(Int::from(90));
    let _ = reg.register_def(cb_def).unwrap();

    let ca = reg.resolve_text("CompassA", &mut interner).unwrap();
    let cb = reg.resolve_text("CompassB", &mut interner).unwrap();

    assert!(check_unit_cmp(&ca, &cb, &reg).is_ok());

    let plan = plan_cross_unit_cmp(
        &reg,
        &interner,
        &ca,
        &cb,
        NumericKind::Rat,
        NumericKind::Rat,
        None,
        CmpKind::Lt,
    )
    .unwrap();
    assert!(matches!(
        plan.strategy,
        CmpStrategy::AffinePointExact { .. }
    ));
}

#[test]
fn unary_unit_coeff_linear_guards_are_enforced() {
    let env = vec![ScalarDomain::int_interval(Interval::from_i64(0, 10))];

    // 1 * v0 == 20 contradicts v0 in [0, 10] -> Empty
    let unsat = Guard::Linear(LinearConstraint::new(
        vec![LinearTerm {
            var: VarId(0),
            coeff: Rat::one(),
        }],
        CmpOp::Eq,
        Rat::from_int(Int::from(20)),
    ));
    assert_eq!(narrow_guard(&env, &unsat).unwrap(), PreimageOutcome::Empty);

    // 1 * v0 <= 5 narrows [0, 10] -> [0, 5]
    let le = Guard::Linear(LinearConstraint::new(
        vec![LinearTerm {
            var: VarId(0),
            coeff: Rat::one(),
        }],
        CmpOp::Le,
        Rat::from_int(Int::from(5)),
    ));
    assert_eq!(
        narrow_guard(&env, &le).unwrap(),
        PreimageOutcome::Narrowed(vec![ScalarDomain::int_interval(Interval::from_i64(0, 5))])
    );

    // Combined with non-UTVPI linear guard: [1*v0 == 20, 2*v1 == 6] -> Empty
    let env2 = vec![
        ScalarDomain::int_interval(Interval::from_i64(0, 10)),
        ScalarDomain::int_interval(Interval::from_i64(0, 10)),
    ];
    let g2 = Guard::Linear(LinearConstraint::new(
        vec![LinearTerm {
            var: VarId(1),
            coeff: Rat::from_int(Int::from(2)),
        }],
        CmpOp::Eq,
        Rat::from_int(Int::from(6)),
    ));
    assert_eq!(
        narrow_guards(&env2, &[unsat, g2]).unwrap(),
        PreimageOutcome::Empty
    );
}
