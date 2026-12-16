//! Adversarial regression tests for `zed-domains` shape unifier quadratic fixes.

use zed_domains::constraint::CmpOp;
use zed_domains::shapes::{AffineSize, ShapeError, ShapeUnifier, SizeExpr};
use zed_num::Int;

#[test]
fn verify_solved_singletons_hash_lookup_handles_large_eq_ne_sets_and_contradictions() {
    let k = 256usize;
    let mut u = ShapeUnifier::new();
    let vars: Vec<_> = (0..(2 * k)).map(|_| u.fresh_var()).collect();

    // k non-singleton equalities: v_{2i} + v_{2i+1} == 4
    for i in 0..k {
        let lhs = SizeExpr::Affine(AffineSize::new(
            Int::zero(),
            vec![(vars[2 * i], Int::one()), (vars[2 * i + 1], Int::one())],
        ));
        u.unify_size(0, &lhs, &SizeExpr::from_usize(4))
            .expect("unify_size");
        // Distinct non-contradicting Ne: v_{2i} != v_{2i+1}
        u.add_cmp(
            &SizeExpr::var(vars[2 * i]),
            CmpOp::Ne,
            &SizeExpr::var(vars[2 * i + 1]),
        )
        .expect("add_cmp");
    }
    u.solve().expect("distinct Eq and Ne sets must be SAT");

    // Adding a scaled multiple of an active equality as Ne must be caught as UNSAT:
    // 3 * (v_0 + v_1) != 12 contradicts v_0 + v_1 == 4.
    let scaled_lhs = SizeExpr::Affine(AffineSize::new(
        Int::zero(),
        vec![(vars[0], Int::from(3)), (vars[1], Int::from(3))],
    ));
    u.add_cmp(&scaled_lhs, CmpOp::Ne, &SizeExpr::from_usize(12))
        .expect("add_cmp");
    assert!(
        matches!(u.solve(), Err(ShapeError::UnsatConstraints { .. })),
        "scaled Ne contradicting active equality must be UNSAT"
    );
}

#[test]
fn reverse_ordered_triangular_chain_solves_in_linear_passes() {
    let n = 60usize;
    let mut u = ShapeUnifier::new();
    let vars: Vec<_> = (0..n).map(|_| u.fresh_var()).collect();

    // Reverse dependency order: t_i == 2 * t_{i-1} for i = n-1 down to 1, then t_0 == 1.
    for i in (1..n).rev() {
        let rhs = SizeExpr::Affine(AffineSize::new(
            Int::zero(),
            vec![(vars[i - 1], Int::from(2))],
        ));
        u.unify_size(0, &SizeExpr::var(vars[i]), &rhs)
            .expect("unify_size");
    }
    u.unify_size(0, &SizeExpr::var(vars[0]), &SizeExpr::from_usize(1))
        .expect("unify_size");

    let sol = u.solve().expect("triangular chain must solve cleanly");
    for (i, &v) in vars.iter().enumerate() {
        let expected = Int::pow2(u16::try_from(i).expect("i fits u16"));
        assert_eq!(
            sol.bounds(v).and_then(|iv| iv.as_singleton()),
            Some(&expected)
        );
    }
}

#[test]
fn triangular_chain_contradictions_and_unit_diff_cascades_remain_sound() {
    // 1. Conflicting reverse chain: t_1 == 2*t_0, t_1 == 7, t_0 == 3 -> UNSAT.
    let mut u1 = ShapeUnifier::new();
    let t0 = u1.fresh_var();
    let t1 = u1.fresh_var();
    u1.unify_size(
        0,
        &SizeExpr::var(t1),
        &SizeExpr::Affine(AffineSize::new(Int::zero(), vec![(t0, Int::from(2))])),
    )
    .expect("unify_size");
    u1.unify_size(0, &SizeExpr::var(t1), &SizeExpr::from_usize(7))
        .expect("unify_size");
    u1.unify_size(0, &SizeExpr::var(t0), &SizeExpr::from_usize(3))
        .expect("unify_size");
    assert!(matches!(
        u1.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // 2. 3-var equation collapsing to unit diff after singleton propagation:
    //    v1 + v0 == v2 + 1, v1 + v2 == 2, v0 == 1 => v0 = 1, v1 = 1, v2 = 1.
    let mut u2 = ShapeUnifier::new();
    let v0 = u2.fresh_var();
    let v1 = u2.fresh_var();
    let v2 = u2.fresh_var();
    u2.unify_size(
        0,
        &SizeExpr::Affine(AffineSize::new(
            Int::zero(),
            vec![(v1, Int::one()), (v0, Int::one())],
        )),
        &SizeExpr::Affine(AffineSize::new(Int::one(), vec![(v2, Int::one())])),
    )
    .expect("unify_size");
    u2.unify_size(
        0,
        &SizeExpr::Affine(AffineSize::new(
            Int::zero(),
            vec![(v1, Int::one()), (v2, Int::one())],
        )),
        &SizeExpr::from_usize(2),
    )
    .expect("unify_size");
    u2.unify_size(0, &SizeExpr::var(v0), &SizeExpr::from_usize(1))
        .expect("unify_size");
    let sol = u2.solve().expect("cascading unit diff must solve");
    assert_eq!(
        sol.bounds(v0).and_then(|iv| iv.as_singleton()),
        Some(&Int::from(1))
    );
    assert_eq!(
        sol.bounds(v1).and_then(|iv| iv.as_singleton()),
        Some(&Int::from(1))
    );
    assert_eq!(
        sol.bounds(v2).and_then(|iv| iv.as_singleton()),
        Some(&Int::from(1))
    );
}
