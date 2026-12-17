//! Soundness, widening termination, IEEE-754 NaN/signed-zero, and low-margin coverage tests.

#![forbid(unsafe_code)]

use zed_domains::{
    AffineSize, Bound, CanonFloat, CmpOp, Congruence, FacetProofGrade, FloatInterval32,
    FloatInterval64, Guard, InjectivityOutcome, IntDomain, Interval, KeyDomain, KeyExpr,
    PreimageOutcome, ScalarDomain, ShapeError, ShapeUnifier, ShortestUnitIndex, SizeExpr,
    SizeVarId, Unit, UnitAxisId, UnitVec, VarId, WtoConfig, WtoLattice, build_prelude_registry,
    check_injective, narrow_float_cmp_const, narrow_guard, narrow_guards, solve_wto,
};
use zed_ds::{DiGraph, NodeId};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};

#[test]
fn lattice_soundness_interval_congruence_and_scalar() {
    let intervals = [
        Interval::empty(),
        Interval::singleton(Int::from(-3)),
        Interval::from_i64(-5, 0),
        Interval::from_i64(0, 10),
        Interval::at_least(Int::from(-2)),
        Interval::at_most(Int::from(4)),
        Interval::top(),
    ];
    for a in &intervals {
        assert!(a.is_subset_of(a));
        assert!(Interval::empty().is_subset_of(a));
        assert!(a.is_subset_of(&Interval::top()));
        for b in &intervals {
            let j = a.join(b);
            let m = a.meet(b);
            assert!(a.is_subset_of(&j) && b.is_subset_of(&j));
            assert!(m.is_subset_of(a) && m.is_subset_of(b));
            assert_eq!(j, b.join(a));
            assert_eq!(m, b.meet(a));
        }
    }

    let c_even = Congruence::new(Int::from(2), Int::zero());
    let c_mod3 = Congruence::new(Int::from(3), Int::from(1));
    let met = c_even.meet_default(&c_mod3).unwrap().unwrap();
    assert_eq!(met, Congruence::new(Int::from(6), Int::from(4)));
    assert!(met.is_subset_of(&c_even) && met.is_subset_of(&c_mod3));

    // Direct negative-modulus struct triggers invalid_constraint refusal cleanly.
    let bad = Congruence {
        modulus: Int::from(-2),
        residue: Int::zero(),
    };
    assert!(bad.meet(&c_mod3, 64).is_err());

    let s1 = ScalarDomain::int_interval(Interval::from_i64(0, 4));
    let s2 = ScalarDomain::int_interval(Interval::from_i64(2, 8));
    assert!(s1.is_leq(&s1.join(&s2)));
    assert!(s2.is_leq(&s1.join(&s2)));
}

#[test]
fn ieee754_float_interval_nan_signed_zero_and_preimage_soundness() {
    let nz = CanonF64::neg_zero();
    let pz = CanonF64::pos_zero();
    let ni = CanonF64::neg_inf();
    let pi = CanonF64::pos_inf();

    // Signed zero addition: (-0.0) + (+0.0) = +0.0, (-0.0) + (-0.0) = -0.0.
    let sum_np = FloatInterval64::singleton(nz).add(&FloatInterval64::singleton(pz));
    assert_eq!(sum_np, FloatInterval64::singleton(pz));
    let sum_nn = FloatInterval64::singleton(nz).add(&FloatInterval64::singleton(nz));
    assert_eq!(sum_nn, FloatInterval64::singleton(nz));

    // Infinity cancellation and mixed-infinity NaN tracking.
    let cancel = FloatInterval64::singleton(pi).add(&FloatInterval64::singleton(ni));
    assert_eq!(cancel, FloatInterval64::nan_only());
    let mixed =
        FloatInterval64::singleton(pi).add(&FloatInterval64::closed(ni, CanonF64::new(1.0), false));
    assert!(mixed.may_nan() && mixed.contains(pi));

    // 0 * Inf and 0 / 0 NaN + signed-zero tracking.
    let z_both = FloatInterval64::closed(nz, pz, false);
    let inf_both = FloatInterval64::closed(ni, pi, false);
    let prod = z_both.mul(&inf_both);
    assert!(prod.may_nan() && prod.may_neg_zero() && prod.may_pos_zero());
    let div_0_0 = FloatInterval64::singleton(pz).div(&z_both);
    assert_eq!(div_0_0, FloatInterval64::nan_only());
    let div_straddle =
        FloatInterval64::closed(CanonF64::new(-1.0), CanonF64::new(1.0), false).div(&z_both);
    assert!(div_straddle.may_nan() && div_straddle.may_neg_inf() && div_straddle.may_pos_inf());

    // Preimage narrowing: -0.0 == +0.0, NaN != NaN, ordered ops exclude NaN.
    let top_f32 = FloatInterval32::top();
    let eq_zero = narrow_float_cmp_const(top_f32, CmpOp::Eq, CanonF32::pos_zero());
    assert!(!eq_zero.may_nan() && eq_zero.may_neg_zero() && eq_zero.may_pos_zero());
    let eq_nan = narrow_float_cmp_const(top_f32, CmpOp::Eq, CanonF32::new(f32::NAN));
    assert!(eq_nan.is_empty());
    let ne_nan = narrow_float_cmp_const(
        FloatInterval32::nan_only(),
        CmpOp::Ne,
        CanonF32::new(f32::NAN),
    );
    assert_eq!(ne_nan, FloatInterval32::nan_only());

    // Self-comparison `x != x` isolates `{NaN}`.
    let env = vec![ScalarDomain::float64(FloatInterval64::top())];
    let out = narrow_guard(
        &env,
        &Guard::VarCmpVar {
            x: VarId(0),
            op: CmpOp::Ne,
            y: VarId(0),
        },
    )
    .unwrap();
    assert_eq!(
        out,
        PreimageOutcome::Narrowed(vec![ScalarDomain::float64(FloatInterval64::nan_only())])
    );
}

#[test]
fn widening_termination_interval_float_and_wto_loop() {
    let landmarks = vec![Int::from(0), Int::from(10), Int::from(100)];
    let mut cur = Interval::singleton(Int::from(0));
    let mut steps = 0usize;
    loop {
        let next = cur.join(&cur.add(&Interval::singleton(Int::from(1))));
        let widened = cur.widen_with(&next, &landmarks);
        steps += 1;
        if widened == cur {
            break;
        }
        cur = widened;
        assert!(steps <= 10, "landmark widening must terminate quickly");
    }
    assert_eq!(cur, Interval::at_least(Int::from(0)));

    let mut fcur = FloatInterval64::singleton(CanonF64::new(0.0));
    let mut fsteps = 0usize;
    loop {
        let fnext = fcur.join(fcur.add(&FloatInterval64::singleton(CanonF64::new(1.0))));
        let fw = fcur.widen(fnext);
        fsteps += 1;
        if fw == fcur {
            break;
        }
        fcur = fw;
        assert!(fsteps <= 4, "float widening must terminate in <= 4 steps");
    }
    assert!(fcur.may_pos_inf());

    // 3-node loop CFG (0 -> 1 -> 2 -> 1) terminates via WTO widening + narrowing.
    let g = DiGraph::from_edges(
        3,
        &[
            (NodeId(0), NodeId(1)),
            (NodeId(1), NodeId(2)),
            (NodeId(2), NodeId(1)),
        ],
    );
    let cfg = WtoConfig::new().with_landmarks(vec![Int::from(0), Int::from(10)]);
    let report = solve_wto(
        &g,
        NodeId(0),
        cfg,
        |node, _preds, states: &[Interval]| match node.0 {
            0 => Interval::singleton(Int::from(0)),
            1 => states[0].join(&states[2]),
            _ => states[1]
                .meet(&Interval::from_i64(0, 9))
                .add(&Interval::singleton(Int::from(1))),
        },
    )
    .unwrap();
    assert!(report.widenings <= 4);
    assert!(report.states[1].contains(&Int::from(0)));
    assert!(report.states[1].contains(&Int::from(10)));
}

#[test]
fn preimage_post_rel_recheck_and_congruence_empty_meet() {
    let (x, y) = (VarId(0), VarId(1));

    // Post-relational ModEq recheck returns Empty: x >= 0, y >= 0, x + y == 2, x == y => x = 1,
    // contradicting ModEq(x, 2, 0).
    let env = vec![
        ScalarDomain::int_interval(Interval::from_i64(0, 10)),
        ScalarDomain::int_interval(Interval::from_i64(0, 10)),
    ];
    let guards = vec![
        Guard::AddCmpConst {
            x,
            y,
            op: CmpOp::Eq,
            rhs: Int::from(2),
        },
        Guard::VarCmpVar {
            x,
            op: CmpOp::Eq,
            y,
        },
        Guard::ModEq {
            x,
            modulus: Int::from(2),
            rem: Int::zero(),
        },
    ];
    assert_eq!(
        narrow_guards(&env, &guards).unwrap(),
        PreimageOutcome::Empty
    );

    // Incompatible congruences in AddCmpConst(Eq): even + even == 1 => Empty.
    let even_dom = ScalarDomain::int_reduced(
        Interval::from_i64(0, 10),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    );
    let env_even = vec![even_dom.clone(), even_dom];
    let res = narrow_guard(
        &env_even,
        &Guard::AddCmpConst {
            x,
            y,
            op: CmpOp::Eq,
            rhs: Int::from(1),
        },
    )
    .unwrap();
    assert_eq!(res, PreimageOutcome::Empty);
}

#[test]
fn preimage_mixed_carrier_and_oob_var_refusals() {
    let (x, y, oob) = (VarId(0), VarId(1), VarId(9));
    let mixed_env = vec![
        ScalarDomain::float64(FloatInterval64::top()),
        ScalarDomain::int_interval(Interval::from_i64(0, 5)),
    ];
    let ok_guards = [
        Guard::ScaleCmpConst {
            coeff: Int::from(2),
            x,
            op: CmpOp::Ge,
            rhs: Int::zero(),
        },
        Guard::ModEq {
            x,
            modulus: Int::from(2),
            rem: Int::zero(),
        },
        Guard::AddCmpConst {
            x,
            y,
            op: CmpOp::Le,
            rhs: Int::from(10),
        },
        Guard::VarCmpVar {
            x,
            op: CmpOp::Lt,
            y,
        },
    ];
    for g in &ok_guards {
        assert!(narrow_guard(&mixed_env, g).is_ok());
    }
    let err_guards = [
        Guard::ScaleCmpConst {
            coeff: Int::from(2),
            x: oob,
            op: CmpOp::Eq,
            rhs: Int::zero(),
        },
        Guard::ModEq {
            x: oob,
            modulus: Int::from(2),
            rem: Int::zero(),
        },
        Guard::AddCmpConst {
            x: oob,
            y,
            op: CmpOp::Eq,
            rhs: Int::zero(),
        },
        Guard::AddCmpConst {
            x,
            y: oob,
            op: CmpOp::Eq,
            rhs: Int::zero(),
        },
        Guard::VarCmpVar {
            x: oob,
            op: CmpOp::Eq,
            y,
        },
        Guard::VarCmpVar {
            x,
            op: CmpOp::Eq,
            y: oob,
        },
    ];
    for g in &err_guards {
        assert!(narrow_guard(&mixed_env, g).is_err());
    }
}

#[test]
fn shapes_unify_and_units_treap_edge_cases() {
    let mut u = ShapeUnifier::new();
    let v0 = u.fresh_var();
    let v1 = u.fresh_var();
    let bad = SizeVarId(99);

    assert!(matches!(
        u.unify_size(0, &SizeExpr::var(bad), &SizeExpr::var(v0)),
        Err(ShapeError::UnsatConstraints { .. })
    ));
    assert!(matches!(
        u.unify_size(0, &SizeExpr::var(v0), &SizeExpr::var(bad)),
        Err(ShapeError::UnsatConstraints { .. })
    ));
    assert!(matches!(
        u.add_cmp(&SizeExpr::var(bad), CmpOp::Le, &SizeExpr::var(v0)),
        Err(ShapeError::UnsatConstraints { .. })
    ));
    assert!(matches!(
        u.add_cmp(&SizeExpr::var(v0), CmpOp::Le, &SizeExpr::var(bad)),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // GCD-normalized unit-diff absorption: 2*v0 - 2*v1 == 4 => v0 - v1 == 2.
    let lhs = SizeExpr::Affine(AffineSize::var(v0).scale(&Int::from(2)));
    let rhs = SizeExpr::Affine(
        AffineSize::var(v1)
            .scale(&Int::from(2))
            .add(&AffineSize::new(Int::from(4), Vec::new())),
    );
    u.unify_size(0, &lhs, &rhs).unwrap();
    u.constrain_var_interval(
        v1,
        Interval::closed(Bound::Finite(Int::from(3)), Bound::Finite(Int::from(3))),
    )
    .unwrap();
    let sol = u.solve().unwrap();
    assert_eq!(sol.resolved_const(&SizeExpr::var(v0)), Some(Int::from(5)));

    // Nonlinear resolved_const returns None cleanly.
    let nl = SizeExpr::var(v0).mul_expr(&SizeExpr::var(v1));
    assert_eq!(sol.resolved_const(&nl), None);

    // UnitVec::sqrt + ShortestUnitIndex multi-axis treap exercise (empty + both join priorities).
    let uv = UnitVec::from_entries(vec![
        (UnitAxisId(0), Rat::from_int(Int::from(2))),
        (UnitAxisId(1), Rat::from_int(Int::from(4))),
    ]);
    let root = uv.sqrt();
    assert_eq!(root.exponent(UnitAxisId(0)), Rat::one());
    assert_eq!(root.exponent(UnitAxisId(1)), Rat::from_int(Int::from(2)));

    let mut interner = Interner::new();
    let (reg, _ids) = build_prelude_registry(&mut interner).unwrap();
    let idx = ShortestUnitIndex::build(&reg);
    let _ = idx.query_shortest(&Unit::one(), &reg, &interner);
    for n in 2..=8u32 {
        let entries: Vec<(UnitAxisId, Rat)> = (0..n)
            .map(|a| (UnitAxisId(a), Rat::from_int(Int::from(1))))
            .collect();
        let unit = Unit::linear(UnitVec::from_entries(entries), None);
        let _ = idx.query_shortest(&unit, &reg, &interner);
    }
}

#[test]
fn injective_eval_opaque_and_witness_eq_edge_cases() {
    let d_int = KeyDomain::Int(
        IntDomain::reduce(Interval::from_i64(0, 10), Congruence::top(), None).unwrap(),
    );
    let domains = vec![d_int.clone(), d_int];

    let uf_expr = KeyExpr::UniqueField {
        receiver_coord: 0,
        field_id: 1,
        grade: FacetProofGrade::Proved,
        transactional: false,
    };
    let _ = check_injective(&uf_expr, &domains);

    let vc_expr = KeyExpr::VerifiedCall {
        target_id: 7,
        args: vec![KeyExpr::Coord(0)],
        grade: FacetProofGrade::Proved,
        bijective: true,
    };
    let _ = check_injective(&vc_expr, &domains);

    let tup_expr = KeyExpr::Tuple(vec![
        KeyExpr::Tag {
            tag_id: 1,
            inner: Box::new(KeyExpr::ConstInt(Int::from(7))),
        },
        KeyExpr::Coord(0),
    ]);
    let out = check_injective(&tup_expr, &domains);
    assert!(matches!(out, InjectivityOutcome::Collision(_)));
}
