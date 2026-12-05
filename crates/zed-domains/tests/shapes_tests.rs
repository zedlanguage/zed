//! Comprehensive unit and negative-control tests for `zed_domains::shapes`
//! (`R6-02a/tensor-shape`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_domains::{
    AffineSize, Bound, CmpOp, DomainRefusal, Interval, NonLinearSize, RefusalKind, ShapeAxis,
    ShapeError, ShapeProofObligation, ShapeUnifier, ShapeWitness, SizeExpr, SizeVarId, TensorShape,
    check_cross_shapes, check_dot_shapes, check_entrywise_shapes, check_inv_shape,
    check_matmul_shapes, check_norm_shape, check_solve_shapes, unify_exact_shapes,
};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn affine_and_nonlinear_size_algebra_and_display() -> TestRes {
    let v0 = SizeVarId::from_u32(0);
    let v1 = SizeVarId::from_u32(1);
    assert_eq!(v0.to_u32(), 0);
    assert_eq!(format!("{v0}"), "s0");

    // Canonicalization: sorting, merging duplicate vars, dropping zeros:
    let a = AffineSize::new(
        Int::from(3),
        vec![
            (v1, Int::from(2)),
            (v0, Int::from(-1)),
            (v1, Int::from(-2)),
            (v0, Int::from(3)),
        ],
    );
    assert_eq!(a.terms, vec![(v0, Int::from(2))]);
    assert_eq!(a.constant, Int::from(3));
    assert_eq!(format!("{a}"), "2*s0 + 3");
    assert_eq!(a.as_const(), None);
    assert_eq!(a.as_single_var(), None);
    assert_eq!(AffineSize::var(v0).as_single_var(), Some(v0));
    assert_eq!(format!("{}", AffineSize::zero()), "0");
    assert_eq!(
        format!(
            "{}",
            AffineSize::new(
                Int::from(-4),
                vec![(v0, Int::from(-1)), (v1, Int::from(-3))]
            )
        ),
        "-s0 - 3*s1 - 4"
    );

    // Exact arithmetic: add, sub, neg, scale, eval, substitute:
    let b = AffineSize::new(Int::from(-1), vec![(v0, Int::from(1)), (v1, Int::from(4))]);
    let sum = a.add(&b);
    assert_eq!(sum.eval(&[Int::from(5), Int::from(2)]), Some(Int::from(25)));
    assert_eq!(sum.eval(&[Int::from(5)]), None);
    let diff = a.sub(&b);
    assert_eq!(diff.eval(&[Int::from(5), Int::from(2)]), Some(Int::from(1)));
    assert_eq!(a.scale(&Int::zero()), AffineSize::zero());
    assert_eq!(
        a.scale(&Int::from(-2)).eval(&[Int::from(5)]),
        Some(Int::from(-26))
    );
    assert_eq!(a.neg().eval(&[Int::from(5)]), Some(Int::from(-13)));

    let mut sub_map = FastHashMap::default();
    sub_map.insert(v0, AffineSize::new(Int::from(1), vec![(v1, Int::from(2))]));
    let subst = b.substitute(&sub_map);
    assert_eq!(subst.terms, vec![(v1, Int::from(6))]);
    assert_eq!(subst.constant, Int::zero());

    // SizeExpr constructors, negative rejection, and nonlinear construction:
    assert!(matches!(
        SizeExpr::const_nonneg(2, Int::from(-1)),
        Err(ShapeError::NegativeExtent { axis: 2, .. })
    ));
    let c3 = SizeExpr::const_nonneg(0, Int::from(3))?;
    let c0 = SizeExpr::from_usize(0);
    let e0 = SizeExpr::var(v0);
    let e1 = SizeExpr::var(v1);
    let w = SizeExpr::wildcard(v1);
    assert_eq!(format!("{w}"), "_s1");
    assert_eq!(w.as_const(), None);
    assert_eq!(c3.mul_expr(&e0).to_string(), "3*s0");
    assert_eq!(e0.mul_expr(&c3).to_string(), "3*s0");
    assert_eq!(c0.mul_expr(&e0).as_const(), Some(&Int::zero()));
    assert_eq!(e0.mul_expr(&c0).as_const(), Some(&Int::zero()));

    let nl_prod = e0.mul_expr(&e1);
    assert!(nl_prod.is_nonlinear());
    assert_eq!(nl_prod.as_const(), None);
    assert_eq!(nl_prod.to_affine(), None);
    assert_eq!(format!("{nl_prod}"), "(s0) * (s1)");
    assert_eq!(format!("{}", nl_prod.add_expr(&c3)), "((s0) * (s1) + 3)");
    assert_eq!(format!("{}", nl_prod.sub_expr(&c3)), "((s0) * (s1) - 3)");
    let nl_div = SizeExpr::NonLinear(NonLinearSize::IntDiv {
        num: Box::new(e0.clone()),
        den: Box::new(e1.clone()),
    });
    let nl_pow = SizeExpr::NonLinear(NonLinearSize::Pow {
        base: Box::new(e0),
        exp: Box::new(e1),
    });
    assert_eq!(format!("{nl_div}"), "(s0 div s1)");
    assert_eq!(format!("{nl_pow}"), "(s0 ^ s1)");

    // TensorShape helpers, named axes, static_dims, transpose_2m:
    let mut interner = Interner::new();
    let sym_r = interner.intern("r");
    let sym_c = interner.intern("c");
    let mat = TensorShape::new(vec![
        ShapeAxis::named(sym_r, SizeExpr::from_usize(2)),
        ShapeAxis::named(sym_c, SizeExpr::from_usize(3)),
    ])?;
    assert_eq!(mat.rank(), 2);
    assert_eq!(mat.axis_index_by_name(sym_r), Some(0));
    assert_eq!(mat.axis_index_by_name(sym_c), Some(1));
    assert_eq!(mat.static_dims(), Some(vec![Int::from(2), Int::from(3)]));
    let tr = mat.transpose_2m()?;
    assert_eq!(tr.static_dims(), Some(vec![Int::from(3), Int::from(2)]));
    assert_eq!(tr.axis_index_by_name(sym_c), Some(0));
    assert!(matches!(
        TensorShape::vector(SizeExpr::from_usize(3)).transpose_2m(),
        Err(ShapeError::NonInvertibleRank { rank: 1, .. })
    ));
    assert!(matches!(
        TensorShape::new(vec![ShapeAxis::unnamed(SizeExpr::Affine(
            AffineSize::constant(Int::from(-5))
        ))]),
        Err(ShapeError::NegativeExtent { axis: 0, .. })
    ));
    let dyn_shape = TensorShape::vector(SizeExpr::var(v0));
    assert_eq!(dyn_shape.static_dims(), None);

    // RefusalKind::kind_name coverage across all 6 variants:
    for (k, exp) in [
        (RefusalKind::NonLinearTerm, "nonlinear-size"),
        (RefusalKind::CoupledDenseSystem, "coupled-dense-system"),
        (RefusalKind::ModulusOverflow, "modulus-overflow"),
        (RefusalKind::UnboundedSplit, "unbounded-split"),
        (RefusalKind::VarOutOfBounds, "var-out-of-bounds"),
        (RefusalKind::InvalidConstraint, "invalid-constraint"),
    ] {
        assert_eq!(k.kind_name(), exp);
    }
    let ob =
        ShapeProofObligation::from_refusal(DomainRefusal::invalid_constraint("bad"), "prove valid");
    assert!(
        format!(
            "{}",
            ShapeError::StructuralRefusal {
                obligation: Box::new(ob)
            }
        )
        .contains("invalid-constraint")
    );
    let _ = ShapeWitness::constant("c");
    Ok(())
}

#[test]
fn affine_unifier_solves_linear_utvpi_and_refuses_nonlinear_and_cycles() -> TestRes {
    // 1. n + m == k with n = 3, m = 4 -> k == 7; plus 2 * p == m -> p == 2:
    let mut u = ShapeUnifier::new();
    let n = u.fresh_var();
    let m = u.fresh_var();
    let k = u.fresh_var();
    let p = u.fresh_var();
    assert_eq!(u.var_count(), 4);
    u.unify_size(
        0,
        &SizeExpr::var(n).add_expr(&SizeExpr::var(m)),
        &SizeExpr::var(k),
    )?;
    u.unify_size(
        1,
        &SizeExpr::from_usize(2).mul_expr(&SizeExpr::var(p)),
        &SizeExpr::var(m),
    )?;
    u.unify_size(2, &SizeExpr::var(n), &SizeExpr::from_usize(3))?;
    u.unify_size(3, &SizeExpr::var(m), &SizeExpr::from_usize(4))?;
    let sol = u.solve()?;
    assert_eq!(sol.resolved_const(&SizeExpr::var(k)), Some(Int::from(7)));
    assert_eq!(sol.resolved_const(&SizeExpr::var(p)), Some(Int::from(2)));
    assert_eq!(sol.bounds(k), Some(&Interval::singleton(Int::from(7))));
    assert!(sol.are_provably_equal(&SizeExpr::var(k), &SizeExpr::from_usize(7))?);
    assert!(!sol.are_provably_equal(&SizeExpr::var(k), &SizeExpr::from_usize(8))?);
    assert_eq!(
        sol.canonical_expr(&SizeExpr::var(k)),
        SizeExpr::from_usize(7)
    );

    // 2. Difference + sum system: a - b == 2 and a + b == 10 -> a == 6, b == 4:
    let mut u2 = ShapeUnifier::new();
    let a = u2.fresh_var();
    let b = u2.fresh_var();
    u2.unify_size(
        0,
        &SizeExpr::var(a),
        &SizeExpr::var(b).add_expr(&SizeExpr::from_usize(2)),
    )?;
    u2.unify_size(
        1,
        &SizeExpr::var(a).add_expr(&SizeExpr::var(b)),
        &SizeExpr::from_usize(10),
    )?;
    let sol2 = u2.solve()?;
    assert_eq!(sol2.resolved_const(&SizeExpr::var(a)), Some(Int::from(6)));
    assert_eq!(sol2.resolved_const(&SizeExpr::var(b)), Some(Int::from(4)));

    // 3. Odd parity contradiction: a - b == 2 and a + b == 9 -> Unsat (no integer solution):
    let mut u_odd = ShapeUnifier::new();
    let oa = u_odd.fresh_var();
    let ob = u_odd.fresh_var();
    u_odd.unify_size(
        0,
        &SizeExpr::var(oa),
        &SizeExpr::var(ob).add_expr(&SizeExpr::from_usize(2)),
    )?;
    u_odd.unify_size(
        1,
        &SizeExpr::var(oa).add_expr(&SizeExpr::var(ob)),
        &SizeExpr::from_usize(9),
    )?;
    assert!(matches!(
        u_odd.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // 4. Negative forced variable: x + 5 == 2 -> x == -3 -> Unsat:
    let mut u_neg = ShapeUnifier::new();
    let x = u_neg.fresh_var();
    u_neg.unify_size(
        0,
        &SizeExpr::var(x).add_expr(&SizeExpr::from_usize(5)),
        &SizeExpr::from_usize(2),
    )?;
    assert!(matches!(
        u_neg.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // 5. Offset cycle contradiction: x - y == 1, y - z == 1, z - x == 0 -> Unsat with witness:
    let mut u_cyc = ShapeUnifier::new();
    let cx = u_cyc.fresh_var();
    let cy = u_cyc.fresh_var();
    let cz = u_cyc.fresh_var();
    u_cyc.unify_size(
        0,
        &SizeExpr::var(cx),
        &SizeExpr::var(cy).add_expr(&SizeExpr::from_usize(1)),
    )?;
    u_cyc.unify_size(
        1,
        &SizeExpr::var(cy),
        &SizeExpr::var(cz).add_expr(&SizeExpr::from_usize(1)),
    )?;
    u_cyc.unify_size(2, &SizeExpr::var(cz), &SizeExpr::var(cx))?;
    assert!(matches!(
        u_cyc.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // 6. UTVPI 2-var inequalities & all CmpOp variants:
    let mut u_ineq = ShapeUnifier::new();
    let ix = u_ineq.fresh_var();
    let iy = u_ineq.fresh_var();
    u_ineq.constrain_var_interval(
        ix,
        Interval::closed(Bound::Finite(Int::from(2)), Bound::Finite(Int::from(10))),
    )?;
    u_ineq.add_cmp(&SizeExpr::var(ix), CmpOp::Le, &SizeExpr::var(iy))?;
    u_ineq.add_cmp(&SizeExpr::var(iy), CmpOp::Lt, &SizeExpr::from_usize(6))?;
    u_ineq.add_cmp(
        &SizeExpr::var(ix).add_expr(&SizeExpr::var(iy)),
        CmpOp::Ge,
        &SizeExpr::from_usize(7),
    )?;
    u_ineq.add_cmp(&SizeExpr::var(iy), CmpOp::Gt, &SizeExpr::from_usize(3))?;
    u_ineq.add_cmp(&SizeExpr::var(ix), CmpOp::Ne, &SizeExpr::from_usize(99))?;
    u_ineq.add_cmp(
        &SizeExpr::from_usize(4),
        CmpOp::Eq,
        &SizeExpr::from_usize(4),
    )?;
    let sol_i = u_ineq.solve()?;
    assert!(sol_i.bounds(iy).is_some());

    // UTVPI UNSAT: x + y <= 3 while x >= 2 and y >= 2:
    let mut u_utvpi_unsat = ShapeUnifier::new();
    let ux = u_utvpi_unsat.fresh_var();
    let uy = u_utvpi_unsat.fresh_var();
    u_utvpi_unsat.constrain_var_interval(ux, Interval::at_least(Int::from(2)))?;
    u_utvpi_unsat.constrain_var_interval(uy, Interval::at_least(Int::from(2)))?;
    u_utvpi_unsat.add_cmp(
        &SizeExpr::var(ux).add_expr(&SizeExpr::var(uy)),
        CmpOp::Le,
        &SizeExpr::from_usize(3),
    )?;
    assert!(matches!(
        u_utvpi_unsat.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // Constant inequality contradiction & out-of-range var & conflicting interval:
    let mut u_bad = ShapeUnifier::new();
    let bx = u_bad.fresh_var();
    assert!(
        u_bad
            .constrain_var_interval(SizeVarId(99), Interval::at_least(Int::zero()))
            .is_err()
    );
    assert!(
        u_bad
            .constrain_var_interval(bx, Interval::at_most(Int::from(-1)))
            .is_err()
    );
    u_bad.add_cmp(
        &SizeExpr::from_usize(5),
        CmpOp::Lt,
        &SizeExpr::from_usize(2),
    )?;
    assert!(matches!(
        u_bad.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // 7. Nonlinear `n * m == p` produces deterministic StructuralRefusal + ProofObligation:
    let mut u_nl = ShapeUnifier::new();
    let na = u_nl.fresh_var();
    let nb = u_nl.fresh_var();
    let nc = u_nl.fresh_var();
    let prod = SizeExpr::var(na).mul_expr(&SizeExpr::var(nb));
    assert!(u_nl.unify_size(0, &prod, &prod).is_ok()); // reflexive identity succeeds
    let nl_err = u_nl
        .unify_size(0, &prod, &SizeExpr::var(nc))
        .err()
        .ok_or("expected nonlinear refusal")?;
    assert!(matches!(
        nl_err,
        ShapeError::StructuralRefusal { ref obligation } if obligation.refusal.kind == RefusalKind::NonLinearTerm
    ));
    assert!(matches!(
        u_nl.add_cmp(&prod, CmpOp::Le, &SizeExpr::var(nc)),
        Err(ShapeError::StructuralRefusal { .. })
    ));
    let sol_nl = u_nl.solve()?;
    assert!(sol_nl.are_provably_equal(&prod, &prod)?);
    assert!(matches!(
        sol_nl.are_provably_equal(&prod, &SizeExpr::var(nc)),
        Err(ShapeError::StructuralRefusal { .. })
    ));
    assert_eq!(sol_nl.canonical_expr(&prod), prod);

    // 8. Coupled 3-var dense cycle refuses deterministically with CoupledDenseSystem:
    let mut u_dense = ShapeUnifier::new();
    let da = u_dense.fresh_var();
    let db = u_dense.fresh_var();
    let dc = u_dense.fresh_var();
    let eq1 = SizeExpr::var(da)
        .add_expr(&SizeExpr::var(db))
        .add_expr(&SizeExpr::var(dc));
    let eq2 = SizeExpr::var(da)
        .add_expr(&SizeExpr::from_usize(2).mul_expr(&SizeExpr::var(db)))
        .add_expr(&SizeExpr::from_usize(3).mul_expr(&SizeExpr::var(dc)));
    u_dense.unify_size(0, &eq1, &SizeExpr::from_usize(10))?;
    u_dense.unify_size(1, &eq2, &SizeExpr::from_usize(20))?;
    assert!(matches!(
        u_dense.solve(),
        Err(ShapeError::StructuralRefusal { obligation })
            if obligation.refusal.kind == RefusalKind::CoupledDenseSystem
    ));
    Ok(())
}

#[test]
fn domain_shape_ops_matmul_dot_norm_cross_inv_solve() -> TestRes {
    let mut u = ShapeUnifier::new();
    let r = u.fresh_var();
    let c = u.fresh_var();
    let k = u.fresh_var();
    let w = u.fresh_var();

    // 1. Exact & entrywise shapes:
    let s1 = TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(3));
    let s2 = TensorShape::matrix(SizeExpr::wildcard(w), SizeExpr::from_usize(3));
    let merged = check_entrywise_shapes(&mut u, &s1, &s2)?;
    assert_eq!(merged.static_dims(), Some(vec![Int::from(2), Int::from(3)]));
    assert!(matches!(
        unify_exact_shapes(
            &mut u,
            &s1,
            &TensorShape::vector(SizeExpr::from_usize(2)),
            "exact"
        ),
        Err(ShapeError::RankMismatch {
            expected: 2,
            actual: 1,
            ..
        })
    ));
    assert!(matches!(
        check_entrywise_shapes(
            &mut u,
            &s1,
            &TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(4)),
        ),
        Err(ShapeError::DimensionMismatch { axis: 1, .. })
    ));

    // 2. matmul arbitrary rank: (r, c) x (c, k) -> (r, k), rank-3 x rank-2 -> rank-3, rank-0 rejected:
    let a = TensorShape::matrix(SizeExpr::var(r), SizeExpr::var(c));
    let b = TensorShape::matrix(SizeExpr::var(c), SizeExpr::var(k));
    let (ab, contracted) = check_matmul_shapes(&mut u, &a, &b)?;
    assert_eq!(ab.rank(), 2);
    assert_eq!(contracted, SizeExpr::var(c));
    let t3 = TensorShape::new(vec![
        ShapeAxis::unnamed(SizeExpr::from_usize(4)),
        ShapeAxis::unnamed(SizeExpr::from_usize(2)),
        ShapeAxis::unnamed(SizeExpr::from_usize(5)),
    ])?;
    let m2 = TensorShape::matrix(SizeExpr::from_usize(5), SizeExpr::from_usize(6));
    let (t3_out, _) = check_matmul_shapes(&mut u, &t3, &m2)?;
    assert_eq!(
        t3_out.static_dims(),
        Some(vec![Int::from(4), Int::from(2), Int::from(6)])
    );
    assert!(matches!(
        check_matmul_shapes(&mut u, &TensorShape::scalar(), &m2),
        Err(ShapeError::RankTooLow { op: "matmul", .. })
    ));
    assert!(matches!(
        check_matmul_shapes(&mut u, &m2, &TensorShape::scalar()),
        Err(ShapeError::RankTooLow { op: "matmul", .. })
    ));

    // 3. dot & norm:
    assert_eq!(check_dot_shapes(&mut u, &s1, &s2)?, TensorShape::scalar());
    assert!(matches!(
        check_dot_shapes(&mut u, &TensorShape::scalar(), &TensorShape::scalar()),
        Err(ShapeError::RankTooLow { op: "dot", .. })
    ));
    assert_eq!(check_norm_shape(&s1)?, TensorShape::scalar());
    assert!(matches!(
        check_norm_shape(&TensorShape::scalar()),
        Err(ShapeError::RankTooLow { op: "norm", .. })
    ));

    // 4. cross: strictly 3 and 7 by Hurwitz's theorem (including affine proof of 3 and wildcard -> 7):
    let mut uc = ShapeUnifier::new();
    let v3 = TensorShape::vector(SizeExpr::from_usize(3));
    let v7 = TensorShape::vector(SizeExpr::from_usize(7));
    let v4 = TensorShape::vector(SizeExpr::from_usize(4));
    assert_eq!(
        check_cross_shapes(&mut uc, &v3, &v3)?.static_dims(),
        Some(vec![Int::from(3)])
    );
    let cw = uc.fresh_var();
    assert_eq!(
        check_cross_shapes(&mut uc, &TensorShape::vector(SizeExpr::wildcard(cw)), &v7)?
            .static_dims(),
        Some(vec![Int::from(7)])
    );
    let cn = uc.fresh_var();
    uc.unify_size(0, &SizeExpr::var(cn), &SizeExpr::from_usize(2))?;
    let c_expr = SizeExpr::var(cn).add_expr(&SizeExpr::from_usize(1)); // 2 + 1 == 3
    assert_eq!(
        check_cross_shapes(
            &mut uc,
            &TensorShape::vector(c_expr.clone()),
            &TensorShape::vector(c_expr)
        )?
        .static_dims(),
        Some(vec![Int::from(3)])
    );
    assert!(matches!(
        check_cross_shapes(&mut uc, &v4, &v4),
        Err(ShapeError::CrossDimensionInvalid { .. })
    ));
    assert!(matches!(
        check_cross_shapes(&mut uc, &s1, &v3),
        Err(ShapeError::RankMismatch {
            expected: 1,
            actual: 2,
            context: "cross"
        })
    ));
    assert!(matches!(
        check_cross_shapes(&mut uc, &v3, &s1),
        Err(ShapeError::RankMismatch {
            expected: 1,
            actual: 2,
            context: "cross"
        })
    ));
    let free_v = uc.fresh_var();
    assert!(matches!(
        check_cross_shapes(
            &mut uc,
            &TensorShape::vector(SizeExpr::var(free_v)),
            &TensorShape::vector(SizeExpr::var(free_v))
        ),
        Err(ShapeError::CrossDimensionInvalid { .. })
    ));

    // 5. inv & solve (2D and 4D 2m-level operators):
    let mut ui = ShapeUnifier::new();
    let sq2 = TensorShape::matrix(SizeExpr::from_usize(3), SizeExpr::from_usize(3));
    assert_eq!(
        check_inv_shape(&mut ui, &sq2)?.static_dims(),
        Some(vec![Int::from(3), Int::from(3)])
    );
    let sq4 = TensorShape::new(vec![
        ShapeAxis::unnamed(SizeExpr::from_usize(2)),
        ShapeAxis::unnamed(SizeExpr::from_usize(3)),
        ShapeAxis::unnamed(SizeExpr::from_usize(2)),
        ShapeAxis::unnamed(SizeExpr::from_usize(3)),
    ])?;
    assert_eq!(
        check_inv_shape(&mut ui, &sq4)?.static_dims(),
        Some(vec![Int::from(2), Int::from(3), Int::from(2), Int::from(3)])
    );
    assert!(matches!(
        check_inv_shape(&mut ui, &TensorShape::vector(SizeExpr::from_usize(3))),
        Err(ShapeError::NonInvertibleRank { op: "inv", rank: 1 })
    ));
    assert!(matches!(
        check_inv_shape(&mut ui, &s1),
        Err(ShapeError::DimensionMismatch { axis: 0, .. })
    ));

    let rhs_vec = TensorShape::vector(SizeExpr::from_usize(3));
    assert_eq!(
        check_solve_shapes(&mut ui, &sq2, &rhs_vec)?.static_dims(),
        Some(vec![Int::from(3)])
    );
    let rhs_mat = TensorShape::matrix(SizeExpr::from_usize(3), SizeExpr::from_usize(5));
    assert_eq!(
        check_solve_shapes(&mut ui, &sq2, &rhs_mat)?.static_dims(),
        Some(vec![Int::from(3), Int::from(5)])
    );
    assert!(matches!(
        check_solve_shapes(&mut ui, &v3, &v3),
        Err(ShapeError::NonInvertibleRank {
            op: "solve",
            rank: 1
        })
    ));
    assert!(matches!(
        check_solve_shapes(&mut ui, &sq4, &v3),
        Err(ShapeError::RankTooLow {
            op: "solve",
            min_rank: 2,
            actual: 1
        })
    ));
    Ok(())
}

#[test]
fn coverage_edge_paths_expr_uf_utvpi_linear_and_ops() -> TestRes {
    // 1. expr.rs edges: positive multi-term Display (" + "), affine sub_expr, const * NonLinear:
    let v0 = SizeVarId(0);
    let v1 = SizeVarId(1);
    assert_eq!(
        format!("{}", AffineSize::var(v0).add(&AffineSize::var(v1))),
        "s0 + s1"
    );
    assert_eq!(
        SizeExpr::var(v0).sub_expr(&SizeExpr::var(v1)).to_string(),
        "s0 - s1"
    );
    let nl = SizeExpr::var(v0).mul_expr(&SizeExpr::var(v1));
    assert!(SizeExpr::from_usize(2).mul_expr(&nl).is_nonlinear());
    assert!(nl.mul_expr(&SizeExpr::from_usize(2)).is_nonlinear());

    // 2. offset_uf.rs + unify.rs edges: redundant union, rank[rx] < rank[ry], path compression,
    //    sync_uf_bounds empty intersection, unify_size(0, x, x), add_cmp(Wildcard),
    //    are_provably_equal(unconstrained x, y) -> Ok(false):
    let mut u = ShapeUnifier::new();
    let a = u.fresh_var();
    let b = u.fresh_var();
    let c = u.fresh_var();
    let d = u.fresh_var();
    let z = u.fresh_var();
    u.unify_size(0, &SizeExpr::var(a), &SizeExpr::var(a))?; // diff.is_zero()
    u.unify_size(
        0,
        &SizeExpr::var(a),
        &SizeExpr::var(b).add_expr(&SizeExpr::from_usize(1)),
    )?;
    u.unify_size(
        0,
        &SizeExpr::var(a),
        &SizeExpr::var(b).add_expr(&SizeExpr::from_usize(1)),
    )?; // redundant consistent
    u.unify_size(
        0,
        &SizeExpr::var(c),
        &SizeExpr::var(d).add_expr(&SizeExpr::from_usize(1)),
    )?;
    u.unify_size(
        0,
        &SizeExpr::var(b),
        &SizeExpr::var(c).add_expr(&SizeExpr::from_usize(1)),
    )?;
    u.unify_size(
        0,
        &SizeExpr::var(z),
        &SizeExpr::var(a).add_expr(&SizeExpr::from_usize(2)),
    )?; // rank[z] < rank[root(a)]
    let w = u.fresh_var();
    u.add_cmp(&SizeExpr::Wildcard(w), CmpOp::Le, &SizeExpr::from_usize(10))?;
    let sol = u.solve()?;
    assert!(!sol.are_provably_equal(&SizeExpr::var(a), &SizeExpr::var(w))?);
    assert!(sol.are_provably_equal(
        &SizeExpr::var(z),
        &SizeExpr::var(d).add_expr(&SizeExpr::from_usize(5))
    )?);

    // sync_uf_bounds empty intersection: x == y, x <= 2, y >= 5 -> Unsat:
    let mut u_empty = ShapeUnifier::new();
    let ex = u_empty.fresh_var();
    let ey = u_empty.fresh_var();
    u_empty.constrain_var_interval(
        ex,
        Interval::closed(Bound::Finite(Int::zero()), Bound::Finite(Int::from(2))),
    )?;
    u_empty.constrain_var_interval(ey, Interval::at_least(Int::from(5)))?;
    u_empty.unify_size(0, &SizeExpr::var(ex), &SizeExpr::var(ey))?;
    assert!(matches!(
        u_empty.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // 3. unify_solve.rs edges: UTVPI Eq/Lt/Gt + linear-then-UTVPI re-run + linear Unsat + Ne violation:
    let mut u_mix = ShapeUnifier::new();
    let p = u_mix.fresh_var();
    let q = u_mix.fresh_var();
    let r = u_mix.fresh_var();
    u_mix.unify_size(
        0,
        &SizeExpr::from_usize(2).mul_expr(&SizeExpr::var(p)),
        &SizeExpr::from_usize(6),
    )?; // linear: p == 3
    u_mix.unify_size(
        1,
        &SizeExpr::var(p).add_expr(&SizeExpr::var(q)),
        &SizeExpr::from_usize(5),
    )?; // UTVPI Eq: q == 2
    u_mix.add_cmp(
        &SizeExpr::var(q).add_expr(&SizeExpr::var(r)),
        CmpOp::Lt,
        &SizeExpr::from_usize(10),
    )?; // UTVPI Lt
    u_mix.add_cmp(
        &SizeExpr::var(q).add_expr(&SizeExpr::var(r)),
        CmpOp::Gt,
        &SizeExpr::from_usize(2),
    )?; // UTVPI Gt
    u_mix.add_cmp(&SizeExpr::var(p), CmpOp::Ne, &SizeExpr::var(q))?; // UTVPI Ne skip -> linear
    let sol_mix = u_mix.solve()?;
    assert_eq!(
        sol_mix.resolved_const(&SizeExpr::var(p)),
        Some(Int::from(3))
    );
    assert_eq!(
        sol_mix.resolved_const(&SizeExpr::var(q)),
        Some(Int::from(2))
    );

    // Pure UTVPI with zero linear constraints (hits !has_linear -> Ok(false)):
    let mut u_utvpi_only = ShapeUnifier::new();
    let ua = u_utvpi_only.fresh_var();
    let ub = u_utvpi_only.fresh_var();
    u_utvpi_only.unify_size(
        0,
        &SizeExpr::var(ua).add_expr(&SizeExpr::var(ub)),
        &SizeExpr::from_usize(4),
    )?;
    assert!(u_utvpi_only.solve().is_ok());

    // 3-var linear Unsat (x + y + z == 5 with x >= 3, y >= 3):
    let mut u_lin_unsat = ShapeUnifier::new();
    let la = u_lin_unsat.fresh_var();
    let lb = u_lin_unsat.fresh_var();
    let lc = u_lin_unsat.fresh_var();
    u_lin_unsat.constrain_var_interval(la, Interval::at_least(Int::from(3)))?;
    u_lin_unsat.constrain_var_interval(lb, Interval::at_least(Int::from(3)))?;
    u_lin_unsat.unify_size(
        0,
        &SizeExpr::var(la)
            .add_expr(&SizeExpr::var(lb))
            .add_expr(&SizeExpr::var(lc)),
        &SizeExpr::from_usize(5),
    )?;
    assert!(matches!(
        u_lin_unsat.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // verify_solved_singletons catches violated multi-var Ne (x == 3, y == 3, x != y):
    let mut u_ne = ShapeUnifier::new();
    let nx = u_ne.fresh_var();
    let ny = u_ne.fresh_var();
    u_ne.unify_size(0, &SizeExpr::var(nx), &SizeExpr::from_usize(3))?;
    u_ne.unify_size(1, &SizeExpr::var(ny), &SizeExpr::from_usize(3))?;
    u_ne.add_cmp(&SizeExpr::var(nx), CmpOp::Ne, &SizeExpr::var(ny))?;
    assert!(matches!(
        u_ne.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    // 4. ops.rs edges: non-const lhs + const rhs in unify_exact_shapes & check_matmul_shapes:
    let mut uo = ShapeUnifier::new();
    let vn = uo.fresh_var();
    let s_var = TensorShape::matrix(SizeExpr::var(vn), SizeExpr::var(vn));
    let s_con = TensorShape::matrix(SizeExpr::from_usize(4), SizeExpr::from_usize(4));
    let unified = unify_exact_shapes(&mut uo, &s_var, &s_con, "var-const")?;
    assert_eq!(
        unified.static_dims(),
        Some(vec![Int::from(4), Int::from(4)])
    );
    let (_, contracted) = check_matmul_shapes(&mut uo, &s_var, &s_con)?;
    assert_eq!(contracted.as_const(), Some(&Int::from(4)));

    // 5. ops.rs negative-extent error propagation across all ops (lhs + rhs):
    let neg_s = TensorShape {
        axes: vec![ShapeAxis::unnamed(SizeExpr::Affine(AffineSize::constant(
            Int::from(-1),
        )))],
    };
    let ok_v = TensorShape::vector(SizeExpr::from_usize(3));
    assert!(unify_exact_shapes(&mut uo, &neg_s, &ok_v, "neg-l").is_err());
    assert!(unify_exact_shapes(&mut uo, &ok_v, &neg_s, "neg-r").is_err());
    assert!(check_matmul_shapes(&mut uo, &neg_s, &ok_v).is_err());
    assert!(check_matmul_shapes(&mut uo, &ok_v, &neg_s).is_err());
    assert!(check_norm_shape(&neg_s).is_err());
    assert!(check_cross_shapes(&mut uo, &neg_s, &ok_v).is_err());
    assert!(check_cross_shapes(&mut uo, &ok_v, &neg_s).is_err());
    assert!(check_inv_shape(&mut uo, &neg_s).is_err());
    assert!(check_solve_shapes(&mut uo, &neg_s, &ok_v).is_err());
    assert!(check_solve_shapes(&mut uo, &s_con, &neg_s).is_err());

    // 6. unify.rs collapsed equality contradiction, singleton bound conflict, and collapsed ineqs:
    let mut uc1 = ShapeUnifier::new();
    let x1 = uc1.fresh_var();
    let y1 = uc1.fresh_var();
    let z1 = uc1.fresh_var();
    uc1.unify_size(
        0,
        &SizeExpr::var(x1),
        &SizeExpr::var(y1).add_expr(&SizeExpr::from_usize(1)),
    )?;
    uc1.unify_size(
        1,
        &SizeExpr::var(y1),
        &SizeExpr::var(z1).add_expr(&SizeExpr::from_usize(1)),
    )?;
    let collapsed = SizeExpr::var(x1)
        .add_expr(&SizeExpr::var(z1))
        .sub_expr(&SizeExpr::from_usize(2).mul_expr(&SizeExpr::var(y1)));
    uc1.unify_size(2, &collapsed, &SizeExpr::from_usize(5))?;
    assert!(matches!(
        uc1.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    let mut uc2 = ShapeUnifier::new();
    let x2 = uc2.fresh_var();
    uc2.constrain_var_interval(x2, Interval::at_least(Int::from(5)))?;
    uc2.unify_size(
        0,
        &SizeExpr::from_usize(2).mul_expr(&SizeExpr::var(x2)),
        &SizeExpr::from_usize(6),
    )?;
    assert!(matches!(
        uc2.solve(),
        Err(ShapeError::UnsatConstraints { .. })
    ));

    let mut uc3 = ShapeUnifier::new();
    let x3 = uc3.fresh_var();
    let y3 = uc3.fresh_var();
    uc3.unify_size(
        0,
        &SizeExpr::var(x3),
        &SizeExpr::var(y3).add_expr(&SizeExpr::from_usize(2)),
    )?;
    let diff3 = SizeExpr::var(x3).sub_expr(&SizeExpr::var(y3));
    uc3.add_cmp(&diff3, CmpOp::Le, &SizeExpr::from_usize(5))?;
    uc3.add_cmp(&diff3, CmpOp::Eq, &SizeExpr::from_usize(2))?;
    uc3.add_cmp(&diff3, CmpOp::Ne, &SizeExpr::from_usize(0))?;
    uc3.add_cmp(&diff3, CmpOp::Ge, &SizeExpr::from_usize(1))?;
    uc3.add_cmp(&diff3, CmpOp::Gt, &SizeExpr::from_usize(0))?;
    assert!(uc3.solve().is_ok());

    // 7. unify_solve.rs: (false, true) diff(y, x) + all eval_cmp_zero arms on pinned singletons:
    let mut us = ShapeUnifier::new();
    let sx = us.fresh_var();
    let sy = us.fresh_var();
    us.add_cmp(
        &SizeExpr::var(sy).sub_expr(&SizeExpr::var(sx)),
        CmpOp::Le,
        &SizeExpr::from_usize(3),
    )?;
    us.unify_size(0, &SizeExpr::var(sx), &SizeExpr::from_usize(3))?;
    us.unify_size(1, &SizeExpr::var(sy), &SizeExpr::from_usize(4))?;
    let sum_xy = SizeExpr::var(sx).add_expr(&SizeExpr::var(sy));
    us.add_cmp(&sum_xy, CmpOp::Lt, &SizeExpr::from_usize(10))?;
    us.add_cmp(&sum_xy, CmpOp::Le, &SizeExpr::from_usize(7))?;
    us.add_cmp(&sum_xy, CmpOp::Eq, &SizeExpr::from_usize(7))?;
    us.add_cmp(&sum_xy, CmpOp::Ge, &SizeExpr::from_usize(7))?;
    us.add_cmp(&sum_xy, CmpOp::Gt, &SizeExpr::from_usize(5))?;
    us.add_cmp(&sum_xy, CmpOp::Ne, &SizeExpr::from_usize(9))?;
    let sol_s = us.solve()?;
    assert_eq!(sol_s.resolved_const(&sum_xy), Some(Int::from(7)));

    // Unpinned 2-var UTVPI Lt / Gt / diff(y, x) coverage:
    let mut u_utv = ShapeUnifier::new();
    let ux1 = u_utv.fresh_var();
    let ux2 = u_utv.fresh_var();
    let s12 = SizeExpr::var(ux1).add_expr(&SizeExpr::var(ux2));
    u_utv.add_cmp(&s12, CmpOp::Lt, &SizeExpr::from_usize(10))?;
    u_utv.add_cmp(&s12, CmpOp::Gt, &SizeExpr::from_usize(2))?;
    u_utv.add_cmp(
        &SizeExpr::var(ux2).sub_expr(&SizeExpr::var(ux1)),
        CmpOp::Le,
        &SizeExpr::from_usize(3),
    )?;
    assert!(u_utv.solve().is_ok());
    Ok(())
}

#[test]
fn round2_gcd_unsat_multihop_fixpoint_and_derived_uf_equivalences() -> TestRes {
    // 1a. UNSAT parity/GCD equations must be rejected as UnsatConstraints (never Ok!):
    for (c1, c2, rhs_c) in [(2usize, -2i64, 1usize), (2, 2, 5), (3, 6, 4)] {
        let mut u = ShapeUnifier::new();
        let x = u.fresh_var();
        let y = u.fresh_var();
        let lhs = if c2 < 0 {
            SizeExpr::from_usize(c1).mul_expr(&SizeExpr::var(x))
        } else {
            SizeExpr::from_usize(c1)
                .mul_expr(&SizeExpr::var(x))
                .add_expr(&SizeExpr::from_usize(c2 as usize).mul_expr(&SizeExpr::var(y)))
        };
        let rhs = if c2 < 0 {
            SizeExpr::from_usize((-c2) as usize)
                .mul_expr(&SizeExpr::var(y))
                .add_expr(&SizeExpr::from_usize(rhs_c))
        } else {
            SizeExpr::from_usize(rhs_c)
        };
        u.unify_size(0, &lhs, &rhs)?;
        assert!(
            matches!(u.solve(), Err(ShapeError::UnsatConstraints { .. })),
            "expected Unsat for ({c1}, {c2}, {rhs_c})"
        );
    }

    // 1b. Multi-hop UTVPI <-> Linear UNSAT chain (both fixed w==0 and UTVPI w+v==0):
    //     w + v == 0 (=> w == 0), x + w == 3 (=> x == 3), 2*x == y (=> y == 6),
    //     y + z == 7 (=> z == 1), 2*z == k (=> k == 2), k >= 5 -> UNSAT!
    for use_utvpi_seed in [false, true] {
        let mut u = ShapeUnifier::new();
        let w = u.fresh_var();
        let x = u.fresh_var();
        let y = u.fresh_var();
        let z = u.fresh_var();
        let k = u.fresh_var();
        if use_utvpi_seed {
            let v = u.fresh_var();
            u.unify_size(
                0,
                &SizeExpr::var(w).add_expr(&SizeExpr::var(v)),
                &SizeExpr::from_usize(0),
            )?;
        } else {
            u.unify_size(0, &SizeExpr::var(w), &SizeExpr::from_usize(0))?;
        }
        u.unify_size(
            1,
            &SizeExpr::var(x).add_expr(&SizeExpr::var(w)),
            &SizeExpr::from_usize(3),
        )?;
        u.unify_size(
            2,
            &SizeExpr::from_usize(2).mul_expr(&SizeExpr::var(x)),
            &SizeExpr::var(y),
        )?;
        u.unify_size(
            3,
            &SizeExpr::var(y).add_expr(&SizeExpr::var(z)),
            &SizeExpr::from_usize(7),
        )?;
        u.unify_size(
            4,
            &SizeExpr::from_usize(2).mul_expr(&SizeExpr::var(z)),
            &SizeExpr::var(k),
        )?;
        u.constrain_var_interval(k, Interval::at_least(Int::from(5)))?;
        assert!(
            matches!(u.solve(), Err(ShapeError::UnsatConstraints { .. })),
            "multi-hop UTVPI<->Linear UNSAT must fail (use_utvpi_seed={use_utvpi_seed})"
        );
    }

    // 1c. Derived unit-difference equivalences preserved in OffsetUnionFind:
    //     (i) a == c, a + b == c + d => are_provably_equal(b, d) == true
    let mut u1 = ShapeUnifier::new();
    let (a, b, c, d) = (
        u1.fresh_var(),
        u1.fresh_var(),
        u1.fresh_var(),
        u1.fresh_var(),
    );
    u1.unify_size(0, &SizeExpr::var(a), &SizeExpr::var(c))?;
    u1.unify_size(
        1,
        &SizeExpr::var(a).add_expr(&SizeExpr::var(b)),
        &SizeExpr::var(c).add_expr(&SizeExpr::var(d)),
    )?;
    let sol1 = u1.solve()?;
    assert!(sol1.are_provably_equal(&SizeExpr::var(b), &SizeExpr::var(d))?);

    //     (ii) a == 2, a + b == c + 2 => are_provably_equal(b, c) == true
    let mut u2 = ShapeUnifier::new();
    let (a2, b2, c2) = (u2.fresh_var(), u2.fresh_var(), u2.fresh_var());
    u2.unify_size(0, &SizeExpr::var(a2), &SizeExpr::from_usize(2))?;
    u2.unify_size(
        1,
        &SizeExpr::var(a2).add_expr(&SizeExpr::var(b2)),
        &SizeExpr::var(c2).add_expr(&SizeExpr::from_usize(2)),
    )?;
    let sol2 = u2.solve()?;
    assert!(sol2.are_provably_equal(&SizeExpr::var(b2), &SizeExpr::var(c2))?);

    //     (iii) 2*x == 2*y + 4 => are_provably_equal(x, y + 2) == true
    let mut u3 = ShapeUnifier::new();
    let (x3, y3) = (u3.fresh_var(), u3.fresh_var());
    u3.unify_size(
        0,
        &SizeExpr::from_usize(2).mul_expr(&SizeExpr::var(x3)),
        &SizeExpr::from_usize(2)
            .mul_expr(&SizeExpr::var(y3))
            .add_expr(&SizeExpr::from_usize(4)),
    )?;
    let sol3 = u3.solve()?;
    assert!(sol3.are_provably_equal(
        &SizeExpr::var(x3),
        &SizeExpr::var(y3).add_expr(&SizeExpr::from_usize(2))
    )?);
    Ok(())
}
