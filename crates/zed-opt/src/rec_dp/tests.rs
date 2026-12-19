//! Unit tests for `affine_solve`, `affine_wf`, and `guard` (`Wave O22A`):
//! 1D/2D/3D/4D separating hyperplanes (including 2D skewed `[2, 1]`, 3D
//! `[1, 1, 1]`, 3D skewed `[2, 1, 1]`, 4D `[1, 1, 1, 1]`, and 4D skewed
//! `[4, 3, 2, 1]`), unimodular shear `det(U) == +/-1` verification, tampered
//! certificates, slice enumeration, and exact guard quantifier elimination.

use std::error::Error;

use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueId, ZirType};

use super::affine_solve::{dot_i128, gcd_u64, gcd_u128, solve_normal, verify_normal};
use super::affine_wf::{
    AffineWavefrontError, AffineWavefrontShape, solve_affine_wavefront,
    verify_affine_wavefront_shape,
};
use super::analyze::resolve_value;
use super::guard::{CmpOp, DimRange, GuardArena, GuardCtx, GuardNode, const_int_of};

type TestRes = Result<(), Box<dyn Error>>;

fn det_exact(m: &[Vec<i64>]) -> i128 {
    match m.len() {
        1 => i128::from(m[0][0]),
        2 => i128::from(m[0][0]) * i128::from(m[1][1]) - i128::from(m[0][1]) * i128::from(m[1][0]),
        3 => {
            let minor = |c0: usize, c1: usize| {
                i128::from(m[1][c0]) * i128::from(m[2][c1])
                    - i128::from(m[1][c1]) * i128::from(m[2][c0])
            };
            i128::from(m[0][0]) * minor(1, 2) - i128::from(m[0][1]) * minor(0, 2)
                + i128::from(m[0][2]) * minor(0, 1)
        }
        4 => (0..4)
            .map(|col| {
                let sub: Vec<Vec<i64>> = m[1..]
                    .iter()
                    .map(|row| {
                        row.iter()
                            .enumerate()
                            .filter(|&(j, _)| j != col)
                            .map(|(_, &v)| v)
                            .collect()
                    })
                    .collect();
                let s = if col % 2 == 0 { 1 } else { -1 };
                s * i128::from(m[0][col]) * det_exact(&sub)
            })
            .sum(),
        _ => 0,
    }
}

fn assert_certified_shape(dims: usize, deps: &[Vec<i64>], expected_normal: &[i64]) {
    let shape = solve_affine_wavefront(dims, deps).expect("expected feasible wavefront");
    assert_eq!(shape.normal, expected_normal);
    assert!(verify_affine_wavefront_shape(&shape, deps).is_ok());
    let d = det_exact(&shape.unimodular_shear);
    assert!(
        d == 1 || d == -1,
        "expected det(U) in {{-1, +1}}, got {d} for {:?}",
        shape.unimodular_shear
    );
    assert!(shape.ring_slices() >= 2);
    for dep in deps {
        let tau = shape.skew_point(dep).expect("skew_point");
        assert!(tau.iter().all(|&c| c >= 0), "negative skew {tau:?}");
    }
}

#[test]
fn affine_wavefront_1d_and_2d_cones_and_det_pm1() {
    assert_eq!(gcd_u64(18, 24), 6);
    assert_eq!(gcd_u128(35, 49), 7);
    assert_eq!(solve_normal(0, &[]), None);
    assert_eq!(solve_normal(3, &[]), Some(vec![1, 1, 1]));
    assert_eq!(solve_normal(2, &[vec![1]]), None);
    assert_eq!(solve_normal(2, &[vec![0, 0]]), None);
    assert_eq!(dot_i128(&[1], &[1, 2]), None);
    assert_eq!(dot_i128(&[i64::MIN; 4], &[i64::MIN; 4]), None);
    assert!(!verify_normal(&[i64::MIN; 4], &[vec![i64::MIN; 4]]));

    assert_certified_shape(1, &[vec![1], vec![2]], &[1]);
    assert_certified_shape(1, &[vec![-1], vec![-3]], &[-1]);

    // 2D axis-aligned, 2D skewed [1, 0], 2D skewed [2, 1], negative [-2, -1], and cone widening.
    assert_certified_shape(2, &[vec![1, 0], vec![0, 1], vec![1, 1]], &[1, 1]);
    assert_certified_shape(2, &[vec![1, -1], vec![1, 0]], &[1, 0]);
    assert_certified_shape(2, &[vec![1, -1], vec![0, 1]], &[2, 1]);
    assert_certified_shape(2, &[vec![0, 1], vec![1, -1]], &[2, 1]);
    assert_certified_shape(2, &[vec![-1, 1], vec![0, -1]], &[-2, -1]);
    assert_certified_shape(
        2,
        &[vec![1, -1], vec![2, -2], vec![0, 1], vec![1, 0]],
        &[2, 1],
    );
    assert_certified_shape(2, &[vec![1, 1], vec![0, 1], vec![1, -1]], &[2, 1]);
    assert_certified_shape(2, &[vec![1, 2], vec![2, 1], vec![-1, 3]], &[0, 1]);
    assert_certified_shape(2, &[vec![2, -1], vec![-1, 1]], &[2, 3]);
}

#[test]
fn affine_wavefront_3d_4d_sum_and_simplex_and_box_slices() {
    // 3D axis, all-ones [1, 1, 1], negative [-1, -1, -1], sum-vector [2, 1, 1], Simplex [2, 1, 1].
    assert_certified_shape(3, &[vec![1, 0, 0], vec![1, -1, 1]], &[1, 0, 0]);
    assert_certified_shape(3, &[vec![-1, 0, 0], vec![-1, 1, -1]], &[-1, 0, 0]);
    assert_certified_shape(
        3,
        &[vec![1, 0, 0], vec![0, 1, 0], vec![0, 0, 1]],
        &[1, 1, 1],
    );
    assert_certified_shape(
        3,
        &[vec![-1, 0, 0], vec![0, -1, 0], vec![0, 0, -1]],
        &[-1, -1, -1],
    );
    assert_certified_shape(
        3,
        &[vec![1, -1, 0], vec![1, 2, 0], vec![0, 0, 1]],
        &[2, 1, 1],
    );
    assert_certified_shape(
        3,
        &[vec![1, -1, 0], vec![2, -2, 0], vec![0, 1, 0], vec![0, 0, 1]],
        &[2, 1, 1],
    );
    // Pairwise non-coprime 3D cone exercising multi-step Euclid unimodular completion.
    assert_certified_shape(
        3,
        &[vec![2, -1, 0], vec![0, 2, -1], vec![-1, 0, 2]],
        &[1, 1, 1],
    );
    // 4D [1, 1, 1, 1] and 4D skewed [4, 3, 2, 1] via rational Simplex.
    assert_certified_shape(
        4,
        &[
            vec![1, 0, 0, 0],
            vec![0, 1, 0, 0],
            vec![0, 0, 1, 0],
            vec![0, 0, 0, 1],
        ],
        &[1, 1, 1, 1],
    );
    assert_certified_shape(
        4,
        &[
            vec![1, -1, 0, 0],
            vec![0, 1, -1, 0],
            vec![0, 0, 1, 0],
            vec![0, 0, 0, 1],
        ],
        &[3, 2, 1, 1],
    );
    assert_certified_shape(
        4,
        &[
            vec![1, -1, 0, 0],
            vec![0, 1, -1, 0],
            vec![0, 0, 1, -1],
            vec![0, 0, 0, 1],
        ],
        &[4, 3, 2, 1],
    );
}

#[test]
fn affine_wavefront_box_slices_partition_and_order_deps() {
    // Slice enumeration partitions the box and strictly orders every dependence edge.
    let deps = [vec![1, -1, 0], vec![0, 1, 0], vec![0, 0, 1]];
    let sh = solve_affine_wavefront(3, &deps).expect("3d skewed");
    let bx = [3usize, 4, 2];
    let (w_lo, w_hi) = sh.wave_bounds(&bx).expect("bounds");
    let mut count = 0usize;
    for w in w_lo..=w_hi {
        let pts = sh.slice_points(&bx, w);
        for w2 in pts.windows(2) {
            assert!(w2[0] < w2[1], "slice must be lexicographic");
        }
        for p in &pts {
            assert_eq!(sh.wave_of(p), Some(w));
            for d in &deps {
                let src = [p[0] - d[0], p[1] - d[1], p[2] - d[2]];
                if (0..3).all(|r| src[r] >= 0 && (src[r] as usize) < bx[r]) {
                    assert!(sh.wave_of(&src).expect("src wave") < w);
                }
            }
        }
        count += pts.len();
    }
    assert_eq!(count, bx[0] * bx[1] * bx[2]);
    assert_eq!(sh.wave_of(&[1, 2]), None);
    assert_eq!(sh.skew_point(&[1]), None);
    assert_eq!(sh.wave_bounds(&[3, 0, 2]), None);
    assert!(sh.slice_points(&[3, 0, 2], 0).is_empty());
}

#[test]
fn affine_wavefront_negative_controls_and_tampered_shapes_fail_closed() {
    assert_eq!(
        solve_affine_wavefront(0, &[vec![]]),
        Err(AffineWavefrontError::ZeroDims)
    );
    assert_eq!(
        solve_affine_wavefront(2, &[]),
        Err(AffineWavefrontError::NoDependences)
    );
    assert_eq!(
        solve_affine_wavefront(2, &[vec![1, 0], vec![1]]),
        Err(AffineWavefrontError::DimMismatch { index: 1 })
    );
    assert_eq!(
        solve_affine_wavefront(2, &[vec![1, 0], vec![0, 0]]),
        Err(AffineWavefrontError::ZeroDependence { index: 1 })
    );
    for (d, cyc) in [
        (1, vec![vec![1], vec![-1]]),
        (2, vec![vec![1, 2], vec![-1, -2]]),
        (2, vec![vec![1, 0], vec![0, 1], vec![0, -1]]),
        (2, vec![vec![1, 0], vec![0, 1], vec![-1, -1]]),
        (
            3,
            vec![
                vec![1, 0, 0],
                vec![0, 1, 0],
                vec![0, 0, 1],
                vec![-1, -1, -1],
            ],
        ),
        (3, vec![vec![2, 0, 0], vec![0, 1, 0], vec![0, -1, 0]]),
    ] {
        assert_eq!(
            solve_affine_wavefront(d, &cyc),
            Err(AffineWavefrontError::Infeasible)
        );
    }
}

#[test]
fn affine_wavefront_tampered_shapes_fail_closed() {
    let deps = vec![vec![1, -1], vec![0, 1]];
    let ok = solve_affine_wavefront(2, &deps).expect("2d [2, 1]");
    let mut bad_norm = ok.clone();
    bad_norm.normal = vec![4, 2];
    assert_eq!(
        verify_affine_wavefront_shape(&bad_norm, &deps),
        Err(AffineWavefrontError::BadNormal)
    );
    bad_norm.normal = vec![0, 0];
    assert!(bad_norm.slice_points(&[2, 2], 0).is_empty());
    bad_norm.normal = vec![-2, -1];
    assert_eq!(
        verify_affine_wavefront_shape(&bad_norm, &deps),
        Err(AffineWavefrontError::BadNormal)
    );

    let mut bad_sum = ok.clone();
    bad_sum.max_wave_lag += 1;
    assert_eq!(
        verify_affine_wavefront_shape(&bad_sum, &deps),
        Err(AffineWavefrontError::BadSummary)
    );

    let mut bad_uni = ok.clone();
    bad_uni.unimodular_shear = vec![vec![2, 0], vec![0, 1]];
    assert_eq!(
        verify_affine_wavefront_shape(&bad_uni, &deps),
        Err(AffineWavefrontError::NotUnimodular)
    );
    bad_uni.unimodular_shear = vec![vec![1, 2], vec![2, 4]];
    assert_eq!(
        verify_affine_wavefront_shape(&bad_uni, &deps),
        Err(AffineWavefrontError::NotUnimodular)
    );
    bad_uni.unimodular_shear = vec![vec![1]];
    assert_eq!(
        verify_affine_wavefront_shape(&bad_uni, &deps),
        Err(AffineWavefrontError::NotUnimodular)
    );

    let mut bad_skew = ok.clone();
    bad_skew.unimodular_shear = vec![vec![1, 0], vec![0, 1]];
    assert_eq!(
        verify_affine_wavefront_shape(&bad_skew, &deps),
        Err(AffineWavefrontError::NegativeSkew)
    );

    let big_shape = AffineWavefrontShape {
        dims: 4,
        normal: vec![1, 1, 1, 1],
        min_wave_step: 1,
        max_wave_lag: 1,
        is_axis_nonneg: false,
        unimodular_shear: vec![vec![i64::MIN; 4]; 4],
    };
    assert!(verify_affine_wavefront_shape(&big_shape, &[vec![i64::MIN; 4]]).is_err());
}

#[test]
fn guard_arena_decision_procedure_and_refusal_caps() {
    let mut arena = GuardArena::default();
    assert!(!arena.eval(0, &[0]));
    let f = arena.push(GuardNode::Const(false));
    let a0 = arena.push(GuardNode::Atom {
        dim: 0,
        op: CmpOp::Gt,
        c: 1,
    });
    let a1 = arena.push(GuardNode::Atom {
        dim: 0,
        op: CmpOp::Ne,
        c: 2,
    });
    let a2 = arena.push(GuardNode::Atom {
        dim: 1,
        op: CmpOp::Ge,
        c: 0,
    });
    let conj = arena.and(a0, a2);
    let disj = arena.push(GuardNode::Or(f, conj));
    let both = arena.and(disj, a1);
    assert_eq!(arena.anchor_consts(0), vec![1, 2]);
    assert!(arena.eval(both, &[3, 0]));
    assert!(!arena.eval(both, &[2, 0]));
    assert_eq!(
        arena.forall_not(both, &[DimRange::closed(5, 3), DimRange::FULL]),
        Some(true)
    );
    assert_eq!(
        arena.forall_not(both, &[DimRange::closed(0, 2), DimRange::FULL]),
        Some(true)
    );
    assert_eq!(
        arena.forall_not(both, &[DimRange::closed(0, 3), DimRange::closed(-2, 4)]),
        Some(false)
    );
    assert_eq!(
        arena.forall_holds(
            a2,
            &[
                DimRange::FULL,
                DimRange {
                    lo: Some(0),
                    hi: None
                }
            ]
        ),
        Some(true)
    );
    assert_eq!(
        arena.forall_holds(a2, &[DimRange::FULL, DimRange::closed(-1, 5)]),
        Some(false)
    );

    // Representative product > 4096 fails closed with `None`.
    let mut big = GuardArena::default();
    let mut g = big.push(GuardNode::Const(true));
    for dim in 0..5 {
        for c in [0, 2, 4] {
            let at = big.push(GuardNode::Atom {
                dim,
                op: CmpOp::Lt,
                c,
            });
            g = big.and(g, at);
        }
    }
    assert_eq!(big.forall_not(g, &[DimRange::FULL; 5]), None);
}

#[test]
fn guard_ctx_parses_flipped_comparisons_bool_gammas_and_depth_caps() -> TestRes {
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let specs = [ParamSpec::named(it.intern("x"), i_f.clone())];
    let (_fid, body, ps) = b.begin_function(it.intern("g"), &specs, true, sp)?;
    let (_, lp) = b.emit_load_param(body, 0, i_f.clone(), sp)?;
    let (_, c2) = b.emit_const(body, ConstVal::Int(Int::from(2)), i_f.clone(), sp)?;
    let (_, huge) = b.emit_const(body, ConstVal::Int(Int::from(1i64 << 42)), i_f.clone(), sp)?;
    let (_, bt) = b.emit_const(body, ConstVal::Bool(true), b_f.clone(), sp)?;

    let mut cmp_vals: Vec<ValueId> = Vec::new();
    for op in [
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
        PrimOp::Eq,
        PrimOp::Ne,
    ] {
        cmp_vals.push(b.emit_prim(body, op, &[lp, c2], b_f.clone(), sp)?.1);
        cmp_vals.push(b.emit_prim(body, op, &[c2, ps[0]], b_f.clone(), sp)?.1);
    }
    let (_, bad_huge) = b.emit_prim(body, PrimOp::Lt, &[ps[0], huge], b_f.clone(), sp)?;
    let (_, sum_v) = b.emit_prim(body, PrimOp::Add, &[ps[0], c2], i_f.clone(), sp)?;

    // Short-circuit boolean Gamma(x > 2, [false, 2 <= x]).
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bf) = b.emit_const(br0, ConstVal::Bool(false), b_f.clone(), sp)?;
    b.set_region_results(br0, &[bf])?;
    let (br1, br1_p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])?;
    let (_, in_cmp) = b.emit_prim(br1, PrimOp::Le, &[c2, br1_p[0]], b_f.clone(), sp)?;
    b.set_region_results(br1, &[in_cmp])?;
    let (gnid, g_outs) = b.emit_gamma(
        body,
        cmp_vals[4],
        &[ps[0]],
        &[br0, br1],
        std::slice::from_ref(&b_f),
        sp,
    )?;

    let (_, conj) = b.emit_prim(body, PrimOp::And, &[g_outs[0], bt], b_f.clone(), sp)?;
    let (_, disj) = b.emit_prim(body, PrimOp::Or, &[conj, cmp_vals[0]], b_f.clone(), sp)?;
    let mut deep = disj;
    for _ in 0..35 {
        deep = b.emit_prim(body, PrimOp::Not, &[deep], b_f.clone(), sp)?.1;
    }
    b.set_region_results(body, &[c2])?;
    let m = b.finish();

    let mut parent = DenseMap::with_capacity(m.regions.len());
    parent.insert(br0, (gnid, 0));
    parent.insert(br1, (gnid, 1));
    let resolve = |v: ValueId| resolve_value(&m, body, &parent, v);
    let ctx = GuardCtx {
        module: &m,
        rec_params: &[ps[0]],
        resolve: &resolve,
    };
    let mut arena = GuardArena::default();
    for &cv in &cmp_vals {
        assert!(ctx.parse(&mut arena, cv).is_some());
    }
    let root = ctx
        .parse(&mut arena, disj)
        .expect("short-circuit gamma guard");
    assert!(arena.eval(root, &[1]));
    assert!(!arena.eval(root, &[2]));
    assert!(arena.eval(root, &[4]));
    assert_eq!(const_int_of(&m, c2), Some(2));
    assert_eq!(const_int_of(&m, huge), None);
    assert_eq!(const_int_of(&m, ps[0]), None);
    assert_eq!(ctx.parse(&mut arena, c2), None);
    assert_eq!(ctx.parse(&mut arena, ps[0]), None);
    assert_eq!(ctx.parse(&mut arena, sum_v), None);
    assert_eq!(ctx.parse(&mut arena, bad_huge), None);
    assert_eq!(ctx.parse(&mut arena, deep), None);
    Ok(())
}

pub(super) fn push_r2_inner(
    b: &mut ModuleBuilder,
    ob: zed_zir::RegionId,
    [prev, cur0, n, c1, bias]: [ValueId; 5],
    var: u8,
) -> Result<ValueId, Box<dyn Error>> {
    use super::cov_a_tests::r2_pr;
    use super::lower_tests::{b_f, i_f, int_c, sp};
    let af = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (ib, ip) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(i_f()), ParamSpec::new(af.clone())],
    )?;
    let jm1 = if var == 1 {
        let m1 = int_c(b, ib, -1)?;
        r2_pr(b, ib, PrimOp::Add, &[ip[0], m1])?
    } else {
        r2_pr(b, ib, PrimOp::Sub, &[ip[0], c1])?
    };
    let up = r2_pr(b, ib, PrimOp::ArrayGet, &[prev, ip[0]])?;
    let lf = r2_pr(b, ib, PrimOp::ArrayGet, &[ip[1], jm1])?;
    let eq = b.emit_prim(ib, PrimOp::Eq, &[ip[0], c1], b_f(), sp())?.1;
    let (gf, gfp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f())])?;
    let dg_idx = if var == 2 { c1 } else { jm1 };
    let dg = r2_pr(b, gf, PrimOp::ArrayGet, &[prev, dg_idx])?;
    let s1 = r2_pr(b, gf, PrimOp::Add, &[gfp[0], lf])?;
    let s2 = r2_pr(b, gf, PrimOp::Add, &[s1, dg])?;
    b.set_region_results(gf, &[s2])?;
    let (gt, gtp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f())])?;
    let s3 = r2_pr(b, gt, PrimOp::Add, &[gtp[0], bias])?;
    b.set_region_results(gt, &[s3])?;
    let val = b.emit_gamma(ib, eq, &[up], &[gf, gt], &[i_f()], sp())?.1[0];
    let iset = b
        .emit_prim(ib, PrimOp::ArraySet, &[ip[1], ip[0], val], af, sp())?
        .1;
    let inx = r2_pr(b, ib, PrimOp::Add, &[ip[0], c1])?;
    let ic = b.emit_prim(ib, PrimOp::Le, &[inx, n], b_f(), sp())?.1;
    b.set_region_results(ib, &[ic, inx, if var == 9 { ip[1] } else { iset }])?;
    if var == 13 {
        let _ = r2_pr(b, ob, PrimOp::ArrayGet, &[prev, c1])?;
    }
    let ipred = b.emit_prim(ob, PrimOp::Ge, &[n, c1], b_f(), sp())?.1;
    super::cov_c_tests::push_1d_gt(b, ob, [ipred, c1, cur0], ib)
}
