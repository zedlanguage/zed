//! Edge-case, soundness, De Morgan, DNF anti-OOM cap, and 10,000-deep
//! stack-safety integration tests for `where` refinements (`design/04-02 §1.2, §3.4`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    E_WHERE_FORWARD_REF, E_WHERE_INVALID_PREDICATE, E_WHERE_REFINEMENT_UNPROVED, ImplicationStore,
    InterfaceContract, InterfaceFieldContract, OpaqueAtomId, OpaqueFormula, RefinedType,
    RefinementScope, WhereBinOp, WhereExpr, WhereUnaryOp, are_refined_disjoint,
    check_refine_coercion, check_refined_subtype, compute_opaque_atom_id, derive_outer_bound,
    normalize_where_refinement, refined_cover_base, validate_interface_defaults,
    validate_refinement_scope,
};
use zed_domains::{
    Congruence, FiniteSet, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16,
    IntDomain, Interval,
};
use zed_hash::{FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_types::{FloatDomain, TypeArena, TypeId, is_subtype};

type TestRes = Result<(), Box<dyn Error>>;
type W = WhereExpr;
type B = WhereBinOp;

fn bin(op: B, l: W, r: W) -> W {
    W::Binary(op, Box::new(l), Box::new(r))
}
fn not(e: W) -> W {
    W::Unary(WhereUnaryOp::Not, Box::new(e))
}
fn neg(e: W) -> W {
    W::Unary(WhereUnaryOp::Neg, Box::new(e))
}
fn lit(n: i64) -> W {
    W::IntLit(Int::from(n))
}
fn var(v: SymId) -> W {
    W::Var(v)
}
fn len(v: SymId) -> W {
    W::Len(Box::new(W::Var(v)))
}
fn norm(
    a: &mut TypeArena,
    i: &Interner,
    base: TypeId,
    b: SymId,
    e: &W,
) -> Result<RefinedType, Box<dyn Error>> {
    normalize_where_refinement(a, i, base, b, e, Span::synthetic())
        .map_err(|d| format!("{d:?}").into())
}

#[test]
fn where_refine_edges_demorgan_float_ops_opaque_dnf_and_deep_stack_safety() -> TestRes {
    let mut a = TypeArena::new();
    let (int_ty, bool_ty, f64_ty, str_ty, never_ty) =
        (a.int_ty, a.bool_ty, a.f64_ty, a.str_ty, a.never);
    let mut i = Interner::new();
    let (x, y, f_tag, fn_s) = (i.intern("x"), i.intern("y"), i.intern("f"), i.intern("chk"));
    let (span, mut st) = (Span::synthetic(), ImplicationStore::new());
    let d1 = Hasher::with_domain("e.1").finish();

    // `WhereBinOp::{negate_cmp, flip_cmp}` exhaustive checks.
    assert_eq!(B::And.negate_cmp(), None);
    assert_eq!(B::And.flip_cmp(), None);
    assert_eq!(B::Eq.flip_cmp(), Some(B::Eq));
    assert_eq!(B::Ne.flip_cmp(), Some(B::Ne));
    assert_eq!(B::Lt.flip_cmp(), Some(B::Gt));
    assert_eq!(B::Ge.flip_cmp(), Some(B::Le));

    // `BoolLit`, `Or`, negated `And`/`Or` (De Morgan), empty branches, and partial-overlap `Union`.
    assert_eq!(norm(&mut a, &i, int_ty, x, &W::BoolLit(true))?.base, int_ty);
    assert!(norm(&mut a, &i, int_ty, x, &W::BoolLit(false))?.is_provably_empty(&a));
    let iv_ge1 = a.int_interval(Interval::at_least(Int::one()));
    let or_emp = bin(B::Or, W::BoolLit(false), bin(B::Ge, var(x), lit(1)));
    assert_eq!(norm(&mut a, &i, int_ty, x, &or_emp)?.base, iv_ge1);
    let or_emp_r = bin(B::Or, bin(B::Ge, var(x), lit(1)), W::BoolLit(false));
    assert_eq!(norm(&mut a, &i, int_ty, x, &or_emp_r)?.base, iv_ge1);
    let dm_and = not(bin(
        B::And,
        bin(B::Ge, var(x), lit(0)),
        bin(B::Le, var(x), lit(5)),
    ));
    let dm_or = not(bin(
        B::Or,
        bin(B::Lt, var(x), lit(0)),
        bin(B::Gt, var(x), lit(5)),
    ));
    let r_dm_and = norm(&mut a, &i, int_ty, x, &dm_and)?;
    let r_dm_or = norm(&mut a, &i, int_ty, x, &dm_or)?;
    assert!(are_refined_disjoint(&a, &st, &r_dm_and, &r_dm_or)?);
    let str_or = bin(
        B::Or,
        bin(B::Le, len(x), lit(1)),
        bin(B::Ge, len(x), lit(3)),
    );
    assert!(norm(&mut a, &i, str_ty, x, &str_or)?.len_domain.is_some());
    let str_or_mix = bin(B::Or, bin(B::Le, len(x), lit(1)), W::BoolLit(true));
    assert!(
        norm(&mut a, &i, str_ty, x, &str_or_mix)?
            .len_domain
            .is_none()
    );

    // Partial-overlap `Union` narrowing (`int | bool` with `x >= 0`, `is int[0..]`, `!(is int[0..])`).
    let ib = a.union([int_ty, bool_ty]);
    let nn_int = a.int_interval(Interval::at_least(Int::zero()));
    let r_ib_pos = norm(&mut a, &i, ib, x, &bin(B::Ge, var(x), lit(0)))?;
    let r_ib_neg = norm(
        &mut a,
        &i,
        ib,
        x,
        &not(W::IsType {
            target: Box::new(var(x)),
            ty: nn_int,
        }),
    )?;
    assert!(are_refined_disjoint(&a, &st, &r_ib_pos, &r_ib_neg)?);
    // `check_refine_coercion` error propagation, `opaque && !opaque -> never`, and two distinct outer bounds.
    let m0 = bin(B::Eq, bin(B::Mod, var(x), lit(0)), lit(0));
    assert_eq!(
        check_refine_coercion(&mut a, &mut i, int_ty, x, &m0, span)
            .expect_err("m0")
            .code
            .0,
        E_WHERE_INVALID_PREDICATE
    );
    assert!(!norm(&mut a, &i, int_ty, x, &bin(B::Add, var(x), lit(1)))?.is_transparent());
    assert!(
        !norm(
            &mut a,
            &i,
            int_ty,
            x,
            &bin(B::Eq, bin(B::Mod, var(x), var(y)), lit(1))
        )?
        .is_transparent()
    );
    assert!(
        !norm(
            &mut a,
            &i,
            int_ty,
            x,
            &bin(B::Eq, lit(1), bin(B::Mod, var(x), var(y)))
        )?
        .is_transparent()
    );
    assert!(
        !norm(
            &mut a,
            &i,
            str_ty,
            x,
            &bin(B::Eq, var(x), W::StrLit("abc".into()))
        )?
        .is_transparent()
    );
    let sq_2 = bin(B::Mul, var(x), var(x));
    let r_two_ob = norm(
        &mut a,
        &i,
        int_ty,
        x,
        &bin(
            B::And,
            bin(B::Lt, sq_2.clone(), lit(100)),
            bin(B::Le, sq_2, lit(25)),
        ),
    )?;
    assert_eq!(r_two_ob.derived_outer_bounds.len(), 2);
    let op_call = W::Call {
        callee_name: fn_s,
        callee_digest: d1,
        args: vec![var(x)],
    };
    assert!(
        norm(
            &mut a,
            &i,
            int_ty,
            x,
            &bin(B::And, op_call.clone(), not(op_call.clone()))
        )?
        .is_provably_empty(&a)
    );
    // `refined_cover_base` with asymmetric `len_domain` and opaque complement failing base coverage.
    let r_op_pos = norm(&mut a, &i, nn_int, x, &op_call)?;
    let r_op_neg = norm(&mut a, &i, nn_int, x, &not(op_call))?;
    assert!(!refined_cover_base(&mut a, &r_op_pos, &r_op_neg, int_ty)?);
    let s_ge1_cov = norm(&mut a, &i, str_ty, x, &bin(B::Ge, len(x), lit(1)))?;
    assert!(refined_cover_base(
        &mut a,
        &RefinedType::unrefined(str_ty),
        &s_ge1_cov,
        str_ty
    )?);

    // Length comparisons: `len == 3`, `len != -1`, `len < 0`, pre-bounded array meet & empty meet, `and` combos.
    assert!(
        norm(&mut a, &i, str_ty, x, &bin(B::Eq, len(x), lit(3)))?
            .len_domain
            .is_some()
    );
    assert!(
        norm(&mut a, &i, str_ty, x, &bin(B::Ne, len(x), lit(-1)))?
            .len_domain
            .is_some()
    );
    assert!(norm(&mut a, &i, str_ty, x, &bin(B::Lt, len(x), lit(0)))?.is_provably_empty(&a));
    let d15 = IntDomain::reduce(Interval::from_i64(1, 5), Congruence::top(), None).ok_or("d")?;
    let arr_1 = a.array_len(int_ty, d15);
    assert!(!norm(&mut a, &i, arr_1, x, &bin(B::Le, len(x), lit(3)))?.is_provably_empty(&a));
    assert!(norm(&mut a, &i, arr_1, x, &bin(B::Ge, len(x), lit(9)))?.is_provably_empty(&a));
    let arr_u = a.array(int_ty);
    assert!(
        norm(
            &mut a,
            &i,
            arr_u,
            x,
            &bin(
                B::And,
                bin(B::Ge, len(x), lit(5)),
                bin(B::Le, len(x), lit(2))
            )
        )?
        .is_provably_empty(&a)
    );
    assert!(
        !norm(
            &mut a,
            &i,
            arr_u,
            x,
            &bin(B::And, bin(B::Ge, len(x), lit(1)), W::BoolLit(true))
        )?
        .is_provably_empty(&a)
    );
    assert!(
        !norm(
            &mut a,
            &i,
            arr_u,
            x,
            &bin(B::And, W::BoolLit(true), bin(B::Ge, len(x), lit(1)))
        )?
        .is_provably_empty(&a)
    );
    assert!(
        !norm(
            &mut a,
            &i,
            arr_u,
            x,
            &bin(B::And, W::BoolLit(true), W::BoolLit(true))
        )?
        .is_provably_empty(&a)
    );
    assert!(
        norm(
            &mut a,
            &i,
            str_ty,
            x,
            &bin(B::And, bin(B::Ge, len(x), lit(1)), W::BoolLit(true))
        )?
        .len_domain
        .is_some()
    );
    assert!(
        norm(
            &mut a,
            &i,
            str_ty,
            x,
            &bin(B::And, W::BoolLit(true), bin(B::Ge, len(x), lit(1)))
        )?
        .len_domain
        .is_some()
    );

    // Float comparisons across all 6 operators + affine edge fallbacks (`0 * x`, `x / 2`).
    let f2 = W::FloatLit(CanonF64::new(2.0));
    for op in [B::Eq, B::Ne, B::Lt, B::Le, B::Gt, B::Ge] {
        assert!(norm(&mut a, &i, f64_ty, x, &bin(op, var(x), f2.clone()))?.is_transparent());
    }
    let zero_x = bin(B::Le, bin(B::Mul, lit(0), var(x)), lit(5));
    assert!(!norm(&mut a, &i, int_ty, x, &zero_x)?.is_transparent());
    let div_x = bin(B::Le, bin(B::Div, var(x), lit(2)), lit(5));
    assert!(!norm(&mut a, &i, int_ty, x, &div_x)?.is_transparent());
    let neg_mod = bin(B::Eq, bin(B::Mod, var(x), lit(4)), lit(-1));
    assert!(norm(&mut a, &i, int_ty, x, &neg_mod)?.is_provably_empty(&a));

    // Opaque hashing over ALL `WhereExpr` variants + HC4 edge cases.
    let all_vars = W::Call {
        callee_name: fn_s,
        callee_digest: d1,
        args: vec![
            var(y),
            W::FloatLit(CanonF64::new(1.5)),
            W::BoolLit(true),
            W::StrLit("hi".into()),
            W::AtomLit(f_tag),
            neg(not(len(x))),
            W::Field(Box::new(var(x)), f_tag),
            W::InRange {
                target: Box::new(var(y)),
                lo: Int::zero(),
                hi: Int::one(),
                inclusive: true,
            },
            W::InSet {
                target: Box::new(var(y)),
                elems: vec![Int::zero(), Int::one()],
            },
            W::IsType {
                target: Box::new(var(y)),
                ty: int_ty,
            },
        ],
    };
    let h_all = compute_opaque_atom_id(&all_vars, x, &a, &i);
    assert_eq!(h_all, compute_opaque_atom_id(&all_vars, x, &a, &i));
    let sc_ok = RefinementScope {
        self_binder: x,
        earlier_names: FastHashSet::default(),
        later_names: FastHashSet::default(),
    };
    validate_refinement_scope(&all_vars, &sc_ok, &i, span).map_err(|d| format!("{d:?}"))?;

    let sq = bin(B::Mul, var(x), var(x));
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Le, sq.clone(), lit(-1))),
        Some(never_ty)
    );
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Eq, sq.clone(), lit(-1))),
        Some(never_ty)
    );
    let z0 = a.int_singleton(Int::zero());
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Eq, sq.clone(), lit(0))),
        Some(z0)
    );
    let z_iv = a.int_interval(Interval::from_i64(0, 0));
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Lt, sq.clone(), lit(1))),
        Some(z_iv)
    );
    let m1_1 = a.int_interval(Interval::from_i64(-1, 1));
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Lt, sq.clone(), lit(2))),
        Some(m1_1)
    );
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Gt, sq.clone(), lit(4))),
        None
    );
    let r_sq_dup = norm(
        &mut a,
        &i,
        int_ty,
        x,
        &bin(
            B::And,
            bin(B::Lt, sq.clone(), lit(10)),
            bin(B::Lt, sq, lit(10)),
        ),
    )?;
    assert_eq!(r_sq_dup.derived_outer_bounds.len(), 1);

    // OpaqueFormula `Top`/`Bottom`/`Disj` lattice + `ImplicationStore` multi-hop nominal.
    let f_a = OpaqueFormula::atom(h_all, true);
    let f_na = OpaqueFormula::atom(h_all, false);
    assert!(OpaqueFormula::Bottom.and(&f_a).is_bottom());
    assert_eq!(OpaqueFormula::Bottom.or(&f_a), f_a);
    assert!(!OpaqueFormula::Top.implies(&OpaqueFormula::Bottom, &st));
    assert!(!f_a.implies(&OpaqueFormula::Bottom, &st));
    assert!(!OpaqueFormula::Top.is_disjoint(&f_a, &st));
    assert!(f_a.is_disjoint(&f_na, &st));
    assert!(!f_a.is_disjoint(&f_a, &st));
    let (g1, g2, g3) = (
        a.atom(i.intern("G1")),
        a.atom(i.intern("G2")),
        a.atom(i.intern("G3")),
    );
    st.add_nominal_implication(g1, g2);
    st.add_nominal_implication(g2, g3);
    assert!(st.implies_nominal(g1, g3));
    assert!(st.implies_nominal(g1, g1));
    assert!(!st.implies_nominal(g3, g1));

    // Subtype + disjoint + cover edge branches.
    check_refined_subtype(
        &a,
        &i,
        &st,
        &RefinedType::unrefined(never_ty),
        &RefinedType::unrefined(int_ty),
        span,
    )
    .map_err(|f| format!("{f:?}"))?;
    let s_ge1 = norm(&mut a, &i, str_ty, x, &bin(B::Ge, len(x), lit(1)))?;
    let s_ge5 = norm(&mut a, &i, str_ty, x, &bin(B::Ge, len(x), lit(5)))?;
    assert_eq!(
        check_refined_subtype(&a, &i, &st, &s_ge1, &s_ge5, span)
            .expect_err("len")
            .diag
            .code
            .0,
        E_WHERE_REFINEMENT_UNPROVED
    );
    assert!(are_refined_disjoint(
        &a,
        &st,
        &RefinedType::unrefined(never_ty),
        &s_ge1
    )?);
    assert!(are_refined_disjoint(
        &a,
        &st,
        &RefinedType::unrefined(int_ty),
        &RefinedType::unrefined(bool_ty)
    )?);
    assert!(refined_cover_base(&mut a, &s_ge1, &s_ge5, never_ty)?);
    let r_op = norm(&mut a, &i, int_ty, x, &all_vars)?;
    assert!(!refined_cover_base(&mut a, &r_op, &r_op, int_ty)?);
    let s_le2 = norm(&mut a, &i, str_ty, x, &bin(B::Le, len(x), lit(2)))?;
    let s_ge3 = norm(&mut a, &i, str_ty, x, &bin(B::Ge, len(x), lit(3)))?;
    let s_ge0 = norm(&mut a, &i, str_ty, x, &bin(B::Ge, len(x), lit(0)))?;
    let s_3_5 = norm(
        &mut a,
        &i,
        str_ty,
        x,
        &bin(
            B::And,
            bin(B::Ge, len(x), lit(3)),
            bin(B::Le, len(x), lit(5)),
        ),
    )?;
    assert!(refined_cover_base(&mut a, &s_ge3, &s_le2, str_ty)?);
    assert!(refined_cover_base(&mut a, &s_ge0, &s_le2, str_ty)?);
    assert!(!refined_cover_base(&mut a, &s_ge1, &s_ge3, str_ty)?);
    assert!(!refined_cover_base(&mut a, &s_le2, &s_3_5, str_ty)?);
    let mut s_even_len = s_ge0;
    s_even_len.len_domain = IntDomain::reduce(
        Interval::at_least(Int::zero()),
        Congruence::new(Int::from(2i64), Int::zero()),
        None,
    );
    assert!(!refined_cover_base(&mut a, &s_even_len, &s_ge3, str_ty)?);

    // 10,000-deep `WhereExpr` stack safety across scope validation, normalization, hashing, and iterative `Drop`.
    let mut deep = bin(B::Ge, var(x), lit(0));
    for _ in 0..10_000 {
        deep = not(not(deep));
    }
    validate_refinement_scope(&deep, &sc_ok, &i, span).map_err(|d| format!("{d:?}"))?;
    let r_deep = norm(&mut a, &i, int_ty, x, &deep)?;
    assert_eq!(r_deep.base, a.int_interval(Interval::at_least(Int::zero())));
    let _ = compute_opaque_atom_id(&deep, x, &a, &i);
    drop(deep);

    // Soundness & anti-OOM regressions:
    // (1) `(x == 0) || isPrime(x)` MUST NOT erase `isPrime(x)` (must reject `x = 4`)!
    let r_z_or_p = norm(
        &mut a,
        &i,
        int_ty,
        x,
        &bin(
            B::Or,
            bin(B::Eq, var(x), lit(0)),
            W::Call {
                callee_name: fn_s,
                callee_digest: d1,
                args: vec![var(x)],
            },
        ),
    )?;
    assert!(!r_z_or_p.is_transparent());
    let four = RefinedType::unrefined(a.int_singleton(Int::from(4i64)));
    assert!(check_refined_subtype(&a, &i, &st, &four, &r_z_or_p, span).is_err());
    // (2) `(s::len <= 1 || s::len >= 3)` MUST stay opaque so `len == 2` is not silently accepted!
    let r_str_gap = norm(
        &mut a,
        &i,
        str_ty,
        x,
        &bin(
            B::Or,
            bin(B::Le, len(x), lit(1)),
            bin(B::Ge, len(x), lit(3)),
        ),
    )?;
    assert!(!r_str_gap.is_transparent());
    // (3) Same-base opaque disjunction `P || !P` STILL collapses to `Top`!
    let op_same = W::Call {
        callee_name: fn_s,
        callee_digest: d1,
        args: vec![var(x)],
    };
    assert!(
        norm(
            &mut a,
            &i,
            int_ty,
            x,
            &bin(B::Or, op_same.clone(), not(op_same.clone()))
        )?
        .is_transparent()
    );
    // (4) `refined_cover_base` rejects one-sided opaque `(x == 0)` vs `isPrime(x)`, opaque+len, and cross-carrier!
    let r_eq0 = norm(&mut a, &i, int_ty, x, &bin(B::Eq, var(x), lit(0)))?;
    let r_p = norm(&mut a, &i, int_ty, x, &op_same)?;
    assert!(!refined_cover_base(&mut a, &r_eq0, &r_p, int_ty)?);
    assert!(!refined_cover_base(&mut a, &r_p, &r_eq0, int_ty)?);
    let r_str_p = norm(
        &mut a,
        &i,
        str_ty,
        x,
        &bin(B::And, bin(B::Ge, len(x), lit(1)), op_same.clone()),
    )?;
    let r_str_np = norm(
        &mut a,
        &i,
        str_ty,
        x,
        &bin(B::And, bin(B::Ge, len(x), lit(1)), not(op_same)),
    )?;
    assert!(!refined_cover_base(&mut a, &r_str_p, &r_str_np, str_ty)?);
    let int_or_str = a.union([int_ty, str_ty]);
    assert!(!refined_cover_base(
        &mut a,
        &RefinedType::unrefined(int_ty),
        &s_ge1,
        int_or_str
    )?);
    assert!(!refined_cover_base(
        &mut a,
        &s_ge1,
        &RefinedType::unrefined(int_ty),
        int_or_str
    )?);
    // (5) Anti-OOM DNF cap: 20 chained `(P_i || Q_i)` conjuncts + 70 disjuncts finish instantly with symmetric collapse!
    let mut big_and = OpaqueFormula::Top;
    let mut big_or = OpaqueFormula::Bottom;
    for k in 0..70u64 {
        let mut h1 = Hasher::with_domain("cap.p");
        h1.write_u64(k);
        let d_p = OpaqueAtomId(h1.finish());
        let mut h2 = Hasher::with_domain("cap.q");
        h2.write_u64(k);
        let d_q = OpaqueAtomId(h2.finish());
        let pair = OpaqueFormula::atom(d_p, true).or(&OpaqueFormula::atom(d_q, true));
        if k < 20 {
            big_and = big_and.and(&pair);
        }
        big_or = big_or.or(&OpaqueFormula::atom(d_p, true));
    }
    assert!(!big_and.is_top() && !big_and.is_bottom());
    assert!(!big_or.is_top() && !big_or.is_bottom());
    // Symmetry of `collapse_formula_atom` when `cs1 > cs2`:
    assert_eq!(big_and.and(&big_or), big_or.and(&big_and));
    Ok(())
}

#[test]
fn round2_regressions_ieee_floats_finite_cover_non_int_hc4_and_linear_contracts() -> TestRes {
    let mut a = TypeArena::new();
    let (f64_ty, f32_ty, f16_ty, bf16_ty, rat_ty, int_ty, str_ty) = (
        a.f64_ty, a.f32_ty, a.f16_ty, a.bf16_ty, a.rat_ty, a.int_ty, a.str_ty,
    );
    let mut i = Interner::new();
    let x = i.intern("x");
    let (span, st) = (Span::synthetic(), ImplicationStore::new());

    // Finding 1: Bit-exact IEEE 754 float refinements (`!=`, `<`, `>`, `<=`, `>=`, `==`, NaN, ±0.0, ±Inf, f32/f16/bf16).
    let f64_p0 = a.float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        0.0,
    ))));
    let f64_n0 = a.float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        -0.0,
    ))));
    let f64_1 = a.float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        1.0,
    ))));
    let f64_m1 = a.float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        -1.0,
    ))));
    let f64_nan = a.float(FloatDomain::F64(FloatInterval64::nan_only()));

    let r_ne0 = norm(
        &mut a,
        &i,
        f64_ty,
        x,
        &bin(B::Ne, var(x), W::FloatLit(CanonF64::new(0.0))),
    )?;
    assert!(!is_subtype(&a, f64_p0, r_ne0.base)? && !is_subtype(&a, f64_n0, r_ne0.base)?);
    assert!(is_subtype(&a, f64_1, r_ne0.base)? && is_subtype(&a, f64_nan, r_ne0.base)?);

    let r_not_ne0 = norm(
        &mut a,
        &i,
        f64_ty,
        x,
        &not(bin(B::Ne, var(x), W::FloatLit(CanonF64::new(0.0)))),
    )?;
    assert!(is_subtype(&a, f64_p0, r_not_ne0.base)? && is_subtype(&a, f64_n0, r_not_ne0.base)?);
    assert!(!is_subtype(&a, f64_1, r_not_ne0.base)? && !is_subtype(&a, f64_nan, r_not_ne0.base)?);

    let r_lt1 = norm(
        &mut a,
        &i,
        f64_ty,
        x,
        &bin(B::Lt, var(x), W::FloatLit(CanonF64::new(1.0))),
    )?;
    let r_not_lt1 = norm(
        &mut a,
        &i,
        f64_ty,
        x,
        &not(bin(B::Lt, var(x), W::FloatLit(CanonF64::new(1.0)))),
    )?;
    assert!(!is_subtype(&a, f64_1, r_lt1.base)? && is_subtype(&a, f64_p0, r_lt1.base)?);
    assert!(is_subtype(&a, f64_1, r_not_lt1.base)? && is_subtype(&a, f64_nan, r_not_lt1.base)?);
    assert!(are_refined_disjoint(&a, &st, &r_lt1, &r_not_lt1)?);
    assert!(refined_cover_base(&mut a, &r_lt1, &r_not_lt1, f64_ty)?);

    let r_lt0 = norm(
        &mut a,
        &i,
        f64_ty,
        x,
        &bin(B::Lt, var(x), W::FloatLit(CanonF64::new(0.0))),
    )?;
    let r_not_lt0 = norm(
        &mut a,
        &i,
        f64_ty,
        x,
        &not(bin(B::Lt, var(x), W::FloatLit(CanonF64::new(0.0)))),
    )?;
    assert!(!is_subtype(&a, f64_n0, r_lt0.base)? && is_subtype(&a, f64_m1, r_lt0.base)?);
    assert!(
        is_subtype(&a, f64_n0, r_not_lt0.base)?
            && is_subtype(&a, f64_p0, r_not_lt0.base)?
            && is_subtype(&a, f64_nan, r_not_lt0.base)?
    );

    // `NaN`, `±0.0`, `±Inf` endpoints on `f64`.
    assert!(
        norm(
            &mut a,
            &i,
            f64_ty,
            x,
            &bin(B::Eq, var(x), W::FloatLit(CanonF64::new(f64::NAN)))
        )?
        .is_provably_empty(&a)
    );
    assert_eq!(
        norm(
            &mut a,
            &i,
            f64_ty,
            x,
            &bin(B::Ne, var(x), W::FloatLit(CanonF64::new(f64::NAN)))
        )?
        .base,
        f64_ty
    );
    assert!(
        norm(
            &mut a,
            &i,
            f64_ty,
            x,
            &bin(B::Lt, var(x), W::FloatLit(CanonF64::new(f64::NEG_INFINITY)))
        )?
        .is_provably_empty(&a)
    );
    assert!(
        norm(
            &mut a,
            &i,
            f64_ty,
            x,
            &bin(B::Gt, var(x), W::FloatLit(CanonF64::new(f64::INFINITY)))
        )?
        .is_provably_empty(&a)
    );
    assert!(
        !norm(
            &mut a,
            &i,
            f64_ty,
            x,
            &bin(B::Le, var(x), W::FloatLit(CanonF64::new(0.0)))
        )?
        .is_provably_empty(&a)
    );
    assert!(
        !norm(
            &mut a,
            &i,
            f64_ty,
            x,
            &bin(B::Gt, var(x), W::FloatLit(CanonF64::new(0.0)))
        )?
        .is_provably_empty(&a)
    );
    assert!(
        !norm(
            &mut a,
            &i,
            f64_ty,
            x,
            &bin(B::Ge, var(x), W::FloatLit(CanonF64::new(0.0)))
        )?
        .is_provably_empty(&a)
    );

    // `f32`, `f16`, `bf16` + non-representable `f64` cuts (`0.1`, `1e-300`, `-1e-300`) + non-float opaque fallback!
    let f32_n0 = a.float(FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(
        -0.0,
    ))));
    let f32_m1 = a.float(FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(
        -1.0,
    ))));
    let f32_p1 = a.float(FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(
        1.0,
    ))));
    let r_f32_ge0 = norm(
        &mut a,
        &i,
        f32_ty,
        x,
        &bin(B::Ge, var(x), W::FloatLit(CanonF64::new(0.0))),
    )?;
    assert!(
        !r_f32_ge0.is_provably_empty(&a)
            && is_subtype(&a, f32_n0, r_f32_ge0.base)?
            && !is_subtype(&a, f32_m1, r_f32_ge0.base)?
    );
    let r_f32_nlt0 = norm(
        &mut a,
        &i,
        f32_ty,
        x,
        &not(bin(B::Lt, var(x), W::FloatLit(CanonF64::new(0.0)))),
    )?;
    assert!(
        r_f32_nlt0.base != f32_ty
            && is_subtype(&a, f32_n0, r_f32_nlt0.base)?
            && !is_subtype(&a, f32_m1, r_f32_nlt0.base)?
    );
    assert!(
        norm(
            &mut a,
            &i,
            f32_ty,
            x,
            &bin(B::Eq, var(x), W::FloatLit(CanonF64::new(0.1)))
        )?
        .is_provably_empty(&a)
    );
    let r_f32_sub_p = norm(
        &mut a,
        &i,
        f32_ty,
        x,
        &bin(B::Lt, var(x), W::FloatLit(CanonF64::new(1e-300))),
    )?;
    assert!(
        is_subtype(&a, f32_n0, r_f32_sub_p.base)? && !is_subtype(&a, f32_p1, r_f32_sub_p.base)?
    );
    let r_f32_sub_n = norm(
        &mut a,
        &i,
        f32_ty,
        x,
        &bin(B::Gt, var(x), W::FloatLit(CanonF64::new(-1e-300))),
    )?;
    assert!(
        is_subtype(&a, f32_n0, r_f32_sub_n.base)? && !is_subtype(&a, f32_m1, r_f32_sub_n.base)?
    );
    // Compound `f32` subtype (`f32 \ {-1.0}`), `f16`, `bf16`, and non-float (`int` w/ float lit -> opaque).
    let f32_sub = a.diff(f32_ty, f32_m1);
    let r_f32_sub = norm(
        &mut a,
        &i,
        f32_sub,
        x,
        &bin(B::Ge, var(x), W::FloatLit(CanonF64::new(0.0))),
    )?;
    assert!(is_subtype(&a, f32_p1, r_f32_sub.base)?);
    let f16_1 = a.float(FloatDomain::F16(FloatInterval16::singleton(
        CanonF16::from_f64(1.0),
    )));
    let bf16_1 = a.float(FloatDomain::Bf16(FloatIntervalBf16::singleton(
        CanonBf16::from_f64(1.0),
    )));
    let r_f16 = norm(
        &mut a,
        &i,
        f16_ty,
        x,
        &bin(B::Ge, var(x), W::FloatLit(CanonF64::new(0.0))),
    )?;
    assert!(is_subtype(&a, f16_1, r_f16.base)?);
    let r_bf16 = norm(
        &mut a,
        &i,
        bf16_ty,
        x,
        &bin(B::Ge, var(x), W::FloatLit(CanonF64::new(0.0))),
    )?;
    assert!(is_subtype(&a, bf16_1, r_bf16.base)?);
    let r_int_flt = norm(
        &mut a,
        &i,
        int_ty,
        x,
        &not(bin(B::Lt, var(x), W::FloatLit(CanonF64::new(0.0)))),
    )?;
    assert!(!r_int_flt.is_transparent() && r_int_flt.base == int_ty);

    // Finding 3a: `refined_cover_base` rejects gapped `FiniteSet` `{0, 1, 10}` + `[11..]` (missing `2..=9`)!
    let fs_len = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([
            Int::zero(),
            Int::one(),
            Int::from(10i64),
        ])),
    )
    .ok_or("fs_len")?;
    let ge11_len = IntDomain::reduce(
        Interval::at_least(Int::from(11i64)),
        Congruence::top(),
        None,
    )
    .ok_or("ge11")?;
    let r_str_fs = RefinedType {
        base: str_ty,
        opaque: OpaqueFormula::Top,
        len_domain: Some(fs_len),
        derived_outer_bounds: Vec::new(),
    };
    let r_str_ge11 = RefinedType {
        base: str_ty,
        opaque: OpaqueFormula::Top,
        len_domain: Some(ge11_len),
        derived_outer_bounds: Vec::new(),
    };
    assert!(!refined_cover_base(&mut a, &r_str_fs, &r_str_ge11, str_ty)?);

    // Finding 3b: Non-`Int` HC4 `x * x < 100` on `rat` and `f64` stays non-empty with opaque atom retained!
    let sq_lt = bin(B::Lt, bin(B::Mul, var(x), var(x)), lit(100));
    let r_rat_sq = norm(&mut a, &i, rat_ty, x, &sq_lt)?;
    assert!(
        !r_rat_sq.is_provably_empty(&a)
            && r_rat_sq.base == rat_ty
            && !r_rat_sq.is_transparent()
            && r_rat_sq.derived_outer_bounds.is_empty()
    );
    let r_f64_sq = norm(&mut a, &i, f64_ty, x, &sq_lt)?;
    assert!(
        !r_f64_sq.is_provably_empty(&a) && r_f64_sq.base == f64_ty && !r_f64_sq.is_transparent()
    );

    // Finding 4: `validate_interface_defaults` scales linearly over 500 predicated fields and still rejects forward refs!
    let field_syms: Vec<SymId> = (0..500).map(|k| i.intern(&format!("f_{k}"))).collect();
    let fields: Vec<InterfaceFieldContract> = field_syms
        .iter()
        .enumerate()
        .map(|(k, &sym)| InterfaceFieldContract {
            name: sym,
            ty: RefinedType::unrefined(int_ty),
            required_facets: Vec::new(),
            default_ty: None,
            default_facets: Vec::new(),
            field_pred: Some(if k == 0 {
                bin(B::Ge, var(sym), lit(0))
            } else {
                bin(B::Ge, var(sym), var(field_syms[k - 1]))
            }),
            is_erased: false,
            span,
        })
        .collect();
    let mut big_iface = InterfaceContract {
        name: i.intern("BigIface"),
        fields,
        invariants: Vec::new(),
        span,
    };
    validate_interface_defaults(&a, &i, &st, &big_iface).map_err(|ds| format!("{ds:?}"))?;
    big_iface.fields[100].field_pred = Some(bin(B::Lt, var(field_syms[100]), var(field_syms[499])));
    let fwd_errs =
        validate_interface_defaults(&a, &i, &st, &big_iface).expect_err("forward ref at 100->499");
    assert!(fwd_errs.iter().any(|d| d.code.0 == E_WHERE_FORWARD_REF));
    Ok(())
}
