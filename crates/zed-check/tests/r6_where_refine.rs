//! End-to-end integration tests for transparent and opaque `where` refinements,
//! HC4 outer bounds, subtyping repair menus, scope ordering, and structural
//! interface contracts (`design/04-01 §1, §4.2.7`, `design/04-02 §1.2, §3.4`,
//! `design/04-06 §9`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    E_INTERFACE_CONTRACT_VIOLATION, E_WHERE_ALWAYS_FAILING, E_WHERE_FORWARD_REF,
    E_WHERE_INVALID_PREDICATE, E_WHERE_REFINEMENT_UNPROVED, ImplicationStore, InterfaceContract,
    InterfaceFieldContract, OpaqueAtom, ProviderField, ProviderModel, RefineCoercionOutcome,
    RefinedType, RefinementScope, RepairKind, WhereBinOp, WhereExpr, WhereUnaryOp,
    are_refined_disjoint, check_provider_conformance, check_refine_coercion, check_refined_subtype,
    compute_opaque_atom_id, derive_outer_bound, normalize_where_refinement, refined_cover_base,
    validate_interface_defaults, validate_refinement_scope,
};
use zed_domains::{Congruence, FiniteSet, IntDomain, Interval};
use zed_hash::{FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_types::{FacetArg, FacetRegistry, TypeArena, TypeId, is_disjoint, is_equiv, is_subtype};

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
fn transparent_where_refinements_normalize_identically_to_domains() -> TestRes {
    let mut a = TypeArena::new();
    let (int_ty, bool_ty, f64_ty, str_ty) = (a.int_ty, a.bool_ty, a.f64_ty, a.str_ty);
    let mut i = Interner::new();
    let (x, av, ok_s, err_s) = (
        i.intern("x"),
        i.intern("a"),
        i.intern("ok"),
        i.intern("err"),
    );
    let (span, st) = (Span::synthetic(), ImplicationStore::new());

    // `(x: int where x >= 0 && x < 10)` == exact `TypeId` of `int[0..<10]`.
    let p010 = bin(
        B::And,
        bin(B::Ge, var(x), lit(0)),
        bin(B::Lt, var(x), lit(10)),
    );
    let r010 = norm(&mut a, &i, int_ty, x, &p010)?;
    let exp010 = a.int_interval(Interval::from_i64(0, 9));
    assert!(r010.is_transparent() && r010.base == exp010);

    // `(a: int where a != 0)` and `(a: int where a == 0)` are disjoint and cover `int`.
    let r_nz = norm(&mut a, &i, int_ty, av, &bin(B::Ne, var(av), lit(0)))?;
    let r_z = norm(&mut a, &i, int_ty, av, &bin(B::Eq, var(av), lit(0)))?;
    assert!(are_refined_disjoint(&a, &st, &r_nz, &r_z)?);
    assert!(refined_cover_base(&mut a, &r_nz, &r_z, int_ty)?);
    assert!(is_disjoint(&a, r_nz.base, r_z.base)?);
    let u = a.union([r_nz.base, r_z.base]);
    assert!(is_equiv(&a, u, int_ty)?);

    // Modular congruences: `x mod 4 == 1`, flipped, negated, impossible rem, `m <= 0` rejected.
    let m_ex = bin(B::Eq, bin(B::Mod, var(x), lit(4)), lit(1));
    let r_mod = norm(&mut a, &i, int_ty, x, &m_ex)?;
    let r_flip = norm(
        &mut a,
        &i,
        int_ty,
        x,
        &bin(B::Eq, lit(1), bin(B::Mod, var(x), lit(4))),
    )?;
    assert_eq!(r_mod.base, r_flip.base);
    let r_nmod = norm(&mut a, &i, int_ty, x, &not(m_ex))?;
    assert!(are_refined_disjoint(&a, &st, &r_mod, &r_nmod)?);
    assert!(refined_cover_base(&mut a, &r_mod, &r_nmod, int_ty)?);
    let r_bad = norm(
        &mut a,
        &i,
        int_ty,
        x,
        &bin(B::Eq, bin(B::Mod, var(x), lit(4)), lit(7)),
    )?;
    assert!(r_bad.is_provably_empty(&a));
    let m0 = bin(B::Eq, bin(B::Mod, var(x), lit(0)), lit(0));
    assert_eq!(
        normalize_where_refinement(&mut a, &i, int_ty, x, &m0, span)
            .expect_err("m=0")
            .code
            .0,
        E_WHERE_INVALID_PREDICATE
    );

    // Range, finite set, `is U`, bool/atom equality, linear affine, and IEEE-754 floats.
    let rng = W::InRange {
        target: Box::new(var(x)),
        lo: Int::from(0i64),
        hi: Int::from(10i64),
        inclusive: false,
    };
    assert_eq!(norm(&mut a, &i, int_ty, x, &rng)?.base, exp010);
    let rng_i = W::InRange {
        target: Box::new(var(x)),
        lo: Int::from(0i64),
        hi: Int::from(9i64),
        inclusive: true,
    };
    assert_eq!(norm(&mut a, &i, int_ty, x, &rng_i)?.base, exp010);
    let set_ex = W::InSet {
        target: Box::new(var(x)),
        elems: vec![Int::from(2i64), Int::from(4i64)],
    };
    let r_set = norm(&mut a, &i, int_ty, x, &set_ex)?;
    assert!(is_subtype(&a, r_set.base, exp010)?);

    let (ok_t, err_t) = (a.atom(ok_s), a.atom(err_s));
    let res_t = a.union([ok_t, err_t]);
    let not_err = not(W::IsType {
        target: Box::new(var(x)),
        ty: err_t,
    });
    assert_eq!(norm(&mut a, &i, res_t, x, &not_err)?.base, ok_t);
    assert_eq!(
        norm(&mut a, &i, res_t, x, &bin(B::Eq, W::AtomLit(ok_s), var(x)))?.base,
        ok_t
    );
    assert_eq!(
        norm(
            &mut a,
            &i,
            bool_ty,
            x,
            &bin(B::Eq, var(x), W::BoolLit(true))
        )?
        .base,
        a.bool_true
    );

    // Affine linear integer predicates.
    let aff = bin(
        B::And,
        bin(
            B::Le,
            bin(B::Add, bin(B::Mul, lit(2), var(x)), lit(1)),
            lit(9),
        ),
        bin(B::Ge, neg(bin(B::Sub, var(x), lit(1))), lit(-3)),
    );
    let iv_le4 = a.int_interval(Interval::at_most(Int::from(4i64)));
    assert_eq!(norm(&mut a, &i, int_ty, x, &aff)?.base, iv_le4);
    assert!(
        norm(
            &mut a,
            &i,
            int_ty,
            x,
            &bin(B::Eq, bin(B::Mul, var(x), lit(2)), lit(5))
        )?
        .is_provably_empty(&a)
    );
    let iv_ge2 = a.int_interval(Interval::at_least(Int::from(2i64)));
    assert_eq!(
        norm(
            &mut a,
            &i,
            int_ty,
            x,
            &bin(B::Gt, bin(B::Mul, lit(2), var(x)), lit(3))
        )?
        .base,
        iv_ge2
    );
    assert_eq!(
        norm(
            &mut a,
            &i,
            int_ty,
            x,
            &bin(B::Ne, bin(B::Mul, lit(2), var(x)), lit(5))
        )?
        .base,
        int_ty
    );

    // IEEE-754 float comparison: `!(x < 1.0)` preserves NaN.
    let f1 = W::FloatLit(CanonF64::new(1.0));
    let r_flt = norm(&mut a, &i, f64_ty, x, &bin(B::Lt, var(x), f1.clone()))?;
    let r_nflt = norm(&mut a, &i, f64_ty, x, &not(bin(B::Gt, f1, var(x))))?;
    assert!(are_refined_disjoint(&a, &st, &r_flt, &r_nflt)?);
    assert!(refined_cover_base(&mut a, &r_flt, &r_nflt, f64_ty)?);

    // Length predicates on `Array` and `Utf8String`, gap-free coverage, sound `len != 5`.
    let arr_ty = a.array(int_ty);
    let r_arr = norm(
        &mut a,
        &i,
        arr_ty,
        x,
        &bin(
            B::And,
            bin(B::Ge, len(x), lit(1)),
            bin(B::Le, len(x), lit(5)),
        ),
    )?;
    let d15 = IntDomain::reduce(Interval::from_i64(1, 5), Congruence::top(), None).ok_or("d")?;
    assert_eq!(r_arr.base, a.array_len(int_ty, d15));
    let r_le2 = norm(&mut a, &i, str_ty, x, &bin(B::Le, len(x), lit(2)))?;
    let r_ge5 = norm(&mut a, &i, str_ty, x, &bin(B::Le, lit(5), len(x)))?;
    let r_ge3 = norm(&mut a, &i, str_ty, x, &bin(B::Gt, len(x), lit(2)))?;
    assert!(are_refined_disjoint(&a, &st, &r_le2, &r_ge5)?);
    assert!(!refined_cover_base(&mut a, &r_le2, &r_ge5, str_ty)?);
    assert!(refined_cover_base(&mut a, &r_le2, &r_ge3, str_ty)?);
    assert!(norm(&mut a, &i, str_ty, x, &bin(B::Ne, len(x), lit(0)))?.is_transparent());
    assert!(!norm(&mut a, &i, str_ty, x, &bin(B::Ne, len(x), lit(5)))?.is_transparent());
    let s_emp = bin(
        B::And,
        bin(B::Ge, len(x), lit(5)),
        bin(B::Lt, len(x), lit(2)),
    );
    assert!(norm(&mut a, &i, str_ty, x, &s_emp)?.is_provably_empty(&a));

    // Checked `.refine(p)` coercion: entailed, always-failing, and runtime-checked.
    let pos_ty = a.int_interval(Interval::from_i64(1, 5));
    let (ge0, lt0) = (bin(B::Ge, var(x), lit(0)), bin(B::Lt, var(x), lit(0)));
    let ok_co = check_refine_coercion(&mut a, &mut i, pos_ty, x, &ge0, span)
        .map_err(|d| format!("{d:?}"))?;
    assert!(matches!(
        ok_co,
        RefineCoercionOutcome::StaticallyEntailed { .. }
    ));
    let fail_co = check_refine_coercion(&mut a, &mut i, pos_ty, x, &lt0, span)
        .map_err(|d| format!("{d:?}"))?;
    assert!(matches!(
        fail_co,
        RefineCoercionOutcome::AlwaysFailing { ref diag } if diag.code.0 == E_WHERE_ALWAYS_FAILING
    ));
    let rt_co = check_refine_coercion(&mut a, &mut i, int_ty, x, &ge0, span)
        .map_err(|d| format!("{d:?}"))?;
    assert!(matches!(
        rt_co,
        RefineCoercionOutcome::RuntimeChecked { .. }
    ));
    Ok(())
}

#[test]
fn opaque_atoms_outer_bounds_subtyping_repairs_and_scope_order() -> TestRes {
    let mut a = TypeArena::new();
    let (int_ty, str_ty, never_ty) = (a.int_ty, a.str_ty, a.never);
    let mut i = Interner::new();
    let (p, q, x, later) = (i.intern("p"), i.intern("q"), i.intern("x"), i.intern("hi"));
    let (f_pr, f_opr, f_pos) = (
        i.intern("isPrime"),
        i.intern("isOddPrime"),
        i.intern("isPositive"),
    );
    let (d_pr, d_opr, d_pos) = (
        Hasher::with_domain("fn.isPrime").finish(),
        Hasher::with_domain("fn.isOddPrime").finish(),
        Hasher::with_domain("fn.isPositive").finish(),
    );
    let span = Span::synthetic();

    // Alpha-normalization: `(p: int where isPrime(p))` == `(q: int where isPrime(q))`.
    let cp = W::Call {
        callee_name: f_pr,
        callee_digest: d_pr,
        args: vec![var(p)],
    };
    let cq = W::Call {
        callee_name: f_pr,
        callee_digest: d_pr,
        args: vec![var(q)],
    };
    let (id_p, id_q) = (
        compute_opaque_atom_id(&cp, p, &a, &i),
        compute_opaque_atom_id(&cq, q, &a, &i),
    );
    assert_eq!(id_p, id_q);
    assert_eq!(id_p.digest(), id_p.0);
    assert!(id_p.to_string().starts_with("opaque:"));

    let r_pr = norm(&mut a, &i, int_ty, p, &cp)?;
    let r_pr_q = norm(&mut a, &i, int_ty, q, &cq)?;
    let r_npr = norm(&mut a, &i, int_ty, p, &not(cp.clone()))?;
    assert_eq!(r_pr, r_pr_q);
    let mut st = ImplicationStore::new();
    assert!(are_refined_disjoint(&a, &st, &r_pr, &r_npr)?);
    assert!(refined_cover_base(&mut a, &r_pr, &r_npr, int_ty)?);
    assert!(r_pr.opaque.and(&r_npr.opaque).is_bottom() && r_pr.opaque.or(&r_npr.opaque).is_top());
    assert!(
        !OpaqueAtom::positive_for(&mut a, &i, p, &cp)
            .negate()
            .positive
    );

    // Conservative HC4 outer bounds.
    let sq = bin(B::Mul, var(x), var(x));
    let r_sq = norm(&mut a, &i, int_ty, x, &bin(B::Lt, sq.clone(), lit(100)))?;
    let iv9 = a.int_interval(Interval::from_i64(-9, 9));
    assert_eq!(r_sq.base, iv9);
    assert_eq!(r_sq.derived_outer_bounds, vec![iv9]);
    let iv10 = a.int_interval(Interval::from_i64(-10, 10));
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Ge, lit(100), sq.clone())),
        Some(iv10)
    );
    let set5 = a.int_set(FiniteSet::from_elements([
        Int::from(-5i64),
        Int::from(5i64),
    ]));
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Eq, sq.clone(), lit(25))),
        Some(set5)
    );
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Eq, sq.clone(), lit(10))),
        Some(never_ty)
    );
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Lt, sq.clone(), lit(0))),
        Some(never_ty)
    );
    assert_eq!(
        derive_outer_bound(&mut a, x, &bin(B::Lt, sq, W::IntLit(Int::pow2(5000)))),
        None
    );

    // Transitive implication store + repair menu (never requires proof block).
    let c_opr = W::Call {
        callee_name: f_opr,
        callee_digest: d_opr,
        args: vec![var(p)],
    };
    let c_pos = W::Call {
        callee_name: f_pos,
        callee_digest: d_pos,
        args: vec![var(p)],
    };
    let r_opr = norm(&mut a, &i, int_ty, p, &c_opr)?;
    let r_pos = norm(&mut a, &i, int_ty, p, &c_pos)?;
    let fail = check_refined_subtype(&a, &i, &st, &r_opr, &r_pos, span).expect_err("unproved");
    assert_eq!(fail.diag.code.0, E_WHERE_REFINEMENT_UNPROVED);
    assert!(
        fail.repairs
            .iter()
            .any(|r| r.kind == RepairKind::RuntimeGuard)
    );
    assert!(
        fail.repairs
            .iter()
            .any(|r| r.kind == RepairKind::RefineCoercion)
    );
    assert!(
        fail.repairs
            .iter()
            .any(|r| r.kind == RepairKind::ProofBlock)
    );

    let (id_o, id_po) = (
        compute_opaque_atom_id(&c_opr, p, &a, &i),
        compute_opaque_atom_id(&c_pos, p, &a, &i),
    );
    st.add_opaque_implication(id_o, id_p);
    st.add_opaque_implication(id_p, id_po);
    st.add_opaque_implication(id_po, id_o);
    check_refined_subtype(&a, &i, &st, &r_opr, &r_pos, span).map_err(|f| format!("{f:?}"))?;
    assert!(are_refined_disjoint(&a, &st, &r_opr, &r_npr)?);

    let g_id = a.atom(i.intern("GrammarIdent"));
    st.add_nominal_implication(g_id, str_ty);
    check_refined_subtype(
        &a,
        &i,
        &st,
        &RefinedType::unrefined(g_id),
        &RefinedType::unrefined(str_ty),
        span,
    )
    .map_err(|f| format!("{f:?}"))?;

    let mut later_names = FastHashSet::default();
    later_names.insert(later);
    let sc = RefinementScope {
        self_binder: x,
        earlier_names: FastHashSet::default(),
        later_names,
    };
    assert_eq!(
        validate_refinement_scope(&bin(B::Lt, var(x), var(later)), &sc, &i, span)
            .expect_err("fwd")
            .code
            .0,
        E_WHERE_FORWARD_REF
    );
    Ok(())
}

#[test]
fn interface_contracts_defaults_and_provider_conformance() -> TestRes {
    let mut a = TypeArena::new();
    let mut i = Interner::new();
    let units = FacetRegistry::with_prelude()
        .id_by_name("units")
        .ok_or("units")?;
    let (if_s, pr_s, lo_s, hi_s) = (
        i.intern("Meter"),
        i.intern("WheelMeter"),
        i.intern("lo"),
        i.intern("hi"),
    );
    let (span, st) = (Span::synthetic(), ImplicationStore::new());
    let inv_id = compute_opaque_atom_id(&W::Field(Box::new(var(lo_s)), hi_s), lo_s, &a, &i);

    let nn = RefinedType::unrefined(a.int_interval(Interval::at_least(Int::zero())));
    let pos = RefinedType::unrefined(a.int_interval(Interval::at_least(Int::one())));
    let neg_t = RefinedType::unrefined(a.int_singleton(Int::from(-3i64)));

    let good = InterfaceContract {
        name: if_s,
        fields: vec![
            InterfaceFieldContract {
                name: lo_s,
                ty: nn.clone(),
                required_facets: vec![(units, FacetArg::Str("m".into()))],
                default_ty: Some(pos.clone()),
                default_facets: vec![(units, FacetArg::Str("m".into()))],
                field_pred: Some(bin(B::Ge, var(lo_s), lit(0))),
                is_erased: false,
                span,
            },
            InterfaceFieldContract {
                name: hi_s,
                ty: nn,
                required_facets: Vec::new(),
                default_ty: None,
                default_facets: Vec::new(),
                field_pred: Some(bin(B::Ge, var(hi_s), var(lo_s))),
                is_erased: false,
                span,
            },
        ],
        invariants: vec![("ordered".into(), inv_id)],
        span,
    };
    validate_interface_defaults(&a, &i, &st, &good).map_err(|ds| format!("{ds:?}"))?;

    let good_p = ProviderModel {
        name: pr_s,
        fields: vec![
            ProviderField {
                name: lo_s,
                ty: pos.clone(),
                facets: vec![(units, FacetArg::Str("m".into()))],
                via_ufcs_function: false,
                span,
            },
            ProviderField {
                name: hi_s,
                ty: pos,
                facets: Vec::new(),
                via_ufcs_function: true,
                span,
            },
        ],
        satisfied_invariants: vec![inv_id],
        span,
    };
    check_provider_conformance(&a, &i, &st, &good, &good_p).map_err(|ds| format!("{ds:?}"))?;

    let mut bad = good.clone();
    bad.fields[0].field_pred = Some(bin(B::Lt, var(lo_s), var(hi_s)));
    bad.fields[0].default_ty = Some(neg_t.clone());
    bad.fields[0].default_facets.clear();
    bad.fields.push(bad.fields[1].clone());
    let d_errs = validate_interface_defaults(&a, &i, &st, &bad).expect_err("bad defaults");
    assert!(d_errs.iter().any(|d| d.code.0 == E_WHERE_FORWARD_REF));
    assert!(
        d_errs
            .iter()
            .any(|d| d.code.0 == E_INTERFACE_CONTRACT_VIOLATION)
    );

    let bad_p = ProviderModel {
        name: pr_s,
        fields: vec![ProviderField {
            name: lo_s,
            ty: neg_t,
            facets: Vec::new(),
            via_ufcs_function: false,
            span,
        }],
        satisfied_invariants: Vec::new(),
        span,
    };
    let p_errs = check_provider_conformance(&a, &i, &st, &good, &bad_p).expect_err("bad provider");
    assert_eq!(p_errs.len(), 4);
    assert!(
        p_errs
            .iter()
            .all(|d| d.code.0 == E_INTERFACE_CONTRACT_VIOLATION)
    );
    Ok(())
}
