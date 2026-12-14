//! Targeted unit tests closing `>= 96%` region, function, and line coverage on
//! `crates/zed-codegen/src/proof_taint_refine.rs`.

#![forbid(unsafe_code)]

use super::*;
use crate::proof_fold::region_preorder;
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, CpuTierSpec, DomainSummary, ElseArm, IntInterval, IntrinsicTag, ModuleBuilder,
    ParBoolOp, ParamSpec, PrimOp, TargetArch, TierVariantEntry, ZirError,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn i64_f(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn ap_dir(
    b: &mut ModuleBuilder,
    r: RegionId,
    f: FuncId,
    args: &[ValueId],
    out: &EdgeFact,
) -> Result<NodeId, ZirError> {
    b.emit_apply(
        r,
        ApplyTarget::Direct(f),
        args,
        std::slice::from_ref(out),
        sp(),
    )
    .map(|(nid, _)| nid)
}

#[test]
fn atom_bits_budget_overflow_and_type_masks() {
    let mut ab = AtomBits::default();
    assert_eq!(ab.lookup(SymId(1)), 0);
    let b1 = ab.intern(SymId(1));
    assert_eq!(b1, 1u64 << 1);
    assert_eq!(ab.intern(SymId(1)), b1);
    assert_eq!(ab.lookup(SymId(1)), b1);
    for raw in 2..=63 {
        assert_ne!(ab.intern(SymId(raw)), UNTRACKED_BIT);
    }
    assert_eq!(ab.intern(SymId(64)), UNTRACKED_BIT);

    let mut ab2 = AtomBits::default();
    assert_eq!(ab2.mask_for_type(&ZirType::Int), UNTRACKED_BIT);
    assert_eq!(ab2.mask_for_type(&ZirType::Unknown), UNTRACKED_BIT);
    assert_eq!(ab2.mask_for_type(&ZirType::Atom(None)), UNTRACKED_BIT);
    let u = ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(SymId(5))),
        ZirType::Union(vec![ZirType::Atom(Some(SymId(6)))]),
    ]);
    assert_eq!(
        ab2.mask_for_type(&u),
        ab2.lookup(SymId(5)) | ab2.lookup(SymId(6))
    );
}

#[test]
fn scalar_intrinsic_specs_and_fact_predicates_cover_all_arms() {
    for (id, expected) in [
        (IntrinsicId::BitPopcount, Some((1, false))),
        (IntrinsicId::BitClz, Some((1, false))),
        (IntrinsicId::BitCtz, Some((1, false))),
        (IntrinsicId::BitBswap, Some((1, false))),
        (IntrinsicId::BitBitreverse, Some((1, false))),
        (IntrinsicId::BitRotl, Some((2, false))),
        (IntrinsicId::BitRotr, Some((2, false))),
        (IntrinsicId::MathSqrt, Some((1, true))),
        (IntrinsicId::MathAbs, Some((1, true))),
        (IntrinsicId::MathFloor, Some((1, true))),
        (IntrinsicId::MathCeil, Some((1, true))),
        (IntrinsicId::MathTrunc, Some((1, true))),
        (IntrinsicId::MathRoundEven, Some((1, true))),
        (IntrinsicId::MathCopysign, Some((2, true))),
        (IntrinsicId::MathMinIeee, Some((2, true))),
        (IntrinsicId::MathMaxIeee, Some((2, true))),
        (IntrinsicId::MathFma, Some((3, true))),
        (IntrinsicId::SimdDotI8, None),
    ] {
        assert_eq!(scalar_intrinsic_spec(id), expected);
    }

    let (str_f, f64_f) = (EdgeFact::typed(ZirType::Str), EdgeFact::typed(ZirType::F64));
    let (raw_i, bnd_i) = (EdgeFact::typed(ZirType::Int), i64_f(-10, 10));
    assert!(!fact_matches_scalar_intrinsic(None, false));
    assert!(!fact_matches_scalar_intrinsic(Some(&str_f), false));
    assert!(fact_matches_scalar_intrinsic(Some(&f64_f), true));
    assert!(!fact_matches_scalar_intrinsic(Some(&bnd_i), true));
    assert!(fact_matches_scalar_intrinsic(Some(&bnd_i), false));
    assert!(!fact_matches_scalar_intrinsic(Some(&raw_i), false));
    assert!(!fact_matches_scalar_intrinsic(Some(&f64_f), false));

    let mut allowed = FastHashSet::default();
    allowed.insert(SymId(7));
    assert!(!atoms_within(&ZirType::Unknown, Some(&allowed)));
    assert!(!atoms_within(&ZirType::Atom(None), Some(&allowed)));
    assert!(!atoms_within(&ZirType::Atom(Some(SymId(7))), None));
    assert!(!atoms_within(
        &ZirType::Atom(Some(SymId(8))),
        Some(&allowed)
    ));
    assert!(atoms_within(
        &ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(SymId(7)))]),
        Some(&allowed)
    ));

    assert!(!is_unboxable_scalar(&str_f) && !is_unboxable_scalar(&raw_i));
    assert!(!is_unboxable_scalar(&EdgeFact::typed(ZirType::Atom(Some(
        SymId(1)
    )))));
    for ty in [ZirType::Unit, ZirType::Bool, ZirType::F32, ZirType::F64] {
        assert!(is_unboxable_scalar(&EdgeFact::typed(ty)));
    }
    assert!(is_unboxable_scalar(&bnd_i));
}

type IntrinsicFixture = (ZirModule, [FuncId; 2], [NodeId; 6]);

fn build_intrinsic_fixture() -> Result<IntrinsicFixture, Box<dyn std::error::Error>> {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let (int_f, f64_f) = (i64_f(0, 100), EdgeFact::typed(ZirType::F64));
    let (p_int, p_f64) = (ParamSpec::new(int_f.clone()), ParamSpec::new(f64_f.clone()));

    let mk_id = |b: &mut ModuleBuilder, intr: &mut Interner, nm: &str, p: &ParamSpec| {
        let (f, r, ps) = b.begin_function(intr.intern(nm), std::slice::from_ref(p), false, sp())?;
        b.set_region_results(r, &[ps[0]])?;
        Ok::<FuncId, ZirError>(f)
    };
    let f_bsw = mk_id(&mut b, &mut intr, "bsw", &p_int)?;
    let f_sq = mk_id(&mut b, &mut intr, "sq", &p_f64)?;
    let f_simd = mk_id(&mut b, &mut intr, "sm", &p_int)?;
    let f_norm = mk_id(&mut b, &mut intr, "nm", &p_int)?;

    let p_bool = ParamSpec::new(EdgeFact::typed(ZirType::Bool));
    let (f_cal, r_cal, cp) = b.begin_function(
        intr.intern("cal"),
        &[p_int, p_f64.clone(), p_bool],
        true,
        sp(),
    )?;
    let n_ok_i = ap_dir(&mut b, r_cal, f_bsw, &[cp[0]], &int_f)?;
    let n_ar = ap_dir(&mut b, r_cal, f_bsw, &[cp[0], cp[0]], &int_f)?;
    let n_out = ap_dir(
        &mut b,
        r_cal,
        f_bsw,
        &[cp[0]],
        &EdgeFact::typed(ZirType::Int),
    )?;
    let n_ok_m = ap_dir(&mut b, r_cal, f_sq, &[cp[1]], &f64_f)?;
    let _ = ap_dir(&mut b, r_cal, f_simd, &[cp[0]], &int_f)?;
    let _ = ap_dir(&mut b, r_cal, f_norm, &[cp[0]], &int_f)?;
    let (gb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb, &[cp[0]])?;
    let (g_nid, _) = b.emit_gamma(
        r_cal,
        cp[2],
        &[],
        &[gb, gb],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    b.set_region_results(r_cal, &[cp[0]])?;

    let (f_cs, r_cs, csp) =
        b.begin_function(intr.intern("cs"), std::slice::from_ref(&p_f64), true, sp())?;
    let n_cs = ap_dir(&mut b, r_cs, f_sq, &[csp[0]], &f64_f)?;
    b.set_region_results(r_cs, &[csp[0]])?;

    let (orph, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let n_or = ap_dir(&mut b, orph, f_bsw, &[cp[0]], &int_f)?;
    b.set_region_results(orph, &[cp[0]])?;

    let mut m = b.finish();
    assert!(compute_native_intrinsic_calls(&m).iter().all(|&x| !x));
    m.region_pool.extend([r_cal, RegionId(999)]);
    let start = u32::try_from(m.region_pool.len() - 2)?;
    if let Some(gn) = m.nodes.get_mut(g_nid) {
        gn.kind = NodeKind::Gamma {
            branches: IdSpan::new(start, 2),
        };
    }
    for (func, id) in [
        (f_bsw, IntrinsicId::BitBswap),
        (f_sq, IntrinsicId::MathSqrt),
        (f_simd, IntrinsicId::SimdDotI8),
    ] {
        m.intrinsics.push(IntrinsicTag { func, id });
    }
    m.cryptosafe_funcs.push(f_cs);
    Ok((m, [f_cal, f_cs], [n_ok_i, n_ar, n_out, n_ok_m, n_cs, n_or]))
}

#[test]
fn native_intrinsic_calls_tiers_and_cyclic_region_owners() -> TestRes {
    let (mut m, [f_cal, f_cs], [n_ok_i, n_ar, n_out, n_ok_m, n_cs, n_or]) =
        build_intrinsic_fixture()?;
    let ex1 = compute_native_intrinsic_calls(&m);
    assert!(ex1[n_ok_i.index()] && ex1[n_ok_m.index()]);
    assert!(!ex1[n_ar.index()] && !ex1[n_out.index()]);
    assert!(!ex1[n_cs.index()] && !ex1[n_or.index()]);

    m.cpu_tiers.push(CpuTierSpec::baseline(TargetArch::host()));
    m.cpu_tiers
        .push(CpuTierSpec::from_host_mask(TargetArch::X86_64, u64::MAX));
    m.tier_variants.extend([
        TierVariantEntry {
            base_func: f_cal,
            tier_idx: 1,
            variant_func: f_cal,
        },
        TierVariantEntry {
            base_func: f_cs,
            tier_idx: 99,
            variant_func: f_cs,
        },
        TierVariantEntry {
            base_func: f_cal,
            tier_idx: 0,
            variant_func: FuncId(999),
        },
    ]);
    assert!(caller_lowers_intrinsic_natively(
        &m,
        f_cal,
        1,
        IntrinsicId::BitPopcount
    ));
    assert!(compute_native_intrinsic_calls(&m)[n_ok_i.index()]);
    m.cpu_tiers = vec![CpuTierSpec::baseline(TargetArch::Wasm32)];
    assert!(!caller_lowers_intrinsic_natively(
        &m,
        f_cal,
        0,
        IntrinsicId::BitBswap
    ));
    Ok(())
}

#[test]
fn par_bool_inline_covers_nested_and_impure_branches() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let p_b = ParamSpec::new(bool_f.clone());
    let (fid, root, ps) = b.begin_function(
        intr.intern("pb_cov"),
        std::slice::from_ref(&p_b),
        true,
        sp(),
    )?;
    let (in_a, iap) = b.create_region(RegionKind::ParBoolBranch, std::slice::from_ref(&p_b))?;
    b.set_region_results(in_a, &[iap[0]])?;
    let (gb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ct) = b.emit_const(gb, ConstVal::Bool(true), bool_f.clone(), sp())?;
    b.set_region_results(gb, &[ct])?;

    let (out_a, oap) = b.create_region(RegionKind::ParBoolBranch, std::slice::from_ref(&p_b))?;
    let (_, gv) = b.emit_gamma(
        out_a,
        oap[0],
        &[],
        &[gb, gb],
        std::slice::from_ref(&bool_f),
        sp(),
    )?;
    let (_, ipb) = b.emit_par_bool(
        out_a,
        ParBoolOp::Or,
        false,
        &[gv[0]],
        &[in_a, in_a],
        bool_f.clone(),
        sp(),
    )?;
    b.set_region_results(out_a, &[ipb])?;
    let (n_ok, pb_ok) = b.emit_par_bool(
        root,
        ParBoolOp::And,
        false,
        &[ps[0]],
        &[out_a, in_a],
        bool_f.clone(),
        sp(),
    )?;

    let (imp_br, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, ap_o) = b.emit_apply(
        imp_br,
        ApplyTarget::Direct(fid),
        &ps,
        std::slice::from_ref(&bool_f),
        sp(),
    )?;
    b.set_region_results(imp_br, &ap_o)?;
    let (n_bad, _) = b.emit_par_bool(
        root,
        ParBoolOp::And,
        false,
        &[],
        &[imp_br, imp_br],
        bool_f,
        sp(),
    )?;
    b.set_region_results(root, &[pb_ok])?;
    let m = b.finish();
    let inl = compute_par_bool_inline(&m, &region_preorder(&m));
    assert!(inl[n_ok.index()] && !inl[n_bad.index()]);
    Ok(())
}

#[test]
fn refine_type_query_predicates_cover_all_cases() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let u_no = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Bool]));
    let u_at = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]));
    let (_, root, ps) = b.begin_function(
        intr.intern("ty_q"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
            ParamSpec::new(i64_f(0, 10)),
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
            ParamSpec::new(u_no),
            ParamSpec::new(u_at),
        ],
        true,
        sp(),
    )?;
    let (_, cf) = b.emit_const(root, ConstVal::F64(CanonF64::new(1.0)), f64_f, sp())?;
    b.set_region_results(root, &[ps[0]])?;
    let m = b.finish();

    assert!(
        is_untyped_any(&m, ps[2]) && is_untyped_any(&m, ValueId(999)) && !is_untyped_any(&m, ps[0])
    );
    assert!(
        !is_atom_union(&m, ps[3]) && is_atom_union(&m, ps[4]) && !is_atom_union(&m, ValueId(999))
    );
    assert!(is_static_bool(&m, ps[0]) && !is_static_bool(&m, ps[1]));
    assert!(is_static_gamma_selector(&m, ps[0]) && is_static_gamma_selector(&m, ps[1]));
    assert!(!is_static_gamma_selector(&m, cf) && !is_static_gamma_selector(&m, ValueId(999)));
    Ok(())
}

#[test]
fn else_uncaught_and_slot0_escape_masks_cover_every_branch() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let (int_f, str_f) = (i64_f(0, 10), EdgeFact::typed(ZirType::Str));
    let (a_c, a_u) = (SymId(11), SymId(12));
    let p_i = ParamSpec::new(int_f.clone());
    let (_, root, ps) = b.begin_function(
        intr.intern("else_m"),
        std::slice::from_ref(&p_i),
        true,
        sp(),
    )?;
    let (eb_emp, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (eb_mix, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let mix_u = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(a_c)),
        ZirType::Atom(Some(a_u)),
        ZirType::Atom(None),
        ZirType::Unknown,
    ]));
    let (_, v_mix) = b.emit_const(eb_mix, ConstVal::Int(Int::from(1)), mix_u, sp())?;
    b.set_region_results(eb_mix, &[v_mix])?;

    let (eb_ok, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let ok_u = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(a_c))]));
    let (_, v_ok) = b.emit_const(eb_ok, ConstVal::Int(Int::from(2)), ok_u, sp())?;
    b.set_region_results(eb_ok, &[v_ok])?;
    let (eh_r, _) = b.create_region(RegionKind::ElseHandler, std::slice::from_ref(&p_i))?;
    b.set_region_results(eh_r, &[ps[0]])?;
    let arms = [ElseArm {
        atom: a_c,
        handler: eh_r,
    }];
    let out_i = std::slice::from_ref(&int_f);
    let (en_ok, _) = b.emit_else_handle(root, eb_ok, &arms, None, &[], out_i, sp())?;
    let (en_str, _) = b.emit_else_handle(root, eb_ok, &arms, None, &[], &[str_f], sp())?;
    let (en_bad_b, _) = b.emit_else_handle(root, eb_mix, &arms, None, &[], out_i, sp())?;
    b.set_region_results(root, &[ps[0]])?;
    let mut m = b.finish();

    let mut ab = AtomBits::default();
    let (c_bit, u_bit) = (ab.intern(a_c), ab.intern(a_u));
    let sp_a = match m.nodes.get(en_ok).map(|n| n.kind) {
        Some(NodeKind::ElseHandle { arms, .. }) => arms,
        _ => IdSpan::EMPTY,
    };
    assert_eq!(else_body_uncaught_fact_mask(&m, eb_emp, sp_a, &mut ab), 0);
    let m_mix = else_body_uncaught_fact_mask(&m, eb_mix, sp_a, &mut ab);
    assert_eq!(m_mix & (u_bit | UNTRACKED_BIT), u_bit | UNTRACKED_BIT);
    if let Some(reg) = m.regions.get_mut(eb_emp) {
        reg.results.push(ValueId(999));
    }
    assert_eq!(
        else_body_uncaught_fact_mask(&m, eb_emp, sp_a, &mut ab),
        UNTRACKED_BIT
    );
    for (en, eb, bmask, exp) in [
        (en_ok, eb_ok, UNTRACKED_BIT, UNTRACKED_BIT),
        (en_ok, eb_ok, c_bit | u_bit, u_bit),
        (en_ok, eb_ok, c_bit, 0),
        (en_str, eb_ok, c_bit, c_bit),
        (en_bad_b, eb_mix, c_bit, c_bit),
    ] {
        assert_eq!(else_slot0_escape_mask(&m, en, (eb, sp_a), bmask, &ab), exp);
    }
    Ok(())
}

#[test]
fn mark_lambda_taint_and_phantom_state_cover_every_branch() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let (int_f, st_f) = (i64_f(0, 10), EdgeFact::typed(ZirType::State(SymId(1))));
    let (_, root, ps) = b.begin_function(
        intr.intern("ph_fn"),
        &[ParamSpec::new(st_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    let (_, ebmp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(st_f.clone())])?;
    let (_, st_1out) = b.emit_const(root, ConstVal::Unit, st_f.clone(), sp())?;
    let (_, st_2out) = b.emit_node(
        root,
        NodeKind::Prim(PrimOp::Add),
        &[],
        &[st_f.clone(), st_f.clone()],
        sp(),
    )?;
    let (lb, _) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
            ParamSpec::new(int_f),
        ],
    )?;
    b.set_region_results(lb, &[ps[1]])?;
    b.set_region_results(root, &[ps[1]])?;
    let mut m = b.finish();

    let (mut masks, mut work) = (vec![0u64; m.values.len()], Vec::new());
    mark(ps[1], 0, &mut masks, &mut work);
    mark(ValueId(999), 1, &mut masks, &mut work);
    mark_region_param(&m, RegionId(999), 0, 1, &mut masks, &mut work);
    mark_region_param(&m, root, 99, 1, &mut masks, &mut work);
    seed_lambda_taint(&m, &[false; 32], (lb, 2), &mut masks, &mut work);
    seed_lambda_taint(&m, &[], (lb, 1), &mut masks, &mut work);
    seed_lambda_taint(&m, &[], (RegionId(999), 1), &mut masks, &mut work);

    let ghost_st = ValueId(u32::try_from(m.edge_facts.len())?);
    m.edge_facts.push(st_f);
    assert!(!is_phantom_state_value(&m, ps[1]) && is_phantom_state_value(&m, ps[0]));
    assert!(!is_phantom_state_value(&m, ebmp[0]) && !is_phantom_state_value(&m, st_1out));
    assert!(is_phantom_state_value(&m, st_2out[0]) && is_phantom_state_value(&m, ghost_st));
    Ok(())
}
