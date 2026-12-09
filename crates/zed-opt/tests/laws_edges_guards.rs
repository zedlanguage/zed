//! Focused edge-case tests: multi-hop substitution, float compound types,
//! zero-containing intervals, impure/call/loop pruning guards, Law 16 bubbling,
//! state-threaded `PortOp::Sync` swap, and non-matching law refusals.

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, PortCommutativity, apply_law};
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval,
    LineageTransform, ModuleBuilder, NodeRemapInfo, ParamSpec, PortOp, PrimOp, Purity, RegionId,
    RegionKind, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirType, ZirWitnessDetail, alpha_hash_cert,
    validate_module,
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

const fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn emit_id_lam(
    b: &mut ModuleBuilder,
    rid: RegionId,
) -> Result<ValueId, Box<dyn std::error::Error>> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
    Ok(b.emit_lambda(
        rid,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?
    .1)
}

fn affine_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

#[test]
fn multi_hop_subst_and_guard_refusal_edges() -> TestResult {
    let mut interner = Interner::new();
    let _ = interner.intern("strict");
    let err_sym = interner.intern("boom");

    // 1. Two-hop substitution in a single IdentityReindex sweep exercises compact::flatten_substitutions!
    let mut b1 = ModuleBuilder::new();
    let (f1, r1, p1) = b1.begin_function(
        interner.intern("two_hop"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b1.set_entry(f1);
    let id1 = emit_id_lam(&mut b1, r1)?;
    let (rn1, rv1) = b1.emit_prim(r1, PrimOp::Reindex, &[p1[0], id1], f_map_int(), sp())?;
    let (rn2, rv2) = b1.emit_prim(r1, PrimOp::Reindex, &[rv1, id1], f_map_int(), sp())?;
    b1.set_region_results(r1, &[rv2])?;
    let mut m1 = b1.finish();
    let id_cert = {
        let mut c = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: zed_hash::Digest::ZERO,
            detail: ZirWitnessDetail::Identity,
            sub_witnesses: Vec::new(),
        };
        c.digest = alpha_hash_cert(&c, &interner);
        c
    };
    for rn in [rn1, rn2] {
        m1.remaps.push(NodeRemapInfo {
            node: rn,
            op: zed_zir::ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(id_cert.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let res1 = apply_law(
        &m1,
        &interner,
        AlgebraLawId::IdentityReindex,
        &LawConfig::release(),
    )?;
    validate_module(&res1.module)?;
    assert_eq!(res1.stats.rewrites_applied, 2);

    // 2. Guards: Array(F64) + Union([Int, F64]) producer refusal in Law 3;
    //    interval containing 0 + impure prim + dead Apply + dead Theta retained in Law 11;
    //    param prior input + failing callee in Law 16!
    let mut b2 = ModuleBuilder::new();
    let (helper_fid, helper_r, helper_p) = b2.begin_function(
        interner.intern("id_fn"),
        &[ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    b2.set_region_results(helper_r, &[helper_p[0]])?;

    let mut zero_iv_fact = f_int();
    zero_iv_fact.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::from(-1)),
            hi: Some(Int::one()),
        }),
        ..DomainSummary::default()
    });
    let mut impure_fact = f_int();
    impure_fact.purity = Purity::Impure;
    let arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let union_f64 = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::F64]));
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("guards_extra"),
        &[ParamSpec::new(f_int()), ParamSpec::new(zero_iv_fact)],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    // Dead nodes that Law 11 MUST retain: Div by [-1, 1], impure Add, Direct Apply, Theta
    let (_, _dead_div_zero_iv) = b2.emit_prim(r2, PrimOp::Div, &[p2[0], p2[1]], f_int(), sp())?;
    let (_, _dead_impure) = b2.emit_prim(r2, PrimOp::Add, &[p2[0], p2[0]], impure_fact, sp())?;
    let (_, _dead_apply) = b2.emit_apply(
        r2,
        ApplyTarget::Direct(helper_fid),
        &[p2[0]],
        &[f_int()],
        sp(),
    )?;
    let (tb, tp) = b2.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, cond_t) = b2.emit_const(
        tb,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    b2.set_region_results(tb, &[cond_t, tp[0]])?;
    let (_, _dead_theta) = b2.emit_theta(r2, tb, &[p2[0]], &[f_int()], sp())?;

    // Law 3 float refusal on actual producer (Lambda returning Array(F64) / Union([Int, F64]))
    let id2 = emit_id_lam(&mut b2, r2)?;
    let (rn_af, rv_af) = b2.emit_prim(r2, PrimOp::Reindex, &[id2, id2], arr_f64, sp())?;
    let (rn_uf, rv_uf) = b2.emit_prim(r2, PrimOp::Reindex, &[id2, id2], union_f64, sp())?;

    // Law 16: Add(param_int, #boom) hits is_safe_prior_input(None) + ApplyIndirect(#boom, p) hits input_idx == 0!
    let (_, boom) = b2.emit_const(
        r2,
        ConstVal::Atom(err_sym),
        EdgeFact::typed(ZirType::Atom(Some(err_sym))),
        sp(),
    )?;
    let (_, add_boom) = b2.emit_prim(r2, PrimOp::Add, &[p2[0], boom], EdgeFact::default(), sp())?;
    let (_, call_boom) = b2.emit_apply(
        r2,
        ApplyTarget::Indirect,
        &[boom, p2[0]],
        &[EdgeFact::default()],
        sp(),
    )?;

    let (_, tup) = b2.emit_prim(
        r2,
        PrimOp::TupleMake,
        &[rv_af, rv_uf, add_boom, call_boom[0]],
        EdgeFact::default(),
        sp(),
    )?;
    b2.set_region_results(r2, &[tup])?;
    let mut m2 = b2.finish();
    for rn in [rn_af, rn_uf] {
        m2.remaps.push(NodeRemapInfo {
            node: rn,
            op: zed_zir::ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(affine_cert(&interner)),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    validate_module(&m2)?;
    let r_dce = apply_law(
        &m2,
        &interner,
        AlgebraLawId::DeadPruning,
        &LawConfig::release(),
    )?;
    assert!(r_dce.cert.steps.is_empty());
    let r_fam = apply_law(
        &m2,
        &interner,
        AlgebraLawId::FamReindexFusion,
        &LawConfig::release(),
    )?;
    assert!(r_fam.cert.steps.is_empty());
    let r_bub = apply_law(
        &m2,
        &interner,
        AlgebraLawId::FailureBubbling,
        &LawConfig::release(),
    )?;
    validate_module(&r_bub.module)?;
    assert_eq!(r_bub.stats.rewrites_applied, 2);
    // Law 12 refuses non-const Theta input
    let r_unfold = apply_law(
        &m2,
        &interner,
        AlgebraLawId::FixUnfolding,
        &LawConfig::release(),
    )?;
    assert!(r_unfold.cert.steps.is_empty());
    Ok(())
}

#[test]
fn port_read_swap_and_non_matching_law_refusals() -> TestResult {
    let mut interner = Interner::new();
    let p_io = interner.intern("io_read");
    let st_fact = EdgeFact::typed(ZirType::State(p_io));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_fact.clone()
    };
    let val_imp = EdgeFact {
        purity: Purity::Impure,
        ..f_int()
    };

    // State-threaded PortOp::Sync swap (2 outputs [state, val]) hits non-state output substitution!
    let mut bp = ModuleBuilder::new();
    let (fp, rp, pp) = bp.begin_function(
        interner.intern("sync_swap"),
        &[ParamSpec::new(st_fact)],
        true,
        sp(),
    )?;
    bp.set_entry(fp);
    let (_, k20) = bp.emit_const(rp, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (_, k10) = bp.emit_const(rp, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, o1) = bp.emit_port_call(
        rp,
        p_io,
        PortOp::Sync,
        &[pp[0], k20],
        &[st_imp.clone(), val_imp.clone()],
        sp(),
    )?;
    let (_, o2) = bp.emit_port_call(
        rp,
        p_io,
        PortOp::Sync,
        &[o1[0], k10],
        &[st_imp, val_imp],
        sp(),
    )?;
    let (_, sum) = bp.emit_prim(rp, PrimOp::Add, &[o1[1], o2[1]], f_int(), sp())?;
    bp.set_region_results(rp, &[sum, o2[0]])?;
    let mp = bp.finish();
    validate_module(&mp)?;
    let mut cfg = LawConfig::release();
    cfg.port_commutativity
        .insert(p_io, PortCommutativity::DistinctKeys);
    let rp_res = apply_law(&mp, &interner, AlgebraLawId::PortCommutationBarrier, &cfg)?;
    validate_module(&rp_res.module)?;
    assert_eq!(rp_res.stats.rewrites_applied, 1);

    // Non-matching cases for Laws 10, 13, 19, 20, 21, 25 (cleanly return 0 fires)
    let mut bn = ModuleBuilder::new();
    let (fn_id, rn, pn) = bn.begin_function(
        interner.intern("refusals"),
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    bn.set_entry(fn_id);
    // Adjacent dependent Thetas (refused by Law 13)
    let (tb1, tp1) = bn.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, cf) = bn.emit_const(
        tb1,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    bn.set_region_results(tb1, &[cf, tp1[0]])?;
    let (tb2, tp2) = bn.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, cf2) = bn.emit_const(
        tb2,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    bn.set_region_results(tb2, &[cf2, tp2[0]])?;
    let (_, th1) = bn.emit_theta(rn, tb1, &[pn[2]], &[f_int()], sp())?;
    let (_, th2) = bn.emit_theta(rn, tb2, &[th1[0]], &[f_int()], sp())?;
    // Non-matching PrefixScan (input is param), ArrayConcat(non-empty, non-empty), JoinNWay(a, b), MapGet(param), Discard(param, non-lam)
    let id_l = emit_id_lam(&mut bn, rn)?;
    let (_, fl0) = bn.emit_const(rn, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, scan_nm) = bn.emit_prim(
        rn,
        PrimOp::PrefixScan,
        &[pn[0], fl0, id_l],
        f_arr_int(),
        sp(),
    )?;
    let (_, cat_nm) = bn.emit_prim(rn, PrimOp::ArrayConcat, &[pn[0], pn[1]], f_arr_int(), sp())?;
    let (_, jn_nm) = bn.emit_prim(
        rn,
        PrimOp::JoinNWay,
        &[fl0, pn[0], pn[1]],
        f_arr_int(),
        sp(),
    )?;
    let (_, mg_nm) = bn.emit_prim(rn, PrimOp::MapGet, &[pn[0], pn[2]], f_int(), sp())?;
    let (ds_n, ds_nm) = bn.emit_prim(rn, PrimOp::Discard, &[pn[0], pn[2]], f_arr_int(), sp())?;
    let (_, al_nm) = bn.emit_prim(rn, PrimOp::ArrayLen, &[pn[0]], f_int(), sp())?;
    let (_, tup_n) = bn.emit_prim(
        rn,
        PrimOp::TupleMake,
        &[th2[0], scan_nm, cat_nm, jn_nm, mg_nm, ds_nm, al_nm],
        EdgeFact::default(),
        sp(),
    )?;
    bn.set_region_results(rn, &[tup_n])?;
    let mut mn = bn.finish();
    mn.remaps.push(NodeRemapInfo {
        node: ds_n,
        op: zed_zir::ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    validate_module(&mn)?;
    for law in [
        AlgebraLawId::MapReduceFusion,
        AlgebraLawId::FixFusion,
        AlgebraLawId::EmptySingletonFam,
        AlgebraLawId::DiscardFamFusion,
        AlgebraLawId::JoinEquivalence,
        AlgebraLawId::LookupThroughGroup,
        AlgebraLawId::DiscardReindexCommutation,
        AlgebraLawId::DisjointUnionDistribution,
        AlgebraLawId::GenUnfoldingPeel,
        AlgebraLawId::GenKeyOnlySplit,
        AlgebraLawId::OrderPreservingReindex,
        AlgebraLawId::RankPassBijection,
        AlgebraLawId::OrderReversalDualFold,
    ] {
        let r = apply_law(&mn, &interner, law, &LawConfig::release())?;
        assert!(r.cert.steps.is_empty(), "expected 0 fires for {law:?}");
    }
    Ok(())
}
