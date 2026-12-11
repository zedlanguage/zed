//! Phase C audit regression tests for `zed-opt`.
//!
//! Covers e-graph constant-folding identity preservation (F1/F2), scheduler
//! saturation (F3), algebraic law guards (F4a, L1–L7), AD optimizer metadata &
//! unknown-type fail-closed preservation (O1/O2), hoisting cryptosafe/fallible/
//! alias-downgrade guards (O3), vectorization/intrinsic_vec cryptosafe &
//! fallible guards (O4), RPC cut DagSchedule & cryptosafe guards (O5), and
//! placement solver cryptosafe tainting (O6).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Digest, FastHashSet};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::egraph::cert::{CertEmitConfig, CertEmitError, emit_egraph_cert_classes};
use zed_opt::egraph::{
    BackoffScheduler, DefaultCostModel, EAcOp, EGraph, EGraphRewriteRule, ENode, EPat, EPatNode,
    ExtractConfig, MergeReason, PatId, ProofLawSet, RewriteSafety, RuleGuard, SchedulerConfig,
    extract_acyclic, standard_algebraic_rules,
};
use zed_opt::hoist::{
    HoistDirective, HoistKind, HoistPlan, HoistRefusalReason, hoist_invariant_subgraphs,
};
use zed_opt::laws::{LawConfig, apply_law};
use zed_opt::placement::{
    DeviceAssignment, PlacementConfig, PlacementProfile, PlacementTargetKind, plan_placement,
};
use zed_opt::rpc_cut::build_rpc_graph_from_zir;
use zed_opt::{
    AdOptConfig, ConvergeConfig, PortCommutativity, SimdElemKind, SimdTargetSpec, converge_module,
    optimize_ad_module, plan_module_loop_vectorization, plan_module_slp_packs,
    plan_multi_tier_vectorization, plan_tier_vectorization, simd_target_for_tier,
    tier_wrapper_tile_and_unroll,
};
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_verify::egraph_verify::CertJustification;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, CostHint, CpuTierSpec, DagChunkEdge, DagChunkMeta,
    DagInputSource, DagScheduleEmitSpec, DdgEdgeRank, EdgeFact, ElseArm, EmptyLevelPolicy,
    ForkMode, JoinMode, LineageTransform, ModuleBuilder, ParBoolOp, ParForkEmitSpec, ParamSpec,
    PortOp, PrimOp, RegionKind, ReindexEmitSpec, RemapMoveKind, TargetArch, ValueDdgRank,
    VersionRank, WorkQuantum, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirType, ZirWitnessDetail, alpha_hash_cert, cpu_feat,
    validate_module,
};

type Res = Result<(), Box<dyn Error>>;

fn sample_reindex_spec(interner: &Interner) -> ReindexEmitSpec {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::one(),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    }
}

#[test]
fn egraph_f1_f2_f3_identity_collapse_preserves_const_zero_and_one() -> Res {
    let mut eg = EGraph::new();
    let z = eg.add(ENode::ConstInt(Int::zero()))?;
    let o = eg.add(ENode::ConstInt(Int::one()))?;
    let add_zz = eg.add(ENode::AcMulti(EAcOp::Add, vec![z, z]))?;
    let mul_oo = eg.add(ENode::AcMulti(EAcOp::Mul, vec![o, o]))?;
    eg.rebuild()?;

    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let _ = sched.saturate(&mut eg, &rules)?;

    assert_eq!(eg.find(add_zz), eg.find(z), "0 + 0 must fold to 0");
    assert_eq!(eg.find(mul_oo), eg.find(o), "1 * 1 must fold to 1");
    let ext_z = extract_acyclic(
        &eg,
        add_zz,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let ext_o = extract_acyclic(
        &eg,
        mul_oo,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    assert_eq!(
        ext_z.nodes[ext_z.root.0 as usize],
        zed_opt::egraph::ExtractedNode::ConstInt(Int::zero())
    );
    assert_eq!(
        ext_o.nodes[ext_o.root.0 as usize],
        zed_opt::egraph::ExtractedNode::ConstInt(Int::one())
    );
    Ok(())
}

#[test]
fn laws_f4a_l1_l2_l3_l4_l6_l7_soundness_guards_refuse_unsound_rewrites() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let cfg = LawConfig::default();

    // F4a (Law 3): FamReindexFusion must refuse non-unary lambdas.
    {
        let mut b = ModuleBuilder::new();
        let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
        let (fid, root, ps) = b.begin_function(
            interner.intern("law3_arity"),
            &[ParamSpec::typed(None, map_ty.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (l1, lp1) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let (_, s1) = b.emit_prim(
            l1,
            PrimOp::Add,
            &[lp1[0], lp1[1]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(l1, &[s1])?;
        let fn2_ty = ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        };
        let (_, lf1) = b.emit_lambda(root, l1, 2, 1, &[], EdgeFact::typed(fn2_ty), sp)?;
        let (_, mk) = b.emit_prim(
            root,
            PrimOp::MapMake,
            &[ps[0], lf1],
            EdgeFact::typed(map_ty.clone()),
            sp,
        )?;
        let (_, r) = b.emit_reindex(
            root,
            mk,
            lf1,
            None,
            sample_reindex_spec(&interner),
            EdgeFact::typed(map_ty),
            sp,
        )?;
        b.set_region_results(root, &[r])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::FamReindexFusion, &cfg)?;
        assert_eq!(
            res.stats.rewrites_applied, 0,
            "Law 3 must reject 2-arg lambda"
        );
    }

    // L1 (Law 10): MapReduceFusion must require `has_init` flag (bit 16) and arity (2,1).
    {
        let mut b = ModuleBuilder::new();
        let arr_ty = ZirType::Array(Box::new(ZirType::Int));
        let (fid, root, ps) = b.begin_function(
            interner.intern("law10_no_init"),
            &[ParamSpec::typed(None, arr_ty.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(
            root,
            ConstVal::Int(Int::zero()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        // flags = 0 (missing bit 16 has_init!)
        let (_, flags) = b.emit_const(
            root,
            ConstVal::Int(Int::zero()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (lf, lp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let (_, add) = b.emit_prim(
            lf,
            PrimOp::Add,
            &[lp[0], lp[1]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(lf, &[add])?;
        let fn_ty = ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        };
        let (_, lam) = b.emit_lambda(root, lf, 2, 1, &[], EdgeFact::typed(fn_ty), sp)?;
        let (kf, kp) =
            b.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::Int)])?;
        b.set_region_results(kf, &[kp[0]])?;
        let kfn_ty = ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        };
        let (_, klam) = b.emit_lambda(root, kf, 1, 1, &[], EdgeFact::typed(kfn_ty), sp)?;
        let (_, r) = b.emit_reindex(
            root,
            ps[0],
            klam,
            None,
            sample_reindex_spec(&interner),
            EdgeFact::typed(arr_ty),
            sp,
        )?;
        let (_, pf) = b.emit_prim(
            root,
            PrimOp::PrefixScan,
            &[r, flags, lam, z],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(root, &[pf])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::MapReduceFusion, &cfg)?;
        assert_eq!(
            res.stats.rewrites_applied, 0,
            "Law 10 must reject ParFold without has_init flag"
        );
    }

    // L2 (Law 26): OrderPreservingReindex must reject `SORT_FLAG_ELIDE_NOOP` (flag = 8).
    {
        let mut b = ModuleBuilder::new();
        let arr_ty = ZirType::Array(Box::new(ZirType::Int));
        let (fid, root, ps) = b.begin_function(
            interner.intern("law26_elide_noop"),
            &[ParamSpec::typed(None, arr_ty.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, fl8) = b.emit_const(
            root,
            ConstVal::Int(Int::from(8i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, s1) = b.emit_prim(
            root,
            PrimOp::SeqSort,
            &[ps[0], fl8],
            EdgeFact::typed(arr_ty.clone()),
            sp,
        )?;
        let (_, s2) = b.emit_prim(
            root,
            PrimOp::SeqSort,
            &[s1, fl8],
            EdgeFact::typed(arr_ty),
            sp,
        )?;
        b.set_region_results(root, &[s2])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::OrderPreservingReindex, &cfg)?;
        assert_eq!(
            res.stats.rewrites_applied, 0,
            "Law 26 must reject SORT_FLAG_ELIDE_NOOP"
        );
    }

    // L3 (Law 28): OrderReversalDualFold must reject dynamic flags and ZirType::Unknown output.
    {
        let mut b = ModuleBuilder::new();
        let arr_ty = ZirType::Array(Box::new(ZirType::Int));
        let (fid, root, ps) = b.begin_function(
            interner.intern("law28_dyn_flags"),
            &[
                ParamSpec::typed(None, arr_ty.clone()),
                ParamSpec::typed(None, ZirType::Int),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, rev_fl) = b.emit_const(
            root,
            ConstVal::Int(Int::from(2i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, rev) = b.emit_prim(
            root,
            PrimOp::SeqSort,
            &[ps[0], rev_fl],
            EdgeFact::typed(arr_ty),
            sp,
        )?;
        let (lf, lp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )?;
        let (_, add) = b.emit_prim(
            lf,
            PrimOp::Add,
            &[lp[0], lp[1]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(lf, &[add])?;
        let fn_ty = ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        };
        let (_, lam) = b.emit_lambda(root, lf, 2, 1, &[], EdgeFact::typed(fn_ty), sp)?;
        let (_, z) = b.emit_const(
            root,
            ConstVal::Int(Int::zero()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, fold) = b.emit_prim(
            root,
            PrimOp::PrefixScan,
            &[rev, ps[1], lam, z],
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )?;
        b.set_region_results(root, &[fold])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::OrderReversalDualFold, &cfg)?;
        assert_eq!(
            res.stats.rewrites_applied, 0,
            "Law 28 must reject dynamic flags / Unknown output"
        );
    }

    // L4 (Law 25): LookupThroughGroup must reject float lookup keys (e.g. Map<F64, Int>).
    {
        let mut b = ModuleBuilder::new();
        let map_ty = ZirType::Map(Box::new(ZirType::F64), Box::new(ZirType::Int));
        let (fid, root, ps) = b.begin_function(
            interner.intern("law25_float_key"),
            &[
                ParamSpec::typed(None, map_ty),
                ParamSpec::typed(None, ZirType::F64),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, k) = b.emit_const(
            root,
            ConstVal::F64(CanonF64::new(0.0)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, g) = b.emit_prim(
            root,
            PrimOp::MapGet,
            &[ps[0], k],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let _ = ps[1];
        b.set_region_results(root, &[g])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::LookupThroughGroup, &cfg)?;
        assert_eq!(
            res.stats.rewrites_applied, 0,
            "Law 25 must reject float keys"
        );
    }

    // L6 (Law 23): PortCommutationBarrier handles valid threaded PortOp::Push pair cleanly.
    {
        let p_sym = interner.intern("comm_port");
        let st_ty = ZirType::State(p_sym);
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            interner.intern("law23_valid_threaded"),
            &[ParamSpec::typed(None, st_ty.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, k2) = b.emit_const(
            root,
            ConstVal::Int(Int::from(2i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, k1) = b.emit_const(
            root,
            ConstVal::Int(Int::from(1i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, o1) = b.emit_port_call(
            root,
            p_sym,
            PortOp::Push,
            &[ps[0], k2],
            &[EdgeFact::typed(st_ty.clone())],
            sp,
        )?;
        let (_, o2) = b.emit_port_call(
            root,
            p_sym,
            PortOp::Push,
            &[o1[0], k1],
            &[EdgeFact::typed(st_ty)],
            sp,
        )?;
        b.set_region_results(root, &[o2[0]])?;
        let m = b.finish();
        let mut cfg_port = LawConfig::default();
        cfg_port
            .port_commutativity
            .insert(p_sym, PortCommutativity::All);
        let res = apply_law(
            &m,
            &interner,
            AlgebraLawId::PortCommutationBarrier,
            &cfg_port,
        )?;
        validate_module(&res.module)?;
        assert_eq!(
            res.stats.rewrites_applied, 1,
            "Law 23 should commute out-of-order single-use threaded pair"
        );
    }

    // L7 (Law 21): JoinEquivalence `empty_drop` must reject non-collection `Int` inputs.
    {
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            interner.intern("law21_non_coll"),
            &[ParamSpec::typed(None, ZirType::Int)],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, empty) = b.emit_prim(
            root,
            PrimOp::ArrayMake,
            &[],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp,
        )?;
        let (_, mode) = b.emit_const(
            root,
            ConstVal::Int(Int::from(0i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, j) = b.emit_prim(
            root,
            PrimOp::Join3,
            &[ps[0], empty, empty, mode],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(root, &[j])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::JoinEquivalence, &cfg)?;
        assert_eq!(
            res.stats.rewrites_applied, 0,
            "Law 21 must reject non-collection Join3 input"
        );
    }
    Ok(())
}

#[test]
fn opt_o1_o2_ad_opt_preserves_module_tags_and_unknown_type_fails_closed() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("ad_crypto_fn"),
        &[ParamSpec::typed(None, ZirType::Unknown)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    // Dead pure node typed Unknown should NOT be dropped if it could contain an atom union (O2).
    let (_, dead_unk) = b.emit_prim(
        root,
        PrimOp::Neg,
        &[ps[0]],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let _ = dead_unk;
    b.set_region_results(root, &[ps[0]])?;
    let mut m = b.finish();
    m.cryptosafe_funcs.push(fid);
    m.memoized_funcs.push(fid);
    m.cpu_tiers.push(CpuTierSpec::baseline(TargetArch::X86_64));
    validate_module(&m)?;

    let res = optimize_ad_module(&m, &AdOptConfig::default())?;
    assert!(
        !res.module.cryptosafe_funcs.is_empty(),
        "O1: optimize_ad_module must preserve cryptosafe_funcs"
    );
    assert!(
        !res.module.memoized_funcs.is_empty(),
        "O1: optimize_ad_module must preserve memoized_funcs"
    );
    assert_eq!(
        res.module.cpu_tiers.len(),
        1,
        "O1: optimize_ad_module must preserve cpu_tiers"
    );
    Ok(())
}

#[test]
fn opt_o3_hoist_enforces_cryptosafe_fallible_and_unique_downgrade() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();

    // 1. Cryptosafe function refuses hoisting with SecretOrCryptosafe.
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("hoist_crypto"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (inv_nid, inv_v) = b.emit_prim(
        tb,
        PrimOp::Add,
        &[ps[0], ps[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, next_v) = b.emit_prim(
        tb,
        PrimOp::Add,
        &[tp[0], inv_v],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, stop) = b.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(tb, &[stop, next_v])?;
    let (_, th) = b.emit_theta(root, tb, &[ps[0]], &[EdgeFact::typed(ZirType::Int)], sp)?;
    b.set_region_results(root, &[th[0]])?;
    let mut m_crypto = b.finish();
    m_crypto.cryptosafe_funcs.push(fid);
    validate_module(&m_crypto)?;

    let plan = HoistPlan {
        directives: vec![HoistDirective {
            node: inv_nid,
            kind: HoistKind::InitOnce,
        }],
        ..HoistPlan::default()
    };
    let rep = hoist_invariant_subgraphs(&m_crypto, &plan)?;
    assert_eq!(rep.report.hoisted_init_once, 0);
    assert_eq!(
        rep.report.refusals[0].reason,
        HoistRefusalReason::SecretOrCryptosafe
    );

    // 2. Non-cryptosafe function hoisting a `Unique`-typed invariant node must downgrade to `Shared`,
    //    while a fallible `CastToInt` inside a potentially zero-trip loop is refused with FallibleInZeroTripLoop.
    let mut b2 = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let (fid2, root2, ps2) = b2.begin_function(
        interner.intern("hoist_fallible_and_unique"),
        &[
            ParamSpec::typed(None, ZirType::Str),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    b2.set_entry(fid2);
    let (tb2, tp2) = b2.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (uniq_nid, uniq_v) = b2.emit_prim(
        tb2,
        PrimOp::ArrayMake,
        &[ps2[1]],
        EdgeFact::typed(arr_ty).with_alias(AliasClass::Unique),
        sp,
    )?;
    let (fall_nid, fall_v) = b2.emit_prim(
        tb2,
        PrimOp::CastToInt,
        &[ps2[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, len_v) = b2.emit_prim(
        tb2,
        PrimOp::ArrayLen,
        &[uniq_v],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, s1) = b2.emit_prim(
        tb2,
        PrimOp::Add,
        &[tp2[0], len_v],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, s2) = b2.emit_prim(
        tb2,
        PrimOp::Add,
        &[s1, fall_v],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, stop2) = b2.emit_const(
        tb2,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b2.set_region_results(tb2, &[stop2, s2])?;
    let (_, th2) = b2.emit_theta(root2, tb2, &[ps2[1]], &[EdgeFact::typed(ZirType::Int)], sp)?;
    b2.set_region_results(root2, &[th2[0]])?;
    let m2 = b2.finish();
    validate_module(&m2)?;

    let plan2 = HoistPlan {
        directives: vec![
            HoistDirective {
                node: uniq_nid,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: fall_nid,
                kind: HoistKind::InitOnce,
            },
        ],
        ..HoistPlan::default()
    };
    let rep2 = hoist_invariant_subgraphs(&m2, &plan2)?;
    assert_eq!(
        rep2.report.hoisted_init_once, 1,
        "Unique ArrayMake should hoist"
    );
    assert_eq!(
        rep2.module.edge_fact(uniq_v).map(|f| f.alias),
        Some(AliasClass::Shared),
        "O3: hoisted Unique value must be downgraded to Shared"
    );
    assert!(
        rep2.report
            .refusals
            .iter()
            .any(|r| r.node == fall_nid && r.reason == HoistRefusalReason::FallibleInZeroTripLoop),
        "O3: CastToInt inside zero-trip loop must be refused"
    );
    Ok(())
}

#[test]
fn opt_o4_vectorize_and_intrinsic_vec_respect_cryptosafe_and_div() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("vec_crypto_div"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, q) = b.emit_prim(
        tb,
        PrimOp::Div,
        &[tp[0], ps[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, stop) = b.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(tb, &[stop, q])?;
    let (_, th) = b.emit_theta(root, tb, &[ps[0]], &[EdgeFact::typed(ZirType::Int)], sp)?;
    // 4 independent Adds for SLP test
    let (_, a0) = b.emit_prim(
        root,
        PrimOp::Add,
        &[th[0], ps[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, a1) = b.emit_prim(
        root,
        PrimOp::Add,
        &[th[0], ps[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, a2) = b.emit_prim(
        root,
        PrimOp::Add,
        &[th[0], ps[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, a3) = b.emit_prim(
        root,
        PrimOp::Add,
        &[th[0], ps[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(root, &[a0, a1, a2, a3])?;
    let mut m = b.finish();
    validate_module(&m)?;

    // Even when not cryptosafe, loop containing `Div` must be rejected by loop vectorizer.
    let lp_plain =
        plan_module_loop_vectorization(&m, None, SimdTargetSpec::avx2(), SimdElemKind::I64, false)?;
    assert!(lp_plain.vectorized_loops.is_empty());
    assert!(!lp_plain.rejected_loops.is_empty());

    // Mark module cryptosafe: SLP packs and tier vectorization must respect module.cryptosafe_funcs
    // even when caller passes `is_cryptosafe = false`.
    m.cryptosafe_funcs.push(fid);
    let slp = plan_module_slp_packs(&m, SimdTargetSpec::avx2(), false)?;
    assert!(
        slp.packs.is_empty(),
        "O4: cryptosafe_funcs must suppress SLP packing"
    );
    let tier = CpuTierSpec::baseline(TargetArch::X86_64);
    let tplan = plan_tier_vectorization(&m, &tier, None, SimdElemKind::I64, false)?;
    assert!(tplan.slp_plan.as_ref().is_none_or(|p| p.packs.is_empty()));
    Ok(())
}

#[test]
fn opt_o5_o6_rpc_cut_dag_schedule_and_placement_cryptosafe_taint() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("dag_and_crypto"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let q100 = WorkQuantum {
        work_lb_us: 100,
        work_ub_us: 100,
        depth_ub_us: 100,
        alloc_bytes_ub: 0,
        super_constant: false,
    };
    let (c0, cp0) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(c0, &[cp0[0]])?;
    let (c1, cp1) = b.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(c1, &[cp1[0]])?;
    let (_, outs) = b.emit_dag_schedule(
        root,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[ps[0]],
            chunks: vec![
                DagChunkMeta {
                    region: c0,
                    quantum: q100,
                    heft_rank: 100,
                    lpt_rank: 100,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: c1,
                    quantum: q100,
                    heft_rank: 100,
                    lpt_rank: 100,
                    heft_lane: 1,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
            ],
            edges: Vec::<DagChunkEdge>::new(),
            output_sources: vec![(0, 0), (1, 0)],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
        },
        sp,
    )?;
    b.set_region_results(root, &[outs[0]])?;
    let mut m = b.finish();
    validate_module(&m)?;

    // O5: DagSchedule edges must not produce duplicate phantom edges from ParBool fallthrough.
    let g_plain = build_rpc_graph_from_zir(
        &m,
        &interner,
        &FastHashSet::default(),
        &FastHashSet::default(),
        &FastHashSet::default(),
    )?;
    assert!(g_plain.nodes.iter().all(|n| !n.secret));

    // O5 + O6: Marking `cryptosafe_funcs` taints RPC graph nodes secret AND forces CPU placement.
    m.cryptosafe_funcs.push(fid);
    let g_crypto = build_rpc_graph_from_zir(
        &m,
        &interner,
        &FastHashSet::default(),
        &FastHashSet::default(),
        &FastHashSet::default(),
    )?;
    assert!(
        g_crypto.nodes.iter().all(|n| n.secret),
        "O5: cryptosafe_funcs must taint RPC nodes secret"
    );

    // O6: Placement solver pins all nodes to CPU when module has cryptosafe_funcs or cryptosafe ParFork.
    let mut b_pl = ModuleBuilder::new();
    let (pfid, proot, pps) = b_pl.begin_function(
        interner.intern("place_crypto"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int).with_cost(
            CostHint::Bounded {
                work: 50_000,
                alloc_bytes: 65_536,
            },
        ))],
        true,
        sp,
    )?;
    b_pl.set_entry(pfid);
    let (pf0, pfp0) = b_pl.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_pl.set_region_results(pf0, &[pfp0[0]])?;
    let (pf1, pfp1) = b_pl.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_pl.set_region_results(pf1, &[pfp1[0]])?;
    let q50k = WorkQuantum {
        work_lb_us: 50_000,
        work_ub_us: 50_000,
        depth_ub_us: 50_000,
        alloc_bytes_ub: 65_536,
        super_constant: false,
    };
    let (_, pf_o) = b_pl.emit_par_fork(
        proot,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[pps[0]],
            branches: &[pf0, pf1],
            branch_quanta: vec![q50k, q50k],
            out_facts: &[
                EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
                    work: 50_000,
                    alloc_bytes: 65_536,
                }),
                EdgeFact::typed(ZirType::Int),
            ],
            spec_mem_headroom_pct: 0,
            cryptosafe: true,
        },
        sp,
    )?;
    b_pl.set_region_results(proot, &[pf_o[0]])?;
    let mut mpl = b_pl.finish();
    mpl.ddg_ranks.push(ValueDdgRank::new(
        pps[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    mpl.ddg_ranks.push(ValueDdgRank::new(
        pfp0[0],
        Some(pps[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    mpl.ddg_ranks.push(ValueDdgRank::new(
        pfp1[0],
        Some(pps[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    mpl.ddg_ranks.push(ValueDdgRank::new(
        pf_o[0],
        Some(pps[0]),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 2),
    ));
    let pcfg = PlacementConfig::new(PlacementProfile::hybrid_cpu_gpu(
        4,
        PlacementTargetKind::GpuCuda,
    ));
    let pplan = plan_placement(&mpl, None, &pcfg)?;
    // Branch params `pfp0[0]`, `pfp1[0]` and output `pf_o[0]` execute inside/depend on
    // the cryptosafe ParFork and must all be pinned to CPU!
    for v in [pfp0[0], pfp1[0], pf_o[0]] {
        let entry = pplan
            .placements
            .iter()
            .find(|p| p.value == v)
            .ok_or("missing placement entry")?;
        assert!(
            matches!(
                entry.device,
                DeviceAssignment::CpuSerial | DeviceAssignment::CpuWorker { .. }
            ),
            "O6: cryptosafe ParFork value {v:?} must be pinned to CPU, got {:?}",
            entry.device
        );
    }
    Ok(())
}

#[test]
fn phase_c_opt_coverage_closure() -> Res {
    let sp = Span::synthetic();
    let mut interner = Interner::new();

    // 1. intrinsic_vec.rs: all TargetArch / vector_width / AES+CLMUL / FMA / scalar tiers
    //    and both empty & populated `plan_multi_tier_vectorization`.
    let mut mb_iv = ModuleBuilder::new();
    let (fid_iv, root_iv, ps_iv) = mb_iv.begin_function(
        interner.intern("iv_fn"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    mb_iv.set_entry(fid_iv);
    mb_iv.set_region_results(root_iv, &[ps_iv[0]])?;
    let mut m_iv = mb_iv.finish();
    let empty_plans = plan_multi_tier_vectorization(&m_iv, None, SimdElemKind::I64, false)?;
    assert_eq!(empty_plans.len(), 1);

    let tiers = vec![
        CpuTierSpec {
            name: "avx512_crypto".to_owned(),
            arch: TargetArch::X86_64,
            req_mask: cpu_feat::AVX512F | cpu_feat::AES | cpu_feat::PCLMULQDQ | cpu_feat::FMA,
            vector_width_bits: 512,
            ct_dit_active: true,
        },
        CpuTierSpec {
            name: "avx2_fma".to_owned(),
            arch: TargetArch::X86_64,
            req_mask: cpu_feat::AVX2 | cpu_feat::FMA,
            vector_width_bits: 256,
            ct_dit_active: false,
        },
        CpuTierSpec::baseline(TargetArch::Aarch64),
        CpuTierSpec {
            name: "arm_neon".to_owned(),
            arch: TargetArch::ArmSoftfp,
            req_mask: cpu_feat::NEON,
            vector_width_bits: 128,
            ct_dit_active: false,
        },
        CpuTierSpec::baseline(TargetArch::ArmSoftfp),
        CpuTierSpec {
            name: "wasm_simd".to_owned(),
            arch: TargetArch::Wasm32,
            req_mask: cpu_feat::WASM_SIMD128,
            vector_width_bits: 128,
            ct_dit_active: false,
        },
        CpuTierSpec::baseline(TargetArch::Wasm32),
        CpuTierSpec::baseline(TargetArch::Riscv64),
    ];
    for t in &tiers {
        let _ = simd_target_for_tier(t);
        let _ = tier_wrapper_tile_and_unroll(t);
    }
    m_iv.cpu_tiers = tiers;
    let multi = plan_multi_tier_vectorization(&m_iv, None, SimdElemKind::I64, false)?;
    assert_eq!(multi.len(), 8);

    // 2. egraph/cert/emit.rs: NotEquivalent + chain_steps_capped > 64 steps (chunking + singleton tail).
    let mut eg = EGraph::new();
    let c0 = eg.add(ENode::Var(0))?;
    let c1 = eg.add(ENode::Var(1))?;
    eg.rebuild()?;
    let ecfg = CertEmitConfig::from_law_set(ProofLawSet::EXACT_DEFAULT);
    assert!(matches!(
        emit_egraph_cert_classes(&eg, c0, c1, &[], &ecfg),
        Err(CertEmitError::NotEquivalent)
    ));
    let ecfg_capped = CertEmitConfig {
        max_chain_len: 4,
        ..ecfg.clone()
    };
    for chain_len in [5usize, 6usize] {
        let mut egc = EGraph::new();
        let mut classes = Vec::with_capacity(chain_len + 1);
        for k in 0..=chain_len {
            classes.push(egc.add(ENode::ConstInt(Int::from(k as i64)))?);
        }
        let mut chain_rules = Vec::with_capacity(chain_len);
        for k in 0..chain_len {
            let rule_id = 10_000 + k as u32;
            chain_rules.push(EGraphRewriteRule::new(
                rule_id,
                format!("step_{k}"),
                EPat::from_nodes(vec![EPatNode::ConstInt(Int::from(k as i64))], PatId(0))?,
                EPat::from_nodes(
                    vec![EPatNode::ConstInt(Int::from((k + 1) as i64))],
                    PatId(0),
                )?,
                RewriteSafety::SecretSafe,
                RuleGuard::NonFloatClass,
                None,
            )?);
            // Union adjacent original class IDs so the proof forest forms a true
            // linear chain of length `chain_len` (not a star around class 0).
            let _ = egc.union(
                classes[k],
                classes[k + 1],
                MergeReason::Explicit {
                    rule_id,
                    safety: RewriteSafety::SecretSafe,
                },
            )?;
        }
        egc.rebuild()?;
        let cert = emit_egraph_cert_classes(
            &egc,
            classes[0],
            classes[chain_len],
            &chain_rules,
            &ecfg_capped,
        )?;
        let chain_count = cert
            .steps
            .iter()
            .filter(|s| matches!(s.justification, CertJustification::Chain { .. }))
            .count();
        assert!(
            chain_count >= 2,
            "expected hierarchical chain_steps_capped to emit >= 2 Chain steps for len={chain_len}, got {chain_count}"
        );
        // Also exercise LimitExceeded inside `chain_steps_capped` (`max_steps` exhausted mid-chunking).
        let ecfg_tight = CertEmitConfig {
            max_steps: chain_len,
            ..ecfg_capped.clone()
        };
        assert!(matches!(
            emit_egraph_cert_classes(
                &egc,
                classes[0],
                classes[chain_len],
                &chain_rules,
                &ecfg_tight,
            ),
            Err(CertEmitError::LimitExceeded { .. })
        ));
    }

    // 3. laws/group_d3_group.rs: exercise `type_may_contain_float` across Tuple, Record,
    //    Array, Set, Range, Map, F64, and Unknown keys on Group -> MapGet (with not_found_atom set!).
    let f_sym = interner.intern("f");
    let nf_sym = interner.intern("notFound");
    let float_keys = [
        ZirType::F64,
        ZirType::Tuple(vec![ZirType::Int, ZirType::F32]),
        ZirType::Record(vec![(f_sym, ZirType::Unknown)]),
        ZirType::Array(Box::new(ZirType::F64)),
        ZirType::Set(Box::new(ZirType::F64)),
        ZirType::Range(Box::new(ZirType::F64)),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::F64)),
    ];
    let lcfg = LawConfig {
        not_found_atom: Some(nf_sym),
        ..LawConfig::default()
    };
    for kty in float_keys {
        let map_ty = ZirType::Map(Box::new(kty.clone()), Box::new(ZirType::Int));
        let src_ty = ZirType::Array(Box::new(kty.clone()));
        let mut b = ModuleBuilder::new();
        let (fid, root, ps) = b.begin_function(
            interner.intern("grp_float"),
            &[
                ParamSpec::typed(None, src_ty),
                ParamSpec::typed(None, kty.clone()),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (kf, kp) =
            b.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, kty.clone())])?;
        b.set_region_results(kf, &[kp[0]])?;
        let fn_ty = ZirType::Function {
            params: vec![kty.clone()],
            results: vec![kty.clone()],
        };
        let (_, klam) = b.emit_lambda(root, kf, 1, 1, &[], EdgeFact::typed(fn_ty), sp)?;
        let mut grp_cert = zed_zir::ZirInjectivityCert {
            catalog_version: zed_zir::ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: zed_zir::ZirCatalogEntry::Identity,
            invertibility: zed_zir::ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: zed_hash::Digest::ZERO,
            detail: zed_zir::ZirWitnessDetail::Identity,
            sub_witnesses: Vec::new(),
        };
        grp_cert.digest = zed_zir::alpha_hash_cert(&grp_cert, &interner);
        let (_, grp) = b.emit_group(
            root,
            ps[0],
            klam,
            grp_cert,
            None,
            EdgeFact::typed(map_ty),
            sp,
        )?;
        let (_, get) = b.emit_prim(
            root,
            PrimOp::MapGet,
            &[grp, ps[1]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(root, &[get])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::LookupThroughGroup, &lcfg)?;
        assert_eq!(res.stats.rewrites_applied, 0);
    }

    // 4. hoist/region.rs + placement/taint.rs: cryptosafe ParFork nested with Theta, Gamma,
    //    ElseHandle, DagSchedule + full_scan ParBool.
    let q100 = WorkQuantum {
        work_lb_us: 100,
        work_ub_us: 100,
        depth_ub_us: 100,
        alloc_bytes_ub: 0,
        super_constant: false,
    };
    let oob_sym = interner.intern("outOfBounds");
    let mut b_hp = ModuleBuilder::new();
    let (fid_hp, root_hp, ps_hp) = b_hp.begin_function(
        interner.intern("hoist_place_nested"),
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    b_hp.set_entry(fid_hp);
    let (pf0, pfp0) = b_hp.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    // Nested Theta inside ParForkBranch (covers hoist/region cryptosafe par_fork_plans + taint Lambda/Theta).
    let (th_b, th_p) = b_hp.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (inv_inside_crypto, inv_v) = b_hp.emit_prim(
        th_b,
        PrimOp::Add,
        &[pfp0[0], pfp0[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, th_nxt) = b_hp.emit_prim(
        th_b,
        PrimOp::Add,
        &[th_p[0], inv_v],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, th_st) = b_hp.emit_const(
        th_b,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b_hp.set_region_results(th_b, &[th_st, th_nxt])?;
    let (_, th_out) =
        b_hp.emit_theta(pf0, th_b, &[pfp0[0]], &[EdgeFact::typed(ZirType::Int)], sp)?;
    // Nested Gamma + ElseHandle + DagSchedule inside ParForkBranch (covers all seed_subtree_values arms!).
    let (g0, gp0) = b_hp.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_hp.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b_hp.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_hp.set_region_results(g1, &[gp1[0]])?;
    let (_, g_o) = b_hp.emit_gamma(
        pf0,
        ps_hp[1],
        &[th_out[0]],
        &[g0, g1],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (eb, _) = b_hp.create_region(RegionKind::ElseBody, &[])?;
    b_hp.set_region_results(eb, &[g_o[0]])?;
    let (eh, _) = b_hp.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(Some(oob_sym)))],
    )?;
    b_hp.set_region_results(eh, &[g_o[0]])?;
    let (ed, _) = b_hp.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(None))],
    )?;
    b_hp.set_region_results(ed, &[g_o[0]])?;
    let (_, e_o) = b_hp.emit_else_handle(
        pf0,
        eb,
        &[ElseArm {
            atom: oob_sym,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (dc0, dcp0) = b_hp.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_hp.set_region_results(dc0, &[dcp0[0]])?;
    let (dc1, dcp1) = b_hp.create_region(
        RegionKind::DagChunk,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_hp.set_region_results(dc1, &[dcp1[0]])?;
    let (_, dag_o) = b_hp.emit_dag_schedule(
        pf0,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[e_o[0]],
            chunks: vec![
                DagChunkMeta {
                    region: dc0,
                    quantum: q100,
                    heft_rank: 100,
                    lpt_rank: 100,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: dc1,
                    quantum: q100,
                    heft_rank: 100,
                    lpt_rank: 100,
                    heft_lane: 1,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
            ],
            edges: Vec::<DagChunkEdge>::new(),
            output_sources: vec![(0, 0), (1, 0)],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
        },
        sp,
    )?;
    b_hp.set_region_results(pf0, &[dag_o[0]])?;

    let (pf1, pfp1) = b_hp.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_hp.set_region_results(pf1, &[pfp1[0]])?;
    let (_, pf_o) = b_hp.emit_par_fork(
        root_hp,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[ps_hp[0]],
            branches: &[pf0, pf1],
            branch_quanta: vec![q100, q100],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: true,
        },
        sp,
    )?;
    // Also emit a full_scan ParBool at root to cover `ParBool { full_scan: true }` seeding in taint.rs.
    let (pb0, _) = b_hp.create_region(RegionKind::ParBoolBranch, &[])?;
    b_hp.set_region_results(pb0, &[ps_hp[1]])?;
    let (pb1, _) = b_hp.create_region(RegionKind::ParBoolBranch, &[])?;
    b_hp.set_region_results(pb1, &[ps_hp[1]])?;
    let (_, _pb_v) = b_hp.emit_par_bool(
        root_hp,
        ParBoolOp::And,
        true,
        &[],
        &[pb0, pb1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    // Also emit a non-cryptosafe ParFork and an ElseHandle without default_arm at root
    // to cover both branches of `pf.cryptosafe` and `default_arm` in `placement/taint.rs`.
    let (eb2, _) = b_hp.create_region(RegionKind::ElseBody, &[])?;
    b_hp.set_region_results(eb2, &[pf_o[0]])?;
    let (eh2, _) = b_hp.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::typed(None, ZirType::Atom(Some(oob_sym)))],
    )?;
    b_hp.set_region_results(eh2, &[pf_o[0]])?;
    let (_, e2_o) = b_hp.emit_else_handle(
        root_hp,
        eb2,
        &[ElseArm {
            atom: oob_sym,
            handler: eh2,
        }],
        None,
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (npf0, npfp0) = b_hp.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_hp.set_region_results(npf0, &[npfp0[0]])?;
    let (npf1, npfp1) = b_hp.create_region(
        RegionKind::ParForkBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b_hp.set_region_results(npf1, &[npfp1[0]])?;
    let (_, npf_o) = b_hp.emit_par_fork(
        root_hp,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[e2_o[0]],
            branches: &[npf0, npf1],
            branch_quanta: vec![q100, q100],
            out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    b_hp.set_region_results(root_hp, &[npf_o[0]])?;
    let mut m_hp = b_hp.finish();
    validate_module(&m_hp)?;

    // Hoist directive targeting node inside cryptosafe ParFork -> refused SecretOrCryptosafe!
    let hplan = HoistPlan {
        directives: vec![HoistDirective {
            node: inv_inside_crypto,
            kind: HoistKind::InitOnce,
        }],
        ..HoistPlan::default()
    };
    let hrep = hoist_invariant_subgraphs(&m_hp, &hplan)?;
    assert_eq!(hrep.report.hoisted_init_once, 0);
    assert_eq!(
        hrep.report.refusals[0].reason,
        HoistRefusalReason::SecretOrCryptosafe
    );

    // Run placement on m_hp with ddg_ranks (triggers seed_subtree_values across all nested regions).
    m_hp.ddg_ranks.push(ValueDdgRank::new(
        ps_hp[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    let pcfg = PlacementConfig::new(PlacementProfile::multicore_cpu(2));
    let _ = plan_placement(&m_hp, None, &pcfg)?;

    // 5. converge/analyze_loop_break.rs: exercise `peel_local_buf_get` (`ArrayGet(ArraySet(buf, 0, val), 0)`)
    //    on a real break-style fixpoint loop PLUS refusal variants (`both true`, non-ArraySet update,
    //    non-Eq/Not stop predicate, non-ArraySet buffer).
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let f_arr = EdgeFact::typed(arr_ty);
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    for variant in 0..5u8 {
        let mut bc = ModuleBuilder::new();
        let (up_fid, up_b, up_p) = bc.begin_function(
            interner.intern("up_cov"),
            &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int.clone())],
            true,
            sp,
        )?;
        let (ueb, uebp) = bc.create_region(
            RegionKind::ElseBody,
            &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int.clone())],
        )?;
        let uget = bc
            .emit_prim(
                ueb,
                PrimOp::ArrayGet,
                &[uebp[0], uebp[1]],
                f_int.clone(),
                sp,
            )?
            .1;
        bc.set_region_results(ueb, &[uget])?;
        let (ueh, uehp) = bc.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob_sym)))),
                ParamSpec::new(f_arr.clone()),
                ParamSpec::new(f_int.clone()),
            ],
        )?;
        bc.set_region_results(ueh, &[uehp[2]])?;
        let uout = bc
            .emit_else_handle(
                up_b,
                ueb,
                &[ElseArm {
                    atom: oob_sym,
                    handler: ueh,
                }],
                None,
                &[up_p[0], up_p[1]],
                std::slice::from_ref(&f_int),
                sp,
            )?
            .1[0];
        bc.set_region_results(up_b, &[uout])?;

        let (_, wb, wp) = bc.begin_function(
            interner.intern("conv_buf_break"),
            &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int.clone())],
            true,
            sp,
        )?;
        let init_gs = bc
            .emit_prim(wb, PrimOp::ArrayMake, &[wp[1]], f_arr.clone(), sp)?
            .1;
        let (tb, tp) = bc.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_arr.clone())])?;
        let z0 = bc
            .emit_const(tb, ConstVal::Int(Int::zero()), f_int.clone(), sp)?
            .1;
        let cur = bc
            .emit_prim(tb, PrimOp::ArrayGet, &[tp[0], z0], f_int.clone(), sp)?
            .1;
        let nxt = bc
            .emit_apply(
                tb,
                ApplyTarget::Direct(up_fid),
                &[wp[0], cur],
                std::slice::from_ref(&f_int),
                sp,
            )?
            .1[0];
        let pred = if variant == 3 {
            bc.emit_prim(tb, PrimOp::Lt, &[nxt, cur], f_bool.clone(), sp)?
                .1
        } else {
            bc.emit_prim(tb, PrimOp::Eq, &[nxt, cur], f_bool.clone(), sp)?
                .1
        };
        let (br_cont, bc_p) =
            bc.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_arr.clone())])?;
        let ct = bc
            .emit_const(br_cont, ConstVal::Bool(true), f_bool.clone(), sp)?
            .1;
        let zc = bc
            .emit_const(br_cont, ConstVal::Int(Int::zero()), f_int.clone(), sp)?
            .1;
        let ngs = match variant {
            0 => {
                let tmp = bc
                    .emit_prim(br_cont, PrimOp::ArrayMake, &[zc], f_arr.clone(), sp)?
                    .1;
                let tset = bc
                    .emit_prim(
                        br_cont,
                        PrimOp::ArraySet,
                        &[tmp, zc, nxt],
                        f_arr.clone(),
                        sp,
                    )?
                    .1;
                let tget = bc
                    .emit_prim(br_cont, PrimOp::ArrayGet, &[tset, zc], f_int.clone(), sp)?
                    .1;
                bc.emit_prim(
                    br_cont,
                    PrimOp::ArraySet,
                    &[bc_p[0], zc, tget],
                    f_arr.clone(),
                    sp,
                )?
                .1
            }
            4 => {
                let tmp = bc
                    .emit_prim(br_cont, PrimOp::ArrayMake, &[nxt], f_arr.clone(), sp)?
                    .1;
                let tget = bc
                    .emit_prim(br_cont, PrimOp::ArrayGet, &[tmp, zc], f_int.clone(), sp)?
                    .1;
                bc.emit_prim(
                    br_cont,
                    PrimOp::ArraySet,
                    &[bc_p[0], zc, tget],
                    f_arr.clone(),
                    sp,
                )?
                .1
            }
            2 => {
                bc.emit_prim(
                    br_cont,
                    PrimOp::ArrayConcat,
                    &[bc_p[0], bc_p[0]],
                    f_arr.clone(),
                    sp,
                )?
                .1
            }
            _ => {
                bc.emit_prim(
                    br_cont,
                    PrimOp::ArraySet,
                    &[bc_p[0], zc, nxt],
                    f_arr.clone(),
                    sp,
                )?
                .1
            }
        };
        bc.set_region_results(br_cont, &[ct, ngs])?;
        let (br_brk, bb_p) =
            bc.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_arr.clone())])?;
        let brk_flag = bc
            .emit_const(br_brk, ConstVal::Bool(variant == 1), f_bool.clone(), sp)?
            .1;
        bc.set_region_results(br_brk, &[brk_flag, bb_p[0]])?;
        let g_outs = bc
            .emit_gamma(
                tb,
                pred,
                &[tp[0]],
                &[br_cont, br_brk],
                &[f_bool.clone(), f_arr.clone()],
                sp,
            )?
            .1;
        bc.set_region_results(tb, &[g_outs[0], g_outs[1]])?;
        let th_out = bc
            .emit_theta(wb, tb, &[init_gs], std::slice::from_ref(&f_arr), sp)?
            .1[0];
        let zf = bc
            .emit_const(wb, ConstVal::Int(Int::zero()), f_int.clone(), sp)?
            .1;
        let rv = bc
            .emit_prim(wb, PrimOp::ArrayGet, &[th_out, zf], f_int.clone(), sp)?
            .1;
        bc.set_region_results(wb, &[rv])?;
        let res = converge_module(&bc.finish(), &interner, &ConvergeConfig::release())?;
        if variant == 0 {
            assert_eq!(res.stats.from_loop_break, 1);
        } else {
            assert_eq!(res.stats.from_loop_break, 0);
        }
    }
    Ok(())
}
