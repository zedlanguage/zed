//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `law_replay`
//! `group_d1`, `group_d2`, `group_d3`, and `group_d4` using exact BFS compact `NodeId`s.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    NodeRemapInfo, ParamSpec, PortOp, PrimOp, RegionKind, ReindexEmitSpec, RemapMoveKind,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

use crate::cert::{AlgebraLawId, RewriteStep, StepJustification, VerifyCert};

use super::r3_cov_laws6_tests::{bfs_compact_ids, try_replay_one};
use super::{LawReplayContext, replay_law_cert};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn cov_verify_groups_d1_d2_d3_d4_with_bfs_compact_ids() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("v7_d");
    let ctx = LawReplayContext::strict();
    let port_sym = interner.intern("p");
    let mut umap = f_map_int();
    umap.alias = AliasClass::Unique;

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
            ParamSpec::new(umap),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_set_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::State(port_sym))),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, cbig) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(i128::from(i64::MAX) + 10)),
        f_int(),
        sp(),
    )?;
    let (_, fl4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, a2) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0, c1], f_arr_int(), sp())?;
    let (_, a_p) = b.emit_prim(rid, PrimOp::ArrayMake, &[ps[4]], f_arr_int(), sp())?;
    let (ac_ne, _) = b.emit_prim(rid, PrimOp::ArrayConcat, &[a2, a2], f_arr_int(), sp())?;
    let (mg_na, _) = b.emit_prim(rid, PrimOp::MapGet, &[a2, c0], f_int(), sp())?;
    let (pr2, pp2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, cz2) = b.emit_const(pr2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt2) = b.emit_prim(pr2, PrimOp::Gt, &[pp2[0], cz2], f_bool(), sp())?;
    b.set_region_results(pr2, &[gt2])?;
    let (_, pred2) = b.emit_lambda(
        rid,
        pr2,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (pr1, pp1) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, cz1) = b.emit_const(pr1, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt1) = b.emit_prim(pr1, PrimOp::Gt, &[pp1[0], cz1], f_bool(), sp())?;
    b.set_region_results(pr1, &[gt1])?;
    let (_, pred1) = b.emit_lambda(
        rid,
        pr1,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (pr_t, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, cbt) = b.emit_const(pr_t, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(pr_t, &[cbt])?;
    let (_, pred_t) = b.emit_lambda(
        rid,
        pr_t,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (d_a2k, _) = b.emit_prim(rid, PrimOp::Discard, &[a2, pred2], f_arr_int(), sp())?;
    let (d_a2n, _) = b.emit_prim(rid, PrimOp::Discard, &[a2, ps[4]], f_arr_int(), sp())?;
    let (d_a2t, _) = b.emit_prim(rid, PrimOp::Discard, &[a2, pred_t], f_arr_int(), sp())?;
    let (d_ap, _) = b.emit_prim(rid, PrimOp::Discard, &[a_p, pred1], f_arr_int(), sp())?;

    let j_ty = ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Tuple(vec![ZirType::Unknown, ZirType::Int])),
    );
    let (jn, jv) = b.emit_prim(
        rid,
        PrimOp::Join3,
        &[ps[0], ps[1], fl4],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_ok, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, pred2],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_nl, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, ps[4]],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_1p, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, pred1],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_pa, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], pred2], f_map_int(), sp())?;
    let (dj_nr, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, pred2],
        EdgeFact::typed(j_ty),
        sp(),
    )?;
    let (pc0, _) = b.emit_port_call(
        rid,
        port_sym,
        PortOp::Read,
        &[ps[5]],
        &[f_int(), EdgeFact::typed(ZirType::State(port_sym))],
        sp(),
    )?;

    let (_, r_05) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, r_bl) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[cbig, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, r_bh) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, cbig],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (rg_hi, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r_05, c10], f_int(), sp())?;
    let (rg_bl, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r_bl, c0], f_int(), sp())?;
    let (rg_bh, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r_bh, c0], f_int(), sp())?;
    let (_, mm_nc) = b.emit_prim(rid, PrimOp::MapMake, &[ps[4], c1], f_map_int(), sp())?;
    let (mg_nc, _) = b.emit_prim(rid, PrimOp::MapGet, &[mm_nc, c0], f_int(), sp())?;
    let (gb_a, gbv_a) = b.emit_prim(
        rid,
        PrimOp::Group,
        &[ps[2], pred1],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    let (gbg_a, _) = b.emit_prim(
        rid,
        PrimOp::MapGet,
        &[gbv_a, c0],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    let (gb_s, gbv_s) = b.emit_prim(
        rid,
        PrimOp::Group,
        &[ps[3], pred1],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    let (gbg_s, _) = b.emit_prim(
        rid,
        PrimOp::MapGet,
        &[gbv_s, c0],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    let (gb_u, gbv_u) = b.emit_prim(
        rid,
        PrimOp::Group,
        &[ps[0], pred1],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    let (gbg_u, _) = b.emit_prim(
        rid,
        PrimOp::MapGet,
        &[gbv_u, c0],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    let (r_nc, _) = b.emit_prim(rid, PrimOp::Reindex, &[ps[2], pred1], f_arr_int(), sp())?;
    let (ps_nm, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[2], fl4, pred2, c0],
        f_int(),
        sp(),
    )?;
    let (ps_nf, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[2], ps[4], pred2, c0],
        f_int(),
        sp(),
    )?;
    b.set_region_results(rid, &[c0])?;
    let mut m = b.finish();
    if let Some(n) = m.nodes.get_mut(pc0) {
        n.inputs.len = 0;
    }
    for n in [d_a2k, d_a2n, d_a2t, d_ap, dj_ok, dj_nl, dj_1p, dj_pa] {
        m.remaps.push(NodeRemapInfo {
            node: n,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    m.remaps.push(NodeRemapInfo {
        node: r_nc,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    for (law, nodes) in [
        (AlgebraLawId::EmptySingletonFam, vec![ac_ne]),
        (AlgebraLawId::EmptySingletonFam, vec![mg_na]),
        (AlgebraLawId::DiscardFamFusion, vec![d_a2k]),
        (AlgebraLawId::DiscardFamFusion, vec![d_a2n]),
        (AlgebraLawId::DiscardFamFusion, vec![d_a2t]),
        (AlgebraLawId::DiscardFamFusion, vec![d_ap]),
        (AlgebraLawId::PredicatePushdown, vec![jn, dj_ok]),
        (AlgebraLawId::PredicatePushdown, vec![jn, dj_nl]),
        (AlgebraLawId::PredicatePushdown, vec![jn, dj_1p]),
        (AlgebraLawId::PredicatePushdown, vec![dj_pa]),
        (AlgebraLawId::PredicatePushdown, vec![jn, dj_nr]),
        (AlgebraLawId::PortCommutationBarrier, vec![ac_ne, mg_na]),
        (AlgebraLawId::PortCommutationBarrier, vec![pc0, pc0]),
        (AlgebraLawId::LookupThroughFam, vec![rg_hi]),
        (AlgebraLawId::LookupThroughFam, vec![rg_bl]),
        (AlgebraLawId::LookupThroughFam, vec![rg_bh]),
        (AlgebraLawId::LookupThroughFam, vec![mg_nc]),
        (AlgebraLawId::LookupThroughGroup, vec![gb_a, gbg_a]),
        (AlgebraLawId::LookupThroughGroup, vec![gb_s, gbg_s]),
        (AlgebraLawId::LookupThroughGroup, vec![gb_u, gbg_u]),
        (AlgebraLawId::OrderPreservingReindex, vec![r_nc]),
        (AlgebraLawId::RankPassBijection, vec![r_nc]),
        (AlgebraLawId::OrderReversalDualFold, vec![ps_nm]),
        (AlgebraLawId::OrderReversalDualFold, vec![ps_nf]),
        (AlgebraLawId::OrderReversalDualFold, vec![ac_ne]),
    ] {
        try_replay_one(&m, &interner, &ctx, law, &nodes)?;
    }
    Ok(())
}

#[test]
fn reindex_fusion_replay_rejects_arity2_key_lambdas() -> Res {
    let mut it = Interner::new();
    let ctx = LawReplayContext::strict();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        it.intern("v_law2_a2"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (l1, lp1) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(l1, &[lp1[0]])?;
    let fn1 = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, u_lam) = b.emit_lambda(rid, l1, 1, 1, &[], fn1, sp())?;
    let (l2, lp2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(l2, &[lp2[0]])?;
    let fn2 = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, b_lam) = b.emit_lambda(rid, l2, 2, 1, &[], fn2, sp())?;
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
    cert.digest = alpha_hash_cert(&cert, &it);
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let (n1, v1) = b.emit_reindex(rid, ps[0], b_lam, None, spec.clone(), f_map_int(), sp())?;
    let (n2, v2) = b.emit_reindex(rid, v1, u_lam, None, spec.clone(), f_map_int(), sp())?;
    let (n3, v3) = b.emit_reindex(rid, v2, u_lam, None, spec.clone(), f_map_int(), sp())?;
    let (n4, v4) = b.emit_reindex(rid, v3, b_lam, None, spec, f_map_int(), sp())?;
    b.set_region_results(rid, &[v4])?;
    let m = b.finish();
    let h = alpha_hash_module(&m, &it)?;
    for pair in [[n1, n2], [n3, n4]] {
        let vc = VerifyCert {
            initial: h,
            final_addr: h,
            steps: vec![RewriteStep {
                before: h,
                after: h,
                matched: bfs_compact_ids(&m, &pair),
                justification: StepJustification::Law {
                    law: AlgebraLawId::ReindexFusion,
                    side: None,
                },
            }],
        };
        assert!(replay_law_cert(&m, &m, &vc, &it, &ctx).is_err());
    }
    Ok(())
}
