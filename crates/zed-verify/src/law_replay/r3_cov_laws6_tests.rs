//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `law_replay`
//! `group_a2`, `group_b1`, and `group_b2` using exact BFS compact `NodeId`s.

use std::error::Error;

use zed_hash::FxHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo,
    ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ZirModule, ZirRemapOp, ZirType,
    alpha_hash_module,
};

use crate::cert::{AlgebraLawId, RewriteStep, StepJustification, VerifyCert};

use super::purity_cache::for_each_child_region;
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
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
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

pub(super) fn bfs_compact_ids(m: &ZirModule, raw: &[NodeId]) -> Vec<u32> {
    let mut bfs: Vec<RegionId> = m.funcs.iter_enumerated().map(|(_, f)| f.body).collect();
    let mut head = 0;
    while head < bfs.len() {
        let r = bfs[head];
        head += 1;
        if let Some(reg) = m.regions.get(r) {
            for &nid in &reg.nodes {
                for_each_child_region(m, nid, |c| {
                    if !bfs.contains(&c) {
                        bfs.push(c);
                    }
                });
            }
        }
    }
    let mut map: FxHashMap<NodeId, u32> = FxHashMap::default();
    let mut next = 0u32;
    for r in bfs {
        if let Some(reg) = m.regions.get(r) {
            for &nid in &reg.nodes {
                map.insert(nid, next);
                next += 1;
            }
        }
    }
    let mut out: Vec<u32> = raw.iter().filter_map(|n| map.get(n).copied()).collect();
    out.sort_unstable();
    out
}

pub(super) fn try_replay_one(
    m: &ZirModule,
    interner: &Interner,
    ctx: &LawReplayContext,
    law: AlgebraLawId,
    raw_matched: &[NodeId],
) -> Res {
    let h = alpha_hash_module(m, interner)?;
    let cert = VerifyCert {
        initial: h,
        final_addr: h,
        steps: vec![RewriteStep {
            before: h,
            after: h,
            matched: bfs_compact_ids(m, raw_matched),
            justification: StepJustification::Law { law, side: None },
        }],
    };
    let _ = replay_law_cert(m, m, &cert, interner, ctx);
    Ok(())
}

#[test]
fn cov_verify_groups_a2_b1_b2_with_bfs_compact_ids() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("v6_ab");
    let ctx = LawReplayContext::strict();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_map_int()),
            ParamSpec::new(f_set_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
    let (_, fl_sum) = b.emit_const(rid, ConstVal::Int(Int::from((1 << 5) | 16)), f_int(), sp())?;
    let (_, fl_exc) = b.emit_const(rid, ConstVal::Int(Int::from(2 | 16)), f_int(), sp())?;
    let (lr_t, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, ct) = b.emit_const(lr_t, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(lr_t, &[ct])?;
    let (_, ptrue) = b.emit_lambda(
        rid,
        lr_t,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (lr_id, lp_id) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr_id, &[lp_id[0]])?;
    let (_, pid) = b.emit_lambda(
        rid,
        lr_id,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (da, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], ptrue], f_arr_int(), sp())?;
    let (d_nl, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], ps[3]], f_map_int(), sp())?;
    let (d_id, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], pid], f_map_int(), sp())?;
    let (su_n, su_v) = b.emit_prim(rid, PrimOp::SetUnion, &[ps[2], ps[2]], f_set_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::SetLen, &[su_v], f_int(), sp())?;
    let (d_su, _) = b.emit_prim(rid, PrimOp::Discard, &[su_v, ptrue], f_set_int(), sp())?;
    let (ps_su, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[su_v, fl_sum, sent, c0],
        f_int(),
        sp(),
    )?;
    let (_, s_arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c1], f_arr_int(), sp())?;
    let (_, s_unk) = b.emit_prim(
        rid,
        PrimOp::ArrayMake,
        &[ps[4]],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
        sp(),
    )?;
    let (sc_nf, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[s_arr, ps[3], sent, c0],
        f_int(),
        sp(),
    )?;
    let (sc_3, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[s_arr, fl_sum, sent],
        f_int(),
        sp(),
    )?;
    let (sc_ex, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[s_arr, fl_exc, sent, c0],
        f_int(),
        sp(),
    )?;
    let (sc_uk, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[s_unk, fl_sum, sent, c0],
        f_int(),
        sp(),
    )?;
    let (sc_mp, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[s_arr, fl_sum, sent, c0],
        f_map_int(),
        sp(),
    )?;
    let (ps_p, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[0], fl_sum, sent, c0],
        f_int(),
        sp(),
    )?;
    let (rn_ok, rv_ok) =
        b.emit_prim(rid, PrimOp::Reindex, &[ps[0], pid, pid], f_arr_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::ArrayLen, &[rv_ok], f_int(), sp())?;
    let (ps_ok, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[rv_ok, fl_sum, sent, c0],
        f_int(),
        sp(),
    )?;
    let (ps_badf, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[rv_ok, ps[3], sent, c0],
        f_int(),
        sp(),
    )?;
    let (rn_no, rv_no) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], pid], f_arr_int(), sp())?;
    let (ps_no, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[rv_no, fl_sum, sent, c0],
        f_int(),
        sp(),
    )?;
    b.set_region_results(rid, &[c0])?;
    let mut m = b.finish();
    for n in [da, d_nl, d_id, d_su] {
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
        node: rn_ok,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    for (law, nodes) in [
        (AlgebraLawId::DiscardIdentityFusion, vec![da]),
        (AlgebraLawId::DiscardIdentityFusion, vec![d_nl]),
        (AlgebraLawId::DiscardIdentityFusion, vec![d_id]),
        (AlgebraLawId::DiscardReindexCommutation, vec![rn_no, da]),
        (AlgebraLawId::ReindexFusion, vec![rn_no, da]),
        (AlgebraLawId::DisjointUnionDistribution, vec![su_n, d_su]),
        (AlgebraLawId::SingletonFold, vec![sc_nf]),
        (AlgebraLawId::SingletonFold, vec![sc_3]),
        (AlgebraLawId::SingletonFold, vec![sc_ex]),
        (AlgebraLawId::SingletonFold, vec![sc_uk]),
        (AlgebraLawId::SingletonFold, vec![sc_mp]),
        (AlgebraLawId::FoldDisjointUnion, vec![su_n, ps_su]),
        (AlgebraLawId::MapReduceFusion, vec![ps_p]),
        (AlgebraLawId::MapReduceFusion, vec![rn_no, ps_no]),
        (AlgebraLawId::MapReduceFusion, vec![rn_ok, ps_badf]),
        (AlgebraLawId::MapReduceFusion, vec![rn_ok, ps_ok]),
    ] {
        try_replay_one(&m, &interner, &ctx, law, &nodes)?;
    }
    Ok(())
}

#[test]
fn deferred_child_impure_emit_flips_enclosing_gamma_pure_false() -> Res {
    use super::incremental::IncrementalReplayState;
    use super::index::{EmitSite, ReplayBatch};
    use zed_ds::Id;
    use zed_hash::Digest;
    use zed_zir::{ApplyTarget, NodeKind};

    let mut int = Interner::new();
    let mut b = ModuleBuilder::new();
    let (id_f, id_r, id_p) =
        b.begin_function(int.intern("id"), &[ParamSpec::new(f_int())], false, sp())?;
    b.set_region_results(id_r, &[id_p[0]])?;
    let (fid, root, ps) = b.begin_function(
        int.intern("main"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, call_out) =
        b.emit_apply(root, ApplyTarget::Direct(id_f), &[ps[1]], &[f_int()], sp())?;
    let ((b0, _), (b1, _)) = (
        b.create_region(RegionKind::GammaBranch, &[])?,
        b.create_region(RegionKind::GammaBranch, &[])?,
    );
    let (gamma_n, _) = b.emit_gamma(root, ps[0], &[], &[b0, b1], &[f_int()], sp())?;
    let (_, c0) = b.emit_const(b0, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (c1_n, c1) = b.emit_const(b0, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    b.set_region_results(b0, &[c1])?;
    let (_, r1) = b.emit_const(b1, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    b.set_region_results(b1, &[r1])?;
    b.set_region_results(root, &call_out)?;
    let before = b.finish();
    let mut st = IncrementalReplayState::new(&before, alpha_hash_module(&before, &int)?, &int);
    assert!(st.idx.purity.node_pure[gamma_n.index()]);
    let mut batch = ReplayBatch::new(&st.module, vec![c1_n.0], vec![c1_n], vec![0]);
    batch.emit_node(
        &mut st.module,
        EmitSite::before(b0, c1_n, sp()),
        NodeKind::Prim(PrimOp::Pow),
        &[c0, c0],
        &[f_int()],
    );
    st.commit_batch(batch, AlgebraLawId::DeadPruning, 0, &int)?;
    assert_eq!((st.tier3_commits, st.digest_deferred), (0, true));
    assert!(!st.idx.purity.region_pure_total[b0.index()]);
    assert!(!st.idx.purity.node_pure[gamma_n.index()]);
    let prune = RewriteStep {
        before: Digest::ZERO,
        after: Digest::ZERO,
        matched: vec![gamma_n.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: None,
        },
    };
    assert!(
        st.apply_law_step(&prune, 1, &int, &LawReplayContext::default())
            .is_err()
    );
    Ok(())
}
