//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `zed-opt`
//! `laws/{group_b1_scan, group_b1, group_b2, group_c1, group_d1, group_d2,
//! group_d3, group_d3_group, guards, linear}` and `fuse/{analyze_loop, guards, prune}`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp,
    RegionKind, ValueKeyPath, ZirRemapOp, ZirType,
};

use crate::fuse::guards::{is_node_directly_impure, prefix_scan_sound_to_sequentialize};
use crate::fuse::prune::{downgrade_shared_container_aliases, prune_orphaned_pure_defs};
use crate::laws::guards::{proved_nonzero_int, value_non_atom_pure};
use crate::laws::index::{ModuleIndex, RewriteBatch};
use crate::{FuseConfig, LawConfig, apply_law, fuse_module};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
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
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn cov_opt_b1_scan_b2_d2_and_d3_group_edges() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt_edges");
    let nf = interner.intern("notFound");
    let mut cfg = LawConfig::release();
    cfg.not_found_atom = Some(nf);

    // Law 8 fast_op codes: IntMul(2), F64Mul(12), no-init IntAdd(1), exclusive IntAdd(1), Array(Unknown) out.
    for &(code, is_f64, has_init, exclusive, unknown_inner) in &[
        (1i64, false, false, false, true),
        (1, false, true, true, false),
        (2, false, true, false, false),
        (12, true, true, false, false),
        (11, true, false, false, false),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (elem, init, arr_f, out_f) = if is_f64 {
            let (_, e) = b.emit_const(rid, ConstVal::F64(CanonF64::new(2.0)), f_f64(), sp())?;
            let (_, iv) = b.emit_const(rid, ConstVal::F64(CanonF64::new(3.0)), f_f64(), sp())?;
            (e, iv, f_arr_f64(), f_arr_f64())
        } else {
            let (_, e) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            let (_, iv) = b.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
            let of = if unknown_inner {
                EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)))
            } else {
                f_arr_int()
            };
            (e, iv, f_arr_int(), of)
        };
        let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
        let flags = (code << 5) | if has_init { 16 } else { 0 } | if exclusive { 1 } else { 0 };
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[elem], arr_f, sp())?;
        let args = if has_init {
            vec![arr, fl, sent, init]
        } else {
            vec![arr, fl, sent]
        };
        let (_, out) = b.emit_prim(rid, PrimOp::PrefixScan, &args, out_f, sp())?;
        b.set_region_results(rid, &[out])?;
        let res = apply_law(&b.finish(), &interner, AlgebraLawId::SingletonFold, &cfg)?;
        assert_eq!(res.cert.steps.len(), 1);
    }

    // Law 22 with Array(Int) + Range(Int) sides covers discard_side_fact & side_kv_types.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let j_ty = ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
        );
        let (_, j) = b.emit_prim(
            rid,
            PrimOp::Join3,
            &[ps[0], ps[1], fl],
            EdgeFact::typed(j_ty.clone()),
            sp(),
        )?;
        let (pr, pp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
                    ZirType::Int,
                    ZirType::Int,
                ]))),
            ],
        )?;
        let (_, c0) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], c0], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pred) = b.emit_lambda(
            rid,
            pr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![
                    ZirType::Int,
                    ZirType::Tuple(vec![ZirType::Int, ZirType::Int]),
                ],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(
            rid,
            PrimOp::Discard,
            &[j, pred],
            EdgeFact::typed(j_ty),
            sp(),
        )?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        assert_eq!(
            apply_law(&m, &interner, AlgebraLawId::PredicatePushdown, &cfg)?
                .cert
                .steps
                .len(),
            1
        );
    }

    // Law 25 with Set(Int) and Array(Int) + Union([Set(Int), Atom(notFound)]) buckets.
    for is_set in [true, false] {
        let mut b = ModuleBuilder::new();
        let src_f = if is_set {
            EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
        } else {
            f_arr_int()
        };
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(src_f), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (gr, gp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(gr, &[gp[0]])?;
        let (_, gfn) = b.emit_lambda(
            rid,
            gr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let bucket_ty = if is_set {
            ZirType::Set(Box::new(ZirType::Int))
        } else {
            ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))
        };
        let grp_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(bucket_ty.clone()));
        let (gn, gv) = b.emit_prim(
            rid,
            PrimOp::Group,
            &[ps[0], gfn],
            EdgeFact::typed(grp_ty),
            sp(),
        )?;
        let out_f = EdgeFact::typed(ZirType::Union(vec![bucket_ty, ZirType::Atom(Some(nf))]));
        let (_, getv) = b.emit_prim(rid, PrimOp::MapGet, &[gv, ps[1]], out_f, sp())?;
        b.set_region_results(rid, &[getv])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: gn,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Widen,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        assert_eq!(
            apply_law(&m, &interner, AlgebraLawId::LookupThroughGroup, &cfg)?
                .cert
                .steps
                .len(),
            usize::from(!is_set)
        );
    }
    Ok(())
}

#[test]
fn cov_opt_guards_fuse_nonzero_and_acc_escape() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt_guards");
    let mut neg_iv = f_int();
    neg_iv.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(-9), Int::from(-1))),
        ..DomainSummary::default()
    });
    let mut bot_iv = f_int();
    bot_iv.domain = Some(DomainSummary {
        is_bottom: true,
        ..DomainSummary::default()
    });
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(neg_iv),
            ParamSpec::new(bot_iv),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, arr1) = b.emit_prim(rid, PrimOp::ArrayMake, &[c5], uniq_arr.clone(), sp())?;
    let (_, arr0) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, alen1) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr1], f_int(), sp())?;
    let (_, alen0) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr0], f_int(), sp())?;
    let (_, rng_pos) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[c0, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rng_empty) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c5, c0],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rlen_pos) = b.emit_prim(rid, PrimOp::RangeLen, &[rng_pos], f_int(), sp())?;
    let (_, rlen_empty) = b.emit_prim(rid, PrimOp::RangeLen, &[rng_empty], f_int(), sp())?;
    let (_, dup) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[arr1, arr1],
        EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Array(Box::new(ZirType::Int)),
        ])),
        sp(),
    )?;

    // Build a DictMerger loop whose `acc` escapes to `MapLen(acc)` inside `ThetaBody` so
    // `acc_used_only_at_sites` rejects it cleanly in `analyze_loop`.
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[c0, len], f_bool(), sp())?;
    let (_, m0) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[m0])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
    let (_, esc_len) = b.emit_prim(tb, PrimOp::MapLen, &[tp[1]], f_int(), sp())?;
    let (_, m1) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], x, esc_len], f_map_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[ct, ni, m1])?;
    let (_, t) = b.emit_theta(lb, tb, &[c0, m0], &[f_int(), f_map_int()], sp())?;
    b.set_region_results(lb, &[t[1]])?;
    let (_, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_map_int()], sp())?;
    let _ = dup;
    b.set_region_results(rid, &[g[0]])?;
    let mut m = b.finish();

    let idx = ModuleIndex::build(&m);
    assert!(proved_nonzero_int(&m, &idx, ps[1]).is_some());
    assert!(proved_nonzero_int(&m, &idx, ps[2]).is_none());
    assert!(proved_nonzero_int(&m, &idx, alen1).is_some());
    assert!(proved_nonzero_int(&m, &idx, alen0).is_none());
    assert_eq!(proved_nonzero_int(&m, &idx, rlen_pos), Some(Int::from(6)));
    assert!(proved_nonzero_int(&m, &idx, rlen_empty).is_none());
    assert!(value_non_atom_pure(&m, &idx, alen1));
    assert!(is_node_directly_impure(&m, zed_zir::NodeId(9999)));
    assert!(!prefix_scan_sound_to_sequentialize(
        &m,
        &idx,
        zed_zir::NodeId(9999),
        &FuseConfig::default()
    ));
    downgrade_shared_container_aliases(&mut m);
    m.keypaths.push(ValueKeyPath {
        value: alen1,
        source: Some(ps[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(ps[1])]),
        origin: OriginDescriptor::new(None, sp()),
    });
    m.keypaths.push(ValueKeyPath {
        value: alen0,
        source: None,
        transform: LineageTransform::Root,
        keypath: KeyPath::from_steps(vec![KeyStep::Rank(0)]),
        origin: OriginDescriptor::new(None, sp()),
    });
    let mut pbatch = RewriteBatch::new(&m, 64);
    pbatch.mark_dead(zed_zir::NodeId(m.nodes.len() as u32 - 1));
    prune_orphaned_pure_defs(&m, &mut pbatch);
    // Cascade-delete an orphaned pure Lambda whose body uses an outer pure Const,
    // a non-prunable Div, and an already-dead inner node to cover `fuse/prune.rs`.
    let mut bl = ModuleBuilder::new();
    let (lfid, lrid, lps) = bl.begin_function(
        f,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bl.set_entry(lfid);
    let (_, outer_c) = bl.emit_const(lrid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, outer_div) = bl.emit_prim(lrid, PrimOp::Div, &[lps[1], outer_c], f_int(), sp())?;
    let (lbody, lbp) = bl.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (inner_dead, _) = bl.emit_const(lbody, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, ladd) = bl.emit_prim(lbody, PrimOp::Add, &[lbp[0], outer_div], f_int(), sp())?;
    bl.set_region_results(lbody, &[ladd])?;
    let (lam_n, lam_v) = bl.emit_lambda(
        lrid,
        lbody,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (reidx_n, _) = bl.emit_prim(lrid, PrimOp::Reindex, &[lps[0], lam_v], f_arr_int(), sp())?;
    bl.set_region_results(lrid, &[lps[1]])?;
    let ml = bl.finish();
    let mut lbatch = RewriteBatch::new(&ml, 64);
    lbatch.mark_dead(reidx_n);
    lbatch.mark_dead(inner_dead);
    prune_orphaned_pure_defs(&ml, &mut lbatch);
    assert!(lbatch.is_dead(lam_n));
    assert!(
        fuse_module(&m, &interner, &FuseConfig::default())?
            .cert
            .steps
            .is_empty()
    );
    Ok(())
}

mod o3_stream_eval_tests {
    use crate::{StreamPlanExecutor, StreamRow};
    use std::collections::BTreeMap;
    use std::error::Error;
    use zed_zir::{
        OrderTag, StreamEffect, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
        WaveScopeDepth,
    };

    #[test]
    fn cov_stream_fuse_eval_nested_fix_feedback() -> Result<(), Box<dyn Error>> {
        let mk = |id, d, kind| StreamStage {
            id: StreamStageId(id),
            region_id: 0,
            scope: WaveScopeDepth(d),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind,
        };
        let plan = StreamPlan {
            stages: vec![
                mk(
                    0,
                    0,
                    StreamStageKind::Source {
                        source_id: 0,
                        initially_distinct: false,
                    },
                ),
                mk(
                    1,
                    1,
                    StreamStageKind::EnterScope {
                        input: StreamStageId(0),
                        inner_scope: 1,
                    },
                ),
                mk(
                    2,
                    1,
                    StreamStageKind::NestedFixFeedback {
                        input: StreamStageId(3),
                        step_inc: 2,
                    },
                ),
                mk(
                    3,
                    1,
                    StreamStageKind::NestedFixFeedback {
                        input: StreamStageId(1),
                        step_inc: 1,
                    },
                ),
            ],
            outputs: vec![StreamStageId(2), StreamStageId(3)],
        };
        let mut exec = StreamPlanExecutor::new(plan)?;
        let w1 = BTreeMap::from([(0_u32, vec![StreamRow::new(10, 1, 1)])]);
        let w2 = BTreeMap::from([(0_u32, vec![StreamRow::new(20, 2, 1)])]);
        let _ = exec.step_wave(&w1)?;
        let _ = exec.step_wave(&w2)?;
        assert_eq!(exec.step_wave(&w1)?.len(), 2);
        Ok(())
    }
}
