#![forbid(unsafe_code)]
//! Deep integration coverage suite (part A) for `zed-verify::fuse_check`:
//! - Multi-step snapshot-free `verify_fusion_cert` (horizontal -> vertical)
//! - `Map` and `Range` root sources (`emit.rs`)
//! - `HighDiscard` producer (2-arg) -> `HighGroup` (2-arg) consumer (`replay_high.rs`, `replay_vert.rs`)
//! - `Map` stage with inner `Gamma`, `Lambda`, `Direct`/`Indirect` `Apply`, `Div`/`Mod`,
//!   `AliasClass::Region`, `Return`, `NodeRemapInfo`, and `ValueKeyPath` (`inliner.rs`, `compact.rs`, `prune.rs`, `guards.rs`)
//! - `HighReindex` consumer with `val_fn` (`replay_high.rs`)
//! - Complex uninvolved-function framing & `InvalidFusedNode` identical-body rejection (`audit.rs`, `audit_hash.rs`).

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, Grade, RewriteStep,
    StepJustification, VerifyCert, verify_fusion_cert, verify_fusion_step,
};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy,
    IntInterval, KeyPath, KeyStep, LineageTransform, ModuleBuilder, NodeId, NodeKind,
    NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, RegionId, RegionKind,
    RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_cert, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_pos_int() -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval::at_least(Int::one())),
        ..DomainSummary::default()
    });
    f
}
fn f_neg_int() -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval::at_most(Int::from(-1))),
        ..DomainSummary::default()
    });
    f
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_int_u() -> EdgeFact {
    let mut f = f_arr_int();
    f.alias = AliasClass::Unique;
    f
}
fn f_range_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_map_grp_u() -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
    ));
    f.alias = AliasClass::Unique;
    f
}

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn emit_map(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Add, &[x, ck], f_int(), sp())?;
    let (_, pu) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, pu])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_sum(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, xk) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], xk], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_fused_map_sum(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    add_k: i64,
    mul_k: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck1) = b.emit_const(tb, ConstVal::Int(Int::from(add_k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Add, &[x, ck1], f_int(), sp())?;
    let (_, ck2) = b.emit_const(tb, ConstVal::Int(Int::from(mul_k)), f_int(), sp())?;
    let (_, yk) = b.emit_prim(tb, PrimOp::Mul, &[y, ck2], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], yk], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (tn, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((tn, gouts[0]))
}

fn find_gamma_nodes_in_root(m: &ZirModule) -> Vec<u32> {
    let root = m.funcs.get(zed_zir::FuncId(0)).map(|f| f.body);
    let Some(rid) = root else {
        return Vec::new();
    };
    let Some(reg) = m.regions.get(rid) else {
        return Vec::new();
    };
    reg.nodes
        .iter()
        .copied()
        .filter(|&nid| {
            matches!(
                m.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Gamma { .. })
            )
        })
        .map(|n| n.0)
        .collect()
}

#[test]
fn verifies_multistep_snapshot_free_cert_and_rejects_corrupt_intermediate() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let ctx = FuseCheckContext::strict();

    // State 0: pipeline A (Map +1 -> Sum *2) + pipeline B (Map +3 -> Sum *5)
    let mut b0 = ModuleBuilder::new();
    let (fid, rid, ps) = b0.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b0.set_entry(fid);
    let (pa, ma) = emit_map(&mut b0, rid, ps[0], 1)?;
    let (ca, sa) = emit_sum(&mut b0, rid, ma, 2)?;
    let (pb, mb) = emit_map(&mut b0, rid, ps[0], 3)?;
    let (cb, sb) = emit_sum(&mut b0, rid, mb, 5)?;
    let (_, tot0) = b0.emit_prim(rid, PrimOp::Add, &[sa, sb], f_int(), sp())?;
    b0.set_region_results(rid, &[tot0])?;
    let m0 = b0.finish();

    // State 1 (after fusing pipeline A only): note compaction places root nodes first, then BFS regions!
    let mut b1 = ModuleBuilder::new();
    let (fid, rid, ps) = b1.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b1.set_entry(fid);
    let (ta_mid, sa1) = emit_fused_map_sum(&mut b1, rid, ps[0], 1, 2)?;
    let (_pb1, mb1) = emit_map(&mut b1, rid, ps[0], 3)?;
    let (_cb1, sb1) = emit_sum(&mut b1, rid, mb1, 5)?;
    let (_, tot1) = b1.emit_prim(rid, PrimOp::Add, &[sa1, sb1], f_int(), sp())?;
    b1.set_region_results(rid, &[tot1])?;
    let m1 = b1.finish();
    // Exact compacted root Gamma IDs in State 1:
    // After BFS compaction of `m0` fusing `(pa, ca)`: root region is RegionId(0) so nodes in root
    // are numbered in order: init(0), len(1), z(2), has(3), gamma_A(4), len_b(5), z_b(6), has_b(7),
    // init_b(8), gamma_pb(9), len_cb(10), z_cb(11), has_cb(12), init_cb(13), gamma_cb(14), add(15)!
    let gammas_m1 = find_gamma_nodes_in_root(&m1);
    assert_eq!(gammas_m1.len(), 3);
    // Compute exact NodeId of `theta_A` after BFS compaction of `m0`:
    // Region 0 has 16 nodes (0..16), Region 1 (eb_A) has 0, Region 2 (lb_A) has theta_A -> NodeId(16)!
    let m1_pb = 9u32;
    let m1_cb = 14u32;
    let m1_ta = 16u32;

    // State 2: both pipelines fused
    let mut b2 = ModuleBuilder::new();
    let (fid, rid, ps) = b2.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b2.set_entry(fid);
    let (_, sa2) = emit_fused_map_sum(&mut b2, rid, ps[0], 1, 2)?;
    let (tb_fin, sb2) = emit_fused_map_sum(&mut b2, rid, ps[0], 3, 5)?;
    let (_, tot2) = b2.emit_prim(rid, PrimOp::Add, &[sa2, sb2], f_int(), sp())?;
    b2.set_region_results(rid, &[tot2])?;
    let m2 = b2.finish();

    let h0 = alpha_hash_module(&m0, &interner)?;
    let h1 = alpha_hash_module(&m1, &interner)?;
    let h2 = alpha_hash_module(&m2, &interner)?;

    let mut m0_matched = vec![pa.0, ca.0];
    m0_matched.sort_unstable();
    let mut m1_matched = vec![m1_pb, m1_cb];
    m1_matched.sort_unstable();

    let cert = VerifyCert {
        initial: h0,
        final_addr: h2,
        steps: vec![
            RewriteStep {
                before: h0,
                after: h1,
                matched: m0_matched.clone(),
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Merger,
                    producers: vec![pa.0],
                    consumers: vec![ca.0],
                    fused: m1_ta,
                }),
            },
            RewriteStep {
                before: h1,
                after: h2,
                matched: m1_matched,
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Merger,
                    producers: vec![m1_pb],
                    consumers: vec![m1_cb],
                    fused: tb_fin.0,
                }),
            },
        ],
    };
    let reports = verify_fusion_cert(&m0, &m2, &cert, &interner, &ctx)?;
    assert_eq!(reports.len(), 2);
    assert_eq!(reports[0].deforested_count, 1);
    assert_eq!(reports[1].deforested_count, 1);
    assert_eq!(reports[0].grade, Grade::Proved);
    assert_eq!(reports[1].grade, Grade::Proved);

    // Negative control: corrupt intermediate `step[0].after` digest (keeping chain valid via step[1].before)
    let mut bad_cert = cert.clone();
    bad_cert.steps[0].after = Digest::from_bytes([0x5A; 32]);
    bad_cert.steps[1].before = Digest::from_bytes([0x5A; 32]);
    assert!(matches!(
        verify_fusion_cert(&m0, &m2, &bad_cert, &interner, &ctx),
        Err(FuseCheckError::ReplayMismatch { step: 0, .. })
    ));
    let _ = (pb, cb, ta_mid);
    Ok(())
}

#[test]
fn verifies_map_source_high_discard_producer_to_2arg_group_and_range_to_reindex_consumer()
-> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let ctx = FuseCheckContext::strict();

    // 1. `Map<Int, Int> -> HighDiscard(2-arg) -> HighGroup(2-arg)`
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let (pr, pp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, s0) = b.emit_prim(pr, PrimOp::Add, &[pp[0], pp[1]], f_int(), sp())?;
        let (_, z0) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, keep) = b.emit_prim(pr, PrimOp::Gt, &[s0, z0], f_bool(), sp())?;
        b.set_region_results(pr, &[keep])?;
        let (_, plam) = b.emit_lambda(
            rid,
            pr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], plam], f_map_int(), sp())?;
        let (gr, gp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, gk0) = b.emit_prim(gr, PrimOp::Add, &[gp[0], gp[1]], f_int(), sp())?;
        b.set_region_results(gr, &[gk0])?;
        let (_, glam) = b.emit_lambda(
            rid,
            gr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (gn, grp) = b.emit_prim(rid, PrimOp::Group, &[disc, glam], f_map_grp_u(), sp())?;
        b.set_region_results(rid, &[grp])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        before.remaps.push(NodeRemapInfo {
            node: gn,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
        a.set_entry(fid);
        let (_, len) = a.emit_prim(rid, PrimOp::MapLen, &[ps[0]], f_int(), sp())?;
        let (_, ks) = a.emit_prim(rid, PrimOp::MapKeys, &[ps[0]], f_arr_int(), sp())?;
        let (_, vs) = a.emit_prim(rid, PrimOp::MapValues, &[ps[0]], f_arr_int(), sp())?;
        let (_, init_m) = a.emit_prim(rid, PrimOp::MapMake, &[], f_map_grp_u(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[init_m])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_grp_u())],
        )?;
        let (_, ck) = a.emit_prim(tb, PrimOp::ArrayGet, &[ks, tp[0]], f_int(), sp())?;
        let (_, cv) = a.emit_prim(tb, PrimOp::ArrayGet, &[vs, tp[0]], f_int(), sp())?;
        let (_, s0) = a.emit_prim(tb, PrimOp::Add, &[ck, cv], f_int(), sp())?;
        let (_, z0) = a.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, keep) = a.emit_prim(tb, PrimOp::Gt, &[s0, z0], f_bool(), sp())?;
        let (sb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(sb, &[tp[1]])?;
        let (kb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (_, gk) = a.emit_prim(kb, PrimOp::Add, &[ck, cv], f_int(), sp())?;
        let (el_b, _) = a.create_region(RegionKind::ElseBody, &[])?;
        let (_, got) = a.emit_prim(
            el_b,
            PrimOp::MapGet,
            &[tp[1], gk],
            EdgeFact::default(),
            sp(),
        )?;
        a.set_region_results(el_b, &[got])?;
        let (def_h, _) = a.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let (_, ea) = a.emit_prim(def_h, PrimOp::MapMake, &[], f_map_int(), sp())?;
        a.set_region_results(def_h, &[ea])?;
        let (_, bkt) = a.emit_else_handle(kb, el_b, &[], Some(def_h), &[], &[f_map_int()], sp())?;
        let (_, nbkt) = a.emit_prim(kb, PrimOp::MapSet, &[bkt[0], ck, cv], f_map_int(), sp())?;
        let (_, nm) = a.emit_prim(kb, PrimOp::MapSet, &[tp[1], gk, nbkt], f_map_grp_u(), sp())?;
        a.set_region_results(kb, &[nm])?;
        let (_, upd) = a.emit_gamma(tb, keep, &[], &[sb, kb], &[f_map_grp_u()], sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, upd[0]])?;
        let (tn, touts) = a.emit_theta(lb, tb, &[z, init_m], &[f_int(), f_map_grp_u()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_map_grp_u()], sp())?;
        a.set_region_results(rid, &[gouts[0]])?;
        let after = a.finish();

        let step = RewriteStep {
            before: alpha_hash_module(&before, &interner)?,
            after: alpha_hash_module(&after, &interner)?,
            matched: vec![dn.0, gn.0],
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::GroupMerger,
                producers: vec![dn.0],
                consumers: vec![gn.0],
                fused: tn.0,
            }),
        };
        let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)
            .map_err(|e| format!("subtest 1 failed: {e:?}"))?;
        assert_eq!(rep.builder, BuilderKind::GroupMerger);
        assert!(rep.unique_alias_preserved);
    }

    // 2. `Range<Int> -> Map(with inner Gamma, Lambda, Direct+Indirect Apply, Div/Mod, AliasClass::Region, Return, KeyPath) -> HighReindex(with val_fn)`
    {
        let h_fn = interner.intern("pure_inc");
        let mut b = ModuleBuilder::new();
        let (hfid, hrid, hps) = b.begin_function(h_fn, &[ParamSpec::new(f_int())], false, sp())?;
        let (_, h1) = b.emit_const(hrid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, hout) = b.emit_prim(hrid, PrimOp::Add, &[hps[0], h1], f_int(), sp())?;
        b.set_region_results(hrid, &[hout])?;

        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_range_int()),
                ParamSpec::new(f_pos_int()),
                ParamSpec::new(f_neg_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::RangeLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::RangeGet, &[ps[0], tp[0]], f_int(), sp())?;
        // Pure Direct Apply, Indirect Apply on Lambda, Div by const 2, Mod by pos_int, Div by neg_int, inner Gamma, AliasClass::Region
        let (_, d_out) = b.emit_apply(tb, ApplyTarget::Direct(hfid), &[x], &[f_int()], sp())?;
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, lc) = b.emit_const(lr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, ldiv) = b.emit_prim(lr, PrimOp::Div, &[lp[0], lc], f_int(), sp())?;
        b.set_region_results(lr, &[ldiv])?;
        let (_, lam) = b.emit_lambda(
            tb,
            lr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, i_out) = b.emit_apply(
            tb,
            ApplyTarget::Indirect,
            &[lam, d_out[0]],
            &[f_int()],
            sp(),
        )?;
        let (_, m_out) = b.emit_prim(tb, PrimOp::Mod, &[i_out[0], ps[1]], f_int(), sp())?;
        let (_, n_out) = b.emit_prim(tb, PrimOp::Div, &[m_out, ps[2]], f_int(), sp())?;
        let (_, gz) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cond_g) = b.emit_prim(tb, PrimOp::Gt, &[n_out, gz], f_bool(), sp())?;
        let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb0, &[n_out])?;
        let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let mut reg_f = f_int();
        reg_f.alias = AliasClass::Region(gb1);
        let (_, inc1) = b.emit_prim(gb1, PrimOp::Add, &[n_out, ps[1]], reg_f, sp())?;
        b.set_region_results(gb1, &[inc1])?;
        let (_, gv) = b.emit_gamma(tb, cond_g, &[], &[gb0, gb1], &[f_int()], sp())?;
        let (_, push) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], gv[0]], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, push])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (p1, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;

        // Consumer: `HighReindex` with Identity cert + `val_fn: Some(vlam)` -> `Array<Int>`
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(kr, &[kp[0]])?;
        let (_, klam) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (vr, vp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, v3) = b.emit_const(vr, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, vm) = b.emit_prim(vr, PrimOp::Mul, &[vp[0], v3], f_int(), sp())?;
        b.set_region_results(vr, &[vm])?;
        let (_, vlam) = b.emit_lambda(
            rid,
            vr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rn, r_out) = b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[mid[0], klam, vlam],
            f_arr_int(),
            sp(),
        )?;
        let (_, kp_v) = b.emit_prim(rid, PrimOp::Add, &[ps[1], ps[2]], f_int(), sp())?;
        b.set_region_results(rid, &[r_out, kp_v])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: true,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::Identity,
                ZirWitnessDetail::Identity,
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        before.keypaths.push(ValueKeyPath::derived(
            kp_v,
            ps[0],
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::DynamicKey(ps[1])]),
            OriginDescriptor::synthetic(),
        ));

        // Canonical fused `after`:
        let mut a = ModuleBuilder::new();
        let (hfid, hrid, hps) = a.begin_function(h_fn, &[ParamSpec::new(f_int())], false, sp())?;
        let (_, h1) = a.emit_const(hrid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, hout) = a.emit_prim(hrid, PrimOp::Add, &[hps[0], h1], f_int(), sp())?;
        a.set_region_results(hrid, &[hout])?;
        let (fid, rid, ps) = a.begin_function(
            f,
            &[
                ParamSpec::new(f_range_int()),
                ParamSpec::new(f_pos_int()),
                ParamSpec::new(f_neg_int()),
            ],
            true,
            sp(),
        )?;
        a.set_entry(fid);
        let (_, len) = a.emit_prim(rid, PrimOp::RangeLen, &[ps[0]], f_int(), sp())?;
        let (_, init_arr) = a.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int_u(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[init_arr])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int_u())],
        )?;
        let (_, x) = a.emit_prim(tb, PrimOp::RangeGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, d_out) = a.emit_apply(tb, ApplyTarget::Direct(hfid), &[x], &[f_int()], sp())?;
        let (lr, lp) = a.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, lc) = a.emit_const(lr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, ldiv) = a.emit_prim(lr, PrimOp::Div, &[lp[0], lc], f_int(), sp())?;
        a.set_region_results(lr, &[ldiv])?;
        let (_, lam) = a.emit_lambda(
            tb,
            lr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, i_out) = a.emit_apply(
            tb,
            ApplyTarget::Indirect,
            &[lam, d_out[0]],
            &[f_int()],
            sp(),
        )?;
        let (_, m_out) = a.emit_prim(tb, PrimOp::Mod, &[i_out[0], ps[1]], f_int(), sp())?;
        let (_, n_out) = a.emit_prim(tb, PrimOp::Div, &[m_out, ps[2]], f_int(), sp())?;
        let (_, gz) = a.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cond_g) = a.emit_prim(tb, PrimOp::Gt, &[n_out, gz], f_bool(), sp())?;
        let (gb0, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(gb0, &[n_out])?;
        let (gb1, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let mut reg_f = f_int();
        reg_f.alias = AliasClass::Region(gb1);
        let (_, inc1) = a.emit_prim(gb1, PrimOp::Add, &[n_out, ps[1]], reg_f, sp())?;
        a.set_region_results(gb1, &[inc1])?;
        let (_, gv) = a.emit_gamma(tb, cond_g, &[], &[gb0, gb1], &[f_int()], sp())?;
        let (_, v3) = a.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, vm) = a.emit_prim(tb, PrimOp::Mul, &[gv[0], v3], f_int(), sp())?;
        let (_, push) = a.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], vm], f_arr_int_u(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, push])?;
        let (tn, touts) = a.emit_theta(lb, tb, &[z, init_arr], &[f_int(), f_arr_int_u()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int_u()], sp())?;
        let (_, kp_v) = a.emit_prim(rid, PrimOp::Add, &[ps[1], ps[2]], f_int(), sp())?;
        a.set_region_results(rid, &[gouts[0], kp_v])?;
        let mut after = a.finish();
        after.keypaths.push(ValueKeyPath::derived(
            kp_v,
            ps[0],
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::DynamicKey(ps[1])]),
            OriginDescriptor::synthetic(),
        ));

        let step = RewriteStep {
            before: alpha_hash_module(&before, &interner)?,
            after: alpha_hash_module(&after, &interner)?,
            matched: vec![p1.0, rn.0],
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Appender,
                producers: vec![p1.0],
                consumers: vec![rn.0],
                fused: tn.0,
            }),
        };
        let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)
            .map_err(|e| format!("subtest 1 failed: {e:?}"))?;
        assert_eq!(rep.builder, BuilderKind::Appender);
        assert!(rep.is_affine_layout);
        assert!(rep.unique_alias_preserved);
    }
    Ok(())
}

#[test]
fn verifies_complex_uninvolved_functions_and_rejects_identical_unrelated_theta() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let u1 = interner.intern("uninvolved_complex");
    let u2 = interner.intern("uninvolved_port");
    let nf = interner.intern("notFound");
    let io = interner.intern("io");
    let ctx = FuseCheckContext::strict();

    type PairTuple = (ZirModule, ZirModule, NodeId, NodeId, NodeId, NodeId);
    let build_pair =
        |tamper_const: bool, add_extra_kp: bool| -> Result<PairTuple, Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
            b.set_entry(fid);
            let (p1, mid) = emit_map(&mut b, rid, ps[0], 1)?;
            let (c1, sum) = emit_sum(&mut b, rid, mid, 2)?;
            b.set_region_results(rid, &[sum])?;

            let (u1_id, r1, up1) = b.begin_function(
                u1,
                &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
                false,
                sp(),
            )?;
            let (_, lp1) = b.emit_load_param(r1, 1, f_int(), sp())?;
            let (el_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
            let (_, mg) = b.emit_prim(
                el_b,
                PrimOp::MapGet,
                &[up1[0], lp1],
                EdgeFact::default(),
                sp(),
            )?;
            b.set_region_results(el_b, &[mg])?;
            let (h1, _) = b.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(EdgeFact::default())],
            )?;
            let (_, hc) = b.emit_const(h1, ConstVal::Int(Int::from(7)), f_int(), sp())?;
            b.set_region_results(h1, &[hc])?;
            let (hd, _) = b.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(EdgeFact::default())],
            )?;
            let (_, hdc) = b.emit_const(hd, ConstVal::Int(Int::zero()), f_int(), sp())?;
            b.set_region_results(hd, &[hdc])?;
            let (_, ev) = b.emit_else_handle(
                r1,
                el_b,
                &[ElseArm {
                    atom: nf,
                    handler: h1,
                }],
                Some(hd),
                &[],
                &[f_int()],
                sp(),
            )?;
            let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
            b.set_region_results(kr, &[kp[0]])?;
            let (_, klam) = b.emit_lambda(
                r1,
                kr,
                1,
                1,
                &[],
                EdgeFact::typed(ZirType::Function {
                    params: vec![ZirType::Int],
                    results: vec![ZirType::Int],
                }),
                sp(),
            )?;
            let (rn_b, _) = b.emit_prim(r1, PrimOp::Reindex, &[up1[0], klam], f_map_int(), sp())?;
            b.set_region_results(r1, &[ev[0]])?;

            let (_, r2, up2) = b.begin_function(u2, &[ParamSpec::new(f_arr_int())], false, sp())?;
            let (_, mm) = b.emit_prim(r2, PrimOp::MapMake, &[], f_map_int(), sp())?;
            let (_, pz) = b.emit_const(r2, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
            let (_, pc) = b.emit_port_call(
                r2,
                io,
                PortOp::Read,
                &[pz],
                &[f_int(), EdgeFact::typed(ZirType::State(io))],
                sp(),
            )?;
            let (_, d_out) = b.emit_apply(
                r2,
                ApplyTarget::Direct(u1_id),
                &[mm, pc[0]],
                &[f_int()],
                sp(),
            )?;
            let (_, dup_s) = emit_fused_map_sum(&mut b, r2, up2[0], 1, 2)?;
            let (_, s2) = b.emit_prim(r2, PrimOp::Add, &[d_out[0], dup_s], f_int(), sp())?;
            b.set_region_results(r2, &[s2])?;
            let mut before = b.finish();
            before.remaps.push(NodeRemapInfo {
                node: rn_b,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(make_cert(
                    &interner,
                    ZirCatalogEntry::Identity,
                    ZirWitnessDetail::Identity,
                )),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });

            let mut a = ModuleBuilder::new();
            let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
            a.set_entry(fid);
            let (tn, sum) = emit_fused_map_sum(&mut a, rid, ps[0], 1, 2)?;
            a.set_region_results(rid, &[sum])?;

            let (u1_id, r1, up1) = a.begin_function(
                u1,
                &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
                false,
                sp(),
            )?;
            let (_, lp1) = a.emit_load_param(r1, 1, f_int(), sp())?;
            let (el_b, _) = a.create_region(RegionKind::ElseBody, &[])?;
            let (_, mg) = a.emit_prim(
                el_b,
                PrimOp::MapGet,
                &[up1[0], lp1],
                EdgeFact::default(),
                sp(),
            )?;
            a.set_region_results(el_b, &[mg])?;
            let (h1, _) = a.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(EdgeFact::default())],
            )?;
            let cv = if tamper_const { 99 } else { 7 };
            let (_, hc) = a.emit_const(h1, ConstVal::Int(Int::from(cv)), f_int(), sp())?;
            a.set_region_results(h1, &[hc])?;
            let (hd, _) = a.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(EdgeFact::default())],
            )?;
            let (_, hdc) = a.emit_const(hd, ConstVal::Int(Int::zero()), f_int(), sp())?;
            a.set_region_results(hd, &[hdc])?;
            let (_, ev) = a.emit_else_handle(
                r1,
                el_b,
                &[ElseArm {
                    atom: nf,
                    handler: h1,
                }],
                Some(hd),
                &[],
                &[f_int()],
                sp(),
            )?;
            let (kr, kp) = a.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
            a.set_region_results(kr, &[kp[0]])?;
            let (_, klam) = a.emit_lambda(
                r1,
                kr,
                1,
                1,
                &[],
                EdgeFact::typed(ZirType::Function {
                    params: vec![ZirType::Int],
                    results: vec![ZirType::Int],
                }),
                sp(),
            )?;
            let (rn_a, _) = a.emit_prim(r1, PrimOp::Reindex, &[up1[0], klam], f_map_int(), sp())?;
            a.set_region_results(r1, &[ev[0]])?;

            let (_, r2, up2) = a.begin_function(u2, &[ParamSpec::new(f_arr_int())], false, sp())?;
            let (_, mm) = a.emit_prim(r2, PrimOp::MapMake, &[], f_map_int(), sp())?;
            let (_, pz) = a.emit_const(r2, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
            let (_, pc) = a.emit_port_call(
                r2,
                io,
                PortOp::Read,
                &[pz],
                &[f_int(), EdgeFact::typed(ZirType::State(io))],
                sp(),
            )?;
            let (_, d_out) = a.emit_apply(
                r2,
                ApplyTarget::Direct(u1_id),
                &[mm, pc[0]],
                &[f_int()],
                sp(),
            )?;
            let (dup_tn, dup_s) = emit_fused_map_sum(&mut a, r2, up2[0], 1, 2)?;
            let (_, s2) = a.emit_prim(r2, PrimOp::Add, &[d_out[0], dup_s], f_int(), sp())?;
            a.set_region_results(r2, &[s2])?;
            let mut after = a.finish();
            after.remaps.push(NodeRemapInfo {
                node: rn_a,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(make_cert(
                    &interner,
                    ZirCatalogEntry::Identity,
                    ZirWitnessDetail::Identity,
                )),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
            if add_extra_kp {
                after.keypaths.push(ValueKeyPath::derived(
                    ev[0],
                    up1[0],
                    LineageTransform::Preserve,
                    KeyPath::from_steps(vec![KeyStep::Rank(0)]),
                    OriginDescriptor::synthetic(),
                ));
            }
            Ok((before, after, p1, c1, tn, dup_tn))
        };

    let mk_step = |b_m: &ZirModule,
                   a_m: &ZirModule,
                   p: NodeId,
                   c: NodeId,
                   fused: NodeId|
     -> Result<RewriteStep, Box<dyn Error>> {
        let mut matched = vec![p.0, c.0];
        matched.sort_unstable();
        Ok(RewriteStep {
            before: alpha_hash_module(b_m, &interner)?,
            after: alpha_hash_module(a_m, &interner)?,
            matched,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers: vec![p.0],
                consumers: vec![c.0],
                fused: fused.0,
            }),
        })
    };

    let (before, after, p1, c1, tn, dup_tn) = build_pair(false, false)?;
    let good = mk_step(&before, &after, p1, c1, tn)?;
    assert_eq!(
        verify_fusion_step(&before, &after, &good, &interner, &ctx)?.grade,
        Grade::Proved
    );

    // Point `fusion.fused` to the unrelated identical `Theta` inside `u2` -> `InvalidFusedNode`!
    let bad_dup = mk_step(&before, &after, p1, c1, dup_tn)?;
    assert!(matches!(
        verify_fusion_step(&before, &after, &bad_dup, &interner, &ctx),
        Err(FuseCheckError::InvalidFusedNode { .. })
    ));

    // Tamper const and KeyPath in uninvolved helper `u1` -> `UninvolvedTampering`
    for (tamper_const, add_kp) in [(true, false), (false, true)] {
        let (b_t, a_t, p1_t, c1_t, tn_t, _) = build_pair(tamper_const, add_kp)?;
        let st_t = mk_step(&b_t, &a_t, p1_t, c1_t, tn_t)?;
        assert!(matches!(
            verify_fusion_step(&b_t, &a_t, &st_t, &interner, &ctx),
            Err(FuseCheckError::UninvolvedTampering { .. })
        ));
    }
    Ok(())
}
