#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmark for `zed-verify::verify_combined_cert`
//! on mixed `Law + Fusion` pipelines (`R3-03b2/mutation-audit`):
//! 1. Verifies `verify_combined_cert` scales strictly linearly `O(V + E)` across
//!    `8 -> 64` (`8x`) independent `IdentityReindex -> Map -> Sum` pipelines
//!    (`RetiredInstructions` & heap bytes `<= 9.0x` preferred / `< 10.5x` hard cap,
//!    `BytesExpectation::MustAllocate`, zero setup/teardown noise inside measured closures).
//! 2. Explicit quadratic negative control proving `check_scaling` fails on `O(n^2)`.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, assert_bytes_ratio,
    check_scaling, check_scaling_allocating,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    AlgebraLawId, BuilderKind, CombinedReplayContext, FusionCert, Grade, RewriteStep,
    StepJustification, VerifyCert, verify_combined_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo,
    ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BuildRes<T> = Result<T, Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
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
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

struct CombinedScaleInput {
    before: ZirModule,
    after: ZirModule,
    cert: VerifyCert,
    interner: Interner,
}

fn id_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn emit_id_lam(b: &mut ModuleBuilder, rid: RegionId) -> BuildRes<ValueId> {
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let (_, lv) = b.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?;
    Ok(lv)
}

fn emit_map(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> BuildRes<(NodeId, ValueId)> {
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
    let (_, to) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[to[1]])?;
    let (gn, go) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok((gn, go[0]))
}

fn emit_sum(b: &mut ModuleBuilder, rid: RegionId, src: ValueId) -> BuildRes<(NodeId, ValueId)> {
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
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, to) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[to[1]])?;
    let (gn, go) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, go[0]))
}

fn emit_fused_map_sum(
    a: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> BuildRes<(NodeId, ValueId)> {
    let (_, init) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    a.set_region_results(eb, &[init])?;
    let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = a.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = a.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = a.emit_prim(tb, PrimOp::Add, &[x, ck], f_int(), sp())?;
    let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], y], f_int(), sp())?;
    let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    a.set_region_results(tb, &[cont, ni, na])?;
    let (tn, to) = a.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    a.set_region_results(lb, &[to[1]])?;
    let (_, go) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((tn, go[0]))
}

fn try_build_combined_scale(count: usize) -> BuildRes<CombinedScaleInput> {
    let mut interner = Interner::new();
    let f = interner.intern("combined_scale");
    let cert_id = id_cert(&interner);

    let mut b0 = ModuleBuilder::new();
    let (fid, rid0, ps0) = b0.begin_function(
        f,
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b0.set_entry(fid);
    let mut acc0 = b0
        .emit_const(rid0, ConstVal::Int(Int::zero()), f_int(), sp())?
        .1;
    let mut r_nodes = Vec::with_capacity(count);
    let mut map_nodes = Vec::with_capacity(count);
    let mut sum_nodes = Vec::with_capacity(count);
    for i in 0..count {
        let id_l = emit_id_lam(&mut b0, rid0)?;
        let (rn, r_out) =
            b0.emit_prim(rid0, PrimOp::Reindex, &[ps0[0], id_l], f_map_int(), sp())?;
        let (_, mlen) = b0.emit_prim(rid0, PrimOp::MapLen, &[r_out], f_int(), sp())?;
        let (pm, m) = emit_map(&mut b0, rid0, ps0[1], (i as i64) + 1)?;
        let (cs, s) = emit_sum(&mut b0, rid0, m)?;
        acc0 = b0
            .emit_prim(rid0, PrimOp::Add, &[acc0, mlen], f_int(), sp())?
            .1;
        acc0 = b0
            .emit_prim(rid0, PrimOp::Add, &[acc0, s], f_int(), sp())?
            .1;
        r_nodes.push(rn);
        map_nodes.push(pm);
        sum_nodes.push(cs);
    }
    b0.set_region_results(rid0, &[acc0])?;
    let mut s0 = b0.finish();
    for &rn in &r_nodes {
        s0.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(cert_id.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }

    let mut producers = Vec::with_capacity(count);
    let mut consumers = Vec::with_capacity(count);
    let mut next_bfs_id = 0u32;
    if let Some(root_reg) = s0.regions.get(rid0) {
        for &nid in &root_reg.nodes {
            if r_nodes.contains(&nid) {
                continue;
            }
            if map_nodes.contains(&nid) {
                producers.push(next_bfs_id);
            } else if sum_nodes.contains(&nid) {
                consumers.push(next_bfs_id);
            }
            next_bfs_id += 1;
        }
    }

    let mut b1 = ModuleBuilder::new();
    let (fid, rid1, ps1) = b1.begin_function(
        f,
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b1.set_entry(fid);
    let mut acc1 = b1
        .emit_const(rid1, ConstVal::Int(Int::zero()), f_int(), sp())?
        .1;
    for i in 0..count {
        let _ = emit_id_lam(&mut b1, rid1)?;
        let (_, mlen) = b1.emit_prim(rid1, PrimOp::MapLen, &[ps1[0]], f_int(), sp())?;
        let (_, m) = emit_map(&mut b1, rid1, ps1[1], (i as i64) + 1)?;
        let (_, s) = emit_sum(&mut b1, rid1, m)?;
        acc1 = b1
            .emit_prim(rid1, PrimOp::Add, &[acc1, mlen], f_int(), sp())?
            .1;
        acc1 = b1
            .emit_prim(rid1, PrimOp::Add, &[acc1, s], f_int(), sp())?
            .1;
    }
    b1.set_region_results(rid1, &[acc1])?;
    let s1 = b1.finish();

    let mut b2 = ModuleBuilder::new();
    let (fid, rid2, ps2) = b2.begin_function(
        f,
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b2.set_entry(fid);
    let mut acc2 = b2
        .emit_const(rid2, ConstVal::Int(Int::zero()), f_int(), sp())?
        .1;
    let mut primary_fused = 0u32;
    for i in 0..count {
        let _ = emit_id_lam(&mut b2, rid2)?;
        let (_, mlen) = b2.emit_prim(rid2, PrimOp::MapLen, &[ps2[0]], f_int(), sp())?;
        let (tn, s) = emit_fused_map_sum(&mut b2, rid2, ps2[1], (i as i64) + 1)?;
        if i == 0 {
            primary_fused = tn.0;
        }
        acc2 = b2
            .emit_prim(rid2, PrimOp::Add, &[acc2, mlen], f_int(), sp())?
            .1;
        acc2 = b2
            .emit_prim(rid2, PrimOp::Add, &[acc2, s], f_int(), sp())?
            .1;
    }
    b2.set_region_results(rid2, &[acc2])?;
    let s2 = b2.finish();

    let h0 = alpha_hash_module(&s0, &interner)?;
    let h1 = alpha_hash_module(&s1, &interner)?;
    let h2 = alpha_hash_module(&s2, &interner)?;

    let mut law_matched: Vec<u32> = r_nodes.iter().map(|n| n.0).collect();
    law_matched.sort_unstable();
    producers.sort_unstable();
    consumers.sort_unstable();
    let mut fuse_matched = producers.clone();
    fuse_matched.extend_from_slice(&consumers);
    fuse_matched.sort_unstable();

    let cert = VerifyCert {
        initial: h0,
        final_addr: h2,
        steps: vec![
            RewriteStep {
                before: h0,
                after: h1,
                matched: law_matched,
                justification: StepJustification::Law {
                    law: AlgebraLawId::IdentityReindex,
                    side: None,
                },
            },
            RewriteStep {
                before: h1,
                after: h2,
                matched: fuse_matched,
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Merger,
                    producers,
                    consumers,
                    fused: primary_fused,
                }),
            },
        ],
    };
    Ok(CombinedScaleInput {
        before: s0,
        after: s2,
        cert,
        interner,
    })
}

fn build_combined_scale_input(count: usize) -> CombinedScaleInput {
    match try_build_combined_scale(count) {
        Ok(inp) => inp,
        Err(_) => std::process::abort(),
    }
}

fn assert_preferred(rep: &ScalingReport) {
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work_ratio={:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes_ratio={br:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
            rep.name
        );
    }
}

#[test]
fn combined_verify_pmu_scaling_suite() -> BuildRes<()> {
    let ctx = CombinedReplayContext::strict();
    let rep = check_scaling_allocating(
        "verify_combined_law_plus_fusion_1x_8x",
        8,
        3,
        build_combined_scale_input,
        |inp| {
            let res = verify_combined_cert(&inp.before, &inp.after, &inp.cert, &inp.interner, &ctx);
            assert!(matches!(
                res,
                Ok(ref r) if r.grade == Grade::Proved && r.law_steps == 1 && r.fusion_reports.len() == 1
            ));
            black_box(res)
        },
    )?;
    assert_bytes_ratio(&rep, BytesExpectation::MustAllocate)?;
    eprintln!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        rep.name,
        rep.metric,
        rep.work_small,
        rep.work_large,
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio
    );
    assert_preferred(&rep);

    let neg = check_scaling(
        "verify_combined_quadratic_negative_control",
        200,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        neg.is_err(),
        "quadratic negative control MUST be rejected by check_scaling"
    );
    eprintln!(
        "negative control rejected quadratic workload: {:?}",
        neg.err()
    );
    Ok(())
}
