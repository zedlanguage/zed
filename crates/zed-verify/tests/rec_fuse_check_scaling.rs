//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed-verify::rec_fuse_check`
//! (`R4-02b`):
//! 1. Independent TCB `verify_rec_fuse_cert` + canonical binary codec round-trip scaling
//!    actual verified `cert.steps.len() = 32 -> 256` with genuine signed Entry-10
//!    `BitSwizzle` certificates (`O((V + E) log F)`, `BytesExpectation::MustAllocate`).
//! 2. Quadratic and `ExpectZero` negative controls proving the PMU scaling checks reject violations.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    ContainerFuseSubKind, RecFuseCert, RecFuseKind, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest, decode_rec_fuse_cert, encode_rec_fuse_cert, verify_rec_fuse_cert,
};
use zed_zir::hash::{FuncDigestTrie, combine_module_digest_with_trie};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder, NodeId,
    ParamSpec, PrimOp, RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_func, alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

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
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    eprintln!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn emit_guarded_fold(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arr_val: ValueId,
    init_acc: ValueId,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr_val], f_int(), sp())?;
    let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt) = b.emit_prim(rid, PrimOp::Gt, &[len_v, z0], f_bool(), sp())?;
    let b_specs = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    let (eb, ep) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    b.set_region_results(eb, &[ep[2]])?;
    let (rb, rp) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[rp[0], tp[0]], f_int(), sp())?;
    let (_, nacc) = b.emit_prim(tb, PrimOp::Add, &[tp[1], elem], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, rp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, nacc])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[to[1]])?;
    let (gn, go) = b.emit_gamma(
        rid,
        gt,
        &[arr_val, len_v, init_acc],
        &[eb, rb],
        &[f_int()],
        sp(),
    )?;
    Ok((gn, go[0]))
}

struct VerifyFixture {
    before: ZirModule,
    after: ZirModule,
    cert: RecFuseCert,
    interner: Interner,
    step_count: usize,
}

struct SiteCoords {
    fid: FuncId,
    rid: RegionId,
    rn: NodeId,
    mvn: NodeId,
    mid: ValueId,
    fold_n: NodeId,
}

fn signed_swizzle_spec(interner: &Interner) -> ReindexEmitSpec {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: vec![0b001, 0b010, 0b101],
            inverse_masks: vec![0b001, 0b010, 0b101],
            outer_affine: Some((Int::from(8), Int::zero())),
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

/// Builds a `k`-step `RecFuseCert` fixture (`k = 32 -> 256` distinct `ReindexMapFold`
/// functions) in `O(k log k)` setup time so `verify_rec_fuse_cert` + codec scale
/// directly with verified step count `k`.
fn build_scaled_k_steps_verify_fixture(k: usize) -> Result<VerifyFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let spec = signed_swizzle_spec(&interner);

    let mut b = ModuleBuilder::new();
    let mut coords = Vec::with_capacity(k);
    for i in 0..k {
        let sym = interner.intern(&format!("fuse_{i}"));
        let (fid, rid, ps) = b.begin_function(sym, &[ParamSpec::new(f_map_int())], i == 0, sp())?;
        if i == 0 {
            b.set_entry(fid);
        }
        // Genuine Entry-10 3-bit involutive swizzle: `k ^ ((k & 4) >> 2)` (outer_affine (8, 0)).
        let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c4) = b.emit_const(kfr, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, b2) = b.emit_prim(kfr, PrimOp::BitAnd, &[kfp[0], c4], f_int(), sp())?;
        let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, sh) = b.emit_prim(kfr, PrimOp::Shr, &[b2, c2], f_int(), sp())?;
        let (_, nk) = b.emit_prim(kfr, PrimOp::BitXor, &[kfp[0], sh], f_int(), sp())?;
        b.set_region_results(kfr, &[nk])?;
        let (_, key_fn) = b.emit_lambda(rid, kfr, 1, 1, &[], f_fn_int(), sp())?;
        let (rn, mid) =
            b.emit_reindex(rid, ps[0], key_fn, None, spec.clone(), f_map_int(), sp())?;
        let (mvn, vals) = b.emit_prim(rid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (fold_n, ans) = emit_guarded_fold(&mut b, rid, vals, z)?;
        b.set_region_results(rid, &[ans])?;
        coords.push(SiteCoords {
            fid,
            rid,
            rn,
            mvn,
            mid,
            fold_n,
        });
    }
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let mut fused_nodes = Vec::with_capacity(k);
    for i in 0..k {
        let sym = interner.intern(&format!("fuse_{i}"));
        let (afid, arid, aps) =
            a.begin_function(sym, &[ParamSpec::new(f_map_int())], i == 0, sp())?;
        if i == 0 {
            a.set_entry(afid);
        }
        let (amvn, avals) = a.emit_prim(arid, PrimOp::MapValues, &[aps[0]], f_arr_int(), sp())?;
        let (_, az) = a.emit_const(arid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, aans) = emit_guarded_fold(&mut a, arid, avals, az)?;
        a.set_region_results(arid, &[aans])?;
        fused_nodes.push(amvn);
    }
    let after = a.finish();

    let d_before = alpha_hash_func(&before, FuncId(0), &interner)?;
    let d_after = alpha_hash_func(&after, FuncId(0), &interner)?;
    let mut trie = FuncDigestTrie::from_entries((0..k).map(|i| (i == 0, d_before)));
    let mut entry_digest = Some(d_before);
    let before_digest = combine_module_digest_with_trie(entry_digest, trie.root_digest());
    let mut cursor = before_digest;
    let mut steps = Vec::with_capacity(k);
    for (i, sc) in coords.iter().enumerate() {
        let exported = i == 0;
        let _ = trie.remove(exported, d_before);
        trie.insert(exported, d_after);
        if exported {
            entry_digest = Some(d_after);
        }
        let next_digest = combine_module_digest_with_trie(entry_digest, trie.root_digest());
        steps.push(RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: cursor,
            after_step_digest: next_digest,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ReindexMapFold,
                caller_func: sc.fid,
                caller_region: sc.rid,
                producer_node: sc.rn,
                consumer_node: sc.mvn,
                intermediate_value: sc.mid,
                aux_node: Some(sc.fold_n),
                fused_node: fused_nodes[i],
                is_affine_layout: false,
                uses_linear_stride: false,
                deforested_allocs: 1,
            },
        });
        cursor = next_digest;
    }
    let mut cert = RecFuseCert {
        before_digest,
        after_digest: cursor,
        steps,
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    Ok(VerifyFixture {
        before,
        after,
        cert,
        interner,
        step_count: k,
    })
}

/// Builds ONE caller function containing `k` independent `ReindexMapFold` pairs
/// summed together, certified as a single same-caller batch (`k = 16 -> 128`, `#1077` Fix 3).
fn build_same_caller_k_pairs_verify_fixture(k: usize) -> Result<VerifyFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let spec = signed_swizzle_spec(&interner);
    let sym = interner.intern("same_caller_reindex_batch");

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(sym, &[ParamSpec::new(f_map_int())], true, sp())?;
    b.set_entry(fid);
    let mut coords = Vec::with_capacity(k);
    let mut b_acc: Option<ValueId> = None;
    for _ in 0..k {
        let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c4) = b.emit_const(kfr, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, b2) = b.emit_prim(kfr, PrimOp::BitAnd, &[kfp[0], c4], f_int(), sp())?;
        let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, sh) = b.emit_prim(kfr, PrimOp::Shr, &[b2, c2], f_int(), sp())?;
        let (_, nk) = b.emit_prim(kfr, PrimOp::BitXor, &[kfp[0], sh], f_int(), sp())?;
        b.set_region_results(kfr, &[nk])?;
        let (_, key_fn) = b.emit_lambda(rid, kfr, 1, 1, &[], f_fn_int(), sp())?;
        let (rn, mid) =
            b.emit_reindex(rid, ps[0], key_fn, None, spec.clone(), f_map_int(), sp())?;
        let (mvn, vals) = b.emit_prim(rid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (fold_n, ans) = emit_guarded_fold(&mut b, rid, vals, z)?;
        b_acc = Some(match b_acc {
            None => ans,
            Some(prev) => {
                b.emit_prim(rid, PrimOp::Add, &[prev, ans], f_int(), sp())?
                    .1
            }
        });
        coords.push(SiteCoords {
            fid,
            rid,
            rn,
            mvn,
            mid,
            fold_n,
        });
    }
    b.set_region_results(rid, &[b_acc.ok_or("k >= 1")?])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (afid, arid, aps) = a.begin_function(sym, &[ParamSpec::new(f_map_int())], true, sp())?;
    a.set_entry(afid);
    let mut fused_nodes = Vec::with_capacity(k);
    let mut a_acc: Option<ValueId> = None;
    for _ in 0..k {
        let (amvn, avals) = a.emit_prim(arid, PrimOp::MapValues, &[aps[0]], f_arr_int(), sp())?;
        let (_, az) = a.emit_const(arid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, aans) = emit_guarded_fold(&mut a, arid, avals, az)?;
        a_acc = Some(match a_acc {
            None => aans,
            Some(prev) => {
                a.emit_prim(arid, PrimOp::Add, &[prev, aans], f_int(), sp())?
                    .1
            }
        });
        fused_nodes.push(amvn);
    }
    a.set_region_results(arid, &[a_acc.ok_or("k >= 1")?])?;
    let after = a.finish();

    let before_digest = alpha_hash_module(&before, &interner)?;
    let after_digest = alpha_hash_module(&after, &interner)?;
    let mut steps = Vec::with_capacity(k);
    for (i, sc) in coords.iter().enumerate() {
        steps.push(RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: before_digest,
            after_step_digest: if i + 1 == k {
                after_digest
            } else {
                before_digest
            },
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ReindexMapFold,
                caller_func: sc.fid,
                caller_region: sc.rid,
                producer_node: sc.rn,
                consumer_node: sc.mvn,
                intermediate_value: sc.mid,
                aux_node: Some(sc.fold_n),
                fused_node: fused_nodes[i],
                is_affine_layout: false,
                uses_linear_stride: false,
                deforested_allocs: 1,
            },
        });
    }
    let mut cert = RecFuseCert {
        before_digest,
        after_digest,
        steps,
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    Ok(VerifyFixture {
        before,
        after,
        cert,
        interner,
        step_count: k,
    })
}

#[test]
fn rec_fuse_check_scaling_suite() -> BenchRes {
    rec_fuse_verify_k_steps_and_codec_1x_to_8x()?;
    rec_fuse_verify_same_caller_16_to_128_pairs_1x_to_8x()?;
    rec_fuse_check_quadratic_negative_control()?;
    rec_fuse_check_expect_zero_negative_control()?;
    Ok(())
}

fn rec_fuse_verify_same_caller_16_to_128_pairs_1x_to_8x() -> BenchRes {
    let report = check_scaling(
        "rec_fuse_verify_same_caller_16_to_128_pairs_1x_to_8x",
        16,
        5,
        |k| build_same_caller_k_pairs_verify_fixture(k).ok(),
        |fx_opt| {
            assert!(fx_opt.is_some(), "same-caller verify fixture build failed");
            let fx = fx_opt.as_ref()?;
            let bytes = encode_rec_fuse_cert(&fx.cert);
            let dec_r = decode_rec_fuse_cert(&bytes);
            assert!(dec_r.is_ok(), "decode_rec_fuse_cert failed: {dec_r:?}");
            let dec = dec_r.ok()?;
            let rep_r = verify_rec_fuse_cert(&fx.before, &fx.after, &dec, &fx.interner);
            assert!(rep_r.is_ok(), "verify_rec_fuse_cert failed: {rep_r:?}");
            let rep = rep_r.ok()?;
            assert_eq!(rep.steps_verified, fx.step_count);
            assert_eq!(rep.container_stage_steps, fx.step_count);
            Some(black_box((bytes, dec, rep)))
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn rec_fuse_verify_k_steps_and_codec_1x_to_8x() -> BenchRes {
    let report = check_scaling(
        "rec_fuse_verify_k_steps_and_codec_1x_to_8x",
        32,
        5,
        |k| build_scaled_k_steps_verify_fixture(k).ok(),
        |fx_opt| {
            assert!(fx_opt.is_some(), "verify scaling fixture build failed");
            let fx = fx_opt.as_ref()?;
            let bytes = encode_rec_fuse_cert(&fx.cert);
            let dec_r = decode_rec_fuse_cert(&bytes);
            assert!(dec_r.is_ok(), "decode_rec_fuse_cert failed: {dec_r:?}");
            let dec = dec_r.ok()?;
            let rep_r = verify_rec_fuse_cert(&fx.before, &fx.after, &dec, &fx.interner);
            assert!(rep_r.is_ok(), "verify_rec_fuse_cert failed: {rep_r:?}");
            let rep = rep_r.ok()?;
            assert_eq!(rep.steps_verified, fx.step_count);
            assert_eq!(rep.container_stage_steps, fx.step_count);
            // Return owned codec/cert/report outputs so `Drop` runs outside the PMU window.
            Some(black_box((bytes, dec, rep)))
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn rec_fuse_check_quadratic_negative_control() -> BenchRes {
    let res = check_scaling(
        "rec_fuse_check_quadratic_negative_control",
        64,
        5,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0i64;
            for &a in xs.iter() {
                for &b in xs.iter() {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail PMU hard limit (got {res:?})"
    );
    Ok(())
}

fn rec_fuse_check_expect_zero_negative_control() -> BenchRes {
    let report = check_scaling(
        "rec_fuse_check_expect_zero_negative_control",
        128,
        5,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut out = Vec::with_capacity(xs.len());
            out.extend_from_slice(xs);
            black_box(out)
        },
    )?;
    let err = report.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(err, Err(BenchError::UnexpectedAllocation { .. })),
        "ExpectZero negative control must reject heap allocation (got {err:?})"
    );
    Ok(())
}
