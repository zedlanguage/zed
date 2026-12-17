//! Core-0 Hardware-PMU `1x -> 8x` scaling & fail-closed negative controls for
//! `interproc_sroa_check` / `interproc_sroa_replay` and `rc_spec_check`.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-verify --test audit_zed_verify_cov95_pmu --all-features -- --test-threads=1`

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::similar_names,
    clippy::too_many_lines,
    reason = "integration test fixture builders and assertions"
)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    InterprocSroaCert, InterprocSroaEntry, InterprocSroaEntryKind, RcSpecCert, RcSpecCloneEntry,
    SroaAggShape, build_interproc_sroa_cert, build_rc_spec_cert,
    compute_interproc_sroa_cert_digest, verify_interproc_sroa_cert, verify_rc_spec_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    StaticCard, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn assert_linear(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

fn build_scaled_sroa_case(n: usize) -> (ZirModule, ZirModule, Interner, InterprocSroaCert) {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let shape = SroaAggShape::Tuple(2);

    let mut mb = ModuleBuilder::new();
    let mut ma = ModuleBuilder::new();
    let mut entries = Vec::with_capacity(n);
    let mut cids_b = Vec::with_capacity(n);
    let mut cids_a = Vec::with_capacity(n);

    for i in 0..n {
        let nm = it.intern(&format!("cal_{i}"));
        let (rb, ps_b) = mb
            .create_region(RegionKind::Function, &[ParamSpec::new(unk_f.clone())])
            .unwrap();
        let gb = mb
            .emit_prim(rb, PrimOp::TupleGet(0), &[ps_b[0]], int_f.clone(), sp)
            .unwrap()
            .1;
        mb.set_region_results(rb, &[gb]).unwrap();
        let fid_b = mb.add_function(nm, rb, false, sp).unwrap();
        cids_b.push(fid_b);

        let (ra, ps_a) = ma
            .create_region(
                RegionKind::Function,
                &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            )
            .unwrap();
        ma.set_region_results(ra, &[ps_a[0]]).unwrap();
        let fid_a = ma.add_function(nm, ra, false, sp).unwrap();
        cids_a.push(fid_a);
        entries.push(InterprocSroaEntry {
            func: fid_b,
            kind: InterprocSroaEntryKind::Param {
                param_index: 0,
                shape: shape.clone(),
            },
        });
    }

    let (rmb, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
    let mut acc_b = mb
        .emit_const(rmb, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .unwrap()
        .1;
    for (i, &fid) in cids_b.iter().enumerate() {
        let v0 = mb
            .emit_const(rmb, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)
            .unwrap()
            .1;
        let tup = mb
            .emit_prim(rmb, PrimOp::TupleMake, &[v0, v0], unk_f.clone(), sp)
            .unwrap()
            .1;
        let o = mb
            .emit_apply(
                rmb,
                ApplyTarget::Direct(fid),
                &[tup],
                std::slice::from_ref(&int_f),
                sp,
            )
            .unwrap()
            .1[0];
        acc_b = mb
            .emit_prim(rmb, PrimOp::Add, &[acc_b, o], int_f.clone(), sp)
            .unwrap()
            .1;
    }
    mb.set_region_results(rmb, &[acc_b]).unwrap();
    let main_b = mb.add_function(it.intern("main"), rmb, true, sp).unwrap();
    mb.set_entry(main_b);

    let (rma, _) = ma.create_region(RegionKind::Function, &[]).unwrap();
    let mut acc_a = ma
        .emit_const(rma, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .unwrap()
        .1;
    for (i, &fid) in cids_a.iter().enumerate() {
        let v0 = ma
            .emit_const(rma, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)
            .unwrap()
            .1;
        let o = ma
            .emit_apply(
                rma,
                ApplyTarget::Direct(fid),
                &[v0, v0],
                std::slice::from_ref(&int_f),
                sp,
            )
            .unwrap()
            .1[0];
        acc_a = ma
            .emit_prim(rma, PrimOp::Add, &[acc_a, o], int_f.clone(), sp)
            .unwrap()
            .1;
    }
    ma.set_region_results(rma, &[acc_a]).unwrap();
    let main_a = ma.add_function(it.intern("main"), rma, true, sp).unwrap();
    ma.set_entry(main_a);

    let (before, after) = (mb.finish(), ma.finish());
    let cert = build_interproc_sroa_cert(&before, &after, &it, entries).expect("cert");
    (before, after, it, cert)
}

fn build_scaled_rc_spec_case(n: usize) -> (ZirModule, ZirModule, Interner, RcSpecCert) {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    let mut mb = ModuleBuilder::new();
    let mut ma = ModuleBuilder::new();
    let mut bases = Vec::with_capacity(n);
    for i in 0..n {
        let nm = it.intern(&format!("h_{i}"));
        let (rb, ps_b) = mb
            .create_region(RegionKind::Function, &[ParamSpec::new(arr_f.clone())])
            .unwrap();
        let cb = mb
            .emit_const(rb, ConstVal::Int(Int::from(9)), int_f.clone(), sp)
            .unwrap()
            .1;
        let lb = mb
            .emit_prim(rb, PrimOp::ArrayPush, &[ps_b[0], cb], arr_f.clone(), sp)
            .unwrap()
            .1;
        mb.set_region_results(rb, &[lb]).unwrap();
        bases.push(mb.add_function(nm, rb, false, sp).unwrap());

        let (ra, ps_a) = ma
            .create_region(RegionKind::Function, &[ParamSpec::new(arr_f.clone())])
            .unwrap();
        let ca = ma
            .emit_const(ra, ConstVal::Int(Int::from(9)), int_f.clone(), sp)
            .unwrap()
            .1;
        let la = ma
            .emit_prim(ra, PrimOp::ArrayPush, &[ps_a[0], ca], arr_f.clone(), sp)
            .unwrap()
            .1;
        ma.set_region_results(ra, &[la]).unwrap();
        ma.add_function(nm, ra, false, sp).unwrap();
    }

    let (rmb, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
    let mut acc_b = mb
        .emit_const(rmb, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .unwrap()
        .1;
    for &fid in &bases {
        let c1 = mb
            .emit_const(rmb, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
            .unwrap()
            .1;
        let arr = mb
            .emit_prim(rmb, PrimOp::ArrayMake, &[c1], arr_f.clone(), sp)
            .unwrap()
            .1;
        let oa = mb
            .emit_apply(
                rmb,
                ApplyTarget::Direct(fid),
                &[arr],
                std::slice::from_ref(&arr_f),
                sp,
            )
            .unwrap()
            .1[0];
        let o = mb
            .emit_prim(rmb, PrimOp::ArrayLen, &[oa], int_f.clone(), sp)
            .unwrap()
            .1;
        acc_b = mb
            .emit_prim(rmb, PrimOp::Add, &[acc_b, o], int_f.clone(), sp)
            .unwrap()
            .1;
    }
    mb.set_region_results(rmb, &[acc_b]).unwrap();
    let main_b = mb.add_function(it.intern("main"), rmb, true, sp).unwrap();
    mb.set_entry(main_b);

    let (rma, _) = ma.create_region(RegionKind::Function, &[]).unwrap();
    let mut acc_a = ma
        .emit_const(rma, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .unwrap()
        .1;
    let first_spec = (n + 1) as u32;
    for i in 0..n {
        let c1 = ma
            .emit_const(rma, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
            .unwrap()
            .1;
        let arr = ma
            .emit_prim(rma, PrimOp::ArrayMake, &[c1], arr_f.clone(), sp)
            .unwrap()
            .1;
        let spec_fid = FuncId(first_spec + i as u32);
        let oa = ma
            .emit_apply(
                rma,
                ApplyTarget::Direct(spec_fid),
                &[arr],
                std::slice::from_ref(&arr_f),
                sp,
            )
            .unwrap()
            .1[0];
        let o = ma
            .emit_prim(rma, PrimOp::ArrayLen, &[oa], int_f.clone(), sp)
            .unwrap()
            .1;
        acc_a = ma
            .emit_prim(rma, PrimOp::Add, &[acc_a, o], int_f.clone(), sp)
            .unwrap()
            .1;
    }
    ma.set_region_results(rma, &[acc_a]).unwrap();
    let main_a = ma.add_function(it.intern("main"), rma, true, sp).unwrap();
    ma.set_entry(main_a);

    let mut clones = Vec::with_capacity(n);
    for (i, &base_func) in bases.iter().enumerate() {
        let (rs, ps_s) = ma
            .create_region(RegionKind::Function, &[ParamSpec::new(arr_f.clone())])
            .unwrap();
        let cs = ma
            .emit_const(rs, ConstVal::Int(Int::from(9)), int_f.clone(), sp)
            .unwrap()
            .1;
        let ls = ma
            .emit_prim(rs, PrimOp::ArrayPush, &[ps_s[0], cs], arr_f.clone(), sp)
            .unwrap()
            .1;
        ma.set_region_results(rs, &[ls]).unwrap();
        let spec_func = ma
            .add_function(it.intern(&format!("h_{i}_spec")), rs, false, sp)
            .unwrap();
        clones.push(RcSpecCloneEntry {
            base_func,
            spec_func,
            param_sig: vec![StaticCard::Unique],
            self_recursive_remapped: false,
        });
    }

    let (before, after) = (mb.finish(), ma.finish());
    let cert = build_rc_spec_cert(&before, &after, &it, clones).expect("cert");
    (before, after, it, cert)
}

#[test]
fn pmu_interproc_sroa_verify_linear_32_to_256() -> BenchRes {
    let rep = check_scaling(
        "interproc_sroa_verify_32_to_256",
        32,
        RUNS,
        build_scaled_sroa_case,
        |(b, a, it, cert)| {
            let r = verify_interproc_sroa_cert(b, a, it, cert).expect("verify");
            black_box(r.call_sites_verified);
        },
    )?;
    assert_linear("interproc_sroa_verify_32_to_256", &rep)
}

#[test]
fn pmu_interproc_sroa_digest_o1_zero_alloc() -> BenchRes {
    let (_, _, it, cert) = build_scaled_sroa_case(4);
    let rep = check_scaling(
        "interproc_sroa_digest_o1",
        64,
        RUNS,
        |_| (),
        |()| {
            let d = compute_interproc_sroa_cert_digest(
                cert.before_digest,
                cert.after_digest,
                &cert.entries,
                &it,
            );
            black_box(d);
        },
    )?;
    eprintln!(
        "[bench] interproc_sroa_digest_o1: {:?} work={:.2}x ({} -> {}) bytes={} -> {}",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_rc_spec_verify_linear_16_to_128() -> BenchRes {
    let rep = check_scaling(
        "rc_spec_verify_16_to_128",
        16,
        RUNS,
        build_scaled_rc_spec_case,
        |(b, a, it, cert)| {
            let r = verify_rc_spec_cert(b, a, it, cert).expect("verify");
            black_box(r.clones_verified);
        },
    )?;
    assert_linear("rc_spec_verify_16_to_128", &rep)
}

#[test]
fn pmu_cov95_negative_controls_fail_closed() -> BenchRes {
    // 1. Quadratic work must fail linear cap.
    let quad = check_scaling(
        "neg_control_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j ^ 0x9e37));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control expected SuperlinearWork, got {quad:?}"
    );

    // 2. Unexpected heap allocation under ExpectZero must fail closed with BenchError::UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "neg_control_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
