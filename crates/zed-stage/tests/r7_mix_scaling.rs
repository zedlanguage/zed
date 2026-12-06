//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R7-01/mix-eval` (`design/05-02 §2.10, §3.3–§3.7`).
//!
//! Compile in `zed-build` (`--profile bench-test --all-features --no-run`) and
//! execute ONLY the pre-compiled binary in `zed-test` on isolated CPUs
//! (`12-15,28-31`) with `ZED_BENCH_REQUIRE_PMU=1 --test-threads=1`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::{
    BtaSeeds, CacheInsertRequest, CanonicalSpecHash, EquivConfig, MixConfig, MixL1Key,
    MixResidualCache, SpecArg, StageLimits, mix_module, verify_mix_equivalence,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report
        .bytes_ratio
        .ok_or("expected measurable bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

fn build_linear_mix_module(
    n_funcs: usize,
) -> Result<(ZirModule, RefCell<Interner>, BtaSeeds), Box<dyn Error>> {
    let mut interner = Interner::new();
    let _ = zed_kernel::BuiltinAtoms::from_interner(&mut interner);
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fin_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(1)),
    ));
    let mut b = ModuleBuilder::new();

    for i in 0..n_funcs {
        let name = interner.intern(&format!("mix_fn_{i}"));
        let (_, rid, _) = b.begin_function(
            name,
            &[ParamSpec::new(fin_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (_, psel) = b.emit_load_param(rid, 0, fin_f.clone(), sp)?;
        let (_, pdyn) = b.emit_load_param(rid, 1, int_f.clone(), sp)?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
        let (_, c4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), int_f.clone(), sp)?;
        let (_, s_sum) = b.emit_prim(rid, PrimOp::Add, &[c3, c4], int_f.clone(), sp)?;
        let (_, d_sum) = b.emit_prim(rid, PrimOp::Add, &[pdyn, s_sum], int_f.clone(), sp)?;
        let (_, d_id) = b.emit_prim(rid, PrimOp::Add, &[d_sum, c0], int_f.clone(), sp)?;
        let (_, cond) = b.emit_prim(rid, PrimOp::Eq, &[psel, c0], bool_f.clone(), sp)?;

        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, p0) = b.emit_load_param(b0, 0, int_f.clone(), sp)?;
        b.set_region_results(b0, &[p0])?;

        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, p1) = b.emit_load_param(b1, 0, int_f.clone(), sp)?;
        let (_, p1_add) = b.emit_prim(b1, PrimOp::Add, &[p1, c3], int_f.clone(), sp)?;
        b.set_region_results(b1, &[p1_add])?;

        let (_, g_out) = b.emit_gamma(
            rid,
            cond,
            &[d_id],
            &[b0, b1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(rid, &g_out)?;
    }

    Ok((b.finish(), RefCell::new(interner), BtaSeeds::default()))
}

fn build_linear_spec_calls_module(
    n_calls: usize,
) -> Result<(ZirModule, RefCell<Interner>), Box<dyn Error>> {
    let mut interner = Interner::new();
    let _ = zed_kernel::BuiltinAtoms::from_interner(&mut interner);
    let _ = interner.intern("add_k__mix_0");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();

    let hname = interner.intern("add_k");
    let (hfid, hrid, _) = b.begin_function(
        hname,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, hk) = b.emit_load_param(hrid, 0, int_f.clone(), sp)?;
    let (_, hx) = b.emit_load_param(hrid, 1, int_f.clone(), sp)?;
    let (_, hres) = b.emit_prim(hrid, PrimOp::Add, &[hk, hx], int_f.clone(), sp)?;
    b.set_region_results(hrid, &[hres])?;

    let mname = interner.intern("caller");
    let (_, mrid, _) = b.begin_function(mname, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (_, mut acc) = b.emit_load_param(mrid, 0, int_f.clone(), sp)?;
    let (_, k5) = b.emit_const(mrid, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    for _ in 0..n_calls {
        let (_, out) = b.emit_apply(
            mrid,
            ApplyTarget::Direct(hfid),
            &[k5, acc],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        acc = out[0];
    }
    b.set_region_results(mrid, &[acc])?;

    Ok((b.finish(), RefCell::new(interner)))
}

fn build_equiv_pair(
    n_funcs: usize,
) -> Result<(ZirModule, ZirModule, RefCell<Interner>), Box<dyn Error>> {
    let mut interner = Interner::new();
    let _ = zed_kernel::BuiltinAtoms::from_interner(&mut interner);
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b_before = ModuleBuilder::new();
    let mut b_after = ModuleBuilder::new();

    for i in 0..n_funcs {
        let name = interner.intern(&format!("eq_fn_{i}"));
        let (_, rb, _) =
            b_before.begin_function(name, &[ParamSpec::new(int_f.clone())], false, sp)?;
        let (_, pb) = b_before.emit_load_param(rb, 0, int_f.clone(), sp)?;
        let (_, z0) = b_before.emit_const(rb, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (_, add0) = b_before.emit_prim(rb, PrimOp::Add, &[pb, z0], int_f.clone(), sp)?;
        b_before.set_region_results(rb, &[add0])?;

        let (_, ra, _) =
            b_after.begin_function(name, &[ParamSpec::new(int_f.clone())], false, sp)?;
        let (_, pa) = b_after.emit_load_param(ra, 0, int_f.clone(), sp)?;
        b_after.set_region_results(ra, &[pa])?;
    }

    Ok((b_before.finish(), b_after.finish(), RefCell::new(interner)))
}

fn build_populated_cache(n: usize) -> Option<(MixResidualCache, MixL1Key)> {
    let interner = Interner::new();
    let limits = StageLimits::default();
    let bta_d = Digest::from_bytes([0xAB; 32]);
    let mut cache = MixResidualCache::with_limits(limits);
    let mut probe = None;
    for i in 0..n {
        let fid = FuncId(u32::try_from(i).ok()?);
        let key = MixL1Key::compute(
            fid,
            None,
            None,
            &[SpecArg::Const(ConstVal::Int(Int::from(i as i64)))],
            bta_d,
            limits,
            &interner,
        );
        let mut hb = [0u8; 32];
        hb[..8].copy_from_slice(&(i as u64).to_le_bytes());
        cache
            .insert(CacheInsertRequest {
                key,
                canonical_hash: CanonicalSpecHash(Digest::from_bytes(hb)),
                specialized_func: fid,
                surviving_params: vec![1],
                folded_const: None,
                estimated_bytes: 128,
            })
            .ok()?;
        if i == n / 2 {
            probe = Some(key);
        }
    }
    Some((cache, probe?))
}

#[test]
fn mix_eval_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(V + E) direct mix_module over N -> 8N functions (folding + Gamma + Jones's Trick).
    let r_mix = check_scaling(
        "mix_module_24_to_192",
        24,
        5,
        |n| build_linear_mix_module(n).ok(),
        |prep| {
            assert!(prep.is_some(), "mix fixture setup failed");
            if let Some((ref m, ref interner, ref seeds)) = *prep {
                let mut cache = MixResidualCache::default();
                let mut int_ref = interner.borrow_mut();
                let res = mix_module(m, seeds, &mut int_ref, MixConfig::default(), &mut cache);
                assert!(res.is_ok(), "mix_module failed: {:?}", res.as_ref().err());
                return black_box(Some((res, cache)));
            }
            black_box(None)
        },
    )?;
    assert_linear_report(&r_mix)?;

    // 2. O(V + E) direct mix_module over 128 -> 1024 specialized call sites with L1/L2 reuse.
    let r_calls = check_scaling(
        "mix_spec_calls_128_to_1024",
        128,
        5,
        |n| build_linear_spec_calls_module(n).ok(),
        |prep| {
            assert!(prep.is_some(), "spec call fixture setup failed");
            if let Some((ref m, ref interner)) = *prep {
                let mut cache = MixResidualCache::default();
                let mut int_ref = interner.borrow_mut();
                let res = mix_module(
                    m,
                    &BtaSeeds::default(),
                    &mut int_ref,
                    MixConfig::default(),
                    &mut cache,
                );
                assert!(res.is_ok(), "spec calls mix failed");
                return black_box(Some((res, cache)));
            }
            black_box(None)
        },
    )?;
    assert_linear_report(&r_calls)?;

    // 3. O(V + E) proof-backed equivalence verification over 16 -> 128 functions.
    let r_equiv = check_scaling(
        "verify_mix_equiv_16_to_128",
        16,
        5,
        |n| build_equiv_pair(n).ok(),
        |prep| {
            assert!(prep.is_some(), "equiv fixture setup failed");
            if let Some((ref mb, ref ma, ref interner)) = *prep {
                let mut int_ref = interner.borrow_mut();
                let res =
                    verify_mix_equivalence(mb, ma, None, &mut int_ref, EquivConfig::default());
                assert!(res.is_ok(), "verify_mix_equivalence failed");
                return black_box(Some(res));
            }
            black_box(None)
        },
    )?;
    assert_linear_report(&r_equiv)?;

    // 4. O(1) ExpectZero MixResidualCache::peek_l1 lookup on 1,024 -> 8,192 populated cache.
    let r_o1 = check_scaling(
        "memo_peek_l1_o1_zero_alloc_1024_to_8192",
        1024,
        5,
        build_populated_cache,
        |prep| {
            assert!(prep.is_some(), "cache fixture setup failed");
            let mut acc = 0usize;
            if let Some((ref cache, probe)) = *prep {
                for _ in 0..4_096usize {
                    if let Some(entry) = cache.peek_l1(black_box(&probe)) {
                        acc = acc.wrapping_add(entry.estimated_bytes);
                    }
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {}) metric={:?}",
        r_o1.name,
        r_o1.work_ratio,
        r_o1.work_small,
        r_o1.work_large,
        r_o1.bytes_small,
        r_o1.bytes_large,
        r_o1.metric,
    );
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 5. Negative controls proving work-cap, ExpectZero, MustAllocate, and Sublinear can fail.
    let quad_err = check_scaling(
        "neg_control_quadratic_mix",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_err:?}"
    );
    assert!(
        r_mix.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero must reject allocating mix pass"
    );
    assert!(
        r_o1.assert_bytes(BytesExpectation::MustAllocate).is_err(),
        "MustAllocate must reject zero-alloc O(1) lookup"
    );
    assert!(
        r_mix
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "Sublinear(1.5) must reject O(V+E) mix pass"
    );
    Ok(())
}
