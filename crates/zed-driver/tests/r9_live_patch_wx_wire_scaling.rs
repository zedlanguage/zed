//! Hardware-PMU `1x -> 8x` scaling verification suite for `R9-00b/reactive-live-patch`
//! W^X unification (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`):
//!
//! 1. Linear `1x -> 8x` multi-wave real W^X hot-swap + epoch drain + native execution +
//!    Perceus `ReconcileState` (`4 -> 32` waves, `MustAllocate`, `<= 9.0x` work & bytes);
//! 2. Strictly `O(1)` `ExpectZero` (`0 -> 0 B`) unchanged-function early-cutoff +
//!    cooperative safepoint poll + native `i64` fast path (`64 -> 512` resident slots,
//!    `<= 1.5x` work);
//! 3. Strictly `O(1)` single-function real W^X body hot-swap independent of program size
//!    (`32 -> 256` resident slots, `<= 1.5x` work & bytes);
//! 4. Fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!    `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_driver::live_patch::{
    ChangeCheckpoint, CodeTier, FnPatchSpec, FnSlotId, LivePatchCap, LivePatchEngine,
    LivePatchReport, LiveStackSnapshot, RecoveryTier, compute_body_alpha_hash,
};
use zed_driver::{EvalCap, VerifiedZirArtifact, compile_source_to_zir_named};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, PortCaps, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn check_pmu_metric(rep: &ScalingReport) {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_live_patch_wx_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn spec_for(name: &str, art: &VerifiedZirArtifact, tier: CodeTier) -> FnPatchSpec {
    FnPatchSpec {
        name: name.to_owned(),
        sig_hash: art.sig_hash(),
        alpha_hash: art.alpha_hash(),
        verified_zir_digest: art.alpha_hash(),
        tier,
        required_caps: PortCaps::deny_all(),
        reads_external: false,
        writes_external: false,
        code_bytes: 96,
        callees: Vec::new(),
    }
}

struct MultiWaveFixture {
    cap: LivePatchCap,
    eng: LivePatchEngine,
    rt: RtContext,
    stack: LiveStackSnapshot,
    slot: FnSlotId,
    art_a: VerifiedZirArtifact,
    art_b: VerifiedZirArtifact,
    spec_a: FnPatchSpec,
    spec_b: FnPatchSpec,
    waves: usize,
}

impl Drop for MultiWaveFixture {
    fn drop(&mut self) {
        let res = self
            .eng
            .shutdown_and_verify_zero_leaks(&mut self.rt.heap, &mut self.stack);
        assert!(res.is_ok(), "MultiWaveFixture teardown leaked: {res:?}");
    }
}

struct TableSizeFixture {
    cap: LivePatchCap,
    eng: LivePatchEngine,
    rt: RtContext,
    stack: LiveStackSnapshot,
    target: FnSlotId,
    next_art: VerifiedZirArtifact,
    next_spec: FnPatchSpec,
}

impl Drop for TableSizeFixture {
    fn drop(&mut self) {
        let res = self
            .eng
            .shutdown_and_verify_zero_leaks(&mut self.rt.heap, &mut self.stack);
        assert!(res.is_ok(), "TableSizeFixture teardown leaked: {res:?}");
    }
}

fn build_populated_engine(
    cap: &LivePatchCap,
    base_art: &VerifiedZirArtifact,
    n_slots: usize,
    native_idx: usize,
) -> Result<(LivePatchEngine, FnSlotId), Box<dyn Error>> {
    let mut eng = LivePatchEngine::new();
    let mut target = FnSlotId(0);
    for i in 0..n_slots {
        let tier = if i == native_idx {
            CodeTier::NativeCodePage
        } else {
            CodeTier::InterpretedZir
        };
        let sp = spec_for(&format!("fn_{i}"), base_art, tier);
        let slot = eng.code.live_add_verified_fn(cap, sp, base_art.clone())?;
        if i == native_idx {
            target = slot;
        }
    }
    Ok((eng, target))
}

#[test]
fn bench_linear_multiwave_wx_hot_swap_and_reconcile() -> BenchRes {
    let eval_cap = EvalCap::pure(10, "wx-bench");
    let art_a =
        compile_source_to_zir_named(&eval_cap, "wave_fn(x: int) -> int = x * 2 + 1;", "wave_fn")?;
    let art_b =
        compile_source_to_zir_named(&eval_cap, "wave_fn(x: int) -> int = x * 3 + 5;", "wave_fn")?;
    let spec_a = spec_for("wave_fn", &art_a, CodeTier::NativeCodePage);
    let spec_b = spec_for("wave_fn", &art_b, CodeTier::NativeCodePage);
    let arg_d = compute_body_alpha_hash(b"arg_11");
    let arg_vals = [Value::Int(Int::from(11))];
    let empty_removed: BTreeSet<FnSlotId> = BTreeSet::new();

    let rep = check_scaling_fresh(
        "r9_lp_wx_linear_multiwave_swap_reconcile_4_to_32",
        4,
        8,
        |waves| {
            let cap = LivePatchCap::new(PortCaps::stdio(), true);
            let mut eng = LivePatchEngine::new();
            let mut rt = RtContext::default();
            let slot = eng
                .code
                .live_add_verified_fn(&cap, spec_a.clone(), art_a.clone())
                .ok()?;
            let init_w = rt.heap.alloc_rope_str_owned("init_memo").ok()?;
            let _ = eng
                .values
                .insert_memo_cell(&rt.heap, slot, spec_a.alpha_hash, arg_d, init_w)
                .ok()?;
            Some(MultiWaveFixture {
                cap,
                eng,
                rt,
                stack: LiveStackSnapshot::default(),
                slot,
                art_a: art_a.clone(),
                art_b: art_b.clone(),
                spec_a: spec_a.clone(),
                spec_b: spec_b.clone(),
                waves,
            })
        },
        |fx_opt| {
            let Some(mut fx) = fx_opt else {
                return (0i64, None);
            };
            let mut acc = 0i64;
            let mut changed = BTreeSet::new();
            changed.insert(fx.slot);
            for w in 0..fx.waves {
                let (sp, art) = if w % 2 == 0 {
                    (fx.spec_b.clone(), fx.art_b.clone())
                } else {
                    (fx.spec_a.clone(), fx.art_a.clone())
                };
                let plan = fx
                    .eng
                    .code
                    .apply_verified_zir_edit(&fx.cap, fx.slot, sp, art);
                assert!(plan.is_ok(), "apply_verified_zir_edit failed: {plan:?}");
                let _ = fx.eng.code.drain_retired_pages();
                assert_eq!(fx.eng.code.eval_retired_code_pages(), 0);

                let mut lrep = LivePatchReport::new(
                    ChangeCheckpoint::BodyOnlyCutoff,
                    RecoveryTier::Tier0ZeroRewind,
                );
                let code_ref = &fx.eng.code;
                let rec_res = fx.eng.values.reconcile_memo_cells(
                    &mut fx.rt.heap,
                    code_ref,
                    &changed,
                    &empty_removed,
                    &|slot, _, _| match &code_ref.invoke_native_slot_ref(slot, &arg_vals)? {
                        Value::Int(n) => Ok(OwnedWord::int(n.to_i64().unwrap_or(0))),
                        _ => Ok(OwnedWord::int(0)),
                    },
                    &mut lrep,
                );
                assert!(rec_res.is_ok(), "reconcile_memo_cells failed: {rec_res:?}");
                let arg_w = OwnedWord::int(11);
                let out = fx
                    .eng
                    .invoke_native_slot_i64_zero_alloc(fx.slot, &mut fx.rt, &arg_w)
                    .unwrap_or(-1);
                acc += out;
            }
            assert!(acc > 0);
            (black_box(acc), Some(fx))
        },
    )?;
    log_report(&rep);
    check_pmu_metric(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    assert!(
        !rep.above_preferred,
        "linear wave hot-swap work {:.2}x > preferred {:.1}x",
        rep.work_ratio, PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "linear wave hot-swap bytes {:.2}x > preferred {:.1}x",
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn bench_o1_early_cutoff_and_zero_alloc_native_fast_path() -> BenchRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let eval_cap = EvalCap::pure(11, "wx-o1");
    let base_art =
        compile_source_to_zir_named(&eval_cap, "fast(x: int) -> int = x * 3 + 7;", "fast")?;
    let (mut small_eng, small_slot) = build_populated_engine(&cap, &base_art, 64, 32)?;
    let (mut large_eng, large_slot) = build_populated_engine(&cap, &base_art, 512, 256)?;
    let sig = base_art.sig_hash();
    let alpha = base_art.alpha_hash();
    let mut rt = RtContext::default();
    let arg_w = OwnedWord::int(13);

    let rep = check_scaling(
        "r9_lp_wx_o1_early_cutoff_zero_alloc_64_to_512",
        64,
        8,
        |n| n > 64,
        |&is_large| {
            let (eng, slot) = if is_large {
                (&large_eng, large_slot)
            } else {
                (&small_eng, small_slot)
            };
            let mut acc = 0i64;
            for _ in 0..256 {
                let cutoff = eng.code.is_alpha_cutoff_o1(slot, sig, alpha);
                let paused = eng.barrier.poll_safepoint_o1();
                let val = eng
                    .invoke_native_slot_i64_zero_alloc(slot, &mut rt, &arg_w)
                    .unwrap_or(-1);
                acc += val + i64::from(cutoff) - i64::from(paused);
            }
            assert!(acc > 0);
            assert_eq!(rt.heap.live_objects(), 0);
            black_box(acc)
        },
    )?;
    log_report(&rep);
    check_pmu_metric(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;

    let mut st = LiveStackSnapshot::default();
    small_eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut st)?;
    large_eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut st)?;
    Ok(())
}

#[test]
fn bench_o1_single_fn_wx_body_swap_independent_of_table_size() -> BenchRes {
    let eval_cap = EvalCap::pure(12, "wx-swap-o1");
    let art_v1 =
        compile_source_to_zir_named(&eval_cap, "fn_0(x: int) -> int = x * 2 + 1;", "fn_0")?;
    let art_v2 =
        compile_source_to_zir_named(&eval_cap, "fn_0(x: int) -> int = x * 5 + 9;", "fn_0")?;
    let spec_v2 = spec_for("fn_0", &art_v2, CodeTier::NativeCodePage);

    let rep = check_scaling_fresh(
        "r9_lp_wx_o1_single_fn_body_swap_32_to_256",
        32,
        8,
        |n| {
            let cap = LivePatchCap::new(PortCaps::stdio(), true);
            let (eng, target) = build_populated_engine(&cap, &art_v1, n, 0).ok()?;
            Some(TableSizeFixture {
                cap,
                eng,
                rt: RtContext::default(),
                stack: LiveStackSnapshot::default(),
                target,
                next_art: art_v2.clone(),
                next_spec: spec_v2.clone(),
            })
        },
        |fx_opt| {
            let Some(mut fx) = fx_opt else {
                return (0i64, None);
            };
            let plan = fx.eng.code.apply_verified_zir_edit(
                &fx.cap,
                fx.target,
                fx.next_spec.clone(),
                fx.next_art.clone(),
            );
            assert!(plan.is_ok(), "single-fn swap failed: {plan:?}");
            let drained = fx.eng.code.drain_retired_pages();
            assert_eq!(drained, 1);
            assert_eq!(fx.eng.code.eval_retired_code_pages(), 0);
            let arg_w = OwnedWord::int(7);
            let out = fx
                .eng
                .invoke_native_slot_i64_zero_alloc(fx.target, &mut fx.rt, &arg_w)
                .unwrap_or(-1);
            assert_eq!(out, 44);
            (black_box(out), Some(fx))
        },
    )?;
    log_report(&rep);
    check_pmu_metric(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(br <= 1.5, "single-fn W^X swap bytes {:.2}x > O(1) 1.5x", br);
    Ok(())
}

#[test]
fn bench_scaling_negative_controls() -> BenchRes {
    // 1. Quadratic O(n^2) loop MUST fail closed with WorkLimitExceeded.
    let quad = check_scaling(
        "neg_ctrl_quadratic_wx_scan_64_to_512",
        64,
        8,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Allocating inside ExpectZero MUST fail closed with UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "neg_ctrl_expect_zero_alloc_64_to_512",
        64,
        8,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // 3. Linear O(n) scan under Sublinear O(1) cap MUST fail with SublinearLimitExceeded.
    let lin_rep = check_scaling(
        "neg_ctrl_linear_under_o1_64_to_512",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..(n * 64) {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    assert!(
        matches!(
            lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded"
    );
    Ok(())
}
