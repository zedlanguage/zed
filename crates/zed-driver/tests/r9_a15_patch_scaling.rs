//! Hardware-PMU `1x -> 8x` scaling verification for `P15 P1-7` & `P0-2`:
//! 1. After invalidating `N = 64 -> 512` historical closures on a slot, stale closures are
//!    physically pruned so subsequent body-only `apply_patch_transaction` stays `O(1)` (`<= 1.5x`
//!    work & bytes, `live_objects() == 0`)!
//! 2. Negative controls proving full-table scan / clone fails `SublinearLimitExceeded`,
//!    quadratic fails `WorkLimitExceeded`, and alloc fails `UnexpectedAllocation`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_driver::live_patch::{
    ChangeCheckpoint, CodeTier, FnPatchSpec, FnSlotId, HandleId, IrreversibleEffectPolicy,
    LivePatchCap, LivePatchEngine, LiveStackSnapshot, OsrTargetSpec, PatchRequest,
    PreservedIdempotentWrites, compute_body_alpha_hash, compute_sig_hash,
};
use zed_hash::Digest;
use zed_rt::{OwnedWord, PortCaps, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn pure_spec(name: &str, body: &[u8]) -> FnPatchSpec {
    let caps = PortCaps::deny_all();
    let alpha = compute_body_alpha_hash(body);
    FnPatchSpec {
        name: name.to_owned(),
        sig_hash: compute_sig_hash("int->int", false, false, &caps),
        alpha_hash: alpha,
        verified_zir_digest: alpha,
        tier: CodeTier::NativeCodePage,
        required_caps: caps,
        reads_external: false,
        writes_external: false,
        code_bytes: 128,
        callees: Vec::new(),
    }
}

#[derive(Default)]
struct EmptyMaps {
    caps: BTreeMap<FnSlotId, Digest>,
    hd: BTreeMap<HandleId, Digest>,
    osr: BTreeMap<FnSlotId, OsrTargetSpec>,
    idem: PreservedIdempotentWrites,
}

struct PrunedClosuresFixture {
    cap: LivePatchCap,
    eng: LivePatchEngine,
    rt: RtContext,
    stack: LiveStackSnapshot,
    edits: Vec<(FnSlotId, FnPatchSpec)>,
    empty: EmptyMaps,
}

impl Drop for PrunedClosuresFixture {
    fn drop(&mut self) {
        let res = self
            .eng
            .shutdown_and_verify_zero_leaks(&mut self.rt.heap, &mut self.stack);
        assert!(res.is_ok(), "PrunedClosuresFixture leaked: {res:?}");
    }
}

fn build_pruned_closures_fixture(n_stale: usize) -> Option<PrunedClosuresFixture> {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut eng = LivePatchEngine::new();
    let mut rt = RtContext::default();
    let mut stack = LiveStackSnapshot::default();
    let s = eng
        .code
        .live_add_fn(&cap, pure_spec("hot_fn", b"v1"))
        .ok()?;
    let sig = eng.code.get(s)?.sig_hash;
    let d1 = compute_body_alpha_hash(b"cap_v1");
    for i in 0..n_stale {
        let w = rt.heap.alloc_rope_str_owned(&format!("stale_{i}")).ok()?;
        let _ = eng.values.insert_closure(s, sig, d1, vec![w]);
    }
    let empty = EmptyMaps::default();
    let inv_caps = BTreeMap::from([(s, compute_body_alpha_hash(b"cap_v2"))]);
    let inv_edits = [(s, pure_spec("hot_fn", b"v2"))];
    let inv_req = PatchRequest {
        cap: &cap,
        edits: &inv_edits,
        removed_slots: &[],
        schema_migrations: &[],
        new_capture_layouts: &inv_caps,
        new_handle_descriptors: &empty.hd,
        osr_targets: &empty.osr,
        preserved_idempotent_writes: &empty.idem,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &[],
        wind_forward: None,
        osr_init: None,
        speculative_groups: &[],
    };
    let inv_rep = eng
        .apply_patch_transaction(
            &mut rt.heap,
            &mut stack,
            &inv_req,
            &|_, sp| Some(sp.alpha_hash),
            &|_, _, _| Ok(OwnedWord::int(0)),
        )
        .ok()?;
    assert_eq!(inv_rep.closures_stale_dropped, n_stale);
    assert_eq!(rt.heap.live_objects(), 0);
    Some(PrunedClosuresFixture {
        cap,
        eng,
        rt,
        stack,
        edits: vec![(s, pure_spec("hot_fn", b"v3_measured"))],
        empty,
    })
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_a15_patch_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

#[test]
fn r9_a15_p1_7_pruned_stale_closures_body_patch_o1() -> BenchRes {
    let rep = check_scaling_fresh(
        "r9_a15_p1_7_pruned_stale_closures_o1_64_to_512",
        64,
        8,
        build_pruned_closures_fixture,
        |fx_opt| {
            let Some(mut fx) = fx_opt else {
                return (0, None);
            };
            let req = PatchRequest {
                cap: &fx.cap,
                edits: &fx.edits,
                removed_slots: &[],
                schema_migrations: &[],
                new_capture_layouts: &fx.empty.caps,
                new_handle_descriptors: &fx.empty.hd,
                osr_targets: &fx.empty.osr,
                preserved_idempotent_writes: &fx.empty.idem,
                effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
                wave_checkpoint: None,
                policy_b_sandbox: None,
                replay_log: &[],
                wind_forward: None,
                osr_init: None,
                speculative_groups: &[],
            };
            let res = fx.eng.apply_patch_transaction(
                &mut fx.rt.heap,
                &mut fx.stack,
                &req,
                &|_, sp| Some(sp.alpha_hash),
                &|_, _, _| Ok(OwnedWord::int(0)),
            );
            assert!(res.is_ok(), "measured body patch failed: {res:?}");
            let score = res.map_or(0, |r| {
                assert_eq!(r.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);
                assert_eq!(r.closures_upgraded_in_place, 0);
                assert_eq!(r.closures_stale_dropped, 0);
                r.recompiled_count
            });
            (black_box(score), Some(fx))
        },
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.bytes_ratio.is_some_and(|r| r <= 1.5));
    Ok(())
}

#[test]
fn r9_a15_p1_7_patch_scaling_negative_controls() -> BenchRes {
    let neg_clone = check_scaling(
        "neg_ctrl_full_table_scan_256_to_2048",
        256,
        8,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |tbl| {
            let mut acc = 0u64;
            for _ in 0..8 {
                let cloned = tbl.clone();
                for &x in &cloned {
                    acc = acc.wrapping_add(x);
                }
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        neg_clone.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_patch",
        64,
        6,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_expect_zero_patch",
        64,
        6,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
