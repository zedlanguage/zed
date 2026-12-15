//! Hardware-PMU `1x -> 8x` scaling verification suite for reactive live patching
//! (`design/05-08`):
//!
//! 1. `O(1)` single-function body-only live edit & swap (`128 -> 1,024` functions, `<= 1.5x` work & bytes);
//! 2. `O(1)` clean-cone value/closure/handle reconciliation (`128 -> 1,024` cached entries, 1 leaf edited, `<= 1.5x` work & bytes);
//! 3. `O(N)` full linear dirty-cone interface migration & Tier-2 stack rewind (`64 -> 512`, `<= 9.0x` work & bytes, `MustAllocate`);
//! 4. `O(1)` `ExpectZero` safepoint poll & alpha-cutoff no-op (`256 -> 2,048` functions, `0 -> 0 B`, `<= 1.5x`);
//! 5. Negative controls proving every check can fail (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_driver::live_patch::{
    ChangeCheckpoint, CodeTier, Epoch, FieldTypeTag, FnPatchSpec, FnSlotId, HandleId,
    IrreversibleEffectPolicy, LiveFrame, LivePatchCap, LivePatchEngine, LivePatchError,
    LiveStackSnapshot, LocalBinding, OsrTargetSpec, PatchRequest, PortReplayEntry,
    PreservedIdempotentWrites, RecoveryTier, RetainedHandleEntry, compute_body_alpha_hash,
    compute_sig_hash,
};
use zed_hash::Digest;
use zed_rt::{OwnedWord, PortCaps, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn fn_spec(name: &str, sig: &str, body: &[u8], callees: Vec<FnSlotId>) -> FnPatchSpec {
    let caps = PortCaps::deny_all();
    let alpha = compute_body_alpha_hash(body);
    FnPatchSpec {
        name: name.to_owned(),
        sig_hash: compute_sig_hash(sig, false, false, &caps),
        alpha_hash: alpha,
        verified_zir_digest: alpha,
        tier: CodeTier::NativeCodePage,
        required_caps: caps,
        reads_external: false,
        writes_external: false,
        code_bytes: 128,
        callees,
    }
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_live_patch_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
}

#[derive(Default)]
struct EmptyMaps {
    caps: BTreeMap<FnSlotId, Digest>,
    hd: BTreeMap<HandleId, Digest>,
    osr: BTreeMap<FnSlotId, OsrTargetSpec>,
    idem: PreservedIdempotentWrites,
}

fn add_slot(eng: &mut LivePatchEngine, cap: &LivePatchCap, spec: FnPatchSpec) -> FnSlotId {
    let res = eng.code.live_add_fn(cap, spec);
    assert!(res.is_ok(), "live_add_fn failed: {res:?}");
    res.unwrap_or(FnSlotId(0))
}

fn alloc_rope(rt: &mut RtContext, text: &str) -> OwnedWord {
    let res = rt.heap.alloc_rope_str_owned(text);
    assert!(res.is_ok(), "alloc_rope failed: {res:?}");
    res.unwrap_or_else(|_| OwnedWord::int(0))
}

struct BodySwapFresh {
    cap: LivePatchCap,
    eng: LivePatchEngine,
    rt: RtContext,
    stack: LiveStackSnapshot,
    target_slot: FnSlotId,
    edits: Vec<(FnSlotId, FnPatchSpec)>,
    n: usize,
    with_cells: bool,
    empty: EmptyMaps,
}

impl Drop for BodySwapFresh {
    fn drop(&mut self) {
        let res = self
            .eng
            .shutdown_and_verify_zero_leaks(&mut self.rt.heap, &mut self.stack);
        assert!(res.is_ok(), "BodySwapFresh teardown leaked: {res:?}");
    }
}

fn build_body_swap_fixture(n: usize, with_cells: bool) -> BodySwapFresh {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut eng = LivePatchEngine::new();
    let mut rt = RtContext::default();
    let stack = LiveStackSnapshot::default();
    let arg_d = compute_body_alpha_hash(b"arg");
    let mut target_slot = FnSlotId(0);
    for i in 0..n {
        let spec = fn_spec(
            &format!("fn_{i}"),
            "int->int",
            format!("body_{i}_v1").as_bytes(),
            vec![],
        );
        let (sig, alpha) = (spec.sig_hash, spec.alpha_hash);
        let slot = add_slot(&mut eng, &cap, spec);
        if i == 0 {
            target_slot = slot;
        }
        if with_cells {
            let word = alloc_rope(&mut rt, &format!("live_patch_cached_val_{i:04}"));
            let ins = eng
                .values
                .insert_memo_cell(&rt.heap, slot, alpha, arg_d, word);
            assert!(ins.is_ok(), "insert_memo_cell failed: {ins:?}");
            let _ = eng.values.insert_closure(slot, sig, arg_d, vec![]);
            eng.values.insert_handle(RetainedHandleEntry {
                handle_id: HandleId(i as u64),
                owner_slot: slot,
                descriptor_digest: arg_d,
                diffable: true,
                active: true,
            });
        }
    }
    let edits = vec![(
        target_slot,
        fn_spec("fn_0", "int->int", b"body_0_v2", vec![]),
    )];
    BodySwapFresh {
        cap,
        eng,
        rt,
        stack,
        target_slot,
        edits,
        n,
        with_cells,
        empty: EmptyMaps::default(),
    }
}

struct DirtyConeFresh {
    cap: LivePatchCap,
    eng: LivePatchEngine,
    rt: RtContext,
    stack: LiveStackSnapshot,
    edits: Vec<(FnSlotId, FnPatchSpec)>,
    replay: Vec<PortReplayEntry>,
    n: usize,
    empty: EmptyMaps,
}

impl Drop for DirtyConeFresh {
    fn drop(&mut self) {
        let res = self
            .eng
            .shutdown_and_verify_zero_leaks(&mut self.rt.heap, &mut self.stack);
        assert!(res.is_ok(), "DirtyConeFresh teardown leaked: {res:?}");
    }
}

fn build_dirty_cone_fixture(n: usize) -> DirtyConeFresh {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut eng = LivePatchEngine::new();
    let mut rt = RtContext::default();
    let mut stack = LiveStackSnapshot::default();
    let arg_d = compute_body_alpha_hash(b"arg");
    let mut slots = Vec::with_capacity(n);
    let mut prev_val = None;
    for i in 0..n {
        let callees = if i == 0 { vec![] } else { vec![slots[i - 1]] };
        let spec = fn_spec(
            &format!("c_{i}"),
            "int->int",
            format!("cb_{i}").as_bytes(),
            callees,
        );
        let alpha = spec.alpha_hash;
        let slot = add_slot(&mut eng, &cap, spec);
        slots.push(slot);
        let ep = eng.code.get(slot).map_or(Epoch(0), |s| s.epoch);
        let word = alloc_rope(&mut rt, &format!("live_patch_cell_val_{i:04}"));
        let vid_res = eng
            .values
            .insert_memo_cell(&rt.heap, slot, alpha, arg_d, word);
        assert!(vid_res.is_ok(), "insert_memo_cell failed: {vid_res:?}");
        let vid = vid_res.unwrap_or(zed_driver::live_patch::ValId(0));
        if let Some(up) = prev_val {
            assert!(eng.values.add_cell_dependency(up, vid));
        }
        prev_val = Some(vid);
        let loc_w = alloc_rope(&mut rt, &format!("loc_{i}"));
        let live_locals = BTreeMap::from([(
            "v".to_owned(),
            LocalBinding {
                ty: FieldTypeTag::Str,
                slice_hash: alpha,
                value: loc_w,
            },
        )]);
        stack.frames.push(LiveFrame {
            fn_slot: slot,
            fn_alpha_hash: alpha,
            pinned_epoch: ep,
            zir_pc: 2,
            region_skeleton_hash: alpha,
            prefix_effects_hash: arg_d,
            entry_args: Vec::new(),
            live_locals,
            must_consume_handles: BTreeSet::new(),
            has_committed_external_write: false,
            committed_external_writes: Vec::new(),
            has_uncommitted_txn: false,
            port_log_cursor: 0,
            wave_epoch: 1,
            active_closures: BTreeSet::new(),
            incompatible_schemas: BTreeSet::new(),
        });
    }
    stack.port_log_cursor = 1;
    let replay = vec![PortReplayEntry {
        port_key: "stdin".to_owned(),
        recorded_value: 7,
    }];
    let edits = vec![(slots[0], fn_spec("c_0", "int->str", b"cb_0_v2", vec![]))];
    DirtyConeFresh {
        cap,
        eng,
        rt,
        stack,
        edits,
        replay,
        n,
        empty: EmptyMaps::default(),
    }
}

fn run_body_swap_measured(mut f: BodySwapFresh) -> (usize, BodySwapFresh) {
    let req = PatchRequest {
        cap: &f.cap,
        edits: &f.edits,
        removed_slots: &[],
        schema_migrations: &[],
        new_capture_layouts: &f.empty.caps,
        new_handle_descriptors: &f.empty.hd,
        osr_targets: &f.empty.osr,
        preserved_idempotent_writes: &f.empty.idem,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &[],
        wind_forward: None,
        osr_init: None,
        speculative_groups: &[],
    };
    let with_cells = f.with_cells;
    let res = f.eng.apply_patch_transaction(
        &mut f.rt.heap,
        &mut f.stack,
        &req,
        &|_, s| Some(s.alpha_hash),
        &|_, _, heap| {
            if with_cells {
                heap.alloc_rope_str_owned("leaf_val_updated")
                    .map_err(|e| LivePatchError::HeapError(e.to_string()))
            } else {
                Ok(OwnedWord::int(0))
            }
        },
    );
    assert!(res.is_ok(), "body swap patch failed: {res:?}");
    let score = if let Ok(r) = res {
        assert_eq!(r.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);
        assert_eq!(r.recompiled_count, 1);
        assert_eq!(r.old_versions_retained, 0);
        if with_cells {
            assert_eq!(r.values_reused_o1, f.n - 1);
            assert_eq!(r.live_objects_after, f.n as u64);
            r.values_reused_o1
        } else {
            r.recompiled_count
        }
    } else {
        0
    };
    (black_box(score), f)
}

fn run_dirty_cone_measured(mut f: DirtyConeFresh) -> (usize, DirtyConeFresh) {
    let req = PatchRequest {
        cap: &f.cap,
        edits: &f.edits,
        removed_slots: &[],
        schema_migrations: &[],
        new_capture_layouts: &f.empty.caps,
        new_handle_descriptors: &f.empty.hd,
        osr_targets: &f.empty.osr,
        preserved_idempotent_writes: &f.empty.idem,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &f.replay,
        wind_forward: Some(&|_, entries| Ok(entries.len())),
        osr_init: None,
        speculative_groups: &[],
    };
    let res = f.eng.apply_patch_transaction(
        &mut f.rt.heap,
        &mut f.stack,
        &req,
        &|slot, _| {
            Some(compute_body_alpha_hash(
                format!("recomp_{}", slot.0).as_bytes(),
            ))
        },
        &|slot, _, heap| {
            heap.alloc_rope_str_owned(&format!("live_patch_reval_{:04}", slot.0))
                .map_err(|e| LivePatchError::HeapError(e.to_string()))
        },
    );
    assert!(res.is_ok(), "dirty cone patch failed: {res:?}");
    let score = if let Ok(r) = res {
        assert_eq!(r.checkpoint, ChangeCheckpoint::InterfaceDirtyCone);
        assert_eq!(r.selected_tier, RecoveryTier::Tier2PureRewindReplay);
        assert_eq!(r.recompiled_count, f.n);
        assert_eq!(r.frames_unwound, f.n);
        r.recompiled_count + r.frames_unwound
    } else {
        0
    };
    (black_box(score), f)
}

#[test]
fn r9_live_patch_pmu_o1_body_swap_clean_cone_linear_and_expect_zero() -> BenchRes {
    // 1. O(1) single-function body-only live edit & swap (`128 -> 1,024` functions).
    let body_rep = check_scaling_fresh(
        "r9_live_patch_body_only_swap_o1_128_to_1024",
        128,
        6,
        |n| build_body_swap_fixture(n, false),
        run_body_swap_measured,
    )?;
    log_report(&body_rep);
    body_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    body_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(body_rep.bytes_ratio.is_some_and(|r| r <= 1.5));

    // 2. O(1) clean-cone value/closure/handle reconciliation (`128 -> 1,024` entries, 1 leaf edited).
    let cone_rep = check_scaling_fresh(
        "r9_live_patch_clean_cone_reconcile_o1_128_to_1024",
        128,
        6,
        |n| build_body_swap_fixture(n, true),
        run_body_swap_measured,
    )?;
    log_report(&cone_rep);
    cone_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    cone_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(cone_rep.bytes_ratio.is_some_and(|r| r <= 1.5));

    // 3. O(N) full linear dirty-cone interface migration & Tier-2 stack rewind (`64 -> 512`).
    let lin_rep = check_scaling_fresh(
        "r9_live_patch_dirty_cone_and_rewind_linear_64_to_512",
        64,
        5,
        build_dirty_cone_fixture,
        run_dirty_cone_measured,
    )?;
    log_report(&lin_rep);
    lin_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    lin_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(lin_rep.work_ratio <= PREFERRED_RATIO);
    assert!(lin_rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));

    // 4. O(1) ExpectZero safepoint poll + alpha-cutoff no-op (`256 -> 2,048` functions).
    let poll_rep = check_scaling(
        "r9_live_patch_safepoint_and_alpha_cutoff_o1_expect_zero",
        256,
        6,
        |n| {
            let f = build_body_swap_fixture(n, false);
            let slot = f.target_slot;
            let s = f.eng.code.get(slot);
            assert!(s.is_some(), "missing target slot");
            let (sig, alpha) =
                s.map_or((Digest::ZERO, Digest::ZERO), |x| (x.sig_hash, x.alpha_hash));
            (f, slot, sig, alpha)
        },
        |(f, slot, sig, alpha)| {
            let mut hits = 0u64;
            for _ in 0..512 {
                if !f.eng.barrier.poll_safepoint_o1()
                    && f.eng.code.is_alpha_cutoff_o1(*slot, *sig, *alpha)
                {
                    hits += 1;
                }
            }
            assert_eq!(hits, 512);
            black_box(hits)
        },
    )?;
    log_report(&poll_rep);
    poll_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    poll_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_live_patch_scaling_negative_controls_fail_closed() -> BenchRes {
    let quad_err = check_scaling(
        "r9_live_patch_neg_quadratic",
        64,
        6,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_err,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let alloc_err = check_scaling(
        "r9_live_patch_neg_expect_zero",
        64,
        6,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?
    .assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(
        alloc_err,
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let sub_err = check_scaling(
        "r9_live_patch_neg_sublinear_rejects_linear",
        2_048,
        6,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) | 1);
            }
            black_box(acc)
        },
    )?
    .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 });
    assert!(matches!(
        sub_err,
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
