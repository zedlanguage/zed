//! Adversarial memory-safety, Perceus RC, concurrency, determinism, and
//! constant-time crypto regression tests for `crates/zed-rt/src/`.

#![allow(
    unsafe_code,
    clippy::expect_used,
    clippy::panic,
    reason = "adversarial safety audit tests inspect raw RC headers, C-ABI, and panic unwinds"
)]

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Barrier};
use std::time::{Duration, Instant};

use zed_rt::abi::{DagChunkFn, RtDagScheduleDesc, zed_rt_dag_schedule_run};
use zed_rt::cancel_group::{
    CancelGroup, RaceBranchResult, RaceOutcome, eval_par_bool_parallel, eval_par_bool_serial,
    race_parallel, race_serial,
};
use zed_rt::dag_exec::{
    DagChunkOutcome, DagExecFailure, DagExecPlan, execute_dag_parallel, execute_dag_serial,
};
use zed_rt::ffi_isolate::{IsolateConfig, IsolatedWorker};
use zed_rt::iter_drop::{ExitReclaimPolicy, ResourceFinalizerRegistry};
use zed_rt::memo::{
    ArenaPolicy, ConcurrentMemoArena, FactAddr, MemoError, MemoLimits, PromotedWord,
};
use zed_rt::tls_chain::{
    RsaPrivateKey, RsaPublicKey, rsa_pkcs1_sha256_sign, rsa_pkcs1_sha256_verify,
    rsa_pss_sha256_sign, rsa_pss_sha256_verify,
};
use zed_rt::tls_tcp::{chacha20_block, hkdf_expand, hmac_sha256, poly1305_mac};
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, OwnedWord, ParBoolLaneResult, ParBoolOutcome,
    RC_COUNT_MASK, RcHeader, RtContext, RtError, RtHeap, RtParBoolOp, SerialScheduler, Word,
    builtin_atom,
};

const RC_FRAME_IMMORTAL: u64 = u64::MAX;
const RSA_E: &[u8] = &[0x01, 0x00, 0x01];
const ROOT_N_HEX: &str = "96711d0e65ccdbc9d447942689efde19deeb8dc535bf713ef64a86a08be9b703de4f0f117bd76a287d5beba231b44abd9fb93a665a72135401ae0260f59971ff3547fc5c60835269a7bfd648337c0619e6748213c0671f033bc7d550497ffdef840cb979ce1f684651c8c30f03c22589b3ca93b33bcdc3bb95f1c0446dba519688d73f6c65d837ee8e9f5540ab8f48a6234c80f492ac393577c7deb1e067d756ad1f9bef1abbff5c5616e3d096cc9c00c400eb4b833a11019979a847414a9e7e977824e0bda44869e8e97733d0f40e825a92d18e1085c079db58f7c6258d044daf12532892c2e80a1f8db341ee7ded6e38a69d2cb08b6804c1f29d0e6a7f0613";
const ROOT_D_HEX: &str = "11e5f134064e8213980ad00869bebce8cd09af3b3832c7915b11f0c46700ee422a8fb3563c2a9bb9a778692749cc8e5bd305e179cde6e67fc71761b71161291bd8c5f0b338d446d8c51960b004580c0dc6ca33b38fdf74e41897a4bc419255aeca420d4afd87e50b00ade6ef015e76c2d43e14a66d4604b46b99706b73b68800371966eab6e41930f31de38056bc1ef21f40771fbe0dc259fa92487b6e8f232d73a3d39a087c3e603c1b27f6c3c0e41f3e3d96a75692238c2b735c05130d5e65af0412f7ebdf363ae708feaf8133b54b6f9f9e296c7481a5bb3e83095c2fa5c962abe70157b674f7af9f6442e5a270cc7e1694f0ee0301e7da7866bc18cf5201";

fn unhex(s: &str) -> Vec<u8> {
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).expect("utf8"), 16).expect("hex"))
        .collect()
}

/// P1-2: `inc_rc` refuses `RC_COUNT_MASK - 1` so `promote_rc_atomic` can never produce `u64::MAX`.
#[test]
fn p1_2_non_atomic_inc_rc_blocks_immortal_collision() {
    let mut heap = RtHeap::new();
    // SAFETY: Allocating tuple of scalar ints on exclusive local heap.
    let w = unsafe {
        heap.alloc_tuple(&[Word::int(1), Word::int(2)])
            .expect("tuple")
    };
    assert!(w.is_heap_ptr());
    let ptr = w.payload() as *mut RcHeader;
    // SAFETY: `w` is a live heap object owned by `heap`; mutating refcount for boundary test.
    unsafe {
        (*ptr).refcount.store(RC_COUNT_MASK - 2, Ordering::Relaxed);
        assert_eq!(heap.inc_rc(w), Ok(()));
        assert_eq!(heap.refcount(w), Ok(RC_COUNT_MASK - 1));
        assert!(matches!(heap.inc_rc(w), Err(RtError::RefCount { .. })));
        // Promoting at max valid non-atomic rc must NOT collide with `RC_FRAME_IMMORTAL`.
        assert_eq!(heap.promote_rc_atomic(w), Ok(()));
        assert_ne!((*ptr).refcount.load(Ordering::Relaxed), RC_FRAME_IMMORTAL);
        (*ptr).refcount.store(1, Ordering::Relaxed);
        assert_eq!(heap.dec_rc(w), Ok(()));
    }
    assert_eq!(heap.live_objects(), 0);
}

/// P1-3: `dec_rc_niched_pair` treats `RC_FRAME_IMMORTAL` (`u64::MAX`) as a no-op.
#[test]
fn p1_3_dec_rc_niched_pair_preserves_frame_immortal() {
    let mut heap = RtHeap::new();
    let raw = heap.alloc_niched_pair(0, 0).expect("alloc niched pair");
    let rc_ptr = raw as *const std::sync::atomic::AtomicU64;
    // SAFETY: `raw` is a live `NichedPairNode` (`#[repr(C)]` with `refcount: AtomicU64` first).
    unsafe {
        (*rc_ptr).store(RC_FRAME_IMMORTAL, Ordering::Relaxed);
        assert_eq!(heap.dec_rc_niched_pair(raw), Ok(()));
        assert_eq!((*rc_ptr).load(Ordering::Relaxed), RC_FRAME_IMMORTAL);
        // Negative control: restore to 1 and verify normal free decrements `live_objects` to 0.
        (*rc_ptr).store(1, Ordering::Relaxed);
    }
    assert_eq!(heap.dec_rc_niched_pair(raw), Ok(()));
    assert_eq!(heap.live_objects(), 0);
}

/// P1-4: Error paths in `word_to_niched_pair` and `niched_pair_to_word` release partial `vals`.
#[test]
fn p1_4_pair_slab_codec_error_paths_zero_leak() {
    let mut heap = RtHeap::new();
    // SAFETY: All heap words belong exclusively to `heap`.
    unsafe {
        let valid_left = heap
            .alloc_tuple(&[Word::atom(0), Word::atom(0)])
            .expect("left tuple");
        let bad_right = heap.alloc_bytes(b"not-a-tuple-heap-bytes").expect("bytes");
        let root = heap
            .alloc_tuple_moving(&[valid_left, bad_right])
            .expect("root");
        assert!(heap.word_to_niched_pair(root, 0).is_err());
        assert_eq!(heap.dec_rc(root), Ok(()));
    }
    assert_eq!(heap.live_objects(), 0);

    // Reverse codec: left is valid niched pair (builds a Tuple in `vals`), right has corrupt rc == 0.
    let left_np = heap.alloc_niched_pair(0, 0).expect("left np");
    let bad_right_np = heap.alloc_niched_pair(0, 0).expect("bad right np");
    let bad_np_root = heap
        .alloc_niched_pair(left_np, bad_right_np)
        .expect("bad np root");
    let right_rc = bad_right_np as *const std::sync::atomic::AtomicU64;
    // SAFETY: `bad_right_np` is a live `NichedPairNode` (`#[repr(C)]` with `refcount: AtomicU64` first).
    unsafe {
        (*right_rc).store(0, Ordering::Relaxed);
    }
    assert!(heap.niched_pair_to_word(bad_np_root, 0).is_err());
    // SAFETY: `bad_right_np` is still live and owned by `heap`.
    unsafe {
        (*right_rc).store(1, Ordering::Relaxed);
    }
    assert_eq!(heap.dec_rc_niched_pair(bad_np_root), Ok(()));
    assert_eq!(heap.live_objects(), 0);
}

/// P1-7: `reuse_niched_pair` releases `fresh` when `dec_rc_niched_pair(old)` fails.
#[test]
fn p1_7_reuse_niched_pair_releases_fresh_on_old_dec_error() {
    let mut heap = RtHeap::new();
    let old = heap.alloc_niched_pair(0, 0).expect("old");
    let rc_ptr = old as *const std::sync::atomic::AtomicU64;
    // SAFETY: `old` is a live `NichedPairNode` with `refcount: AtomicU64` at offset 0.
    unsafe {
        (*rc_ptr).store(0, Ordering::Relaxed);
    }
    assert!(matches!(
        heap.reuse_niched_pair(old, 0, 0),
        Err(RtError::RefCount { .. })
    ));
    assert_eq!(heap.live_objects(), 1);
    // SAFETY: Restore valid rc=1 so `old` can be freed cleanly.
    unsafe {
        (*rc_ptr).store(1, Ordering::Relaxed);
    }
    assert_eq!(heap.dec_rc_niched_pair(old), Ok(()));
    assert_eq!(heap.live_objects(), 0);
}

/// P1-6: Panicking resource finalizer during `exit_reclaim_owned_roots` restores `retire` state.
#[test]
fn p1_6_exit_reclaim_restores_retire_on_finalizer_panic() {
    let should_panic = Arc::new(AtomicBool::new(true));
    let flag = Arc::clone(&should_panic);

    let mut heap = RtHeap::new();
    let mut reg: ResourceFinalizerRegistry<()> = ResourceFinalizerRegistry::new();
    reg.register("panic_once", &[], move |_| {
        if flag.swap(false, Ordering::SeqCst) {
            panic!("simulated finalizer panic");
        }
    })
    .expect("register");

    let t1 = heap
        .alloc_tuple_owned(&[&OwnedWord::int(1), &OwnedWord::int(2)])
        .expect("t1");
    let t2 = heap
        .alloc_tuple_owned(&[&OwnedWord::int(3), &OwnedWord::int(4)])
        .expect("t2");
    let mut roots = vec![t1, t2];

    let res = catch_unwind(AssertUnwindSafe(|| {
        let _ = heap.exit_reclaim_owned_roots(
            &mut reg,
            &mut (),
            &mut roots,
            ExitReclaimPolicy::FullTeardownVerify,
        );
    }));
    assert!(res.is_err(), "expected finalizer panic to propagate");
    // Verify retire queue was restored (not dropped/leaked) and drains cleanly on retry.
    let mut empty_reg: ResourceFinalizerRegistry<()> = ResourceFinalizerRegistry::new();
    let report = heap
        .exit_reclaim_owned_roots(
            &mut empty_reg,
            &mut (),
            &mut roots,
            ExitReclaimPolicy::FullTeardownVerify,
        )
        .expect("follow-up reclaim succeeds");
    assert_eq!(report.freed_objects, 2);
    assert_eq!(heap.live_objects(), 0);
}

/// P2-1: `ConcurrentMemoArena::with_initial_capacity` never panics or wraps on `usize::MAX`.
#[test]
fn p2_1_concurrent_memo_capacity_overflow_fails_closed() {
    for bad_cap in [
        usize::MAX,
        (usize::MAX / 2) + 2,
        1usize << (usize::BITS - 1),
    ] {
        let arena = ConcurrentMemoArena::with_initial_capacity(
            bad_cap,
            MemoLimits::default(),
            ArenaPolicy::default(),
        );
        assert_eq!(arena.capacity(), 0);
        let key = FactAddr::from_bytes([1u8; 32]);
        let val_hash = FactAddr::from_bytes([2u8; 32]);
        let val = PromotedWord::from_scalar(Word::int(7)).expect("scalar");
        let res = arena.insert(key, val, val_hash, 1);
        assert!(
            matches!(
                res,
                Err((_, MemoError::CapacityOverflow)) | Err((_, MemoError::BudgetExceeded { .. }))
            ),
            "unexpected result for bad_cap={bad_cap}: {res:?}"
        );
    }
}

/// P3-1: A panicking worker in `execute_dag_parallel` never livelocks sibling workers.
#[test]
fn p3_1_dag_parallel_worker_panic_propagates_without_livelock() {
    let plan = DagExecPlan::new(2, vec![10, 5], &[(0, 1)], vec![1]).expect("2-node chain");
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).expect("2w pool");
    let res = catch_unwind(AssertUnwindSafe(|| {
        let _ = execute_dag_parallel(
            &plan,
            &sched,
            None,
            |cid, _tok| {
                if cid == 0 {
                    panic!("worker panic in chunk 0");
                }
                DagChunkOutcome::<u32>::Ok
            },
            |_| {},
        );
    }));
    assert!(res.is_err(), "worker panic must propagate cleanly");
}

/// P3-2: `eval_par_bool_parallel` matches `eval_par_bool_serial` even when higher-index lane finishes first.
#[test]
fn p3_2_par_bool_parallel_matches_serial_error_precedence() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).expect("2w pool");
    let serial_sched = SerialScheduler;
    let barrier = Arc::new(Barrier::new(2));

    let serial =
        eval_par_bool_serial(
            RtParBoolOp::And,
            false,
            &serial_sched,
            2,
            |idx, _tok| match idx {
                0 => ParBoolLaneResult::Failure(99u32),
                1 => ParBoolLaneResult::Bool(false),
                _ => unreachable!(),
            },
        );
    let b = Arc::clone(&barrier);
    let parallel =
        eval_par_bool_parallel(RtParBoolOp::And, false, &sched, 2, move |idx, _tok, _o| {
            b.wait();
            match idx {
                0 => {
                    std::thread::sleep(Duration::from_millis(15));
                    ParBoolLaneResult::Failure(99u32)
                }
                1 => ParBoolLaneResult::Bool(false),
                _ => unreachable!(),
            }
        });
    assert_eq!(serial, ParBoolOutcome::Failure(99));
    assert_eq!(
        parallel, serial,
        "parallel ParBool must match serial lane-0 precedence"
    );
}

/// P3-3: `race_parallel` tie-breaks `completed_at_ms == 0` by lowest branch index.
#[test]
fn p3_3_eop_race_parallel_zero_ms_tie_breaks_by_lowest_index() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).expect("2w pool");
    let group = CancelGroup::new(2);
    let barrier = Arc::new(Barrier::new(2));

    let serial = race_serial(&group, |idx, _tok| {
        RaceBranchResult::<u32, u32>::ok_at(idx as u32 + 10, 0)
    });
    let group_par = CancelGroup::new(2);
    let b = Arc::clone(&barrier);
    let parallel = race_parallel(&sched, &group_par, move |idx, tok, _o| {
        b.wait();
        if idx == 0 {
            std::thread::sleep(Duration::from_millis(15));
            assert!(
                !tok.is_cancelled(),
                "higher-index 0ms branch must not cancel branch 0"
            );
        }
        RaceBranchResult::<u32, u32>::ok_at(idx as u32 + 10, 0)
    });
    assert_eq!(
        serial,
        RaceOutcome::Won {
            branch: 0,
            value: 10,
            completed_at_ms: 0,
        }
    );
    assert_eq!(parallel, serial);
}

/// P3-4: `execute_dag_parallel` selects the same error as `execute_dag_serial` under HEFT rank ordering.
#[test]
fn p3_4_dag_parallel_error_matches_serial_heft_order() {
    let plan = DagExecPlan::new(2, vec![1, 100], &[], vec![0, 1]).expect("plan");
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1)).expect("2w pool");

    let serial = execute_dag_serial(&plan, |cid| DagChunkOutcome::Err(cid as u32 + 10), |_| {});
    let barrier = Arc::new(Barrier::new(2));
    let b = Arc::clone(&barrier);
    let parallel = execute_dag_parallel(
        &plan,
        &sched,
        None,
        move |cid, _tok| {
            b.wait();
            if cid == 1 {
                std::thread::sleep(Duration::from_millis(15));
            }
            DagChunkOutcome::Err(cid as u32 + 10)
        },
        |_| {},
    );
    assert_eq!(serial, Err(DagExecFailure::Chunk(11)));
    assert_eq!(
        parallel, serial,
        "parallel DAG error must match serial HEFT order"
    );
}

/// P3-5: `dag_exec_abi_dag` frees `chunk_slots` before error materialization under tight budget.
#[test]
fn p3_5_dag_abi_clears_chunk_slots_before_error_materialization() {
    unsafe extern "C" fn chunk_ok(
        ctx: *mut RtContext,
        _inputs: *const Word,
        _cancel: *const u8,
        out: *mut Word,
    ) -> Word {
        // SAFETY: Exclusive `ctx` pointer provided by `zed_rt_dag_schedule_run`.
        let ctx = unsafe { &mut *ctx };
        let big = ctx
            .heap
            .alloc_bytes(&[0xABu8; 4096])
            .expect("alloc 4KiB chunk");
        // SAFETY: Valid `out` slot provided by `zed_rt_dag_schedule_run`.
        unsafe { *out = big };
        Word::unit()
    }
    unsafe extern "C" fn chunk_fail(
        ctx: *mut RtContext,
        _inputs: *const Word,
        _cancel: *const u8,
        _out: *mut Word,
    ) -> Word {
        // SAFETY: Exclusive `ctx` pointer provided by `zed_rt_dag_schedule_run`.
        let ctx = unsafe { &mut *ctx };
        let payload = ctx
            .heap
            .alloc_bytes(&[0xEEu8; 2048])
            .expect("alloc 2KiB err");
        // SAFETY: `payload` is an owned heap Word belonging to `ctx.heap`.
        unsafe {
            let err = ctx
                .heap
                .alloc_atom_payload(builtin_atom::NOT_FOUND, payload)
                .expect("fail atom payload");
            ctx.heap.dec_rc(payload).expect("release local payload ref");
            err
        }
    }
    let mut ctx = RtContext::with_limits(1024, 6 * 1024);
    let chunk_fns: [DagChunkFn; 2] = [chunk_ok, chunk_fail];
    let ranks = [100u64, 50u64];
    let efrom = [0u32];
    let eto = [1u32];
    let in_offs = [0u32, 0, 1];
    let in_kind = [1u8];
    let in_a = [0u32];
    let in_b = [0u32];
    let res_cnts = [1u32, 1];
    let out_ch = [1u32];
    let out_ri = [0u32];
    let desc = RtDagScheduleDesc {
        chunk_fns: chunk_fns.as_ptr(),
        chunk_count: 2,
        chunk_heft_ranks: ranks.as_ptr(),
        edge_from: efrom.as_ptr(),
        edge_to: eto.as_ptr(),
        edge_count: 1,
        input_offsets: in_offs.as_ptr(),
        input_src_kind: in_kind.as_ptr(),
        input_src_a: in_a.as_ptr(),
        input_src_b: in_b.as_ptr(),
        total_inputs: 1,
        chunk_result_counts: res_cnts.as_ptr(),
        out_src_chunk: out_ch.as_ptr(),
        out_src_ridx: out_ri.as_ptr(),
        out_count: 1,
    };
    let mut dag_out = [Word::unit(); 1];
    // SAFETY: All slices inside `desc` and `dag_out` remain live for the duration of the call.
    let st = unsafe {
        zed_rt_dag_schedule_run(
            &mut ctx,
            &desc,
            std::ptr::null(),
            0,
            dag_out.as_mut_ptr(),
            1,
        )
    };
    assert_ne!(st, Word::unit(), "chunk failure should propagate cleanly");
    // SAFETY: `st` is an owned failure Word returned on `ctx.heap`.
    unsafe {
        assert_eq!(ctx.heap.dec_rc(st), Ok(()));
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

/// P3-6: `ffi_isolate` fails closed quickly when spawning a missing worker image.
#[test]
fn p3_6_ffi_isolate_timeout_respects_monotonic_deadline() {
    let cfg = IsolateConfig::new("missing_audit_worker");
    let start = Instant::now();
    let res = IsolatedWorker::spawn(cfg, None, &[], &BTreeMap::new());
    assert!(res.is_err());
    assert!(start.elapsed() < Duration::from_secs(2));
}

/// P3-7 & P3-8: Constant-time Montgomery RSA signing (incl. leading-zero exponents) & symmetric crypto vectors.
#[test]
fn p3_7_and_p3_8_ct_rsa_sign_and_wiped_crypto_vectors() {
    let n = unhex(ROOT_N_HEX);
    let mut d_padded = vec![0u8; 4];
    d_padded.extend_from_slice(&unhex(ROOT_D_HEX));
    let pk = RsaPublicKey::from_be_bytes(&n, RSA_E).expect("pk");
    let sk = RsaPrivateKey::from_be_bytes(&n, RSA_E, &d_padded).expect("sk with leading zeros");

    let msg = b"zed-rt constant-time montgomery ladder audit";
    let salt = [0x42u8; 32];
    let sig_pss = rsa_pss_sha256_sign(&sk, msg, &salt).expect("pss sign");
    assert!(rsa_pss_sha256_verify(&pk, msg, &sig_pss));
    assert!(!rsa_pss_sha256_verify(&pk, b"tampered", &sig_pss));

    let sig_pkcs1 = rsa_pkcs1_sha256_sign(&sk, msg).expect("pkcs1 sign");
    assert!(rsa_pkcs1_sha256_verify(&pk, msg, &sig_pkcs1));
    assert!(!rsa_pkcs1_sha256_verify(&pk, b"tampered", &sig_pkcs1));

    // RFC 4231 Test Case 1 for HMAC-SHA256.
    let mac = hmac_sha256(&[0x0bu8; 20], b"Hi There");
    assert_eq!(
        mac,
        [
            0xb0, 0x34, 0x4c, 0x61, 0xd8, 0xdb, 0x38, 0x53, 0x5c, 0xa8, 0xaf, 0xce, 0xaf, 0x0b,
            0xf1, 0x2b, 0x88, 0x1d, 0xc2, 0x00, 0xc9, 0x83, 0x3d, 0xa7, 0x26, 0xe9, 0x37, 0x6c,
            0x2e, 0x32, 0xcf, 0xf7,
        ]
    );
    let mut okm = [0u8; 42];
    assert!(hkdf_expand(&mac, b"info", &mut okm));
    let block = chacha20_block(&[0u8; 32], 1, &[0u8; 12]);
    assert_ne!(block, [0u8; 64]);
    let tag = poly1305_mac(&[0x11u8; 32], b"poly1305-zeroize-check");
    assert_ne!(tag, [0u8; 16]);
}
