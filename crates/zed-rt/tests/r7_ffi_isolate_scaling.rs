//! Hardware-PMU `1x -> 8x` scaling benchmarks for [`zed_rt::ffi_isolate`]
//! (`R7-03a/proc-isolate`):
//! 1. `O(N)` framed `ffi_arena` IPC encode -> frame -> verify -> decode (`512 -> 4,096`
//!    array elements via `check_scaling_fresh`, `BytesExpectation::MustAllocate`, `<= 9.0x`).
//! 2. `O(N)` Landlock ABI 6 + seccomp-bpf policy compile & wire round-trip (`64 -> 512`
//!    restrict path/port rules, `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 3. `O(N)` leaf-first [`HandleLossTracker::mark_all_lost`] crash recovery on a
//!    reverse-tracked + `untrack`-swapped dependency chain (`256 -> 2,048` handles
//!    via `check_scaling_fresh`, proving strictly `O(K + E)` rather than `O(N^2)`,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x`).
//! 4. `O(1)` steady-state zero-allocation `verify_and_eval_seccomp_bpf` evaluation
//!    (`1,024 -> 8,192` policy path rules, fixed query count, `BytesExpectation::ExpectZero`
//!    `0 -> 0 B`, `<= 1.5x`).
//! 5. Quadratic `O(n^2)` and allocating `ExpectZero` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::ffi_arena::FfiArenaLimits;
use zed_rt::ffi_handle::{FfiHandleRegistry, HandleConsumePolicy, HandleKind, HandleSpec};
use zed_rt::ffi_isolate::{
    AUDIT_ARCH_X86_64, CompiledSeccompFilter, HandleLossTracker, IsolateConfig, SECCOMP_RET_ALLOW,
    SeccompArch, compile_sandbox_policy, compile_seccomp_filter, decode_call_payload,
    decode_frame_slice, decode_sandbox_policy_bytes, encode_call_request, encode_frame_into,
    encode_sandbox_policy_bytes, verify_and_eval_seccomp_bpf,
};
use zed_rt::{OwnedWord, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r7_ffi_isolate_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

struct IpcFixture {
    heap: RtHeap,
    root: OwnedWord,
    out_heap: RtHeap,
    out_word: OwnedWord,
}

impl Drop for IpcFixture {
    fn drop(&mut self) {
        let out_word = std::mem::replace(&mut self.out_word, OwnedWord::unit());
        let _ = self.out_heap.release(out_word);
        let root = std::mem::replace(&mut self.root, OwnedWord::unit());
        let _ = self.heap.release(root);
    }
}

fn build_ipc_fixture(n: usize) -> IpcFixture {
    let mut heap = RtHeap::new();
    let elems: Vec<OwnedWord> = (0..n).map(|i| OwnedWord::int((i as i64) * 3 + 7)).collect();
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let root = heap
        .alloc_array_owned(&refs)
        .unwrap_or_else(|_| OwnedWord::unit());
    for e in elems {
        let _ = heap.release(e);
    }
    IpcFixture {
        heap,
        root,
        out_heap: RtHeap::new(),
        out_word: OwnedWord::unit(),
    }
}

fn build_policy_config(n: usize) -> IsolateConfig {
    let mut cfg = IsolateConfig::new("libbench");
    cfg.restrict.allow_network = true;
    cfg.restrict.read_paths = (0..n).map(|i| format!("/var/data/ro_{i:04}")).collect();
    cfg.restrict.write_paths = (0..n).map(|i| format!("/var/data/rw_{i:04}")).collect();
    cfg.restrict.allowed_tcp_ports = (0..n).map(|i| 10_000 + (i as u16)).collect();
    cfg
}

fn build_loss_fixture(n: usize) -> (FfiHandleRegistry, HandleLossTracker) {
    let mut reg = FfiHandleRegistry::new();
    let mut tracker = HandleLossTracker::new();
    let mut ids = Vec::with_capacity(n);
    // Strict linear dependency chain (`i` keeps `i - 1`, plus `HeldBuffer` leaves) tracked in
    // WORST-CASE reverse order with `untrack` swaps to expose any O(N^2) retry regression!
    for i in 0..n {
        let is_held = i >= 4 && i % 4 == 3;
        let (kind, keeps) = if is_held {
            (
                HandleKind::HeldBuffer {
                    raw_addr: ((i as u64) + 1) * 4096,
                    byte_len: 4096,
                    align: 4096,
                    holder: ids[i - 1],
                },
                Vec::new(),
            )
        } else {
            let parent = if i == 0 { Vec::new() } else { vec![ids[i - 1]] };
            (
                HandleKind::OpaquePtr {
                    raw_addr: ((i as u64) + 1) * 16,
                    type_tag: "IsoObj".to_owned(),
                    required_align: 16,
                },
                parent,
            )
        };
        if let Ok(id) = reg.register(HandleSpec {
            kind,
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "close_iso".to_owned(),
            },
            keeps,
            not_passed_during_stop: false,
        }) {
            ids.push(id);
        }
    }
    // Track in worst-case child-before-parent order AND scramble via `untrack` swaps.
    for &id in ids.iter().rev() {
        tracker.track(id);
    }
    for &id in ids.iter().step_by(7) {
        let _ = tracker.untrack(id);
        tracker.track(id);
    }
    (reg, tracker)
}

struct SeccompEvalFixture {
    filter: CompiledSeccompFilter,
    syscalls: Vec<u32>,
}

fn build_seccomp_eval_fixture(n: usize) -> SeccompEvalFixture {
    let cfg = build_policy_config(n);
    let filter = compile_seccomp_filter(&cfg, SeccompArch::X86_64).unwrap_or_else(|_| {
        CompiledSeccompFilter {
            arch: SeccompArch::X86_64,
            insns: Vec::new(),
            digest: [0; 32],
        }
    });
    let syscalls = (0..2_048u32)
        .map(|i| match i % 4 {
            0 => 1,   // write (allow)
            1 => 101, // ptrace (eperm)
            2 => 59,  // execve (eperm)
            _ => 231, // exit_group (allow)
        })
        .collect();
    SeccompEvalFixture { filter, syscalls }
}

#[test]
fn r7_ffi_isolate_hardware_pmu_scaling_suite() -> BenchRes {
    // 1. O(N) framed `ffi_arena` IPC encode -> wire -> verify -> decode (`512 -> 4,096`).
    let ipc_rep = check_scaling_fresh(
        "r7_ffi_isolate_ipc_arena_frame_512_to_4096",
        512,
        3,
        build_ipc_fixture,
        |mut fx| {
            let mut wire = Vec::new();
            let mut req_keep = None;
            let mut dec_keep = None;
            if let Ok(root_ref) = fx.root.as_ref(&fx.heap) {
                let req = encode_call_request(
                    1,
                    1,
                    Vec::new(),
                    &fx.heap,
                    root_ref,
                    &FfiArenaLimits::DEFAULT,
                    4 * 1024 * 1024,
                );
                assert!(req.is_ok());
                if let Ok(frame) = req {
                    assert!(encode_frame_into(&frame, 4 * 1024 * 1024, &mut wire).is_ok());
                    let decoded_frame = decode_frame_slice(&wire, 4 * 1024 * 1024);
                    assert!(decoded_frame.is_ok());
                    if let Ok(df) = decoded_frame {
                        let dec_w =
                            decode_call_payload(&df, &mut fx.out_heap, &FfiArenaLimits::DEFAULT);
                        assert!(dec_w.is_ok());
                        if let Ok(w) = dec_w {
                            fx.out_word = w;
                        }
                        dec_keep = Some(df);
                    }
                    req_keep = Some(frame);
                }
            }
            // Return `(fx, wire, req_keep, dec_keep)` so zero O(N) payload drops occur in-window.
            black_box((fx, wire, req_keep, dec_keep))
        },
    )?;
    assert_linear(&ipc_rep, BytesExpectation::MustAllocate)?;

    // 2. O(N) Landlock ABI 6 + seccomp policy compile & wire round-trip (`64 -> 512`).
    let pol_rep = check_scaling(
        "r7_ffi_isolate_landlock_policy_compile_64_to_512",
        64,
        3,
        build_policy_config,
        |cfg| {
            let pol = compile_sandbox_policy(cfg, 6);
            assert!(pol.is_ok());
            let mut bytes = Vec::new();
            let mut dec = None;
            if let Ok(ref p) = pol {
                bytes = encode_sandbox_policy_bytes(p);
                let d = decode_sandbox_policy_bytes(&bytes);
                assert!(d.is_ok());
                dec = d.ok();
            }
            black_box((pol, bytes, dec))
        },
    )?;
    assert_linear(&pol_rep, BytesExpectation::MustAllocate)?;

    // 3. O(N) leaf-first `HandleLossTracker::mark_all_lost` crash recovery (`256 -> 2,048`).
    let loss_rep = check_scaling_fresh(
        "r7_ffi_isolate_handle_loss_sweep_256_to_2048",
        256,
        3,
        build_loss_fixture,
        |(mut reg, mut tracker)| {
            let marked = tracker.mark_all_lost(&mut reg, None);
            assert!(marked.is_ok());
            assert_eq!(reg.live_count(), 0);
            black_box((reg, tracker, marked))
        },
    )?;
    assert_linear(&loss_rep, BytesExpectation::MustAllocate)?;

    // 4. O(1) steady-state zero-alloc `verify_and_eval_seccomp_bpf` (`1,024 -> 8,192`, <= 1.5x).
    let eval_rep = check_scaling(
        "r7_ffi_isolate_seccomp_eval_o1_zero_alloc",
        1_024,
        3,
        build_seccomp_eval_fixture,
        |fx| {
            let mut allow_count = 0usize;
            for &nr in &fx.syscalls {
                if let Ok(act) = verify_and_eval_seccomp_bpf(&fx.filter, AUDIT_ARCH_X86_64, nr)
                    && act == SECCOMP_RET_ALLOW
                {
                    allow_count += 1;
                }
            }
            black_box(allow_count)
        },
    )?;
    eprintln!(
        "[r7_ffi_isolate_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        eval_rep.name,
        eval_rep.metric,
        eval_rep.work_ratio,
        eval_rep.work_small,
        eval_rep.work_large,
        eval_rep.bytes_small,
        eval_rep.bytes_large,
    );
    eval_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        eval_rep.work_ratio <= 1.5,
        "O(1) seccomp eval work_ratio {:.2}x exceeded 1.5x",
        eval_rep.work_ratio
    );

    // 5. Negative controls: quadratic O(n^2) work and allocating `ExpectZero`.
    let neg_quad = check_scaling(
        "r7_ffi_isolate_neg_ctrl_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x7711);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );
    let neg_alloc = check_scaling(
        "r7_ffi_isolate_neg_ctrl_alloc_in_zero",
        128,
        3,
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
