//! Targeted regressions for Linux process-isolation sandboxing and cascading
//! handle loss (BestEffort Landlock `ENOENT` skip, untracked dependent cascade,
//! and worker handle-loss error propagation).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::path::Path;

use zed_rt::RtHeap;
use zed_rt::ffi_handle::{
    FfiHandleError, FfiHandleRegistry, HandleConsumePolicy, HandleId, HandleKind, HandleSpec,
    HandleState,
};
use zed_rt::ffi_isolate::{
    HandleLossTracker, IsolateConfig, IsolateFailure, IsolatedWorker, LauncherMode,
    SandboxEnforcement, WorkerDispatchResult, probe_kernel_landlock_abi, run_child_worker_ipc_fds,
    trigger_child_fault_signal,
};

const CHILD_ENV: &str = "ZED_A10_ISOLATE_CHILD";
const OP_CRASH_SIGSEGV: u32 = 11;

fn child_args() -> Vec<String> {
    vec![
        "--exact".to_owned(),
        "a10_isolate_child_worker_entry".to_owned(),
        "--nocapture".to_owned(),
    ]
}

fn child_env(write_paths: &mut Vec<String>) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert(CHILD_ENV.to_owned(), "1".to_owned());
    if let Ok(prof) = std::env::var("LLVM_PROFILE_FILE") {
        if let Some(parent) = Path::new(&prof).parent().and_then(Path::to_str)
            && parent.starts_with('/')
        {
            write_paths.push(parent.to_owned());
        }
        env.insert("LLVM_PROFILE_FILE".to_owned(), prof);
    }
    env
}

fn dispatch(opcode: u32, _handles: &[HandleId], _payload: &[u8]) -> WorkerDispatchResult {
    if opcode == OP_CRASH_SIGSEGV {
        let _ = trigger_child_fault_signal(11);
    }
    WorkerDispatchResult::Ok(Vec::new())
}

#[test]
fn a10_isolate_child_worker_entry() -> Result<(), Box<dyn Error>> {
    if std::env::var_os(CHILD_ENV).is_none() {
        return Ok(());
    }
    let _ = run_child_worker_ipc_fds(4 * 1024 * 1024, dispatch);
    Ok(())
}

fn ptr_spec(addr: u64, keeps: Vec<HandleId>) -> HandleSpec {
    HandleSpec {
        kind: HandleKind::OpaquePtr {
            raw_addr: addr,
            type_tag: "IsoObj".to_owned(),
            required_align: 8,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "obj_free".to_owned(),
        },
        keeps,
        not_passed_during_stop: false,
    }
}

#[test]
fn untracked_keeps_and_held_buffer_cascade_to_lost_releasing_pinned_words()
-> Result<(), Box<dyn Error>> {
    let mut heap = RtHeap::new();
    let mut reg = FfiHandleRegistry::new();
    let w_p = heap.alloc_bytes_owned(b"parent-pin")?;
    let w_d = heap.alloc_bytes_owned(b"dep-pin")?;
    let w_b = heap.alloc_bytes_owned(b"buf-pin")?;

    let parent = reg.register_with_pinned_word(ptr_spec(0x1000, Vec::new()), &w_p, &mut heap)?;
    let dep = reg.register_with_pinned_word(ptr_spec(0x2000, vec![parent]), &w_d, &mut heap)?;
    let held = reg.register_with_pinned_word(
        HandleSpec {
            kind: HandleKind::HeldBuffer {
                raw_addr: 0x3000,
                byte_len: 1024,
                align: 16,
                holder: dep,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "unmap".to_owned(),
            },
            keeps: Vec::new(),
            not_passed_during_stop: false,
        },
        &w_b,
        &mut heap,
    )?;

    // Track ONLY `parent`; `dep` (`keeps = [parent]`) and `held` (`holder = dep`) are untracked.
    let mut tracker = HandleLossTracker::new();
    tracker.track(parent);

    // Without `heap`, atomic check catches untracked pinned dependent and keeps everything live!
    assert!(matches!(
        tracker.mark_all_lost(&mut reg, None),
        Err(IsolateFailure::Handle(
            FfiHandleError::MissingHeapForPinnedWord { .. }
        ))
    ));
    assert_eq!(reg.state(parent), Some(HandleState::Live));
    assert_eq!(reg.state(dep), Some(HandleState::Live));
    assert_eq!(reg.state(held), Some(HandleState::Live));

    // With `heap`, all 3 handles cascade to `Lost` leaf-first and release every pinned word.
    assert_eq!(tracker.mark_all_lost(&mut reg, Some(&mut heap))?, 3);
    assert_eq!(reg.state(parent), Some(HandleState::Lost));
    assert_eq!(reg.state(dep), Some(HandleState::Lost));
    assert_eq!(reg.state(held), Some(HandleState::Lost));
    assert_eq!(reg.pinned_word_count(), 0);
    reg.audit_scope_exit()?;

    for w in [w_p, w_d, w_b] {
        heap.release(w).map_err(|e| e.to_string())?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn worker_crash_surfaces_missing_heap_handle_loss_error_instead_of_discarding()
-> Result<(), Box<dyn Error>> {
    let mut cfg = IsolateConfig::new("lib_a10_loss");
    cfg.launcher = LauncherMode::SelfExeFallback;
    let env = child_env(&mut cfg.restrict.write_paths);
    let mut worker = IsolatedWorker::spawn(cfg, None, &child_args(), &env)?;

    let mut heap = RtHeap::new();
    let mut reg = FfiHandleRegistry::new();
    let pin_w = heap.alloc_bytes_owned(b"crash-pin")?;
    let h = reg.register_with_pinned_word(ptr_spec(0x4000, Vec::new()), &pin_w, &mut heap)?;
    worker.track_handle(h);

    // Crash worker with `heap = None`: must surface `MissingHeapForPinnedWord` (not swallow it!).
    assert!(matches!(
        worker.call_raw(OP_CRASH_SIGSEGV, &[h], &[], Some(&mut reg), None),
        Err(IsolateFailure::Handle(FfiHandleError::MissingHeapForPinnedWord { id })) if id == h
    ));
    assert!(reg.is_live(h));

    // Subsequent call on the dead worker with `heap = None` also propagates `MissingHeapForPinnedWord`.
    assert!(matches!(
        worker.call_raw(OP_CRASH_SIGSEGV, &[], &[], Some(&mut reg), None),
        Err(IsolateFailure::Handle(FfiHandleError::MissingHeapForPinnedWord { id })) if id == h
    ));

    // Providing `Some(&mut heap)` on the dead worker drains the tracked handle to `Lost`.
    assert!(matches!(
        worker.call_raw(OP_CRASH_SIGSEGV, &[], &[], Some(&mut reg), Some(&mut heap)),
        Err(IsolateFailure::Lost { .. })
    ));
    assert_eq!(reg.state(h), Some(HandleState::Lost));
    assert_eq!(reg.pinned_word_count(), 0);
    reg.audit_scope_exit()?;
    heap.release(pin_w).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn best_effort_landlock_skips_missing_path_and_still_enforces_ruleset() -> Result<(), Box<dyn Error>>
{
    if probe_kernel_landlock_abi() == 0 {
        return Ok(());
    }
    let mut cfg = IsolateConfig::new("lib_a10_be");
    cfg.launcher = LauncherMode::SelfExeFallback;
    cfg.restrict.read_paths = vec!["/nonexistent_zed_a10_best_effort_9999".to_owned()];
    cfg.restrict.enforcement = SandboxEnforcement::BestEffort;
    let env = child_env(&mut cfg.restrict.write_paths);
    let mut worker = IsolatedWorker::spawn(cfg, None, &child_args(), &env)?;
    assert!(worker.sandbox_report().landlock_enforced);
    assert!(worker.sandbox_report().seccomp_enforced);
    worker.shutdown()?;
    Ok(())
}
