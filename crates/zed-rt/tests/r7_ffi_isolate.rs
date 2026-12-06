//! Real OS child-process fault containment, Linux Landlock ABI 1–6 & seccomp-bpf
//! sandboxing, sealed `memfd_create` RAM launcher, bounded `O(N)` `ffi_arena` IPC,
//! and `FfiHandleRegistry` `#lost` cleanup suite (`R7-03a/proc-isolate`,
//! `design/05-06 §7.1–§7.2`, `design/05-04 §1.4(6)`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Duration;

use zed_rt::ffi_arena::{FfiArenaLimits, decode_dag_arena, encode_dag_arena};
use zed_rt::ffi_handle::{
    FailureAtom, FfiHandleRegistry, HandleConsumePolicy, HandleId, HandleKind, HandleSpec,
    HandleState,
};
use zed_rt::ffi_isolate::{
    IsolateConfig, IsolateFailure, IsolatedWorker, LauncherMode, SandboxEnforcement,
    WorkerDispatchResult, probe_kernel_landlock_abi, probe_kernel_memfd_support,
    run_child_worker_ipc_fds, trigger_child_fault_signal,
};
use zed_rt::{OwnedWord, RtHeap};

const CHILD_MODE_ENV: &str = "ZED_ISOLATE_CHILD_MODE";
const CHILD_CRASH_INIT_ENV: &str = "ZED_ISOLATE_CRASH_ON_INIT";
const OP_ECHO_ARENA: u32 = 1;
const OP_FAULT_REPLY: u32 = 2;
const OP_CRASH_SIGILL: u32 = 4;
const OP_CRASH_SIGABRT: u32 = 6;
const OP_CRASH_SIGSEGV: u32 = 11;
const OP_EXIT_42: u32 = 20;
const OP_CLEAN_EOF: u32 = 21;
const OP_HANG_TIMEOUT: u32 = 22;
const OP_OOM_ALLOC: u32 = 23;
const OP_SANDBOX_PROBES: u32 = 30;
const OP_WRITE_ALLOWED: u32 = 31;
const OP_EMPTY_OK: u32 = 32;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_isolate_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn child_args() -> Vec<String> {
    vec![
        "--exact".to_owned(),
        "zed_isolate_child_worker_entry".to_owned(),
        "--nocapture".to_owned(),
    ]
}

fn child_env_for_test(write_paths: &mut Vec<String>) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert(CHILD_MODE_ENV.to_owned(), "1".to_owned());
    // Forward `LLVM_PROFILE_FILE` only when running under coverage so clean-exit
    // child workers flush `.profraw` cleanly into the configured coverage folder.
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

fn child_dispatch(opcode: u32, _handles: &[HandleId], payload: &[u8]) -> WorkerDispatchResult {
    match opcode {
        OP_ECHO_ARENA => {
            let mut heap = RtHeap::new();
            let decoded = match decode_dag_arena(&mut heap, payload, &FfiArenaLimits::DEFAULT) {
                Ok(w) => w,
                Err(err) => return WorkerDispatchResult::Fault(format!("decode: {err}")),
            };
            let dec_ref = match decoded.as_ref(&heap) {
                Ok(r) => r,
                Err(err) => {
                    let _ = heap.release(decoded);
                    return WorkerDispatchResult::Fault(format!("ref: {err}"));
                }
            };
            let encoded = match encode_dag_arena(&heap, dec_ref, &FfiArenaLimits::DEFAULT) {
                Ok(buf) => buf,
                Err(err) => {
                    let _ = heap.release(decoded);
                    return WorkerDispatchResult::Fault(format!("encode: {err}"));
                }
            };
            let _ = heap.release(decoded);
            if heap.live_objects() != 0 {
                return WorkerDispatchResult::Fault("child heap leak".to_owned());
            }
            WorkerDispatchResult::Ok(encoded.into_bytes())
        }
        OP_FAULT_REPLY => WorkerDispatchResult::Fault("contained_codec_fault".to_owned()),
        OP_CRASH_SIGSEGV => {
            let _ = trigger_child_fault_signal(11);
            WorkerDispatchResult::Fault("sigsegv_unreachable".to_owned())
        }
        OP_CRASH_SIGABRT => {
            let _ = trigger_child_fault_signal(6);
            WorkerDispatchResult::Fault("sigabrt_unreachable".to_owned())
        }
        OP_CRASH_SIGILL => {
            let _ = trigger_child_fault_signal(4);
            WorkerDispatchResult::Fault("sigill_unreachable".to_owned())
        }
        OP_EXIT_42 => std::process::exit(42),
        OP_CLEAN_EOF => std::process::exit(0),
        OP_HANG_TIMEOUT => {
            thread::sleep(Duration::from_secs(5));
            WorkerDispatchResult::Ok(Vec::new())
        }
        OP_OOM_ALLOC => {
            let mut v = Vec::<u8>::new();
            match v.try_reserve_exact(2 * 1024 * 1024 * 1024) {
                Err(_) => WorkerDispatchResult::Ok(vec![1]),
                Ok(()) => WorkerDispatchResult::Fault("rlimit_as_did_not_block".to_owned()),
            }
        }
        OP_SANDBOX_PROBES => {
            let Ok(spec) = std::str::from_utf8(payload) else {
                return WorkerDispatchResult::Fault("bad probe payload".to_owned());
            };
            let Some((allowed_read, denied_write)) = spec.split_once('\n') else {
                return WorkerDispatchResult::Fault("missing probe separator".to_owned());
            };
            let tcp_blocked = u8::from(TcpListener::bind("127.0.0.1:0").is_err());
            let write_blocked = u8::from(fs::write(denied_write, b"escape").is_err());
            let read_ok = u8::from(fs::read(allowed_read).is_ok_and(|b| b == b"hello-landlock"));
            // P0-5 live kernel check: `clone`/`clone3` process/thread creation blocked with `EPERM`.
            let clone_blocked = u8::from(
                thread::Builder::new()
                    .spawn(|| {})
                    .is_err_and(|e| e.raw_os_error() == Some(1)),
            );
            let spawn_blocked = u8::from(std::process::Command::new("/bin/true").spawn().is_err());
            WorkerDispatchResult::Ok(vec![
                tcp_blocked,
                write_blocked,
                read_ok,
                clone_blocked,
                spawn_blocked,
            ])
        }
        OP_WRITE_ALLOWED => {
            let Ok(path) = std::str::from_utf8(payload) else {
                return WorkerDispatchResult::Fault("bad path".to_owned());
            };
            match fs::write(path, b"allowed-output") {
                Ok(()) => WorkerDispatchResult::Ok(vec![1]),
                Err(err) => WorkerDispatchResult::Fault(format!("write failed: {err}")),
            }
        }
        OP_EMPTY_OK => WorkerDispatchResult::Ok(Vec::new()),
        _ => WorkerDispatchResult::Fault(format!("unknown opcode {opcode}")),
    }
}

/// Child-process worker entrypoint when spawned by the host isolation tests.
/// Returns immediately with `Ok(())` during normal parent `cargo test` execution.
#[test]
fn zed_isolate_child_worker_entry() -> Result<(), Box<dyn Error>> {
    if std::env::var_os(CHILD_MODE_ENV).is_none() {
        return Ok(());
    }
    if std::env::var_os(CHILD_CRASH_INIT_ENV).is_some() {
        std::process::exit(77);
    }
    let _ = run_child_worker_ipc_fds(16 * 1024 * 1024, child_dispatch);
    Ok(())
}

fn build_shared_diamond_dag(heap: &mut RtHeap) -> Result<OwnedWord, Box<dyn Error>> {
    let leaf = heap.alloc_rope_str_owned("shared-isolated-dag-leaf")?;
    let pair = heap.alloc_tuple_owned(&[&leaf, &leaf])?;
    let top = heap.alloc_tuple_owned(&[&pair, &pair])?;
    heap.release(pair).map_err(|e| e.to_string())?;
    heap.release(leaf).map_err(|e| e.to_string())?;
    Ok(top)
}

#[test]
fn isolated_worker_live_arena_dag_sandbox_and_memfd_launcher() -> Result<(), Box<dyn Error>> {
    let tmp = TempDirGuard::new("sandbox")?;
    let read_dir = tmp.path().join("ro");
    let write_dir = tmp.path().join("rw");
    let denied_dir = tmp.path().join("denied");
    fs::create_dir_all(&read_dir)?;
    fs::create_dir_all(&write_dir)?;
    fs::create_dir_all(&denied_dir)?;
    let read_file = read_dir.join("input.txt");
    fs::write(&read_file, b"hello-landlock")?;
    let allowed_out = write_dir.join("out.txt");
    let denied_out = denied_dir.join("escape.txt");

    let abi = probe_kernel_landlock_abi();
    let mut cfg = IsolateConfig::new("libcodec");
    cfg.launcher = LauncherMode::SelfExeFallback;
    cfg.limits.memory_bytes = 512 * 1024 * 1024;
    cfg.restrict.read_paths = vec![
        read_dir.display().to_string(),
        read_file.display().to_string(),
    ];
    cfg.restrict.write_paths = vec![write_dir.display().to_string()];
    cfg.restrict.allow_network = false;
    cfg.restrict.allow_processes = false;
    cfg.restrict.enforcement = if abi > 0 {
        SandboxEnforcement::Strict
    } else {
        SandboxEnforcement::BestEffort
    };
    let env = child_env_for_test(&mut cfg.restrict.write_paths);

    let mut worker = IsolatedWorker::spawn(cfg, None, &child_args(), &env)?;
    assert!(worker.pid() > 0);
    assert!(worker.is_alive());
    assert!(!worker.is_reaped());
    assert!(worker.pgroup_alive());
    assert_eq!(worker.config().library, "libcodec");
    assert_ne!(worker.compiled_policy().policy_digest, [0u8; 32]);
    assert!(!format!("{worker:?}").is_empty());

    // Invalid config and NUL extra_child_args rejected before spawning child.
    let mut bad_cfg = IsolateConfig::new("libbad");
    bad_cfg.limits.cpu_secs = 0;
    assert!(matches!(
        IsolatedWorker::spawn(bad_cfg, None, &child_args(), &env),
        Err(IsolateFailure::InvalidConfig { .. })
    ));
    let nul_arg_cfg = IsolateConfig::new("libnul");
    assert!(matches!(
        IsolatedWorker::spawn(nul_arg_cfg, None, &["bad\0arg".to_owned()], &env),
        Err(IsolateFailure::InvalidConfig {
            field: "extra_child_args",
            ..
        })
    ));
    // `max_payload_bytes` too small for `Init` policy fails closed and cleans up child.
    let mut tiny_init_cfg = IsolateConfig::new("libtiny");
    tiny_init_cfg.launcher = LauncherMode::SelfExeFallback;
    tiny_init_cfg.limits.max_payload_bytes = 64;
    let tiny_env = child_env_for_test(&mut tiny_init_cfg.restrict.write_paths);
    assert!(matches!(
        IsolatedWorker::spawn(tiny_init_cfg, None, &child_args(), &tiny_env),
        Err(IsolateFailure::ResourceLimit {
            kind: "max_payload_bytes",
            ..
        })
    ));

    let rep = worker.sandbox_report();
    assert!(rep.dumpable_disabled);
    assert!(rep.rlimits_applied);
    assert!(rep.no_new_privs_applied);
    assert!(rep.seccomp_enforced);
    assert_eq!(rep.launcher_used, LauncherMode::SelfExeFallback);
    if abi > 0 {
        assert!(rep.landlock_enforced);
        assert_eq!(rep.landlock_abi_detected, abi);
    }

    // 1. Live end-to-end `O(N)` DAG-preserving `ffi_arena` round-trip over OS IPC pipes.
    let mut heap = RtHeap::new();
    let dag = build_shared_diamond_dag(&mut heap)?;
    let returned = worker.call_word(
        OP_ECHO_ARENA,
        &[HandleId::new(0, 1)],
        &mut heap,
        &dag,
        &FfiArenaLimits::DEFAULT,
        None,
    )?;
    let enc_a = encode_dag_arena(&heap, dag.as_ref(&heap)?, &FfiArenaLimits::DEFAULT)?;
    let enc_b = encode_dag_arena(&heap, returned.as_ref(&heap)?, &FfiArenaLimits::DEFAULT)?;
    assert_eq!(enc_a.content_hash(), enc_b.content_hash());
    heap.release(returned).map_err(|e| e.to_string())?;
    heap.release(dag).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);

    // 2. Live kernel sandbox probes inside child: TCP blocked (seccomp), denied write blocked (Landlock), allowed read/write OK.
    let probe_payload = format!("{}\n{}", read_file.display(), denied_out.display());
    let probe_res =
        worker.call_raw(OP_SANDBOX_PROBES, &[], probe_payload.as_bytes(), None, None)?;
    assert_eq!(probe_res[0], 1, "seccomp must block TCP bind/socket");
    if rep.landlock_enforced {
        assert_eq!(probe_res[1], 1, "Landlock must block denied write path");
        assert!(!denied_out.exists());
    }
    assert_eq!(probe_res[2], 1, "Landlock must allow granted read path");
    assert_eq!(
        probe_res[3], 1,
        "seccomp must block clone/clone3 with EPERM when allow_processes == false"
    );
    assert_eq!(
        probe_res[4], 1,
        "seccomp must block child process spawning when allow_processes == false"
    );
    let wr_res = worker.call_raw(
        OP_WRITE_ALLOWED,
        &[],
        allowed_out.display().to_string().as_bytes(),
        None,
        None,
    )?;
    assert_eq!(wr_res, vec![1]);
    assert_eq!(fs::read(&allowed_out)?, b"allowed-output");

    // 3. Live `RLIMIT_AS` enforcement blocks 2 GiB allocation cleanly inside child.
    let oom_res = worker.call_raw(OP_OOM_ALLOC, &[], &[], None, None)?;
    assert_eq!(oom_res, vec![1]);

    // 4. Direct worker handle tracking, untracking, and manual `#lost` cleanup on live worker.
    let mut manual_reg = FfiHandleRegistry::new();
    let h1 = manual_reg.register(HandleSpec {
        kind: HandleKind::IntegerFd {
            raw_fd: 9,
            min_valid: 0,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "close".to_owned(),
        },
        keeps: Vec::new(),
        not_passed_during_stop: false,
    })?;
    let h2 = manual_reg.register(HandleSpec {
        kind: HandleKind::IntegerFd {
            raw_fd: 10,
            min_valid: 0,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "close".to_owned(),
        },
        keeps: Vec::new(),
        not_passed_during_stop: false,
    })?;
    worker.track_handle(h1);
    worker.track_handle(h2);
    assert!(worker.untrack_handle(h1));
    assert!(!worker.untrack_handle(h1));
    assert_eq!(worker.tracked_handle_count(), 1);
    assert_eq!(worker.mark_tracked_handles_lost(&mut manual_reg, None)?, 1);
    assert_eq!(manual_reg.state(h2), Some(HandleState::Lost));
    let _ = manual_reg.mark_lost(h1, None);
    manual_reg.audit_scope_exit()?;

    // 5. Contained logical fault, empty OK reply, & `call_word` error paths without killing worker.
    assert!(
        worker
            .call_raw(OP_EMPTY_OK, &[], &[], None, None)?
            .is_empty()
    );
    let fault = worker.call_raw(OP_FAULT_REPLY, &[], &[], None, None);
    assert!(matches!(
        fault,
        Err(IsolateFailure::Lost { ref reason, atom: FailureAtom::Lost })
            if reason == "contained_codec_fault"
    ));
    let small_word = OwnedWord::int(9);
    let tiny_limits = FfiArenaLimits {
        max_bytes: 8,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(
        worker
            .call_word(
                OP_ECHO_ARENA,
                &[],
                &mut heap,
                &small_word,
                &tiny_limits,
                None
            )
            .is_err()
    );
    assert!(
        worker
            .call_word(
                OP_FAULT_REPLY,
                &[],
                &mut heap,
                &small_word,
                &FfiArenaLimits::DEFAULT,
                None
            )
            .is_err()
    );
    assert!(
        worker
            .call_word(
                OP_OOM_ALLOC,
                &[],
                &mut heap,
                &small_word,
                &FfiArenaLimits::DEFAULT,
                None
            )
            .is_err()
    );
    heap.release(small_word).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);
    assert!(worker.is_alive());
    let ping = worker.call_raw(OP_OOM_ALLOC, &[], &[], None, None)?;
    assert_eq!(ping, vec![1]);

    // 6. Orderly shutdown reaps child cleanly with zero zombies.
    worker.shutdown()?;
    assert!(worker.is_reaped());
    assert!(!worker.is_alive());
    assert!(!worker.pgroup_alive());
    worker.shutdown()?; // idempotent

    // 7. Live kernel Landlock ABI >= 4 `LANDLOCK_RULE_NET_PORT` rule installation + oversized send check.
    let mut net_cfg = IsolateConfig::new("libnet");
    net_cfg.launcher = LauncherMode::SelfExeFallback;
    net_cfg.limits.max_payload_bytes = 2048;
    net_cfg.restrict.allow_network = true;
    net_cfg.restrict.allowed_tcp_ports = vec![443];
    net_cfg.restrict.enforcement = if abi >= 4 {
        SandboxEnforcement::Strict
    } else {
        SandboxEnforcement::BestEffort
    };
    let net_env = child_env_for_test(&mut net_cfg.restrict.write_paths);
    let mut net_worker = IsolatedWorker::spawn(net_cfg, None, &child_args(), &net_env)?;
    if abi >= 4 {
        assert!(net_worker.sandbox_report().landlock_enforced);
    }
    assert_eq!(
        net_worker.call_raw(OP_OOM_ALLOC, &[], &[], None, None)?,
        vec![1]
    );
    // P0-4 regression: local pre-send `ResourceLimit` fails cleanly WITHOUT killing
    // the healthy worker or invalidating its tracked live handles!
    let mut alive_reg = FfiHandleRegistry::new();
    let keep_h = alive_reg.register(HandleSpec {
        kind: HandleKind::IntegerFd {
            raw_fd: 11,
            min_valid: 0,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "close".to_owned(),
        },
        keeps: Vec::new(),
        not_passed_during_stop: false,
    })?;
    net_worker.track_handle(keep_h);
    let big_payload = vec![0u8; 4096];
    assert!(matches!(
        net_worker.call_raw(
            OP_OOM_ALLOC,
            &[keep_h],
            &big_payload,
            Some(&mut alive_reg),
            None
        ),
        Err(IsolateFailure::ResourceLimit {
            kind: "max_payload_bytes",
            ..
        })
    ));
    assert!(
        net_worker.is_alive(),
        "pre-send limit error must not kill worker"
    );
    assert!(!net_worker.is_reaped());
    assert_eq!(alive_reg.state(keep_h), Some(HandleState::Live));
    assert_eq!(
        net_worker.call_raw(OP_OOM_ALLOC, &[], &[], Some(&mut alive_reg), None)?,
        vec![1]
    );
    assert_eq!(
        net_worker.mark_tracked_handles_lost(&mut alive_reg, None)?,
        1
    );
    alive_reg.audit_scope_exit()?;
    net_worker.shutdown()?;
    assert!(!net_worker.pgroup_alive());

    // 8. Real sealed RAM `memfd_create` + `F_SEAL_*` launcher execution (`design/05-06 §7.1(1)`).
    let exe_bytes = fs::read(std::env::current_exe()?)?;
    let mut memfd_cfg = IsolateConfig::new("libmemfd");
    memfd_cfg.launcher = LauncherMode::MemfdExecveat;
    let memfd_env = child_env_for_test(&mut memfd_cfg.restrict.write_paths);
    let mut memfd_worker =
        IsolatedWorker::spawn(memfd_cfg, Some(&exe_bytes), &child_args(), &memfd_env)?;
    if probe_kernel_memfd_support() {
        assert_eq!(
            memfd_worker.sandbox_report().launcher_used,
            LauncherMode::MemfdExecveat
        );
    }
    let word = heap.alloc_rope_str_owned("sealed-memfd-echo")?;
    let echoed = memfd_worker.call_word(
        OP_ECHO_ARENA,
        &[],
        &mut heap,
        &word,
        &FfiArenaLimits::DEFAULT,
        None,
    )?;
    assert_eq!(
        heap.inspect_rope_to_string(word.as_ref(&heap)?)?,
        heap.inspect_rope_to_string(echoed.as_ref(&heap)?)?
    );
    heap.release(echoed).map_err(|e| e.to_string())?;
    heap.release(word).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);
    memfd_worker.shutdown()?;
    assert!(!memfd_worker.pgroup_alive());
    Ok(())
}

fn register_worker_handle_dag(
    worker: &mut IsolatedWorker,
    reg: &mut FfiHandleRegistry,
    heap: &mut RtHeap,
) -> Result<(Vec<HandleId>, Vec<OwnedWord>), Box<dyn Error>> {
    let w_db = heap.alloc_bytes_owned(b"db-pin")?;
    let w_stmt = heap.alloc_bytes_owned(b"stmt-pin")?;
    let w_dma = heap.alloc_bytes_owned(b"dma-pin")?;
    let db = reg.register_with_pinned_word(
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: 0x4000,
                type_tag: "IsoDb".to_owned(),
                required_align: 8,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "db_close".to_owned(),
            },
            keeps: Vec::new(),
            not_passed_during_stop: false,
        },
        &w_db,
        heap,
    )?;
    let stmt = reg.register_with_pinned_word(
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: 0x4080,
                type_tag: "IsoStmt".to_owned(),
                required_align: 8,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "stmt_fin".to_owned(),
            },
            keeps: vec![db],
            not_passed_during_stop: false,
        },
        &w_stmt,
        heap,
    )?;
    let held = reg.register_with_pinned_word(
        HandleSpec {
            kind: HandleKind::HeldBuffer {
                raw_addr: 0x5000,
                byte_len: 4096,
                align: 4096,
                holder: db,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "free_dma".to_owned(),
            },
            keeps: Vec::new(),
            not_passed_during_stop: false,
        },
        &w_dma,
        heap,
    )?;
    worker.track_handle(db);
    worker.track_handle(stmt);
    worker.track_handle(held);
    Ok((vec![db, stmt, held], vec![w_db, w_stmt, w_dma]))
}

#[test]
fn real_os_fault_containment_sigsegv_sigabrt_sigill_exit_eof_timeout_and_handle_loss()
-> Result<(), Box<dyn Error>> {
    let cases = [
        ("sigsegv", OP_CRASH_SIGSEGV, 1_500u64),
        ("sigabrt", OP_CRASH_SIGABRT, 1_500),
        ("sigill", OP_CRASH_SIGILL, 1_500),
        ("exit42", OP_EXIT_42, 1_500),
        ("eof", OP_CLEAN_EOF, 1_500),
        ("timeout", OP_HANG_TIMEOUT, 120),
    ];
    for (label, opcode, timeout_ms) in cases {
        let mut cfg = IsolateConfig::new(format!("lib_{label}"));
        cfg.launcher = LauncherMode::SelfExeFallback;
        cfg.limits.call_timeout_ms = timeout_ms;
        let env = child_env_for_test(&mut cfg.restrict.write_paths);
        let mut worker = IsolatedWorker::spawn(cfg, None, &child_args(), &env)?;

        let mut heap = RtHeap::new();
        let mut reg = FfiHandleRegistry::new();
        let (ids, caller_words) = register_worker_handle_dag(&mut worker, &mut reg, &mut heap)?;
        assert_eq!(worker.tracked_handle_count(), 3);

        let err = match worker.call_raw(opcode, &ids, &[], Some(&mut reg), Some(&mut heap)) {
            Err(e) => e,
            Ok(_) => return Err(format!("expected fault for {label}").into()),
        };
        match opcode {
            OP_CRASH_SIGSEGV => {
                assert!(matches!(
                    err,
                    IsolateFailure::Signal {
                        sig: 11,
                        atom: FailureAtom::Signal
                    }
                ));
                assert_eq!(err.failure_atom(), FailureAtom::Signal);
            }
            OP_CRASH_SIGABRT => {
                assert!(matches!(
                    err,
                    IsolateFailure::Signal {
                        sig: 6,
                        atom: FailureAtom::Signal
                    }
                ));
            }
            OP_CRASH_SIGILL => {
                assert!(matches!(
                    err,
                    IsolateFailure::Signal {
                        sig: 4,
                        atom: FailureAtom::Signal
                    }
                ));
            }
            OP_EXIT_42 => {
                assert!(matches!(
                    err,
                    IsolateFailure::Exit {
                        code: 42,
                        atom: FailureAtom::Exit
                    }
                ));
                assert_eq!(err.failure_atom(), FailureAtom::Exit);
            }
            OP_CLEAN_EOF => {
                assert!(matches!(
                    err,
                    IsolateFailure::Lost {
                        atom: FailureAtom::Lost,
                        ..
                    }
                ));
                assert_eq!(err.failure_atom(), FailureAtom::Lost);
            }
            OP_HANG_TIMEOUT => {
                assert!(matches!(
                    err,
                    IsolateFailure::Timeout {
                        timeout_ms: 120,
                        atom: FailureAtom::Lost
                    }
                ));
                assert_eq!(err.failure_atom(), FailureAtom::Lost);
            }
            other => return Err(format!("unexpected test opcode {other}").into()),
        }

        // Child reaped with zero zombies; all tracked handles marked `#lost` & pinned words freed!
        assert!(worker.is_reaped(), "{label} worker must be reaped");
        assert!(!worker.is_alive());
        assert!(!worker.pgroup_alive(), "{label} pgroup must be gone");
        assert_eq!(worker.tracked_handle_count(), 0);
        for id in ids {
            assert_eq!(reg.state(id), Some(HandleState::Lost));
        }
        reg.audit_scope_exit()?;
        assert_eq!(reg.pinned_word_count(), 0);

        // Subsequent call on dead worker immediately returns `#lost` (both with and without `reg`).
        assert!(matches!(
            worker.call_raw(OP_OOM_ALLOC, &[], &[], Some(&mut reg), Some(&mut heap)),
            Err(IsolateFailure::Lost {
                atom: FailureAtom::Lost,
                ..
            })
        ));
        assert!(matches!(
            worker.call_raw(OP_OOM_ALLOC, &[], &[], None, None),
            Err(IsolateFailure::Lost {
                atom: FailureAtom::Lost,
                ..
            })
        ));

        for w in caller_words {
            heap.release(w).map_err(|e| e.to_string())?;
        }
        assert_eq!(heap.live_objects(), 0);
    }

    // Dropping a live worker without `shutdown()` kills & reaps its pgroup automatically.
    let mut drop_cfg = IsolateConfig::new("lib_drop");
    drop_cfg.launcher = LauncherMode::SelfExeFallback;
    let drop_env = child_env_for_test(&mut drop_cfg.restrict.write_paths);
    let drop_worker = IsolatedWorker::spawn(drop_cfg, None, &child_args(), &drop_env)?;
    let drop_pid = drop_worker.pid();
    assert!(drop_pid > 0);
    drop(drop_worker);

    // Child exiting before handshake is reaped cleanly and classified as `#exit(77)`.
    let mut init_crash_cfg = IsolateConfig::new("lib_init_crash");
    init_crash_cfg.launcher = LauncherMode::SelfExeFallback;
    let mut init_crash_env = child_env_for_test(&mut init_crash_cfg.restrict.write_paths);
    init_crash_env.insert(CHILD_CRASH_INIT_ENV.to_owned(), "1".to_owned());
    assert!(matches!(
        IsolatedWorker::spawn(init_crash_cfg, None, &child_args(), &init_crash_env),
        Err(IsolateFailure::Exit {
            code: 77,
            atom: FailureAtom::Exit
        })
    ));

    // Strict Landlock enforcement fails closed when a granted path does not exist on disk;
    // BestEffort reports `landlock_enforced == false` while still enforcing seccomp-bpf and rlimits.
    if probe_kernel_landlock_abi() > 0 {
        let mut bad_ll = IsolateConfig::new("lib_bad_ll");
        bad_ll.launcher = LauncherMode::SelfExeFallback;
        bad_ll.restrict.read_paths = vec!["/nonexistent_zed_landlock_path_9999".to_owned()];
        bad_ll.restrict.enforcement = SandboxEnforcement::Strict;
        let bad_env = child_env_for_test(&mut bad_ll.restrict.write_paths);
        let res = IsolatedWorker::spawn(bad_ll, None, &child_args(), &bad_env);
        assert!(matches!(res, Err(IsolateFailure::SandboxViolation { .. })));

        let mut be_ll = IsolateConfig::new("lib_be_ll");
        be_ll.launcher = LauncherMode::SelfExeFallback;
        be_ll.restrict.read_paths = vec!["/nonexistent_zed_landlock_path_9999".to_owned()];
        be_ll.restrict.allow_network = true; // handled_access_net == 0 (unrestricted ports)
        be_ll.restrict.enforcement = SandboxEnforcement::BestEffort;
        let be_env = child_env_for_test(&mut be_ll.restrict.write_paths);
        let mut be_worker = IsolatedWorker::spawn(be_ll, None, &child_args(), &be_env)?;
        assert!(!be_worker.sandbox_report().landlock_enforced);
        assert!(be_worker.sandbox_report().seccomp_enforced);
        be_worker.shutdown()?;

        let mut open_net = IsolateConfig::new("lib_open_net");
        open_net.launcher = LauncherMode::SelfExeFallback;
        open_net.restrict.allow_network = true; // handled_access_net == 0 with valid Landlock FS
        open_net.restrict.enforcement = SandboxEnforcement::Strict;
        let open_env = child_env_for_test(&mut open_net.restrict.write_paths);
        let mut open_worker = IsolatedWorker::spawn(open_net, None, &child_args(), &open_env)?;
        assert!(open_worker.sandbox_report().landlock_enforced);
        open_worker.shutdown()?;
    }
    Ok(())
}
