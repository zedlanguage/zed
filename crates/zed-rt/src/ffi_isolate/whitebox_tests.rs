//! Focused whitebox unit tests for private (`pub(super)`) helpers across
//! `sys_linux`, `sys_sandbox`, `seccomp`, `server`, `worker`, and `worker_launch`
//! (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::io::{self, Cursor};
use std::os::fd::AsRawFd;
use std::thread;

use crate::ffi_handle::{FailureAtom, HandleId};

use super::config::{IsolateConfig, LauncherMode, SandboxEnforcement, SandboxReport};
use super::error::IsolateFailure;
use super::ipc::{IsolateFrame, IsolateFrameKind, write_frame};
use super::sandbox::{
    BpfInsn, CompiledLandlockPlan, LANDLOCK_ACCESS_FS_IOCTL_DEV, LANDLOCK_ACCESS_FS_REFER,
    LANDLOCK_ACCESS_FS_TRUNCATE, LandlockPathRule,
};
use super::seccomp::push_deny_jumps;
use super::server::{WorkerDispatchResult, run_child_worker_over};
use super::sys_fd_hygiene::run_pre_exec_fd_setup;
use super::sys_linux::{
    NonblockStep, WaitTermination, apply_nonblock_step, check_rc_bool, check_rc_unit,
    create_cloexec_pipe, create_sealed_memfd, create_worker_ipc_pipes, dup_fd_above_ipc,
    dup2_pair_into, kill_pgroup, pgroup_alive, populate_and_seal_memfd, read_exact_timeout,
    remaining_poll_ms, seal_memfd, set_fd_nonblocking, trigger_fault_signal, wait_pid_status,
    write_all_raw, write_all_timeout,
};
use super::sys_sandbox::{
    apply_landlock_ruleset, apply_one_rlimit, apply_seccomp_filter, build_landlock_ruleset_attr,
    check_sandbox_step, clamp_landlock_abi, compute_path_access_mask, finalize_sandbox_report,
    landlock_attr_size, probe_landlock_abi, require_if_strict, verify_landlock_net_abi,
    verify_sandbox_preconditions,
};
use super::worker::require_open_pipe;
use super::worker_launch::{
    build_launcher_command, call_deadline_ns, classify_call_reply, classify_termination,
    map_timeout_or_lost, parse_handshake_reply, try_io, try_timeout, validate_child_args,
    validate_child_env,
};

fn echo_dispatch(_op: u32, _handles: &[HandleId], payload: &[u8]) -> WorkerDispatchResult {
    WorkerDispatchResult::Ok(payload.to_vec())
}

fn make_ll_plan(
    abi: u32,
    fs: u64,
    net: u64,
    scoped: u64,
    paths: Vec<LandlockPathRule>,
) -> CompiledLandlockPlan {
    CompiledLandlockPlan {
        abi,
        handled_access_fs: fs,
        handled_access_net: net,
        scoped,
        path_rules: paths,
        net_port_rules: Vec::new(),
        digest: [0; 32],
    }
}

fn make_report(abi: u32, ll: bool, sc: bool) -> SandboxReport {
    SandboxReport {
        dumpable_disabled: true,
        rlimits_applied: true,
        no_new_privs_applied: true,
        landlock_abi_detected: abi,
        landlock_enforced: ll,
        seccomp_enforced: sc,
        launcher_used: LauncherMode::SelfExeFallback,
    }
}

#[test]
fn sys_linux_pipes_timeouts_nonblock_and_signal_probe() {
    let _fd_lock = super::sys_fd_hygiene::TEST_FD_LOCK.lock();
    assert!(check_rc_unit(0).is_ok() && check_rc_unit(-1).is_err());
    assert!(check_rc_bool(0).ok() == Some(true) && check_rc_bool(-1).is_err());
    assert!(create_worker_ipc_pipes().is_ok());
    // SIGWINCH (28) has POSIX SIG_DFL = Ignore; exercises `sig > 0` safely in-process.
    assert!(trigger_fault_signal(0).is_ok() && trigger_fault_signal(28).is_ok());
    assert!(trigger_fault_signal(-1).is_err());
    assert!(write_all_raw(-1, b"x").is_err() && populate_and_seal_memfd(-1, b"x").is_err());
    assert!(dup2_pair_into(-1, -1, -1, -1).is_err());
    assert!(run_pre_exec_fd_setup(-1, [-1, -1], [3, 4], 5).is_err());
    assert!(run_pre_exec_fd_setup(0, [-1, -1], [3, 4], 5).is_err());
    if let Ok((a_r, a_w)) = create_cloexec_pipe()
        && let Ok((b_r, b_w)) = create_cloexec_pipe()
    {
        assert!(
            run_pre_exec_fd_setup(
                0,
                [a_r.as_raw_fd(), a_w.as_raw_fd()],
                [b_r.as_raw_fd(), b_w.as_raw_fd()],
                1_000_000
            )
            .is_ok()
        );
        assert!(populate_and_seal_memfd(a_r.as_raw_fd(), b"").is_err());
    }
    for bad_fd in -35..0 {
        assert!(set_fd_nonblocking(bad_fd).is_err() && dup_fd_above_ipc(bad_fd).is_err());
    }
    for ms in 1..=95u64 {
        assert!(remaining_poll_ms(call_deadline_ns(ms)).is_some());
    }
    assert_eq!(remaining_poll_ms(0), None);
    assert_eq!(remaining_poll_ms(1), None);
    assert!(remaining_poll_ms(u64::MAX).is_some() && !pgroup_alive(0));
    for pid in -16..=0 {
        kill_pgroup(pid);
    }
    assert!(wait_pid_status(-999_999, false).is_err() && create_sealed_memfd(b"abc").is_ok());
    assert_eq!(WaitTermination::Exited(0), WaitTermination::Exited(0));
    assert_ne!(WaitTermination::Exited(0), WaitTermination::Signaled(9));
    assert!(!format!("{:?}", WaitTermination::Signaled(9)).is_empty());

    let mut pos = 0usize;
    for chunk in 1..=64usize {
        let before = pos;
        assert_eq!(
            apply_nonblock_step(Ok(chunk), &mut pos, true).ok(),
            Some(NonblockStep::Continue)
        );
        assert_eq!(pos, before + chunk);
        assert_eq!(
            apply_nonblock_step(
                Err(io::Error::new(io::ErrorKind::WouldBlock, "eagain")),
                &mut pos,
                false
            )
            .ok(),
            Some(NonblockStep::Continue)
        );
    }
    assert_eq!(
        apply_nonblock_step(Ok(0), &mut pos, false).ok(),
        Some(NonblockStep::Eof)
    );
    assert!(
        apply_nonblock_step(Ok(0), &mut pos, true)
            .is_err_and(|e| e.kind() == io::ErrorKind::BrokenPipe)
    );
    assert!(apply_nonblock_step(Err(io::Error::other("io")), &mut pos, false).is_err());

    let mut small = [0u8; 4];
    // Closed positive fd returns `POLLNVAL` immediately (`EBADF` on read, `BrokenPipe` on write).
    assert!(read_exact_timeout(999_999, &mut small, call_deadline_ns(200)).is_err());
    assert!(
        write_all_timeout(999_999, b"x", call_deadline_ns(200))
            .is_err_and(|e| e.kind() == io::ErrorKind::BrokenPipe)
    );

    if let Ok((r, w)) = create_cloexec_pipe() {
        assert!(require_open_pipe(Some(&r), "closed").is_ok());
        assert!(seal_memfd(r.as_raw_fd()).is_err());
        assert!(set_fd_nonblocking(r.as_raw_fd()).is_ok());
        assert!(set_fd_nonblocking(w.as_raw_fd()).is_ok());
        assert!(
            read_exact_timeout(r.as_raw_fd(), &mut small, 0)
                .is_err_and(|e| e.kind() == io::ErrorKind::TimedOut)
        );
        assert!(
            write_all_timeout(w.as_raw_fd(), b"x", 0)
                .is_err_and(|e| e.kind() == io::ErrorKind::TimedOut)
        );

        let payload: Vec<u8> = (0..262_144usize).map(|i| (i & 0xff) as u8).collect();
        let expected = payload.clone();
        let dl = call_deadline_ns(2_000);
        let reader_thread = thread::spawn(move || {
            let mut dst = vec![0u8; expected.len()];
            assert!(read_exact_timeout(r.as_raw_fd(), &mut dst, dl).is_ok_and(|done| done));
            assert_eq!(dst, expected);
            drop(r);
        });
        assert!(write_all_timeout(w.as_raw_fd(), &payload, dl).is_ok());
        assert!(reader_thread.join().is_ok());
        assert!(
            write_all_timeout(w.as_raw_fd(), b"after-close", call_deadline_ns(500))
                .is_err_and(|e| e.kind() == io::ErrorKind::BrokenPipe)
        );
    }
    if let Ok((r, w)) = create_cloexec_pipe() {
        assert!(set_fd_nonblocking(r.as_raw_fd()).is_ok());
        drop(w);
        assert_eq!(
            read_exact_timeout(r.as_raw_fd(), &mut small, call_deadline_ns(500)).ok(),
            Some(false)
        );
    }
}

#[test]
fn sys_sandbox_helpers_landlock_edges_and_seccomp_size_limit() {
    for raw in -10..=20 {
        let clamped = clamp_landlock_abi(raw);
        assert!(clamped <= 6 && (clamped == 0) == (raw <= 0));
    }
    for abi in 0..=10 {
        let expected = if abi >= 6 {
            24
        } else if abi >= 4 {
            16
        } else {
            8
        };
        assert_eq!(landlock_attr_size(abi), expected);
    }
    assert!(apply_one_rlimit(-1, 1024).is_err());

    for abi in 0..=6 {
        let built = build_landlock_ruleset_attr(&make_ll_plan(abi, 0x3, 0x3, 0x3, Vec::new()), abi);
        assert_eq!(built.is_some(), abi > 0);
        if let Some((eff, attr, sz)) = built {
            assert_eq!(eff, abi);
            assert_eq!(attr.handled_access_net != 0, abi >= 4);
            assert_eq!(attr.scoped != 0, abi >= 6);
            assert_eq!(sz, landlock_attr_size(abi));
        }
        assert!(build_landlock_ruleset_attr(&make_ll_plan(abi, 0, 0, 0, Vec::new()), 6).is_none());
    }
    // P0-2 regression: ABI-6 plan downgraded to ABI 1/3 clamps `handled_access_fs` to kernel ABI.
    let abi6_full = make_ll_plan(6, (1u64 << 16) - 1, 0x3, 0x3, Vec::new());
    if let Some((eff1, a1, sz1)) = build_landlock_ruleset_attr(&abi6_full, 1) {
        assert_eq!((eff1, sz1, a1.handled_access_net, a1.scoped), (1, 8, 0, 0));
        assert_eq!(
            a1.handled_access_fs
                & (LANDLOCK_ACCESS_FS_REFER
                    | LANDLOCK_ACCESS_FS_TRUNCATE
                    | LANDLOCK_ACCESS_FS_IOCTL_DEV),
            0
        );
    }
    if let Some((eff3, a3, _)) = build_landlock_ruleset_attr(&abi6_full, 3) {
        assert_eq!(eff3, 3);
        assert_ne!(a3.handled_access_fs & LANDLOCK_ACCESS_FS_TRUNCATE, 0);
        assert_eq!(a3.handled_access_fs & LANDLOCK_ACCESS_FS_IOCTL_DEV, 0);
    }
    assert_eq!(compute_path_access_mask(true, 0xFF, 0x0F), 0x0F);
    assert_eq!(compute_path_access_mask(false, 0xFF, 0x0F), 0x07);
    assert_eq!(compute_path_access_mask(false, 0, 0x0F), 0);

    // P0-1 regression: Strict mode fails closed on unenforced Landlock OR seccomp even at ABI 0.
    for strict in [false, true] {
        for ll_ok in [false, true] {
            for sc_ok in [false, true] {
                let rep = make_report(if ll_ok { 6 } else { 0 }, ll_ok, sc_ok);
                assert_eq!(
                    finalize_sandbox_report(strict, rep).is_ok(),
                    !strict || (ll_ok && sc_ok)
                );
            }
        }
        for dz in [false, true] {
            for (d, r, n) in [
                (true, true, true),
                (false, true, true),
                (true, false, true),
                (true, true, false),
            ] {
                assert_eq!(
                    verify_sandbox_preconditions(strict, dz, d, r, n).is_ok(),
                    !strict || ((!dz || d) && r && n)
                );
            }
        }
    }

    assert!(require_if_strict(false, false, "m", "d").is_ok());
    assert!(verify_landlock_net_abi(true, true, 3).is_err());
    assert!(verify_landlock_net_abi(true, true, 4).is_ok());
    assert!(verify_landlock_net_abi(false, true, 3).is_ok());
    assert!(require_if_strict(true, true, "m", "d").is_ok());
    assert!(matches!(
        require_if_strict(true, false, "m", "d"),
        Err(IsolateFailure::SandboxViolation { mechanism: "m", .. })
    ));
    assert_eq!(check_sandbox_step(true, "m", Ok(true)).ok(), Some(true));
    assert_eq!(
        check_sandbox_step(false, "m", Err(io::Error::other("be"))).ok(),
        Some(false)
    );
    assert!(matches!(
        check_sandbox_step(true, "m", Err(io::Error::other("strict"))),
        Err(IsolateFailure::SandboxViolation { mechanism: "m", .. })
    ));

    assert_eq!(
        apply_landlock_ruleset(&make_ll_plan(0, 0, 0, 0, Vec::new()), 6, true).ok(),
        Some(false)
    );
    if probe_landlock_abi() > 0 {
        let clamped_empty = make_ll_plan(1, 1u64 << 63, 0, 0, Vec::new());
        assert_eq!(
            apply_landlock_ruleset(&clamped_empty, 1, true).ok(),
            Some(false)
        );
        let nul_plan = make_ll_plan(
            1,
            1,
            0,
            0,
            vec![
                LandlockPathRule {
                    path: "/etc/hosts".to_owned(),
                    access_fs: 0,
                },
                LandlockPathRule {
                    path: "/bad\0path".to_owned(),
                    access_fs: 1,
                },
            ],
        );
        assert!(apply_landlock_ruleset(&nul_plan, 1, true).is_err());
        let enoent_then_nul = make_ll_plan(
            1,
            1,
            0,
            0,
            vec![
                LandlockPathRule {
                    path: "/nonexistent_zed_whitebox_landlock_9999".to_owned(),
                    access_fs: 1,
                },
                LandlockPathRule {
                    path: "/bad\0path".to_owned(),
                    access_fs: 1,
                },
            ],
        );
        // BestEffort skips ENOENT rule then hits the NUL path error without mutating the parent.
        assert!(apply_landlock_ruleset(&enoent_then_nul, 1, false).is_err());
        // Strict fails immediately on the missing path.
        assert!(apply_landlock_ruleset(&enoent_then_nul, 1, true).is_err());
    }
    let insn = |code| BpfInsn {
        code,
        jt: 0,
        jf: 0,
        k: 0,
    };
    assert!(apply_seccomp_filter(&[insn(0xFFFF)]).is_err());
    assert!(apply_seccomp_filter(&vec![insn(0); usize::from(u16::MAX) + 1]).is_err());
}

#[test]
fn worker_and_server_internal_classifiers() {
    assert_eq!(
        echo_dispatch(0, &[], b"ok"),
        WorkerDispatchResult::Ok(b"ok".to_vec())
    );
    assert!(matches!(
        require_open_pipe(None, "closed"),
        Err(IsolateFailure::Lost { .. })
    ));
    assert_eq!(try_io("op", Ok(7usize)).ok(), Some(7));
    assert!(matches!(
        try_io::<usize>("op", Err(io::Error::other("io"))),
        Err(IsolateFailure::Io { op: "op", .. })
    ));
    assert_eq!(try_timeout(Ok(3usize), 50).ok(), Some(3));
    assert!(matches!(
        try_timeout::<usize>(Err(io::Error::new(io::ErrorKind::TimedOut, "t")), 50),
        Err(IsolateFailure::Timeout { timeout_ms: 50, .. })
    ));
    assert!(matches!(
        map_timeout_or_lost(io::Error::new(io::ErrorKind::BrokenPipe, "eof"), 50),
        IsolateFailure::Lost { .. }
    ));

    // P0-5: `push_deny_jumps` fails closed when offset overflows `u8`.
    let mut jump_buf = Vec::new();
    assert!(push_deny_jumps(&mut jump_buf, &[1], 300).is_err());

    // P0-1 regressions: handshake seq, launcher match, and host-side Strict report verification.
    let mk_f = |k, seq, op, p: Vec<u8>| IsolateFrame::new(k, seq, op, Vec::new(), p);
    let mode = LauncherMode::SelfExeFallback;
    let strict = SandboxEnforcement::Strict;
    let hs = mk_f(
        IsolateFrameKind::Handshake,
        0,
        0,
        make_report(6, true, true).to_wire_bytes().to_vec(),
    );
    assert!(parse_handshake_reply(&hs, mode, strict).is_ok());
    let mut bad_seq = hs.clone();
    bad_seq.seq = 5;
    assert!(matches!(
        parse_handshake_reply(&bad_seq, mode, strict),
        Err(IsolateFailure::ProtocolError { .. })
    ));
    assert!(matches!(
        parse_handshake_reply(&hs, LauncherMode::MemfdExecveat, strict),
        Err(IsolateFailure::ProtocolError { .. })
    ));
    let weak_hs = mk_f(
        IsolateFrameKind::Handshake,
        0,
        0,
        make_report(0, false, true).to_wire_bytes().to_vec(),
    );
    assert!(parse_handshake_reply(&weak_hs, mode, SandboxEnforcement::BestEffort).is_ok());
    assert!(matches!(
        parse_handshake_reply(&weak_hs, mode, strict),
        Err(IsolateFailure::SandboxViolation {
            mechanism: "handshake",
            ..
        })
    ));
    let fault_hs = mk_f(
        IsolateFrameKind::ResponseFault,
        0,
        0,
        b"bad-sandbox".to_vec(),
    );
    assert!(matches!(
        parse_handshake_reply(&fault_hs, mode, strict),
        Err(IsolateFailure::SandboxViolation { .. })
    ));
    let wrong_hs = mk_f(IsolateFrameKind::Shutdown, 0, 0, Vec::new());
    assert!(matches!(
        parse_handshake_reply(&wrong_hs, mode, strict),
        Err(IsolateFailure::ProtocolError { .. })
    ));

    assert_eq!(
        classify_call_reply(3, mk_f(IsolateFrameKind::ResponseOk, 3, 1, vec![7])).ok(),
        Some(vec![7])
    );
    assert!(matches!(
        classify_call_reply(3, mk_f(IsolateFrameKind::ResponseOk, 4, 1, Vec::new())),
        Err((IsolateFailure::ProtocolError { .. }, true))
    ));
    assert!(matches!(
        classify_call_reply(
            3,
            mk_f(IsolateFrameKind::ResponseFault, 3, 1, b"logical".to_vec())
        ),
        Err((IsolateFailure::Lost { .. }, false))
    ));
    assert!(matches!(
        classify_call_reply(3, mk_f(IsolateFrameKind::Init, 3, 1, Vec::new())),
        Err((IsolateFailure::ProtocolError { .. }, true))
    ));

    let proto = IsolateFailure::ProtocolError {
        detail: "corrupt".to_owned(),
    };
    let limit = IsolateFailure::ResourceLimit {
        kind: "max_payload_bytes",
        detail: "big".to_owned(),
        atom: FailureAtom::Lost,
    };
    assert!(matches!(
        classify_termination(WaitTermination::Signaled(11), proto.clone()),
        IsolateFailure::Signal { sig: 11, .. }
    ));
    assert!(matches!(
        classify_termination(WaitTermination::Exited(9), proto.clone()),
        IsolateFailure::Exit { code: 9, .. }
    ));
    assert!(matches!(
        classify_termination(WaitTermination::Exited(0), proto),
        IsolateFailure::ProtocolError { .. }
    ));
    assert!(matches!(
        classify_termination(WaitTermination::Exited(0), limit),
        IsolateFailure::ResourceLimit { .. }
    ));
    assert!(matches!(
        classify_termination(
            WaitTermination::Exited(0),
            IsolateFailure::Lost {
                reason: "eof".to_owned(),
                atom: FailureAtom::Lost,
            }
        ),
        IsolateFailure::Lost { .. }
    ));

    let mut cfg = IsolateConfig::new("libw");
    cfg.launcher = LauncherMode::MemfdExecveat;
    let mut env = BTreeMap::new();
    env.insert("K".to_owned(), "V".to_owned());
    assert!(validate_child_args(&["--ok".to_owned()]).is_ok());
    assert!(validate_child_args(&["bad\0arg".to_owned()]).is_err());
    assert!(validate_child_env(&env).is_ok());
    assert!(build_launcher_command(&cfg, None, &[], &env).is_ok());
    assert!(build_launcher_command(&cfg, Some(b""), &["--flag".to_owned()], &env).is_ok());
    assert!(build_launcher_command(&cfg, Some(b"ELF"), &[], &env).is_ok());
    env.insert(String::new(), "bad".to_owned());
    assert!(validate_child_env(&env).is_err());

    let mut out = Vec::new();
    let mut handler = echo_dispatch;
    assert!(matches!(
        run_child_worker_over(&mut Cursor::new(&[][..]), &mut out, 1024, &mut handler),
        Err(IsolateFailure::Lost { .. })
    ));
    let mut non_init = Vec::new();
    let shut = IsolateFrame::new(IsolateFrameKind::Shutdown, 0, 0, Vec::new(), Vec::new());
    assert!(write_frame(&mut non_init, &shut, 1024).is_ok());
    assert!(matches!(
        run_child_worker_over(&mut Cursor::new(&non_init), &mut out, 1024, &mut handler),
        Err(IsolateFailure::ProtocolError { .. })
    ));
    let mut bad_init = Vec::new();
    let init_bad = IsolateFrame::new(IsolateFrameKind::Init, 0, 2, Vec::new(), vec![0u8; 4]);
    assert!(write_frame(&mut bad_init, &init_bad, 1024).is_ok());
    assert!(matches!(
        run_child_worker_over(&mut Cursor::new(&bad_init), &mut out, 1024, &mut handler),
        Err(IsolateFailure::ProtocolError { .. })
    ));
}
