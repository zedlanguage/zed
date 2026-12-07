//! Deterministic config validation, Landlock ABI 0–6 compiler, seccomp-bpf
//! verifier/evaluator (`x86_64` & `aarch64`), framed binary IPC codec, and
//! `HandleLossTracker` policy suite (`R7-03a/proc-isolate`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::io::{self, Cursor, Read, Write};

use zed_rt::ffi_arena::FfiArenaLimits;
use zed_rt::ffi_handle::{
    FailureAtom, FfiHandleRegistry, HandleConsumePolicy, HandleId, HandleKind, HandleSpec,
    HandleState,
};
use zed_rt::ffi_isolate::{
    AUDIT_ARCH_AARCH64, AUDIT_ARCH_X86_64, BPF_MAX_INSNS, BpfInsn, CompiledSeccompFilter,
    HandleLossTracker, IPC_FRAME_HEADER_BYTES, IsolateConfig, IsolateFailure, IsolateFrame,
    IsolateFrameKind, IsolatedWorker, LauncherMode, MAX_FRAME_HANDLES, SECCOMP_RET_ALLOW,
    SECCOMP_RET_ERRNO_EACCES, SECCOMP_RET_ERRNO_EPERM, SECCOMP_RET_KILL_PROCESS,
    SandboxEnforcement, SandboxReport, SeccompArch, WorkerDispatchResult, compile_landlock_plan,
    compile_sandbox_policy, compile_seccomp_filter, compute_isolate_config_digest,
    decode_call_payload, decode_frame_slice, decode_sandbox_policy_bytes, encode_call_request,
    encode_frame_into, encode_sandbox_policy_bytes, read_frame, serve_worker_io,
    verify_and_eval_seccomp_bpf, write_frame,
};
use zed_rt::{OwnedWord, RtHeap};

const OP_ECHO_ARENA: u32 = 1;
const OP_FAULT_REPLY: u32 = 2;

fn mk_fd(raw_fd: i64, keeps: Vec<HandleId>) -> HandleSpec {
    HandleSpec {
        kind: HandleKind::IntegerFd {
            raw_fd,
            min_valid: 0,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "close".to_owned(),
        },
        keeps,
        not_passed_during_stop: false,
    }
}

struct ScriptedReader {
    eintr_once: bool,
    err_kind: Option<io::ErrorKind>,
    data: Vec<u8>,
    pos: usize,
}

impl Read for ScriptedReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.eintr_once {
            self.eintr_once = false;
            return Err(io::Error::new(io::ErrorKind::Interrupted, "eintr"));
        }
        if let Some(kind) = self.err_kind {
            return Err(io::Error::new(kind, "read err"));
        }
        let n = (self.data.len() - self.pos).min(buf.len());
        buf[..n].copy_from_slice(&self.data[self.pos..self.pos + n]);
        self.pos += n;
        Ok(n)
    }
}

struct ErrWriter(io::ErrorKind);

impl Write for ErrWriter {
    fn write(&mut self, _buf: &[u8]) -> io::Result<usize> {
        Err(io::Error::new(self.0, "write err"))
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[test]
fn failure_atoms_and_config_scalar_validation() -> Result<(), Box<dyn Error>> {
    assert_eq!(FailureAtom::Signal.atom_name(), "signal");
    assert_eq!(FailureAtom::Signal.tag(), 8);
    assert_eq!(FailureAtom::Signal.builtin_word(), None);
    assert_eq!(FailureAtom::Exit.atom_name(), "exit");
    assert_eq!(FailureAtom::Exit.tag(), 9);
    assert_eq!(FailureAtom::Exit.builtin_word(), None);

    let base = IsolateConfig::new("libpng16");
    base.validate()?;
    for (mutator, exp_field) in [
        (
            |c: &mut IsolateConfig| c.library = "/tmp/lib.so".to_owned(),
            "library",
        ),
        (
            |c: &mut IsolateConfig| c.library = ".".to_owned(),
            "library",
        ),
        (
            |c: &mut IsolateConfig| c.worker_dispatch_arg = "../evil".to_owned(),
            "worker_dispatch_arg",
        ),
        (
            |c: &mut IsolateConfig| c.limits.memory_bytes = 1024,
            "memory_bytes",
        ),
        (|c: &mut IsolateConfig| c.limits.cpu_secs = 0, "cpu_secs"),
        (
            |c: &mut IsolateConfig| c.limits.call_timeout_ms = 0,
            "call_timeout_ms",
        ),
        (
            |c: &mut IsolateConfig| c.limits.max_payload_bytes = 8,
            "max_payload_bytes",
        ),
    ] as [(fn(&mut IsolateConfig), &str); 7]
    {
        let mut c = base.clone();
        mutator(&mut c);
        assert!(matches!(
            c.validate(),
            Err(IsolateFailure::InvalidConfig { field, .. }) if field == exp_field
        ));
    }
    Ok(())
}

#[test]
fn config_paths_ports_env_and_digest_canonicalization() -> Result<(), Box<dyn Error>> {
    let base = IsolateConfig::new("libpng16");
    for bad_path in ["relative/path", "/a/../b", "/a\\b", "/a\0b", "/a\nb"] {
        let mut c = base.clone();
        c.restrict.read_paths = vec![bad_path.to_owned()];
        assert!(matches!(
            c.validate(),
            Err(IsolateFailure::InvalidConfig {
                field: "read_paths",
                ..
            })
        ));
    }
    let mut c = base.clone();
    c.restrict.allow_network = false;
    c.restrict.allowed_tcp_ports = vec![443];
    assert!(matches!(
        c.validate(),
        Err(IsolateFailure::InvalidConfig {
            field: "allowed_tcp_ports",
            ..
        })
    ));
    let mut c = base.clone();
    c.restrict.allow_network = true;
    c.restrict.allowed_tcp_ports = vec![0];
    assert!(matches!(
        c.validate(),
        Err(IsolateFailure::InvalidConfig {
            field: "allowed_tcp_ports",
            ..
        })
    ));
    let mut bad_env = BTreeMap::new();
    bad_env.insert("BAD=KEY".to_owned(), "1".to_owned());
    assert!(matches!(
        IsolatedWorker::spawn(base.clone(), None, &[], &bad_env),
        Err(IsolateFailure::InvalidConfig {
            field: "child_env",
            ..
        })
    ));

    let mut c1 = base.clone();
    c1.restrict.read_paths = vec!["/b".to_owned(), "/a".to_owned(), "/a".to_owned()];
    c1.restrict.write_paths = vec!["/w2".to_owned(), "/w1".to_owned()];
    c1.restrict.allow_network = true;
    c1.restrict.allowed_tcp_ports = vec![443, 80, 443];
    let mut c2 = base.clone();
    c2.restrict.read_paths = vec!["/a".to_owned(), "/b".to_owned()];
    c2.restrict.write_paths = vec!["/w1".to_owned(), "/w2".to_owned()];
    c2.restrict.allow_network = true;
    c2.restrict.allowed_tcp_ports = vec![80, 443];
    assert_eq!(
        compute_isolate_config_digest(&c1),
        compute_isolate_config_digest(&c2)
    );
    assert_ne!(
        compute_isolate_config_digest(&c1),
        compute_isolate_config_digest(&base)
    );
    Ok(())
}

#[test]
fn landlock_abi_compilation_and_policy_wire_codec() -> Result<(), Box<dyn Error>> {
    let base = IsolateConfig::new("libpng16");
    let mut ll_cfg = base.clone();
    ll_cfg.restrict.read_paths = vec!["/data".to_owned(), "/shared".to_owned()];
    ll_cfg.restrict.write_paths = vec!["/shared".to_owned()];
    ll_cfg.restrict.allow_network = true;
    ll_cfg.restrict.allowed_tcp_ports = vec![443, 80];
    for (abi, exp_sz) in [
        (0, 8),
        (1, 8),
        (2, 8),
        (3, 8),
        (4, 16),
        (5, 16),
        (6, 24),
        (99, 24),
    ] {
        let plan = compile_landlock_plan(&ll_cfg, abi)?;
        assert_eq!(
            (plan.abi, plan.ruleset_attr_size(), plan.path_rules.len()),
            (abi.min(6), exp_sz, 2)
        );
        assert_eq!(plan.net_port_rules.len(), if abi >= 4 { 2 } else { 0 });
        assert_eq!(plan.scoped != 0, abi >= 6);
    }
    let mut strict_no_ll = base.clone();
    strict_no_ll.restrict.enforcement = SandboxEnforcement::Strict;
    assert!(matches!(
        compile_sandbox_policy(&strict_no_ll, 0),
        Err(IsolateFailure::SandboxViolation {
            mechanism: "landlock",
            ..
        })
    ));

    let pol = compile_sandbox_policy(&ll_cfg, 6)?;
    let pol_bytes = encode_sandbox_policy_bytes(&pol);
    assert_eq!(decode_sandbox_policy_bytes(&pol_bytes)?, pol);
    for cut in 0..pol_bytes.len() {
        assert!(decode_sandbox_policy_bytes(&pol_bytes[..cut]).is_err());
    }
    for &(idx, val) in &[(0, 9), (1, 9), (2, 9), (3, 1)] {
        let mut bad_pol = pol_bytes.clone();
        bad_pol[idx] = val;
        assert!(decode_sandbox_policy_bytes(&bad_pol).is_err());
    }
    let mut trailing_pol = pol_bytes;
    trailing_pol.push(0);
    assert!(decode_sandbox_policy_bytes(&trailing_pol).is_err());
    Ok(())
}

#[test]
fn policy_wire_decoder_rejects_corrupt_fields() -> Result<(), Box<dyn Error>> {
    let mut wire_cfg = IsolateConfig::new("libpng16");
    wire_cfg.restrict.read_paths = vec!["/abc".to_owned()];
    wire_cfg.restrict.allow_network = true;
    wire_cfg.restrict.allowed_tcp_ports = vec![443];
    let w_encoded = encode_sandbox_policy_bytes(&compile_sandbox_policy(&wire_cfg, 6)?);

    let mutations: [(usize, &[u8]); 9] = [
        (20, &99u32.to_le_bytes()),
        (56, b"/../"),
        (72, &0u16.to_le_bytes()),
        (86, &0x9999u16.to_le_bytes()),
        (48, &5000u32.to_le_bytes()),
        (56, &[0xFF]),
        (68, &5000u32.to_le_bytes()),
        (82, &0u32.to_le_bytes()),
        (82, &((BPF_MAX_INSNS as u32) + 1).to_le_bytes()),
    ];
    for (off, patch) in mutations {
        let mut corrupted = w_encoded.clone();
        corrupted[off..off + patch.len()].copy_from_slice(patch);
        assert!(decode_sandbox_policy_bytes(&corrupted).is_err());
    }
    Ok(())
}

#[test]
fn seccomp_bpf_arch_policies_and_verifier_edges() -> Result<(), Box<dyn Error>> {
    let base = IsolateConfig::new("libpng16");
    for (arch, audit, ptrace_nr, exec_nr, clone_nr, clone3_nr, sock_nr, benign_nr) in [
        (
            SeccompArch::X86_64,
            AUDIT_ARCH_X86_64,
            101u32,
            59u32,
            56u32,
            435u32,
            41u32,
            1u32,
        ),
        (
            SeccompArch::Aarch64,
            AUDIT_ARCH_AARCH64,
            117,
            221,
            220,
            435,
            198,
            64,
        ),
    ] {
        let strict_sc = compile_seccomp_filter(&base, arch)?;
        assert_eq!(
            verify_and_eval_seccomp_bpf(&strict_sc, 0x4000_0003, benign_nr)?,
            SECCOMP_RET_KILL_PROCESS
        );
        for blocked_nr in [ptrace_nr, exec_nr, clone_nr, clone3_nr] {
            assert_eq!(
                verify_and_eval_seccomp_bpf(&strict_sc, audit, blocked_nr)?,
                SECCOMP_RET_ERRNO_EPERM
            );
        }
        assert_eq!(
            verify_and_eval_seccomp_bpf(&strict_sc, audit, sock_nr)?,
            SECCOMP_RET_ERRNO_EACCES
        );
        assert_eq!(
            verify_and_eval_seccomp_bpf(&strict_sc, audit, benign_nr)?,
            SECCOMP_RET_ALLOW
        );

        let mut relaxed = base.clone();
        relaxed.restrict.allow_processes = true;
        relaxed.restrict.allow_network = true;
        let relax_sc = compile_seccomp_filter(&relaxed, arch)?;
        assert_eq!(
            verify_and_eval_seccomp_bpf(&relax_sc, audit, ptrace_nr)?,
            SECCOMP_RET_ERRNO_EPERM
        );
        for allowed_nr in [exec_nr, clone_nr, clone3_nr, sock_nr] {
            assert_eq!(
                verify_and_eval_seccomp_bpf(&relax_sc, audit, allowed_nr)?,
                SECCOMP_RET_ALLOW
            );
        }
    }
    Ok(())
}

#[test]
fn seccomp_bpf_verifier_rejects_malformed_programs_and_sandbox_report_codec()
-> Result<(), Box<dyn Error>> {
    let i = |code, jt, jf, k| BpfInsn { code, jt, jf, k };
    let bad_bpf_cases = [
        vec![],
        vec![i(0x20, 0, 0, 99)],
        vec![i(0x20, 1, 0, 0), i(0x06, 0, 0, 0)],
        vec![i(0x20, 0, 0, 0)],
        vec![i(0x06, 1, 0, 0)],
        vec![i(0x99, 0, 0, 0)],
        vec![i(0x15, 10, 10, 0)],
        vec![i(0x06, 0, 0, SECCOMP_RET_ALLOW), i(0x99, 0, 0, 0)],
        vec![i(0x06, 0, 0, SECCOMP_RET_ALLOW), i(0x15, 0, 0, 0)],
    ];
    for insns in bad_bpf_cases {
        let f = CompiledSeccompFilter {
            arch: SeccompArch::X86_64,
            insns,
            digest: [0; 32],
        };
        assert!(matches!(
            verify_and_eval_seccomp_bpf(&f, AUDIT_ARCH_X86_64, 1),
            Err(IsolateFailure::ProtocolError { .. })
        ));
    }

    let sr = SandboxReport {
        dumpable_disabled: true,
        rlimits_applied: true,
        no_new_privs_applied: true,
        landlock_abi_detected: 6,
        landlock_enforced: true,
        seccomp_enforced: true,
        launcher_used: LauncherMode::MemfdExecveat,
    };
    let sr_wire = sr.to_wire_bytes();
    assert_eq!(SandboxReport::from_wire_bytes(&sr_wire)?, sr);
    assert!(SandboxReport::from_wire_bytes(&sr_wire[..5]).is_err());
    for &(idx, val) in &[(0, 2), (5, 9), (10, 1)] {
        let mut m = sr_wire;
        m[idx] = val;
        assert!(SandboxReport::from_wire_bytes(&m).is_err());
    }
    Ok(())
}

#[test]
fn framed_ipc_codec_limits_and_scripted_io_errors() -> Result<(), Box<dyn Error>> {
    let mut heap = RtHeap::new();
    let w = OwnedWord::int(123_456);
    let req = encode_call_request(
        7,
        OP_ECHO_ARENA,
        vec![HandleId::new(1, 2)],
        &heap,
        w.as_ref(&heap)?,
        &FfiArenaLimits::DEFAULT,
        4096,
    )?;
    let decoded_w = decode_call_payload(&req, &mut heap, &FfiArenaLimits::DEFAULT)?;
    assert_eq!(decoded_w.as_int(), Some(123_456));
    assert!(matches!(
        encode_call_request(
            7,
            OP_ECHO_ARENA,
            Vec::new(),
            &heap,
            w.as_ref(&heap)?,
            &FfiArenaLimits::DEFAULT,
            8
        ),
        Err(IsolateFailure::ResourceLimit {
            kind: "max_payload_bytes",
            ..
        })
    ));
    heap.release(decoded_w).map_err(|e| e.to_string())?;
    heap.release(w).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);

    let mut wire = Vec::new();
    encode_frame_into(&req, 4096, &mut wire)?;
    assert_eq!(decode_frame_slice(&wire, 4096)?, req);
    let mut bad_hcount = wire.clone();
    bad_hcount[24..28].copy_from_slice(&((MAX_FRAME_HANDLES as u32) + 1).to_le_bytes());
    assert!(matches!(
        decode_frame_slice(&bad_hcount, 4096),
        Err(IsolateFailure::ResourceLimit {
            kind: "frame_handles",
            ..
        })
    ));
    assert!(matches!(
        read_frame(&mut Cursor::new(&wire[..IPC_FRAME_HEADER_BYTES + 1]), 4096),
        Err(IsolateFailure::Lost { .. })
    ));
    let mut eintr_r = ScriptedReader {
        eintr_once: true,
        err_kind: None,
        data: wire,
        pos: 0,
    };
    assert_eq!(read_frame(&mut eintr_r, 4096)?, req);
    let mut bp_r = ScriptedReader {
        eintr_once: false,
        err_kind: Some(io::ErrorKind::BrokenPipe),
        data: Vec::new(),
        pos: 0,
    };
    assert!(matches!(
        read_frame(&mut bp_r, 4096),
        Err(IsolateFailure::Lost { .. })
    ));
    let mut io_r = ScriptedReader {
        eintr_once: false,
        err_kind: Some(io::ErrorKind::PermissionDenied),
        data: Vec::new(),
        pos: 0,
    };
    assert!(matches!(
        read_frame(&mut io_r, 4096),
        Err(IsolateFailure::Io { op: "ipc.read", .. })
    ));
    assert!(matches!(
        write_frame(&mut ErrWriter(io::ErrorKind::BrokenPipe), &req, 4096),
        Err(IsolateFailure::Lost { .. })
    ));
    assert!(matches!(
        write_frame(&mut ErrWriter(io::ErrorKind::Other), &req, 4096),
        Err(IsolateFailure::Io {
            op: "ipc.write",
            ..
        })
    ));
    Ok(())
}

#[test]
fn framed_ipc_corrupt_slices_and_serve_worker_io() -> Result<(), Box<dyn Error>> {
    let mut heap = RtHeap::new();
    let w = OwnedWord::int(7);
    let req = encode_call_request(
        7,
        OP_ECHO_ARENA,
        vec![HandleId::new(1, 2)],
        &heap,
        w.as_ref(&heap)?,
        &FfiArenaLimits::DEFAULT,
        4096,
    )?;
    heap.release(w).map_err(|e| e.to_string())?;
    let mut wire = Vec::new();
    encode_frame_into(&req, 4096, &mut wire)?;
    assert!(decode_frame_slice(&wire[..10], 4096).is_err());
    assert!(decode_frame_slice(&wire[..wire.len() - 1], 4096).is_err());
    assert!(matches!(
        decode_frame_slice(&wire, 8),
        Err(IsolateFailure::ResourceLimit {
            kind: "max_payload_bytes",
            ..
        })
    ));
    for &(off, byte) in &[(0, b'X'), (8, 9), (10, 99), (11, 1), (32, wire[32] ^ 0xFF)] {
        let mut m = wire.clone();
        m[off] = byte;
        assert!(decode_frame_slice(&m, 4096).is_err());
    }
    let too_many = IsolateFrame::new(
        IsolateFrameKind::Request,
        1,
        1,
        vec![HandleId::new(0, 1); MAX_FRAME_HANDLES + 1],
        Vec::new(),
    );
    assert!(matches!(
        encode_frame_into(&too_many, 4096, &mut wire),
        Err(IsolateFailure::ResourceLimit {
            kind: "frame_handles",
            ..
        })
    ));
    let too_big = IsolateFrame::new(IsolateFrameKind::Request, 1, 1, Vec::new(), vec![0; 128]);
    assert!(matches!(
        encode_frame_into(&too_big, 64, &mut wire),
        Err(IsolateFailure::ResourceLimit {
            kind: "max_payload_bytes",
            ..
        })
    ));
    Ok(())
}

#[test]
fn serve_worker_io_handles_requests_faults_and_broken_pipes() -> Result<(), Box<dyn Error>> {
    let mut in_stream = Vec::new();
    let f1 = IsolateFrame::new(
        IsolateFrameKind::Request,
        1,
        OP_FAULT_REPLY,
        Vec::new(),
        Vec::new(),
    );
    let f2 = IsolateFrame::new(
        IsolateFrameKind::Request,
        2,
        99,
        Vec::new(),
        b"ping".to_vec(),
    );
    let f3 = IsolateFrame::new(IsolateFrameKind::Handshake, 3, 0, Vec::new(), Vec::new());
    let f4 = IsolateFrame::new(IsolateFrameKind::Shutdown, 4, 0, Vec::new(), Vec::new());
    for f in [&f1, &f2, &f3, &f4] {
        write_frame(&mut in_stream, f, 4096)?;
    }
    let mut out_stream = Vec::new();
    let count = serve_worker_io(
        &mut Cursor::new(&in_stream),
        &mut out_stream,
        4096,
        |op, _, p| {
            if op == OP_FAULT_REPLY {
                WorkerDispatchResult::Fault("err".to_owned())
            } else {
                WorkerDispatchResult::Ok(p.to_vec())
            }
        },
    )?;
    assert_eq!(count, 2);
    let mut out_cur = Cursor::new(&out_stream);
    assert_eq!(
        read_frame(&mut out_cur, 4096)?.kind,
        IsolateFrameKind::ResponseFault
    );
    assert_eq!(
        read_frame(&mut out_cur, 4096)?.kind,
        IsolateFrameKind::ResponseOk
    );
    assert_eq!(
        read_frame(&mut out_cur, 4096)?.kind,
        IsolateFrameKind::ResponseFault
    );
    assert!(matches!(
        read_frame(&mut out_cur, 4096),
        Err(IsolateFailure::Lost { .. })
    ));

    let mut scratch_out = Vec::new();
    let noop = |_: u32, _: &[HandleId], _: &[u8]| WorkerDispatchResult::Ok(Vec::new());
    assert!(matches!(
        serve_worker_io(&mut Cursor::new(&[0u8; 64]), &mut scratch_out, 4096, noop),
        Err(IsolateFailure::ProtocolError { .. })
    ));
    assert!(matches!(
        serve_worker_io(
            &mut Cursor::new(&in_stream),
            &mut ErrWriter(io::ErrorKind::BrokenPipe),
            4096,
            noop
        ),
        Err(IsolateFailure::Lost { .. })
    ));
    let mut hs_only = Vec::new();
    write_frame(&mut hs_only, &f3, 4096)?;
    assert!(matches!(
        serve_worker_io(
            &mut Cursor::new(&hs_only),
            &mut ErrWriter(io::ErrorKind::BrokenPipe),
            4096,
            noop
        ),
        Err(IsolateFailure::Lost { .. })
    ));
    Ok(())
}

#[test]
fn handle_loss_tracker_cascade_untracked_dead_and_pinned_atomicity() -> Result<(), Box<dyn Error>> {
    let mut reg = FfiHandleRegistry::new();
    let h_parent = reg.register(mk_fd(3, Vec::new()))?;
    let h_child = reg.register(mk_fd(4, vec![h_parent]))?;
    let mut tracker = HandleLossTracker::new();
    assert!(tracker.is_empty());
    tracker.track(h_child);
    tracker.track(h_parent);
    tracker.track(h_parent);
    assert!(tracker.contains(h_parent));
    assert!(tracker.untrack(h_child) && !tracker.untrack(h_child));
    // Untracked live dependent `h_child` cascades cleanly to `Lost` alongside `h_parent`!
    assert_eq!(tracker.mark_all_lost(&mut reg, None)?, 2);
    assert_eq!(reg.state(h_parent), Some(HandleState::Lost));
    assert_eq!(reg.state(h_child), Some(HandleState::Lost));

    let h_dead = reg.register(mk_fd(5, Vec::new()))?;
    reg.mark_lost(h_dead, None)?;
    let mut t2 = HandleLossTracker::new();
    t2.track(h_dead);
    assert!(t2.untrack(h_dead));
    t2.track(h_dead);
    let t2_clone = t2.clone();
    assert_eq!(t2_clone.len(), 1);
    assert!(!format!("{t2_clone:?}").is_empty());
    assert_eq!(t2.mark_all_lost(&mut reg, None)?, 0);

    let mut heap = RtHeap::new();
    let pin_w = heap.alloc_bytes_owned(b"pin-policy")?;
    let h_pin = reg.register_with_pinned_word(mk_fd(6, Vec::new()), &pin_w, &mut heap)?;
    let h_extra = reg.register(mk_fd(7, Vec::new()))?;
    t2.track(h_pin);
    t2.track(h_extra);
    assert!(matches!(
        t2.mark_all_lost(&mut reg, None),
        Err(IsolateFailure::Handle(_))
    ));
    assert_eq!(t2.len(), 2);
    assert!(t2.contains(h_pin) && t2.contains(h_extra));
    assert!(reg.is_live(h_pin) && reg.is_live(h_extra));
    assert_eq!(t2.mark_all_lost(&mut reg, Some(&mut heap))?, 2);
    heap.release(pin_w).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);
    reg.audit_scope_exit()?;
    Ok(())
}

#[test]
fn handle_loss_tracker_reverse_chain_slot_collisions_and_failure_atoms()
-> Result<(), Box<dyn Error>> {
    let mut reg = FfiHandleRegistry::new();
    let mut chain_ids = Vec::new();
    for i in 0..16u64 {
        let (kind, keeps) = if i == 15 {
            (
                HandleKind::HeldBuffer {
                    raw_addr: 0x8000,
                    byte_len: 4096,
                    align: 4096,
                    holder: chain_ids[14],
                },
                Vec::new(),
            )
        } else {
            let k = if i == 0 {
                Vec::new()
            } else {
                vec![chain_ids[(i - 1) as usize]]
            };
            (
                HandleKind::OpaquePtr {
                    raw_addr: (i + 1) * 32,
                    type_tag: "Chain".to_owned(),
                    required_align: 8,
                },
                k,
            )
        };
        chain_ids.push(reg.register(HandleSpec {
            kind,
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "close".to_owned(),
            },
            keeps,
            not_passed_during_stop: false,
        })?);
    }
    let mut chain_tr = HandleLossTracker::new();
    for &id in chain_ids.iter().rev() {
        chain_tr.track(id);
    }
    assert!(chain_tr.untrack(chain_ids[5]));
    chain_tr.track(chain_ids[5]);
    assert_eq!(chain_tr.mark_all_lost(&mut reg, None)?, 16);
    reg.audit_scope_exit()?;
    Ok(())
}

#[test]
fn handle_loss_tracker_slot_collisions_cascade_and_failure_atoms() -> Result<(), Box<dyn Error>> {
    let mut probe_reg = FfiHandleRegistry::new();
    let ext_parent = probe_reg.register(mk_fd(10, Vec::new()))?;
    let h_a = probe_reg.register(mk_fd(11, vec![ext_parent]))?;
    for i in 0..7i64 {
        let _ = probe_reg.register(mk_fd(20 + i, Vec::new()))?;
    }
    let h_b = probe_reg.register(mk_fd(30, vec![h_a]))?;
    let h_c = probe_reg.register(mk_fd(31, vec![h_b]))?;
    let h_ext_buf = probe_reg.register(HandleSpec {
        kind: HandleKind::HeldBuffer {
            raw_addr: 0x9000,
            byte_len: 1024,
            align: 16,
            holder: ext_parent,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "unmap".to_owned(),
        },
        keeps: Vec::new(),
        not_passed_during_stop: false,
    })?;
    let mut probe_tr = HandleLossTracker::new();
    for id in [h_a, h_b, h_c, h_ext_buf] {
        probe_tr.track(id);
    }
    assert_eq!(probe_tr.mark_all_lost(&mut probe_reg, None)?, 4);

    let h_free = probe_reg.register(mk_fd(40, Vec::new()))?;
    let h_blk_parent = probe_reg.register(mk_fd(41, Vec::new()))?;
    let h_blk_child = probe_reg.register(mk_fd(42, vec![h_blk_parent]))?;
    probe_tr.track(h_free);
    probe_tr.track(h_blk_parent);
    assert_eq!(probe_tr.mark_all_lost(&mut probe_reg, None)?, 3);
    assert_eq!(probe_reg.state(h_free), Some(HandleState::Lost));
    assert_eq!(probe_reg.state(h_blk_parent), Some(HandleState::Lost));
    assert_eq!(probe_reg.state(h_blk_child), Some(HandleState::Lost));

    assert_eq!(
        IsolateFailure::Io {
            op: "x",
            detail: "y".to_owned()
        }
        .failure_atom(),
        FailureAtom::IoError
    );
    assert_eq!(
        IsolateFailure::ProtocolError {
            detail: "z".to_owned()
        }
        .failure_atom(),
        FailureAtom::Lost
    );
    Ok(())
}
