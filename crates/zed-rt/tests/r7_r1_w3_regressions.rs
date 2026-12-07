//! `#1077` regressions for Ring-R7 Cross-Review Round-1 findings `U-14(b,c)` and `U-15`
//! covering transitive `HeldBuffer + keeps` dependency cycles, flat-arena shared-slice
//! `max_bytes` amplification bombs & `max_depth` enforcement, strict minimal allowlist
//! `seccomp-bpf` (`x32` ABI kill, `io_uring`/`bpf`/`userfaultfd`/`kcmp`/`pidfd_*` denial,
//! complete 18-syscall network denial), and `Strict` Landlock ABI `< 4` TCP port rejection.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::RtHeap;
use zed_rt::ffi_arena::codec::compute_arena_digest;
use zed_rt::ffi_arena::{
    ARENA_HEADER_BYTES, ARENA_MAGIC, ARENA_NODE_BYTES, ARENA_VERSION, ArenaKind, ArenaNode,
    FfiArenaError, FfiArenaLimits, decode_dag_arena, encode_dag_arena,
};
use zed_rt::ffi_handle::{
    FfiHandleError, FfiHandleRegistry, HandleConsumePolicy, HandleKind, HandleSpec,
};
use zed_rt::ffi_isolate::{
    AUDIT_ARCH_AARCH64, AUDIT_ARCH_X86_64, BpfInsn, CompiledSeccompFilter, IsolateConfig,
    IsolateFailure, SECCOMP_RET_ALLOW, SECCOMP_RET_ERRNO_EACCES, SECCOMP_RET_ERRNO_EPERM,
    SECCOMP_RET_KILL_PROCESS, SandboxEnforcement, SeccompArch, X32_SYSCALL_BIT,
    compile_sandbox_policy, compile_seccomp_filter, verify_and_eval_seccomp_bpf,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn u14b_transitive_held_buffer_keeps_cycle_rejected_with_zero_leaks() -> TestRes {
    let mut heap = RtHeap::new();
    let pin_a = heap.alloc_bytes_owned(b"ring-a")?;
    let pin_b = heap.alloc_bytes_owned(b"dep-b")?;
    let pin_c = heap.alloc_bytes_owned(b"buf-c")?;

    let mut reg = FfiHandleRegistry::new();
    // A (ring)
    let a = reg.register_with_pinned_word(
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: 0x1000,
                type_tag: "IoRing".to_owned(),
                required_align: 8,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "ring_exit".to_owned(),
            },
            keeps: Vec::new(),
            not_passed_during_stop: false,
        },
        &pin_a,
        &mut heap,
    )?;
    // B keeps A (release edge: B -> A)
    let b = reg.register_with_pinned_word(
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: 0x2000,
                type_tag: "Queue".to_owned(),
                required_align: 8,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "queue_free".to_owned(),
            },
            keeps: vec![a],
            not_passed_during_stop: false,
        },
        &pin_b,
        &mut heap,
    )?;
    // C is HeldBuffer { holder: A } (release edge: A -> C) AND keeps B (release edge: C -> B).
    // Combined cycle: A -> C -> B -> A! Registration MUST fail closed and release `pin_c`!
    let err = reg.register_with_pinned_word(
        HandleSpec {
            kind: HandleKind::HeldBuffer {
                raw_addr: 0x3000,
                byte_len: 4096,
                align: 4096,
                holder: a,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "dma_free".to_owned(),
            },
            keeps: vec![b],
            not_passed_during_stop: false,
        },
        &pin_c,
        &mut heap,
    );
    assert!(
        matches!(err, Err(FfiHandleError::DependencyCycle { holder, dependency }) if holder == a && dependency == b),
        "expected DependencyCycle(a, b), got {err:?}"
    );
    if let Err(ref e) = err {
        assert!(e.to_string().contains("cycle"));
    }
    assert_eq!(reg.live_count(), 2);

    // Non-cyclic `HeldBuffer` with multiple siblings (`first_held_child` + `next_held_sibling`)
    // plus a cycle traversing through a held-child edge (`b -> sib1` where new `HeldBuffer{holder: sib1}` keeps `b`)!
    let unrelated = reg.register(HandleSpec {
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
    let sib1 = reg.register(HandleSpec {
        kind: HandleKind::HeldBuffer {
            raw_addr: 0x3400,
            byte_len: 1024,
            align: 64,
            holder: b,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "dma_free".to_owned(),
        },
        keeps: vec![unrelated],
        not_passed_during_stop: false,
    })?;
    let _sib2 = reg.register(HandleSpec {
        kind: HandleKind::HeldBuffer {
            raw_addr: 0x3800,
            byte_len: 1024,
            align: 64,
            holder: b,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "dma_free".to_owned(),
        },
        keeps: vec![unrelated],
        not_passed_during_stop: false,
    })?;
    // Cycle through held-child list (`b -> sib2 -> sib1` vs `keeps: [b]` for `holder: sib1`).
    let err_held_edge = reg.register(HandleSpec {
        kind: HandleKind::HeldBuffer {
            raw_addr: 0x3C00,
            byte_len: 1024,
            align: 64,
            holder: sib1,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "dma_free".to_owned(),
        },
        keeps: vec![b],
        not_passed_during_stop: false,
    });
    assert!(matches!(
        err_held_edge,
        Err(FfiHandleError::DependencyCycle { .. })
    ));

    // 4-node chain: D keeps B (D -> B -> A), E is HeldBuffer{holder: A} with keeps=[D] -> MUST fail!
    let d = reg.register(HandleSpec {
        kind: HandleKind::IntegerFd {
            raw_fd: 10,
            min_valid: 0,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "close".to_owned(),
        },
        keeps: vec![b],
        not_passed_during_stop: false,
    })?;
    let err4 = reg.register(HandleSpec {
        kind: HandleKind::HeldBuffer {
            raw_addr: 0x4000,
            byte_len: 4096,
            align: 4096,
            holder: a,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "dma_free".to_owned(),
        },
        keeps: vec![d],
        not_passed_during_stop: false,
    });
    assert!(matches!(err4, Err(FfiHandleError::DependencyCycle { .. })));

    // Clean stop-release unwinds A, B, D, unrelated, sib1, sib2 in exact postorder with zero leaks.
    let rep = reg.stop_release_all(Some(&mut heap), |_, _, _| 0)?;
    assert_eq!(rep.entries.len(), 6);
    assert_eq!(reg.live_count(), 0);
    heap.release(pin_a).map_err(|e| e.to_string())?;
    heap.release(pin_b).map_err(|e| e.to_string())?;
    heap.release(pin_c).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

/// Crafts a valid-digest flat-arena buffer where `repeat_count` `Bytes` nodes all alias the
/// SAME `slice_len`-byte payload slice, creating an amplification bomb (`wire << decoded`).
fn craft_shared_slice_bomb(repeat_count: u32, slice_len: u32) -> Vec<u8> {
    let node_count = repeat_count + 1; // 0..repeat_count are Bytes, last is Tuple root
    let root_id = repeat_count;
    let payload_offset = ARENA_HEADER_BYTES + (node_count as usize) * ARENA_NODE_BYTES;
    let tuple_payload_off = slice_len;
    let payload_len = (slice_len as usize) + (repeat_count as usize) * 4;
    let total_len = payload_offset + payload_len;

    let mut buf = vec![0u8; total_len];
    buf[0..8].copy_from_slice(&ARENA_MAGIC);
    buf[8..12].copy_from_slice(&ARENA_VERSION.to_le_bytes());
    buf[12..16].copy_from_slice(&0u32.to_le_bytes()); // flags
    buf[16..20].copy_from_slice(&node_count.to_le_bytes());
    buf[20..24].copy_from_slice(&root_id.to_le_bytes());
    buf[24..32].copy_from_slice(&(payload_offset as u64).to_le_bytes());

    // Emit `repeat_count` Bytes nodes all pointing to `(offset = 0, meta = slice_len)`.
    let mut nodes_raw = Vec::with_capacity((node_count as usize) * ARENA_NODE_BYTES);
    for _ in 0..repeat_count {
        ArenaNode {
            kind: ArenaKind::Bytes,
            flags: 0,
            aux: 0,
            meta: slice_len,
            data_a: 0,
            data_b: 0,
        }
        .write_le(&mut nodes_raw);
    }
    // Emit root Tuple node referencing `0..repeat_count`.
    ArenaNode {
        kind: ArenaKind::Tuple,
        flags: 0,
        aux: 0,
        meta: repeat_count,
        data_a: u64::from(tuple_payload_off),
        data_b: 0,
    }
    .write_le(&mut nodes_raw);
    buf[ARENA_HEADER_BYTES..payload_offset].copy_from_slice(&nodes_raw);

    // Fill shared slice payload + tuple child IDs.
    for b in &mut buf[payload_offset..payload_offset + (slice_len as usize)] {
        *b = 0xAB;
    }
    let child_base = payload_offset + (tuple_payload_off as usize);
    for i in 0..repeat_count {
        let p = child_base + (i as usize) * 4;
        buf[p..p + 4].copy_from_slice(&i.to_le_bytes());
    }

    let digest = compute_arena_digest(&buf[..32], &buf[ARENA_HEADER_BYTES..]);
    buf[32..64].copy_from_slice(&digest);
    buf
}

#[test]
fn u14c_arena_decoder_blocks_shared_slice_amplification_and_max_depth_with_zero_leaks() -> TestRes {
    // 1. Shared-slice amplification bomb: ~9 KiB wire buffer trying to allocate > 1 MiB of Bytes!
    let bomb = craft_shared_slice_bomb(256, 4096);
    assert!(bomb.len() < 16 * 1024);
    let tight_limits = FfiArenaLimits {
        max_bytes: 32 * 1024,
        max_nodes: 1024,
        max_depth: 64,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(bomb.len() <= tight_limits.max_bytes);
    let mut heap = RtHeap::new();
    let err = decode_dag_arena(&mut heap, &bomb, &tight_limits);
    assert!(
        matches!(
            err,
            Err(FfiArenaError::LimitExceeded {
                kind: "max_bytes",
                ..
            })
        ),
        "amplification bomb must fail closed on max_bytes, got {err:?}"
    );
    assert_eq!(heap.live_objects(), 0, "failed decode must leak 0 objects");

    // 2. Deep nested tuple chain exceeding `limits.max_depth` MUST fail closed with 0 leaks!
    let mut enc_heap = RtHeap::new();
    let mut cur = enc_heap.alloc_rope_str_owned("leaf")?;
    for _ in 0..16 {
        let next = enc_heap.alloc_tuple_owned(&[&cur])?;
        enc_heap.release(cur).map_err(|e| e.to_string())?;
        cur = next;
    }
    let wide = FfiArenaLimits {
        max_bytes: 1024 * 1024,
        max_nodes: 1024,
        max_depth: 64,
        ..FfiArenaLimits::DEFAULT
    };
    let encoded = encode_dag_arena(&enc_heap, cur.as_ref(&enc_heap)?, &wide)?;
    enc_heap.release(cur).map_err(|e| e.to_string())?;
    assert_eq!(enc_heap.live_objects(), 0);

    // Depth is 16 -> `max_depth = 10` MUST fail, `max_depth = 16` MUST succeed!
    let shallow = FfiArenaLimits {
        max_depth: 10,
        ..wide
    };
    let depth_err = decode_dag_arena(&mut heap, encoded.as_bytes(), &shallow);
    assert!(
        matches!(
            depth_err,
            Err(FfiArenaError::LimitExceeded {
                kind: "max_depth",
                actual: 11,
                limit: 10
            })
        ),
        "deep chain must fail closed on max_depth, got {depth_err:?}"
    );
    assert_eq!(heap.live_objects(), 0);

    let exact = FfiArenaLimits {
        max_depth: 16,
        ..wide
    };
    let ok = decode_dag_arena(&mut heap, encoded.as_bytes(), &exact)?;
    heap.release(ok).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);

    // 3. Deep `AtomPayload` chain exceeding `max_depth` ALSO fails closed!
    let mut ap = enc_heap.alloc_rope_str_owned("base")?;
    for _ in 0..8 {
        let next = enc_heap.alloc_atom_payload_owned(7, &ap)?;
        enc_heap.release(ap).map_err(|e| e.to_string())?;
        ap = next;
    }
    let ap_buf = encode_dag_arena(&enc_heap, ap.as_ref(&enc_heap)?, &wide)?;
    enc_heap.release(ap).map_err(|e| e.to_string())?;
    assert!(matches!(
        decode_dag_arena(
            &mut heap,
            ap_buf.as_bytes(),
            &FfiArenaLimits {
                max_depth: 5,
                ..wide
            }
        ),
        Err(FfiArenaError::LimitExceeded {
            kind: "max_depth",
            ..
        })
    ));
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn u15_seccomp_strict_allowlist_x32_kill_and_strict_landlock_net_abi_check() -> TestRes {
    let base = IsolateConfig::new("libstrict");

    // 1. x86_64 strict allowlist: x32 ABI killed, io_uring/bpf/userfaultfd/kcmp/pidfd/ptrace/mount
    //    default-denied with EPERM, all 18 network syscalls denied with EACCES!
    let f_x64 = compile_seccomp_filter(&base, SeccompArch::X86_64)?;
    for x32_nr in [
        X32_SYSCALL_BIT,
        X32_SYSCALL_BIT | 1,
        X32_SYSCALL_BIT | 59,
        u32::MAX,
    ] {
        assert_eq!(
            verify_and_eval_seccomp_bpf(&f_x64, AUDIT_ARCH_X86_64, x32_nr)?,
            SECCOMP_RET_KILL_PROCESS,
            "x32 syscall 0x{x32_nr:x} must trigger SECCOMP_RET_KILL_PROCESS"
        );
    }
    for dangerous_x64 in [
        101, // ptrace
        157, // prctl
        165, // mount
        272, // unshare
        298, // perf_event_open
        308, // setns
        310, // process_vm_readv
        311, // process_vm_writev
        312, // kcmp
        317, // seccomp
        319, // memfd_create
        321, // bpf
        323, // userfaultfd
        425, // io_uring_setup
        426, // io_uring_enter
        427, // io_uring_register
        434, // pidfd_open
        438, // pidfd_getfd
        56,  // clone
        59,  // execve
        322, // execveat
        435, // clone3
    ] {
        assert_eq!(
            verify_and_eval_seccomp_bpf(&f_x64, AUDIT_ARCH_X86_64, dangerous_x64)?,
            SECCOMP_RET_ERRNO_EPERM,
            "dangerous x86_64 syscall {dangerous_x64} must be denied with EPERM"
        );
    }
    for net_x64 in [
        41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 288, 299, 307,
    ] {
        assert_eq!(
            verify_and_eval_seccomp_bpf(&f_x64, AUDIT_ARCH_X86_64, net_x64)?,
            SECCOMP_RET_ERRNO_EACCES,
            "network x86_64 syscall {net_x64} must be denied with EACCES"
        );
    }
    for allowed_x64 in [0, 1, 3, 9, 11, 202, 231, 257, 318] {
        assert_eq!(
            verify_and_eval_seccomp_bpf(&f_x64, AUDIT_ARCH_X86_64, allowed_x64)?,
            SECCOMP_RET_ALLOW
        );
    }

    // 2. aarch64 strict allowlist checks.
    let f_arm = compile_seccomp_filter(&base, SeccompArch::Aarch64)?;
    for dangerous_arm in [117, 167, 270, 271, 272, 280, 282, 425, 426, 427, 434, 438] {
        assert_eq!(
            verify_and_eval_seccomp_bpf(&f_arm, AUDIT_ARCH_AARCH64, dangerous_arm)?,
            SECCOMP_RET_ERRNO_EPERM
        );
    }
    for net_arm in [
        198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 242, 243, 269,
    ] {
        assert_eq!(
            verify_and_eval_seccomp_bpf(&f_arm, AUDIT_ARCH_AARCH64, net_arm)?,
            SECCOMP_RET_ERRNO_EACCES
        );
    }

    // 3. Invalid `BPF_JMP_JGE_K` out-of-bounds target rejected by full-program verifier.
    let bad_jge = CompiledSeccompFilter {
        arch: SeccompArch::X86_64,
        insns: vec![
            BpfInsn {
                code: 0x35,
                jt: 99,
                jf: 0,
                k: X32_SYSCALL_BIT,
            },
            BpfInsn {
                code: 0x06,
                jt: 0,
                jf: 0,
                k: SECCOMP_RET_ALLOW,
            },
        ],
        digest: [0; 32],
    };
    assert!(matches!(
        verify_and_eval_seccomp_bpf(&bad_jge, AUDIT_ARCH_X86_64, 1),
        Err(IsolateFailure::ProtocolError { .. })
    ));

    // 4. `Strict` + `allowed_tcp_ports` MUST fail closed on Landlock ABI `0, 1, 2, 3`,
    //    and succeed on ABI `4, 5, 6`!
    let mut net_strict = base.clone();
    net_strict.restrict.allow_network = true;
    net_strict.restrict.allowed_tcp_ports = vec![443];
    net_strict.restrict.enforcement = SandboxEnforcement::Strict;
    for low_abi in 0..4u32 {
        assert!(
            matches!(
                compile_sandbox_policy(&net_strict, low_abi),
                Err(IsolateFailure::SandboxViolation {
                    mechanism: "landlock",
                    ..
                })
            ),
            "Strict + allowed_tcp_ports must fail closed on Landlock ABI {low_abi}"
        );
    }
    for ok_abi in 4..=6u32 {
        let pol = compile_sandbox_policy(&net_strict, ok_abi)?;
        assert_eq!(pol.landlock.net_port_rules.len(), 1);
        assert_eq!(pol.landlock.net_port_rules[0].port, 443);
    }
    Ok(())
}
