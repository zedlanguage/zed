//! Rust `zed-rt` oracle checksums for `audit_selfhost_rt_ffi_isolate_handle_pmu`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::ResourceConsumeContract;
use zed_rt::ffi_handle::{
    ConsumeMode, FfiHandleRegistry, FinalizerReturnMapping, HandleConsumePolicy, HandleId,
    HandleKind, HandleSpec, compute_handle_digest, compute_registry_digest,
};
use zed_rt::ffi_isolate::{
    AUDIT_ARCH_AARCH64, AUDIT_ARCH_X86_64, HandleLossTracker, IsolateConfig, IsolateFrame,
    IsolateFrameKind, RestrictPolicy, SandboxEnforcement, SeccompArch, X32_SYSCALL_BIT,
    compile_sandbox_policy, compute_isolate_config_digest, encode_frame_into,
    encode_sandbox_policy_bytes, verify_and_eval_seccomp_bpf,
};

pub(crate) fn wsum(bs: &[u8]) -> i64 {
    bs.iter()
        .enumerate()
        .map(|(i, &b)| (i as i64 + 1) * i64::from(b))
        .sum()
}

pub(crate) fn auto_spec(kind: HandleKind, rel: &str, keeps: Vec<HandleId>, np: bool) -> HandleSpec {
    HandleSpec {
        kind,
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: rel.to_owned(),
        },
        keeps,
        not_passed_during_stop: np,
    }
}

pub(crate) fn opaque_ptr(addr: u64, tag: &str) -> HandleKind {
    HandleKind::OpaquePtr {
        raw_addr: addr,
        type_tag: tag.to_owned(),
        required_align: 8,
    }
}

pub(crate) fn rust_oracle_ffi_handle_checksum() -> Result<i64, Box<dyn Error>> {
    let mut reg = FfiHandleRegistry::new();
    let ring = reg.register(auto_spec(
        opaque_ptr(0x2000, "Ring"),
        "ring_exit",
        Vec::new(),
        true,
    ))?;
    let buf = reg.register(auto_spec(
        HandleKind::HeldBuffer {
            raw_addr: 0x4000,
            byte_len: 4096,
            align: 64,
            holder: ring,
        },
        "buf_free",
        Vec::new(),
        false,
    ))?;
    let stmt = reg.register(auto_spec(
        opaque_ptr(0x3000, "Stmt"),
        "stmt_fin",
        vec![ring],
        false,
    ))?;
    let contract =
        ResourceConsumeContract::new("DbConn", vec!["db_close".to_owned()], "close DbConn", None)?;
    let db = reg.register(HandleSpec {
        kind: HandleKind::IntegerFd {
            raw_fd: 7,
            min_valid: 0,
        },
        policy: HandleConsumePolicy::MustConsume { contract },
        keeps: Vec::new(),
        not_passed_during_stop: false,
    })?;
    let _ = reg.consume_with_finalizer(
        db,
        "db_close",
        ConsumeMode::Unconditional,
        &FinalizerReturnMapping::zero_is_ok_close_failed(),
        None,
        |_| 0,
    )?;
    let d_ring = compute_handle_digest(&reg, ring)?;
    let d_reg = compute_registry_digest(&reg);
    let rep = reg.stop_release_all(None, |_, _, _| 0)?;
    assert_eq!(
        (rep.entries[0].id, rep.entries[1].id, rep.entries[2].id),
        (stmt, ring, buf)
    );
    let order = (stmt.slot as i64) * 100 + (ring.slot as i64) * 10 + (buf.slot as i64);
    Ok(wsum(&d_ring) + wsum(&d_reg) + order)
}

pub(crate) fn rust_oracle_ffi_isolate_checksum() -> Result<i64, Box<dyn Error>> {
    let mut cfg = IsolateConfig::new("libcrypto.so");
    cfg.restrict = RestrictPolicy {
        read_paths: vec!["/usr/lib".to_owned(), "/etc/ssl".to_owned()],
        write_paths: vec!["/tmp/out".to_owned()],
        allow_network: false,
        allowed_tcp_ports: Vec::new(),
        allow_processes: false,
        enforcement: SandboxEnforcement::Strict,
    };
    let d_cfg = compute_isolate_config_digest(&cfg);
    let pol = compile_sandbox_policy(&cfg, 6)?;
    let r_sum = verify_and_eval_seccomp_bpf(&pol.seccomp, AUDIT_ARCH_X86_64, 0)? as i64
        + verify_and_eval_seccomp_bpf(&pol.seccomp, AUDIT_ARCH_X86_64, 41)? as i64
        + verify_and_eval_seccomp_bpf(&pol.seccomp, AUDIT_ARCH_X86_64, 101)? as i64
        + verify_and_eval_seccomp_bpf(&pol.seccomp, AUDIT_ARCH_X86_64, X32_SYSCALL_BIT)? as i64
        + verify_and_eval_seccomp_bpf(&pol.seccomp, AUDIT_ARCH_AARCH64, 0)? as i64;
    let pol_wire = encode_sandbox_policy_bytes(&pol);
    let frame = IsolateFrame::new(
        IsolateFrameKind::Request,
        7,
        42,
        vec![HandleId::new(0, 1)],
        vec![10, 20, 30, 40],
    );
    let mut fbuf = Vec::new();
    encode_frame_into(&frame, 4096, &mut fbuf)?;
    let mut reg = FfiHandleRegistry::new();
    let p = reg.register(auto_spec(
        opaque_ptr(0x1000, "Conn"),
        "conn_close",
        Vec::new(),
        false,
    ))?;
    let _c = reg.register(auto_spec(
        opaque_ptr(0x2000, "Stmt"),
        "stmt_close",
        vec![p],
        false,
    ))?;
    let mut tr = HandleLossTracker::new();
    tr.track(p);
    let lost = tr.mark_all_lost(&mut reg, None)? as i64;
    assert_eq!(lost, 2);
    assert_eq!(SeccompArch::host(), SeccompArch::X86_64);
    Ok(wsum(&d_cfg)
        + wsum(&pol.policy_digest)
        + (pol_wire.len() as i64)
        + wsum(&fbuf)
        + (r_sum & 0xFFFFF)
        + lost)
}
