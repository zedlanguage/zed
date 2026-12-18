//! Deterministic Linux **Landlock ABI 1–6** policy compiler and combined
//! [`CompiledSandboxPolicy`] builder (`design/05-06 §7.2`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ffi_handle::FailureAtom;

use super::config::{IsolateConfig, SandboxEnforcement};
use super::error::IsolateFailure;
pub use super::sandbox_wire::{decode_sandbox_policy_bytes, encode_sandbox_policy_bytes};
pub use super::seccomp::{
    AUDIT_ARCH_AARCH64, AUDIT_ARCH_X86_64, BPF_MAX_INSNS, BpfInsn, CompiledSeccompFilter,
    SECCOMP_HASH_DOMAIN, SECCOMP_RET_ALLOW, SECCOMP_RET_ERRNO_EACCES, SECCOMP_RET_ERRNO_EPERM,
    SECCOMP_RET_KILL_PROCESS, SeccompArch, X32_SYSCALL_BIT, compile_seccomp_filter,
    verify_and_eval_seccomp_bpf,
};

/// Framed BLAKE3 domain tag for [`CompiledLandlockPlan`].
pub const LANDLOCK_HASH_DOMAIN: &str = "zed.rt.ffi_isolate.landlock.v1";
/// Framed BLAKE3 domain tag for [`CompiledSandboxPolicy`].
pub const POLICY_HASH_DOMAIN: &str = "zed.rt.ffi_isolate.policy.v1";

/// Maximum Linux Landlock ABI revision supported (`design/05-06 §7.2`).
pub const LANDLOCK_MAX_ABI: u32 = 6;

pub(crate) const LANDLOCK_ACCESS_FS_EXECUTE: u64 = 1 << 0;
pub(crate) const LANDLOCK_ACCESS_FS_WRITE_FILE: u64 = 1 << 1;
pub(crate) const LANDLOCK_ACCESS_FS_READ_FILE: u64 = 1 << 2;
pub(crate) const LANDLOCK_ACCESS_FS_READ_DIR: u64 = 1 << 3;
pub(crate) const LANDLOCK_ACCESS_FS_REMOVE_DIR: u64 = 1 << 4;
pub(crate) const LANDLOCK_ACCESS_FS_REMOVE_FILE: u64 = 1 << 5;
pub(crate) const LANDLOCK_ACCESS_FS_MAKE_DIR: u64 = 1 << 7;
pub(crate) const LANDLOCK_ACCESS_FS_MAKE_REG: u64 = 1 << 8;
pub(crate) const LANDLOCK_ACCESS_FS_REFER: u64 = 1 << 13;
pub(crate) const LANDLOCK_ACCESS_FS_TRUNCATE: u64 = 1 << 14;
pub(crate) const LANDLOCK_ACCESS_FS_IOCTL_DEV: u64 = 1 << 15;
pub(crate) const LANDLOCK_ACCESS_NET_BIND_TCP: u64 = 1 << 0;
pub(crate) const LANDLOCK_ACCESS_NET_CONNECT_TCP: u64 = 1 << 1;
pub(crate) const LANDLOCK_SCOPE_ABSTRACT_UNIX: u64 = 1 << 0;
pub(crate) const LANDLOCK_SCOPE_SIGNAL: u64 = 1 << 1;

const LANDLOCK_FS_ABI1_MASK: u64 = (1 << 13) - 1;
const LANDLOCK_FS_ABI2_MASK: u64 = (1 << 14) - 1;
const LANDLOCK_FS_ABI3_MASK: u64 = (1 << 15) - 1;
const LANDLOCK_FS_ABI5_MASK: u64 = (1 << 16) - 1;

/// Subset of Landlock filesystem bits valid on regular (non-directory) file fds.
pub(crate) const LANDLOCK_FILE_ONLY_MASK: u64 = LANDLOCK_ACCESS_FS_EXECUTE
    | LANDLOCK_ACCESS_FS_WRITE_FILE
    | LANDLOCK_ACCESS_FS_READ_FILE
    | LANDLOCK_ACCESS_FS_TRUNCATE
    | LANDLOCK_ACCESS_FS_IOCTL_DEV;

const READ_ACCESS_BITS: u64 = LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR;
const WRITE_ACCESS_BITS: u64 = READ_ACCESS_BITS
    | LANDLOCK_ACCESS_FS_WRITE_FILE
    | LANDLOCK_ACCESS_FS_REMOVE_DIR
    | LANDLOCK_ACCESS_FS_REMOVE_FILE
    | LANDLOCK_ACCESS_FS_MAKE_DIR
    | LANDLOCK_ACCESS_FS_MAKE_REG
    | LANDLOCK_ACCESS_FS_REFER
    | LANDLOCK_ACCESS_FS_TRUNCATE;

/// One canonical path rule in [`CompiledLandlockPlan`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LandlockPathRule {
    /// Canonical absolute path.
    pub path: String,
    /// ABI-clamped `LANDLOCK_ACCESS_FS_*` mask granted beneath `path`.
    pub access_fs: u64,
}

/// One canonical TCP port rule in [`CompiledLandlockPlan`] (ABI `>= 4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LandlockNetRule {
    /// Allowed TCP port (`1..=65535`).
    pub port: u16,
    /// `LANDLOCK_ACCESS_NET_*` mask (`BIND_TCP | CONNECT_TCP`).
    pub access_net: u64,
}

/// Compiled Linux Landlock ABI 1–6 ruleset descriptor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledLandlockPlan {
    /// Negotiated ABI revision (`0` if unavailable, `1..=6` otherwise).
    pub abi: u32,
    /// `landlock_ruleset_attr.handled_access_fs` clamped to `abi`.
    pub handled_access_fs: u64,
    /// `landlock_ruleset_attr.handled_access_net` (non-zero on ABI `>= 4` when restricted).
    pub handled_access_net: u64,
    /// `landlock_ruleset_attr.scoped` (non-zero on ABI `>= 6`).
    pub scoped: u64,
    /// Deduplicated, canonically sorted path allowlist rules.
    pub path_rules: Vec<LandlockPathRule>,
    /// Deduplicated, canonically sorted TCP port allowlist rules (ABI `>= 4`).
    pub net_port_rules: Vec<LandlockNetRule>,
    /// Framed BLAKE3 digest of this Landlock plan.
    pub digest: [u8; 32],
}

impl CompiledLandlockPlan {
    /// Returns the exact `landlock_ruleset_attr` struct byte length for `self.abi`.
    #[must_use]
    pub const fn ruleset_attr_size(&self) -> usize {
        if self.abi >= 6 {
            24
        } else if self.abi >= 4 {
            16
        } else {
            8
        }
    }
}

/// Complete compiled sandbox policy shipped to the isolated child before untrusted execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledSandboxPolicy {
    /// Whether to enforce `PR_SET_DUMPABLE = 0`.
    pub dumpable_zero: bool,
    /// Address-space ceiling (`RLIMIT_AS`).
    pub rlimit_as: u64,
    /// CPU time ceiling (`RLIMIT_CPU`).
    pub rlimit_cpu: u64,
    /// Enforcement strictness (`BestEffort` or `Strict`).
    pub enforcement: SandboxEnforcement,
    /// Compiled Landlock ABI 1–6 ruleset plan.
    pub landlock: CompiledLandlockPlan,
    /// Compiled seccomp-bpf syscall filter.
    pub seccomp: CompiledSeccompFilter,
    /// Combined framed BLAKE3 policy digest.
    pub policy_digest: [u8; 32],
}

/// Compiles `config.restrict` into a deterministic [`CompiledLandlockPlan`] clamped to
/// `detected_abi` (`0..=6`).
pub fn compile_landlock_plan(
    config: &IsolateConfig,
    detected_abi: u32,
) -> Result<CompiledLandlockPlan, IsolateFailure> {
    config.validate()?;
    let abi = detected_abi.min(LANDLOCK_MAX_ABI);
    let fs_mask = landlock_fs_mask_for_abi(abi);
    let handled_access_net = if abi >= 4
        && (!config.restrict.allow_network || !config.restrict.allowed_tcp_ports.is_empty())
    {
        LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP
    } else {
        0
    };
    let scoped = if abi >= 6 {
        LANDLOCK_SCOPE_ABSTRACT_UNIX | LANDLOCK_SCOPE_SIGNAL
    } else {
        0
    };

    let mut merged_paths: BTreeMap<&str, u64> = BTreeMap::new();
    for p in &config.restrict.read_paths {
        *merged_paths.entry(p.as_str()).or_insert(0) |= READ_ACCESS_BITS & fs_mask;
    }
    for p in &config.restrict.write_paths {
        *merged_paths.entry(p.as_str()).or_insert(0) |= WRITE_ACCESS_BITS & fs_mask;
    }
    let path_rules: Vec<LandlockPathRule> = merged_paths
        .into_iter()
        .map(|(p, access_fs)| LandlockPathRule {
            path: p.to_owned(),
            access_fs,
        })
        .collect();

    let net_port_rules = if abi >= 4 && config.restrict.allow_network {
        let ports: BTreeSet<u16> = config.restrict.allowed_tcp_ports.iter().copied().collect();
        ports
            .into_iter()
            .map(|port| LandlockNetRule {
                port,
                access_net: LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP,
            })
            .collect()
    } else {
        Vec::new()
    };

    let digest = hash_landlock_plan(
        abi,
        fs_mask,
        handled_access_net,
        scoped,
        &path_rules,
        &net_port_rules,
    );
    Ok(CompiledLandlockPlan {
        abi,
        handled_access_fs: fs_mask,
        handled_access_net,
        scoped,
        path_rules,
        net_port_rules,
        digest,
    })
}

/// Compiles the full [`CompiledSandboxPolicy`] for `config` and `detected_landlock_abi`.
///
/// Under [`SandboxEnforcement::Strict`], fails closed with [`IsolateFailure::SandboxViolation`]
/// when `detected_landlock_abi == 0`, when `read_paths`/`write_paths` require Landlock ABI `>= 3`
/// (`LANDLOCK_ACCESS_FS_TRUNCATE`), or when `allowed_tcp_ports` requires Landlock ABI `>= 4`.
pub fn compile_sandbox_policy(
    config: &IsolateConfig,
    detected_landlock_abi: u32,
) -> Result<CompiledSandboxPolicy, IsolateFailure> {
    config.validate()?;
    if config.restrict.enforcement == SandboxEnforcement::Strict {
        if detected_landlock_abi == 0 {
            return Err(IsolateFailure::SandboxViolation {
                mechanism: "landlock",
                detail: "Landlock LSM unavailable in kernel (abi 0) under Strict enforcement"
                    .to_owned(),
                atom: FailureAtom::Lost,
            });
        }
        let has_fs_paths =
            !config.restrict.read_paths.is_empty() || !config.restrict.write_paths.is_empty();
        if has_fs_paths && detected_landlock_abi < 3 {
            return Err(IsolateFailure::SandboxViolation {
                mechanism: "landlock",
                detail: format!(
                    "Landlock ABI {detected_landlock_abi} (< 3) cannot enforce \
                     LANDLOCK_ACCESS_FS_TRUNCATE under Strict enforcement"
                ),
                atom: FailureAtom::Lost,
            });
        }
        if !config.restrict.allowed_tcp_ports.is_empty() && detected_landlock_abi < 4 {
            return Err(IsolateFailure::SandboxViolation {
                mechanism: "landlock",
                detail: format!(
                    "Landlock ABI {detected_landlock_abi} (< 4) cannot enforce \
                     allowed_tcp_ports under Strict enforcement"
                ),
                atom: FailureAtom::Lost,
            });
        }
    }
    let landlock = compile_landlock_plan(config, detected_landlock_abi)?;
    let seccomp = compile_seccomp_filter(config, SeccompArch::host())?;
    let mut h = blake3::Hasher::new();
    h.update(POLICY_HASH_DOMAIN.as_bytes());
    h.update(&[0, 1, config.restrict.enforcement.tag()]);
    h.update(&config.limits.memory_bytes.to_le_bytes());
    h.update(&config.limits.cpu_secs.to_le_bytes());
    h.update(&landlock.digest);
    h.update(&seccomp.digest);
    Ok(CompiledSandboxPolicy {
        dumpable_zero: true,
        rlimit_as: config.limits.memory_bytes,
        rlimit_cpu: config.limits.cpu_secs,
        enforcement: config.restrict.enforcement,
        landlock,
        seccomp,
        policy_digest: *h.finalize().as_bytes(),
    })
}

pub(super) const fn landlock_fs_mask_for_abi(abi: u32) -> u64 {
    match abi {
        0 => 0,
        1 => LANDLOCK_FS_ABI1_MASK,
        2 => LANDLOCK_FS_ABI2_MASK,
        3 | 4 => LANDLOCK_FS_ABI3_MASK,
        _ => LANDLOCK_FS_ABI5_MASK,
    }
}

pub(super) fn hash_landlock_plan(
    abi: u32,
    handled_fs: u64,
    handled_net: u64,
    scoped: u64,
    paths: &[LandlockPathRule],
    nets: &[LandlockNetRule],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(LANDLOCK_HASH_DOMAIN.as_bytes());
    h.update(&[0]);
    h.update(&abi.to_le_bytes());
    h.update(&handled_fs.to_le_bytes());
    h.update(&handled_net.to_le_bytes());
    h.update(&scoped.to_le_bytes());
    h.update(&(paths.len() as u64).to_le_bytes());
    for r in paths {
        h.update(&(r.path.len() as u64).to_le_bytes());
        h.update(r.path.as_bytes());
        h.update(&r.access_fs.to_le_bytes());
    }
    h.update(&(nets.len() as u64).to_le_bytes());
    for n in nets {
        h.update(&n.port.to_le_bytes());
        h.update(&n.access_net.to_le_bytes());
    }
    *h.finalize().as_bytes()
}
