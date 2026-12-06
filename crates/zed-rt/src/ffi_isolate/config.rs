//! Typed configuration, resource limits, capability policies, sandbox telemetry,
//! and fail-closed error surface for [`super`] (`design/05-06 §7.1–§7.2`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ffi_arena::ARENA_HEADER_BYTES;

pub use super::error::IsolateFailure;

/// Framed BLAKE3 domain tag for [`compute_isolate_config_digest`].
pub const ISOLATE_CONFIG_HASH_DOMAIN: &str = "zed.rt.ffi_isolate.config.v1";

/// Minimum configurable virtual-memory ceiling (`16 MiB`) to avoid unrunnable limits.
pub const MIN_ISOLATE_MEMORY_BYTES: u64 = 16 * 1024 * 1024;

/// Maximum configurable framed IPC payload size (`256 MiB`).
pub const MAX_ISOLATE_PAYLOAD_BYTES: usize = 256 * 1024 * 1024;

/// Child-process launch strategy (`design/05-06 §7.1(1)`, `design/05-04 §1.4(6)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LauncherMode {
    /// Execute sealed embedded launcher bytes via RAM `memfd_create` + `F_SEAL_*`
    /// (`/proc/self/fd/<fd>`), falling back to `/proc/self/exe` if `memfd_create` is blocked.
    MemfdExecveat,
    /// Execute `/proc/self/exe` directly with an internal worker dispatch argument.
    SelfExeFallback,
}

impl LauncherMode {
    /// Stable wire and digest discriminant tag.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::MemfdExecveat => 1,
            Self::SelfExeFallback => 2,
        }
    }

    /// Decodes a wire tag into a [`LauncherMode`].
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::MemfdExecveat),
            2 => Some(Self::SelfExeFallback),
            _ => None,
        }
    }
}

/// Kernel sandbox enforcement strictness (`design/05-06 §7.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SandboxEnforcement {
    /// Apply every supported kernel mechanism (`PR_SET_DUMPABLE=0`, `setrlimit`,
    /// Landlock ABI 1–6, seccomp-bpf) and report exact status in [`SandboxReport`].
    BestEffort,
    /// Fail closed with [`IsolateFailure::SandboxViolation`] if any requested
    /// kernel restriction cannot be enforced.
    Strict,
}

impl SandboxEnforcement {
    /// Stable wire and digest discriminant tag.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::BestEffort => 1,
            Self::Strict => 2,
        }
    }

    /// Decodes a wire tag into a [`SandboxEnforcement`].
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::BestEffort),
            2 => Some(Self::Strict),
            _ => None,
        }
    }
}

/// Explicit OS resource limits enforced on the isolated child (`design/05-06 §7.1(3)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct IsolateLimits {
    /// Address-space limit in bytes (`RLIMIT_AS`, must be `>= MIN_ISOLATE_MEMORY_BYTES`).
    pub memory_bytes: u64,
    /// CPU time limit in seconds (`RLIMIT_CPU`, must be `>= 1`).
    pub cpu_secs: u64,
    /// Per-call wall-clock deadline in milliseconds (`CLOCK_MONOTONIC`, must be `>= 1`).
    pub call_timeout_ms: u64,
    /// Maximum single IPC frame payload in bytes (anti-OOM ceiling).
    pub max_payload_bytes: usize,
}

impl Default for IsolateLimits {
    fn default() -> Self {
        Self {
            memory_bytes: 512 * 1024 * 1024,
            cpu_secs: 30,
            call_timeout_ms: 5_000,
            max_payload_bytes: 16 * 1024 * 1024,
        }
    }
}

impl IsolateLimits {
    /// Validates every resource limit fail-closed.
    pub fn validate(&self) -> Result<(), IsolateFailure> {
        if self.memory_bytes < MIN_ISOLATE_MEMORY_BYTES {
            return Err(IsolateFailure::InvalidConfig {
                field: "memory_bytes",
                reason: "memory limit must be at least 16 MiB",
            });
        }
        if self.cpu_secs == 0 {
            return Err(IsolateFailure::InvalidConfig {
                field: "cpu_secs",
                reason: "CPU limit must be at least 1 second",
            });
        }
        if self.call_timeout_ms == 0 {
            return Err(IsolateFailure::InvalidConfig {
                field: "call_timeout_ms",
                reason: "call timeout must be at least 1 ms",
            });
        }
        if self.max_payload_bytes < ARENA_HEADER_BYTES
            || self.max_payload_bytes > MAX_ISOLATE_PAYLOAD_BYTES
        {
            return Err(IsolateFailure::InvalidConfig {
                field: "max_payload_bytes",
                reason: "payload ceiling must be between 64 bytes and 256 MiB",
            });
        }
        Ok(())
    }
}

/// Least-privilege OS capability restriction (`with restrict(...)`, `design/05-06 §7.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RestrictPolicy {
    /// Canonical absolute paths granted read access via Landlock.
    pub read_paths: Vec<String>,
    /// Canonical absolute paths granted read+write access via Landlock.
    pub write_paths: Vec<String>,
    /// Whether TCP/UDP socket syscalls are permitted (`false` blocks sockets in seccomp+Landlock).
    pub allow_network: bool,
    /// Optional TCP ports allowed under Landlock ABI 4+ when `allow_network == true`.
    pub allowed_tcp_ports: Vec<u16>,
    /// Whether `fork`/`vfork`/`execve`/`execveat` are permitted (`false` blocks in seccomp).
    pub allow_processes: bool,
    /// Enforcement strictness when kernel sandbox features are unavailable.
    pub enforcement: SandboxEnforcement,
}

impl Default for RestrictPolicy {
    fn default() -> Self {
        Self {
            read_paths: Vec::new(),
            write_paths: Vec::new(),
            allow_network: false,
            allowed_tcp_ports: Vec::new(),
            allow_processes: false,
            enforcement: SandboxEnforcement::BestEffort,
        }
    }
}

impl RestrictPolicy {
    /// Validates every path and capability combination fail-closed.
    pub fn validate(&self) -> Result<(), IsolateFailure> {
        for p in &self.read_paths {
            validate_restrict_path("read_paths", p)?;
        }
        for p in &self.write_paths {
            validate_restrict_path("write_paths", p)?;
        }
        if !self.allow_network && !self.allowed_tcp_ports.is_empty() {
            return Err(IsolateFailure::InvalidConfig {
                field: "allowed_tcp_ports",
                reason: "TCP port allowlist cannot be non-empty when allow_network is false",
            });
        }
        if self.allowed_tcp_ports.contains(&0) {
            return Err(IsolateFailure::InvalidConfig {
                field: "allowed_tcp_ports",
                reason: "TCP port 0 is forbidden in Landlock port rules",
            });
        }
        Ok(())
    }
}

/// Complete configuration for spawning an isolated foreign worker process.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IsolateConfig {
    /// Logical foreign library identifier (zero path separators or host-path leakage).
    pub library: String,
    /// Resource limits enforced on the child process and IPC boundary.
    pub limits: IsolateLimits,
    /// Least-privilege OS filesystem, network, and process sandbox policy.
    pub restrict: RestrictPolicy,
    /// Launcher selection (`MemfdExecveat` with clean fallback, or `SelfExeFallback`).
    pub launcher: LauncherMode,
    /// Internal worker dispatch argument token (validated ASCII, zero path traversal).
    pub worker_dispatch_arg: String,
}

impl IsolateConfig {
    /// Creates a conservative default isolation config for `library`.
    #[must_use]
    pub fn new(library: impl Into<String>) -> Self {
        Self {
            library: library.into(),
            limits: IsolateLimits::default(),
            restrict: RestrictPolicy::default(),
            launcher: LauncherMode::MemfdExecveat,
            worker_dispatch_arg: "--zed-isolate-worker".to_owned(),
        }
    }

    /// Validates every configuration field fail-closed.
    pub fn validate(&self) -> Result<(), IsolateFailure> {
        validate_library_token(&self.library)?;
        validate_dispatch_arg(&self.worker_dispatch_arg)?;
        self.limits.validate()?;
        self.restrict.validate()?;
        Ok(())
    }
}

/// Live enforcement telemetry returned by the isolated child during handshake.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SandboxReport {
    /// `PR_SET_DUMPABLE = 0` confirmed active (`prctl(PR_GET_DUMPABLE) == 0`).
    pub dumpable_disabled: bool,
    /// `RLIMIT_AS` and `RLIMIT_CPU` applied cleanly.
    pub rlimits_applied: bool,
    /// `PR_SET_NO_NEW_PRIVS = 1` applied cleanly.
    pub no_new_privs_applied: bool,
    /// Kernel Landlock ABI version detected (`0` if unavailable, `1..=6` otherwise).
    pub landlock_abi_detected: u32,
    /// Whether Landlock ruleset restriction was enforced on the child.
    pub landlock_enforced: bool,
    /// Whether the compiled `seccomp-bpf` filter was loaded into the kernel.
    pub seccomp_enforced: bool,
    /// Actual launcher mechanism used to start the child process.
    pub launcher_used: LauncherMode,
}

impl SandboxReport {
    /// Wire byte length of an encoded [`SandboxReport`].
    pub const WIRE_BYTES: usize = 12;

    /// Encodes this report into 12 fixed little-endian wire bytes.
    #[must_use]
    pub fn to_wire_bytes(self) -> [u8; Self::WIRE_BYTES] {
        let mut out = [0u8; Self::WIRE_BYTES];
        out[0] = u8::from(self.dumpable_disabled);
        out[1] = u8::from(self.rlimits_applied);
        out[2] = u8::from(self.no_new_privs_applied);
        out[3] = u8::from(self.landlock_enforced);
        out[4] = u8::from(self.seccomp_enforced);
        out[5] = self.launcher_used.tag();
        out[6..10].copy_from_slice(&self.landlock_abi_detected.to_le_bytes());
        out
    }

    /// Decodes a 12-byte wire [`SandboxReport`], failing closed on invalid flags.
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, IsolateFailure> {
        if bytes.len() != Self::WIRE_BYTES {
            return Err(IsolateFailure::ProtocolError {
                detail: format!(
                    "expected {} bytes for SandboxReport, got {}",
                    Self::WIRE_BYTES,
                    bytes.len()
                ),
            });
        }
        for &flag in &bytes[0..5] {
            if flag > 1 {
                return Err(IsolateFailure::ProtocolError {
                    detail: format!("non-boolean flag byte {flag} in SandboxReport"),
                });
            }
        }
        if bytes[10] != 0 || bytes[11] != 0 {
            return Err(IsolateFailure::ProtocolError {
                detail: "non-zero reserved bytes in SandboxReport".to_owned(),
            });
        }
        let launcher_used =
            LauncherMode::from_tag(bytes[5]).ok_or_else(|| IsolateFailure::ProtocolError {
                detail: format!("invalid launcher mode tag {}", bytes[5]),
            })?;
        let landlock_abi_detected = u32::from_le_bytes([bytes[6], bytes[7], bytes[8], bytes[9]]);
        Ok(Self {
            dumpable_disabled: bytes[0] == 1,
            rlimits_applied: bytes[1] == 1,
            no_new_privs_applied: bytes[2] == 1,
            landlock_abi_detected,
            landlock_enforced: bytes[3] == 1,
            seccomp_enforced: bytes[4] == 1,
            launcher_used,
        })
    }
}

/// Computes the deterministic framed BLAKE3 digest of `config`, canonicalizing
/// `read_paths`, `write_paths`, and `allowed_tcp_ports` order and duplicates.
#[must_use]
pub fn compute_isolate_config_digest(config: &IsolateConfig) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(ISOLATE_CONFIG_HASH_DOMAIN.as_bytes());
    h.update(&[0]);
    write_str_field(&mut h, &config.library);
    write_str_field(&mut h, &config.worker_dispatch_arg);
    h.update(&[config.launcher.tag(), config.restrict.enforcement.tag()]);
    h.update(&config.limits.memory_bytes.to_le_bytes());
    h.update(&config.limits.cpu_secs.to_le_bytes());
    h.update(&config.limits.call_timeout_ms.to_le_bytes());
    h.update(&(config.limits.max_payload_bytes as u64).to_le_bytes());
    h.update(&[
        u8::from(config.restrict.allow_network),
        u8::from(config.restrict.allow_processes),
    ]);
    let reads: BTreeSet<&str> = config
        .restrict
        .read_paths
        .iter()
        .map(String::as_str)
        .collect();
    h.update(&(reads.len() as u64).to_le_bytes());
    for p in reads {
        write_str_field(&mut h, p);
    }
    let writes: BTreeSet<&str> = config
        .restrict
        .write_paths
        .iter()
        .map(String::as_str)
        .collect();
    h.update(&(writes.len() as u64).to_le_bytes());
    for p in writes {
        write_str_field(&mut h, p);
    }
    let ports: BTreeSet<u16> = config.restrict.allowed_tcp_ports.iter().copied().collect();
    h.update(&(ports.len() as u64).to_le_bytes());
    for port in ports {
        h.update(&port.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

fn write_str_field(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn validate_library_token(raw: &str) -> Result<(), IsolateFailure> {
    if raw.is_empty()
        || raw == "."
        || raw.contains("..")
        || raw.contains('/')
        || raw.contains('\\')
        || !raw
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'+'))
    {
        return Err(IsolateFailure::InvalidConfig {
            field: "library",
            reason: "library name must be a path-free identifier token",
        });
    }
    Ok(())
}

fn validate_dispatch_arg(raw: &str) -> Result<(), IsolateFailure> {
    if raw.is_empty()
        || raw.contains("..")
        || raw.contains('/')
        || raw.contains('\\')
        || !raw.bytes().all(|b| b.is_ascii_graphic())
    {
        return Err(IsolateFailure::InvalidConfig {
            field: "worker_dispatch_arg",
            reason: "dispatch flag must be non-empty printable ASCII without path separators",
        });
    }
    Ok(())
}

pub(super) fn validate_restrict_path(
    field: &'static str,
    path: &str,
) -> Result<(), IsolateFailure> {
    if path.is_empty() || !path.starts_with('/') {
        return Err(IsolateFailure::InvalidConfig {
            field,
            reason: "restrict path must be a non-empty canonical absolute path starting with `/`",
        });
    }
    if path.contains('\0') || path.bytes().any(|b| b < 0x20) {
        return Err(IsolateFailure::InvalidConfig {
            field,
            reason: "NUL or control byte forbidden in restrict path",
        });
    }
    if path.contains('\\') || path.split('/').any(|seg| seg == "..") {
        return Err(IsolateFailure::InvalidConfig {
            field,
            reason: "backslash or `..` traversal segment forbidden in restrict path",
        });
    }
    Ok(())
}
