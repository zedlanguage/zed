//! Runtime `zed.manifest` capability grant and `MainLimits` derivation
//! (`R2-03/cap-grants`) plus deterministic CLI `MockPortHost` builder
//! (`R5-01a/test-doubles`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use zed_resolve::{Capability, PackageManifest};
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::port_proc::{ExitCode, ProcGrant, ProcStatus, RunOutput};
use zed_rt::{MainLimits, MockPortHost, PortCaps};

use crate::unit_link::CompiledWorkspace;
use crate::{DriverError, io_err};

/// Default allowlisted direct executables enabled when a `zed.manifest` grants `proc`.
///
/// Intentionally excludes file-exfiltration utilities (`/bin/cat`, `/usr/bin/cat`) so a
/// package granted `port(Process)` without `port(Files)` cannot read arbitrary host files.
const MANIFEST_SAFE_PROCS: &[&str] = &[
    "/bin/echo",
    "/bin/true",
    "/bin/false",
    "/usr/bin/echo",
    "/usr/bin/true",
    "/usr/bin/false",
];

/// Default safe read-only environment variables enabled when a `zed.manifest` grants `env`.
const MANIFEST_SAFE_ENV: &[&str] = &["LANG", "TZ", "NO_COLOR"];

/// Runtime capability grants and resource limits derived from `zed.manifest`
/// (or default single-file CLI settings when no manifest is present).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimePolicy {
    /// Capability set attached to the runtime port host and AOT grant table.
    pub port_caps: PortCaps,
    /// Deterministic resource bounds (`max_steps`, `max_wall_ns`, `max_heap_bytes`, `max_stack_depth`).
    pub main_limits: MainLimits,
    /// `true` iff this policy was derived fail-closed from a package `zed.manifest`.
    pub from_manifest: bool,
}

/// Default single-file CLI capability grants (`stdin`, `stdout`, `stderr`, `clock`)
/// used only when no `zed.manifest` governs the entry file.
#[must_use]
pub fn default_cli_caps() -> PortCaps {
    PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        clock: true,
        ..PortCaps::default()
    }
}

/// Derives fail-closed runtime [`PortCaps`] and [`MainLimits`] directly from a
/// parsed `zed.manifest` across all loaded `unit_paths` rooted at `package_root`.
#[must_use]
pub fn derive_manifest_runtime_policy(
    manifest: &PackageManifest,
    unit_paths: &[Vec<String>],
    package_root: &Path,
) -> RuntimePolicy {
    let mut granted: BTreeSet<Capability> = BTreeSet::new();
    for path in unit_paths {
        for cap in manifest.granted_for_unit(path) {
            granted.insert(cap.canonical());
        }
    }
    let mut caps = PortCaps::deny_all();
    for cap in &granted {
        caps = apply_capability_grant(caps, cap, package_root);
    }
    let main_limits = parse_manifest_limits(&manifest.options);
    RuntimePolicy {
        port_caps: caps,
        main_limits,
        from_manifest: true,
    }
}

fn apply_capability_grant(mut caps: PortCaps, cap: &Capability, package_root: &Path) -> PortCaps {
    match cap {
        Capability::Named(name) if name == "stdio" => {
            caps.stdin = true;
            caps.stdout = true;
            caps.stderr = true;
        }
        // `MainArgs` carries `args`, `stdin`, `stdout`, and `stderr` per `design/03-06 §6.4`.
        Capability::Port(kind) if kind == "MainArgs" => {
            caps.stdin = true;
            caps.stdout = true;
            caps.stderr = true;
        }
        Capability::Port(kind) if kind == "Clock" => {
            caps.clock = true;
        }
        Capability::Port(kind) if kind == "Pmu" => {
            caps.pmu = true;
        }
        Capability::Named(name) if name == "log" => {
            caps.log = true;
        }
        Capability::Port(kind) if kind == "Log" => {
            caps.log = true;
        }
        Capability::Port(kind) if kind == "Files" => {
            let canon =
                fs::canonicalize(package_root).unwrap_or_else(|_| package_root.to_path_buf());
            for root in [Some(canon.as_path()), Some(package_root)] {
                if let Some(root_str) = root.and_then(|p| p.to_str()) {
                    if let Ok(next) = caps.clone().allow_read(root_str) {
                        caps = next;
                    }
                    if let Ok(next) = caps.clone().allow_write(root_str) {
                        caps = next;
                    }
                }
            }
        }
        Capability::Port(kind) if kind == "Socket" => {
            caps = caps
                .allow_net_connect(NetGrant::loopback_v4(PortRange::any()))
                .allow_net_connect(NetGrant::loopback_v6(PortRange::any()))
                .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
                .allow_net_listen(NetGrant::loopback_v6(PortRange::any()));
        }
        Capability::Port(kind) if kind == "Process" => {
            for &exe in MANIFEST_SAFE_PROCS {
                if let Ok(grant) = ProcGrant::new(exe) {
                    caps = caps.allow_proc_spawn(grant);
                }
            }
        }
        Capability::Named(name) if name == "env" => {
            for &var in MANIFEST_SAFE_ENV {
                if let Ok(next) = caps.clone().allow_env(var) {
                    caps = next;
                }
            }
        }
        _ => {}
    }
    caps
}

fn parse_manifest_limits(options: &[String]) -> MainLimits {
    let mut limits = MainLimits::unbounded();
    for opt in options {
        if let Some(raw) = opt.strip_prefix("max_steps_")
            && let Ok(n) = raw.parse::<u64>()
        {
            limits = limits.with_steps(n);
        } else if let Some(raw) = opt.strip_prefix("max_wall_ms_")
            && let Ok(n) = raw.parse::<u64>()
        {
            limits = limits.with_wall_ns(n.saturating_mul(1_000_000));
        } else if let Some(raw) = opt.strip_prefix("max_heap_bytes_")
            && let Ok(n) = raw.parse::<usize>()
        {
            limits = limits.with_heap_bytes(n);
        } else if let Some(raw) = opt.strip_prefix("max_stack_depth_")
            && let Ok(n) = raw.parse::<u32>()
        {
            limits = limits.with_stack_depth(n);
        }
    }
    limits
}

/// Derives the effective runtime [`RuntimePolicy`] for a compiled workspace:
/// fail-closed from `zed.manifest` whenever a manifest exists, or default
/// single-file CLI grants otherwise.
#[must_use]
pub(crate) fn derive_loaded_workspace_policy(loaded: &crate::LoadedWorkspace) -> RuntimePolicy {
    if let Some(manifest) = loaded.manifest.as_ref() {
        let unit_paths: Vec<Vec<String>> = loaded.units.iter().map(|u| u.path.clone()).collect();
        let root = loaded
            .package_root
            .as_deref()
            .unwrap_or_else(|| Path::new("."));
        return derive_manifest_runtime_policy(manifest, &unit_paths, root);
    }
    if loaded.package_root.is_some() {
        return RuntimePolicy {
            port_caps: PortCaps::deny_all(),
            main_limits: MainLimits::unbounded(),
            from_manifest: true,
        };
    }
    RuntimePolicy {
        port_caps: default_cli_caps(),
        main_limits: MainLimits::unbounded(),
        from_manifest: false,
    }
}

/// Derives runtime capability and resource limits from a compiled workspace.
pub fn derive_workspace_runtime_policy(ws: &CompiledWorkspace) -> RuntimePolicy {
    if let Some(loaded) = ws.workspace.as_ref() {
        return derive_loaded_workspace_policy(loaded);
    }
    RuntimePolicy {
        port_caps: default_cli_caps(),
        main_limits: MainLimits::unbounded(),
        from_manifest: false,
    }
}

/// Builds a deterministic [`MockPortHost`] configured with `caps`, anchored virtual
/// clock `(1_700_000_000_000_000_000, 1_000_000, 1_000)`, default scripted stdin/proc
/// entries, and optional line-based fixture overrides from `spec_path`.
pub fn build_mock_port_host(
    caps: PortCaps,
    spec_path: Option<&Path>,
) -> Result<MockPortHost, DriverError> {
    let mut host = MockPortHost::new(caps)
        .with_clock(1_700_000_000_000_000_000, 1_000_000, 1_000)
        .with_stdin("mock-line-1\nmock-line-2\n");
    host.proc_mut().script_run(
        "/bin/echo",
        vec!["hello".to_owned()],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: b"hello\n".to_vec(),
            stderr: Vec::new(),
        },
    );
    let Some(path) = spec_path else {
        return Ok(host);
    };
    let text = crate::workspace_fs::read_to_string_nofollow(path).map_err(io_err)?;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        host = apply_mock_spec_line(host, trimmed)?;
    }
    Ok(host)
}

fn apply_mock_spec_line(mut host: MockPortHost, line: &str) -> Result<MockPortHost, DriverError> {
    let Some((key, val)) = line.split_once('=') else {
        return Err(DriverError::Runtime(format!(
            "invalid mock port spec line (expected key=value): `{line}`"
        )));
    };
    if key == "stdin" {
        let unescaped = val.replace("\\n", "\n");
        return Ok(host.with_stdin(&unescaped));
    }
    if key == "clock" {
        let parts: Vec<&str> = val.split(',').collect();
        if parts.len() != 3 {
            return Err(DriverError::Runtime(format!(
                "invalid mock clock spec `{val}` (expected wall,mono,step)"
            )));
        }
        let wall: u64 = parts[0]
            .parse()
            .map_err(|_| DriverError::Runtime(format!("invalid clock wall `{}`", parts[0])))?;
        let mono: u64 = parts[1]
            .parse()
            .map_err(|_| DriverError::Runtime(format!("invalid clock mono `{}`", parts[1])))?;
        let step: u64 = parts[2]
            .parse()
            .map_err(|_| DriverError::Runtime(format!("invalid clock step `{}`", parts[2])))?;
        return Ok(host.with_clock(wall, mono, step));
    }
    if let Some(fpath) = key.strip_prefix("file:") {
        let content = val.replace("\\n", "\n");
        return host
            .with_file(fpath, content.as_bytes())
            .map_err(|e| DriverError::Runtime(e.to_string()));
    }
    if let Some(proc_spec) = key.strip_prefix("proc:") {
        let mut split = proc_spec.split('|');
        let exe = split.next().unwrap_or_default();
        let args: Vec<String> = split
            .next()
            .filter(|s| !s.is_empty())
            .map_or_else(Vec::new, |s| s.split(',').map(str::to_owned).collect());
        let mut out_parts = val.splitn(3, '|');
        let status: i32 = out_parts
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| DriverError::Runtime(format!("invalid proc status in `{line}`")))?;
        let stdout = out_parts
            .next()
            .unwrap_or_default()
            .replace("\\n", "\n")
            .into_bytes();
        let stderr = out_parts
            .next()
            .unwrap_or_default()
            .replace("\\n", "\n")
            .into_bytes();
        host.proc_mut().script_run(
            exe,
            args,
            RunOutput {
                status: if status == 0 {
                    ProcStatus::Ok
                } else {
                    ProcStatus::Exit(
                        ExitCode::from_raw(status).unwrap_or_else(|| ExitCode::from_u8(1)),
                    )
                },
                stdout,
                stderr,
            },
        );
        return Ok(host);
    }
    Err(DriverError::Runtime(format!(
        "unknown mock port spec key `{key}`"
    )))
}

#[cfg(test)]
#[path = "manifest_caps_tests.rs"]
mod tests;

/// Extracts explicit FFI static-constructor waiver library names from `zed.manifest` options
/// (`waive_ffi_ctors=<lib>` or `allow_ffi_ctor=<lib>`).
#[must_use]
pub fn parse_manifest_ffi_ctor_waivers(options: &[String]) -> BTreeSet<String> {
    let mut waived = BTreeSet::new();
    for raw in options {
        let entry = raw.trim();
        let lib = entry
            .strip_prefix("waive_ffi_ctors=")
            .or_else(|| entry.strip_prefix("allow_ffi_ctor="));
        if let Some(name) = lib.map(str::trim).filter(|n| !n.is_empty()) {
            waived.insert(name.to_owned());
        }
    }
    waived
}

/// Audits raw native library bytes for forbidden static constructors/destructors under
/// `isolated` (`isolate: true`) and optional `zed.manifest` waivers.
pub fn audit_foreign_native_bytes(
    lib_name: &str,
    bytes: &[u8],
    isolated: bool,
    manifest: Option<&PackageManifest>,
) -> Result<zed_codegen::ffi_call::CtorAuditReport, DriverError> {
    let waived_libs = manifest
        .map(|m| parse_manifest_ffi_ctor_waivers(&m.options))
        .unwrap_or_default();
    let policy = zed_codegen::ffi_call::CtorAuditPolicy {
        isolated,
        waived_libs,
    };
    zed_codegen::ffi_call::audit_ffi_library_bytes(lib_name, bytes, &policy)
        .map_err(|e| DriverError::Codegen(zed_codegen::CodegenError::Link(e.to_string())))
}

/// Audits a native library on disk for forbidden static constructors/destructors under
/// `isolated` (`isolate: true`) and optional `zed.manifest` waivers.
pub fn audit_foreign_native_library(
    path: &Path,
    isolated: bool,
    manifest: Option<&PackageManifest>,
) -> Result<zed_codegen::ffi_call::CtorAuditReport, DriverError> {
    let waived_libs = manifest
        .map(|m| parse_manifest_ffi_ctor_waivers(&m.options))
        .unwrap_or_default();
    let policy = zed_codegen::ffi_call::CtorAuditPolicy {
        isolated,
        waived_libs,
    };
    zed_codegen::ffi_call::audit_ffi_library_path(path, &policy)
        .map_err(|e| DriverError::Codegen(zed_codegen::CodegenError::Link(e.to_string())))
}
