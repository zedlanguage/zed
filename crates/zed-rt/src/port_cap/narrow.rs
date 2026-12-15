//! Capability builders, runtime checks, and exact intersectional narrowing
//! on [`PortCaps`] (`R5-01a/net-proc`, `design/03-06 §6.10`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};

use super::grants::{NetGrant, ProcGrant, validate_env_name};
use super::{PortCaps, PortError, check_flag, normalize_port_path};

pub(super) fn is_protected_manifest_basename(name: &str) -> bool {
    matches!(name, "zed.manifest" | "zed.pins")
}

pub(super) fn is_protected_manifest_write(norm: &str, grants: &BTreeSet<String>) -> bool {
    let base = norm.rsplit('/').next().unwrap_or(norm);
    is_protected_manifest_basename(base) && !grants.contains(norm)
}

pub(crate) fn pre_canonicalize_grants(grants: &BTreeSet<String>) -> Vec<PathBuf> {
    grants
        .iter()
        .filter_map(|g| canonicalize_grant(g))
        .collect()
}

pub(super) fn parent_or_dot(p: &Path) -> &Path {
    p.parent()
        .filter(|par| !par.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
}

fn canonicalize_grant(grant: &str) -> Option<PathBuf> {
    if let Ok(canon) = std::fs::canonicalize(grant) {
        return Some(canon);
    }
    let p = Path::new(grant);
    let name = p.file_name()?;
    Some(std::fs::canonicalize(parent_or_dot(p)).ok()?.join(name))
}

/// Checks `resolved` exclusively against startup-pinned canonical grant roots.
pub(crate) fn grants_contain_canonical(cached: &[PathBuf], resolved: &Path) -> bool {
    cached.iter().any(|g| resolved.starts_with(g))
}

pub(super) fn grants_allow_write_target(cached: &[PathBuf], resolved: &Path) -> bool {
    let is_protected = resolved
        .file_name()
        .and_then(|n| n.to_str())
        .is_some_and(is_protected_manifest_basename);
    if is_protected {
        cached.iter().any(|g| g == resolved)
    } else {
        grants_contain_canonical(cached, resolved)
    }
}

pub(super) fn path_covered_by_set(target: &str, grants: &BTreeSet<String>) -> bool {
    if target.is_empty() {
        return false;
    }
    if grants.contains(target) {
        return true;
    }
    if target.starts_with('/') {
        if grants.contains("/") {
            return true;
        }
    } else if grants.contains(".") {
        return true;
    }
    let mut prefix = target;
    while let Some(slash) = prefix.rfind('/') {
        if slash == 0 {
            break;
        }
        prefix = &prefix[..slash];
        if grants.contains(prefix) {
            return true;
        }
    }
    false
}

fn intersect_path_sets(a: &BTreeSet<String>, b: &BTreeSet<String>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for p in a {
        if path_covered_by_set(p, b) {
            out.insert(p.clone());
        }
    }
    for q in b {
        if path_covered_by_set(q, a) {
            out.insert(q.clone());
        }
    }
    out
}

fn intersect_net_grants(a: &BTreeSet<NetGrant>, b: &BTreeSet<NetGrant>) -> BTreeSet<NetGrant> {
    let mut out = BTreeSet::new();
    for ga in a {
        for gb in b {
            if let Some(narrowed) = ga.intersect(gb) {
                out.insert(narrowed);
            }
        }
    }
    out
}

fn intersect_proc_grants(a: &BTreeSet<ProcGrant>, b: &BTreeSet<ProcGrant>) -> BTreeSet<ProcGrant> {
    let mut out = BTreeSet::new();
    let mut ia = a.iter().peekable();
    let mut ib = b.iter().peekable();
    while let (Some(&ga), Some(&gb)) = (ia.peek(), ib.peek()) {
        match ga.executable.cmp(&gb.executable) {
            std::cmp::Ordering::Less => {
                let _ = ia.next();
            }
            std::cmp::Ordering::Greater => {
                let _ = ib.next();
            }
            std::cmp::Ordering::Equal => {
                let exe = ga.executable.as_str();
                let mut run_a = Vec::new();
                while let Some(&next) = ia.peek()
                    && next.executable == exe
                {
                    run_a.push(next);
                    let _ = ia.next();
                }
                let mut run_b = Vec::new();
                while let Some(&next) = ib.peek()
                    && next.executable == exe
                {
                    run_b.push(next);
                    let _ = ib.next();
                }
                for xa in &run_a {
                    for xb in &run_b {
                        if let Some(narrowed) = xa.intersect(xb) {
                            out.insert(narrowed);
                        }
                    }
                }
            }
        }
    }
    out
}

impl PortCaps {
    /// Sets structured `log` write capability.
    #[must_use]
    pub fn with_log(mut self, allow: bool) -> Self {
        self.log = allow;
        self
    }

    /// Sets hardware PMU & heap telemetry capability (never granted to `@pure` or `@cryptosafe`).
    #[must_use]
    pub fn with_pmu(mut self, allow: bool) -> Self {
        self.pmu = allow;
        self
    }

    /// Sets POSIX `signal` port capability (default-deny).
    #[must_use]
    pub fn with_signal(mut self, allow: bool) -> Self {
        self.signal = allow;
        self
    }

    /// Grants access to environment variable `name` (default-deny).
    pub fn allow_env(mut self, name: &str) -> Result<Self, PortError> {
        self.env_vars.insert(validate_env_name(name)?);
        Ok(self)
    }

    /// Grants outbound TCP/UDP connect/send capability matching `grant`.
    #[must_use]
    pub fn allow_net_connect(mut self, grant: NetGrant) -> Self {
        self.net_connect.insert(grant);
        self
    }

    /// Grants local TCP listen / UDP bind capability matching `grant`.
    #[must_use]
    pub fn allow_net_listen(mut self, grant: NetGrant) -> Self {
        self.net_listen.insert(grant);
        self
    }

    /// Grants child process spawning matching `grant`.
    #[must_use]
    pub fn allow_proc_spawn(mut self, grant: ProcGrant) -> Self {
        self.proc_spawn.insert(grant);
        self
    }

    /// Validates structured `log` permission.
    pub fn check_log(&self) -> Result<(), PortError> {
        check_flag(self.log, "log")
    }

    /// Validates hardware PMU & heap telemetry permission.
    pub fn check_pmu(&self) -> Result<(), PortError> {
        check_flag(self.pmu, "pmu")
    }

    /// Validates environment variable read permission for `name`.
    pub fn check_env(&self, name: &str) -> Result<(), PortError> {
        let valid = validate_env_name(name)?;
        if self.env_vars.contains(&valid) {
            Ok(())
        } else {
            Err(PortError::PermissionDenied {
                capability: "env",
                target: valid,
            })
        }
    }

    /// Validates outbound network connect/send permission for `addr`.
    pub fn check_net_connect(&self, addr: SocketAddr) -> Result<(), PortError> {
        if self.net_connect.iter().any(|g| g.matches_addr(addr)) {
            Ok(())
        } else {
            Err(PortError::PermissionDenied {
                capability: "net.connect",
                target: addr.to_string(),
            })
        }
    }

    /// Validates outbound network connect permission for `(host, port)`.
    pub fn check_net_connect_host(&self, host: &str, port: u16) -> Result<(), PortError> {
        if self
            .net_connect
            .iter()
            .any(|g| g.matches_host_port(host, port))
        {
            Ok(())
        } else {
            Err(PortError::PermissionDenied {
                capability: "net.connect",
                target: format!("{host}:{port}"),
            })
        }
    }

    /// Validates local network bind/listen permission for `addr`.
    pub fn check_net_listen(&self, addr: SocketAddr) -> Result<(), PortError> {
        if self.net_listen.iter().any(|g| g.matches_addr(addr)) {
            Ok(())
        } else {
            Err(PortError::PermissionDenied {
                capability: "net.listen",
                target: addr.to_string(),
            })
        }
    }

    /// Validates child process spawn permission for `executable` and all requested `env_keys`.
    pub fn check_proc_spawn(
        &self,
        executable: &str,
        env_keys: &[&str],
    ) -> Result<String, PortError> {
        let norm = normalize_port_path(executable)?;
        if !norm.starts_with('/') || norm == "/" {
            return Err(PortError::InvalidPath {
                path: executable.to_owned(),
            });
        }
        for &key in env_keys {
            validate_env_name(key)?;
        }
        let matching_grants: Vec<&ProcGrant> = self
            .proc_spawn
            .iter()
            .filter(|g| g.executable == norm)
            .collect();
        if matching_grants.is_empty() {
            return Err(PortError::PermissionDenied {
                capability: "proc.spawn",
                target: norm,
            });
        }
        let env_ok = matching_grants
            .iter()
            .any(|g| env_keys.iter().all(|k| g.allowed_env.contains(*k)));
        if !env_ok {
            return Err(PortError::PermissionDenied {
                capability: "proc.env",
                target: format!("{norm} ({})", env_keys.join(",")),
            });
        }
        Ok(norm)
    }

    /// Exact intersectional capability narrowing (`design/03-06 §6.10`).
    ///
    /// Guarantees child capabilities can never widen parent grants along any axis
    /// (stdio, clock, log, filesystem prefixes, network CIDRs/ports, process grants, env vars).
    #[must_use]
    pub fn intersect(&self, other: &Self) -> Self {
        Self {
            stdin: self.stdin && other.stdin,
            stdout: self.stdout && other.stdout,
            stderr: self.stderr && other.stderr,
            clock: self.clock && other.clock,
            read_paths: intersect_path_sets(&self.read_paths, &other.read_paths),
            write_paths: intersect_path_sets(&self.write_paths, &other.write_paths),
            net_connect: intersect_net_grants(&self.net_connect, &other.net_connect),
            net_listen: intersect_net_grants(&self.net_listen, &other.net_listen),
            proc_spawn: intersect_proc_grants(&self.proc_spawn, &other.proc_spawn),
            env_vars: self
                .env_vars
                .intersection(&other.env_vars)
                .cloned()
                .collect(),
            log: self.log && other.log,
            pmu: self.pmu && other.pmu,
            signal: self.signal && other.signal,
        }
    }
}
