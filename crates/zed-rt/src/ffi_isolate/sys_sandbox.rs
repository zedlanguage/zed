//! Isolated Linux kernel sandbox application (`PR_SET_DUMPABLE = 0`, `setrlimit`,
//! `PR_SET_NO_NEW_PRIVS`, Landlock ABI 1–6 rulesets, and `seccomp-bpf` filters).

use std::ffi::{CString, c_char, c_int, c_long, c_ulong, c_void};
use std::fs::File;
use std::io;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

use crate::ffi_handle::FailureAtom;

use super::config::{LauncherMode, SandboxEnforcement, SandboxReport};
use super::error::IsolateFailure;
use super::sandbox::{
    BpfInsn, CompiledLandlockPlan, CompiledSandboxPolicy, LANDLOCK_FILE_ONLY_MASK,
    LandlockPathRule, landlock_fs_mask_for_abi,
};
use super::sys_linux::{check_rc, check_rc_bool, check_rc_unit};

const PR_GET_DUMPABLE: c_int = 3;
const PR_SET_DUMPABLE: c_int = 4;
const PR_SET_SECCOMP: c_int = 22;
const PR_SET_NO_NEW_PRIVS: c_int = 38;
const SECCOMP_MODE_FILTER: c_ulong = 2;

const RLIMIT_CPU: c_int = 0;
const RLIMIT_AS: c_int = 9;
const O_CLOEXEC: c_int = 0x0008_0000;
const O_PATH: c_int = 0x0020_0000;
const ENOENT: i32 = 2;

const SYS_LANDLOCK_CREATE_RULESET: c_long = 444;
const SYS_LANDLOCK_ADD_RULE: c_long = 445;
const SYS_LANDLOCK_RESTRICT_SELF: c_long = 446;
const LANDLOCK_CREATE_RULESET_VERSION: c_ulong = 1;
const LANDLOCK_RULE_PATH_BENEATH: c_ulong = 1;
const LANDLOCK_RULE_NET_PORT: c_ulong = 2;

#[repr(C)]
#[derive(Clone, Copy)]
struct RLimit {
    rlim_cur: u64,
    rlim_max: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct SockFprog {
    len: u16,
    _pad: [u16; 3],
    filter: *const BpfInsn,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(super) struct LandlockRulesetAttr {
    pub(super) handled_access_fs: u64,
    pub(super) handled_access_net: u64,
    pub(super) scoped: u64,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
struct LandlockPathBeneathAttr {
    allowed_access: u64,
    parent_fd: c_int,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct LandlockNetPortAttr {
    allowed_access: u64,
    port: u64,
}

const _: () = {
    assert!(std::mem::size_of::<RLimit>() == 16);
    assert!(std::mem::size_of::<SockFprog>() == 16);
    assert!(std::mem::size_of::<LandlockRulesetAttr>() == 24);
    assert!(std::mem::size_of::<LandlockPathBeneathAttr>() == 12);
    assert!(std::mem::size_of::<LandlockNetPortAttr>() == 16);
};

#[expect(
    unsafe_code,
    reason = "declaring Linux prctl, rlimit, open, and syscall symbols for child sandboxing"
)]
unsafe extern "C" {
    fn prctl(option: c_int, arg2: c_ulong, arg3: c_ulong, arg4: c_ulong, arg5: c_ulong) -> c_int;
    fn getrlimit(resource: c_int, rlim: *mut RLimit) -> c_int;
    fn setrlimit(resource: c_int, rlim: *const RLimit) -> c_int;
    fn open(path: *const c_char, flags: c_int, ...) -> c_int;
    fn syscall(num: c_long, ...) -> c_long;
}

pub(super) fn clamp_landlock_abi(rc: c_long) -> u32 {
    if rc <= 0 { 0 } else { (rc as u32).min(6) }
}

/// Probes the running Linux kernel's Landlock ABI version (`0` if unavailable, `1..=6` clamped).
#[must_use]
pub fn probe_landlock_abi() -> u32 {
    #[expect(
        unsafe_code,
        reason = "querying Linux landlock_create_ruleset(NULL, 0, VERSION) ABI level"
    )]
    // SAFETY: Passing NULL attr and size 0 with `LANDLOCK_CREATE_RULESET_VERSION` is read-only.
    let rc = unsafe {
        syscall(
            SYS_LANDLOCK_CREATE_RULESET,
            std::ptr::null::<c_void>(),
            0usize,
            LANDLOCK_CREATE_RULESET_VERSION,
        )
    };
    clamp_landlock_abi(rc)
}

/// Lowers `resource` to `min(desired, current_hard_limit)` via `getrlimit` + `setrlimit`.
pub(super) fn apply_one_rlimit(resource: c_int, desired: u64) -> io::Result<()> {
    let mut cur = RLimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    #[expect(
        unsafe_code,
        reason = "reading current POSIX rlimit before lowering ceiling"
    )]
    // SAFETY: `cur` is valid writable stack storage matching Linux `struct rlimit64`.
    check_rc(unsafe { getrlimit(resource, &raw mut cur) } as isize)?;
    let hard = cur.rlim_max.min(desired);
    let next = RLimit {
        rlim_cur: desired.min(hard),
        rlim_max: hard,
    };
    #[expect(
        unsafe_code,
        reason = "lowering child POSIX resource limit via setrlimit"
    )]
    // SAFETY: `next` is valid initialized stack storage and `rlim_cur <= rlim_max <= cur.rlim_max`.
    check_rc_unit(unsafe { setrlimit(resource, &raw const next) } as isize)
}

fn disable_dumpable() -> bool {
    #[expect(
        unsafe_code,
        reason = "disabling child dumpability and verifying PR_GET_DUMPABLE"
    )]
    // SAFETY: `PR_SET_DUMPABLE` and `PR_GET_DUMPABLE` take integer arguments only.
    let combined =
        unsafe { prctl(PR_SET_DUMPABLE, 0, 0, 0, 0) | prctl(PR_GET_DUMPABLE, 0, 0, 0, 0) };
    combined == 0
}

/// Applies `PR_SET_DUMPABLE = 0`, `RLIMIT_AS`/`RLIMIT_CPU`, `PR_SET_NO_NEW_PRIVS`,
/// Landlock ABI 1–6 ruleset, and `seccomp-bpf` filter inside the isolated child worker.
pub(super) fn apply_child_sandbox(
    policy: &CompiledSandboxPolicy,
    launcher_used: LauncherMode,
) -> Result<SandboxReport, IsolateFailure> {
    let strict = policy.enforcement == SandboxEnforcement::Strict;
    let dumpable_disabled = !policy.dumpable_zero || disable_dumpable();
    let as_ok = apply_one_rlimit(RLIMIT_AS, policy.rlimit_as).is_ok();
    let cpu_ok = apply_one_rlimit(RLIMIT_CPU, policy.rlimit_cpu).is_ok();
    let rlimits_applied = as_ok & cpu_ok;
    #[expect(
        unsafe_code,
        reason = "enabling PR_SET_NO_NEW_PRIVS before Landlock and seccomp"
    )]
    // SAFETY: `PR_SET_NO_NEW_PRIVS` with `(1, 0, 0, 0)` is standard Linux unprivileged prctl.
    let no_new_privs_applied = unsafe { prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) == 0 };
    verify_sandbox_preconditions(
        strict,
        policy.dumpable_zero,
        dumpable_disabled,
        rlimits_applied,
        no_new_privs_applied,
    )?;

    let landlock_abi_detected = probe_landlock_abi();
    verify_landlock_net_abi(
        strict,
        !policy.landlock.net_port_rules.is_empty(),
        landlock_abi_detected,
    )?;
    let landlock_enforced = check_sandbox_step(
        strict,
        "landlock",
        apply_landlock_ruleset(&policy.landlock, landlock_abi_detected, strict),
    )?;
    let seccomp_enforced = check_sandbox_step(
        strict,
        "seccomp",
        apply_seccomp_filter(&policy.seccomp.insns),
    )?;
    finalize_sandbox_report(
        strict,
        SandboxReport {
            dumpable_disabled,
            rlimits_applied,
            no_new_privs_applied,
            landlock_abi_detected,
            landlock_enforced,
            seccomp_enforced,
            launcher_used,
        },
    )
}

pub(super) fn finalize_sandbox_report(
    strict: bool,
    report: SandboxReport,
) -> Result<SandboxReport, IsolateFailure> {
    require_if_strict(
        strict,
        report.landlock_enforced,
        "landlock",
        "Landlock LSM unavailable or unenforced under Strict mode",
    )?;
    require_if_strict(
        strict,
        report.seccomp_enforced,
        "seccomp",
        "seccomp-bpf filter unenforced under Strict mode",
    )?;
    Ok(report)
}

pub(super) fn verify_sandbox_preconditions(
    strict: bool,
    dumpable_zero: bool,
    dumpable_disabled: bool,
    rlimits_applied: bool,
    no_new_privs_applied: bool,
) -> Result<(), IsolateFailure> {
    require_if_strict(
        strict && dumpable_zero,
        dumpable_disabled,
        "dumpable",
        "PR_SET_DUMPABLE=0 failed",
    )?;
    require_if_strict(
        strict,
        rlimits_applied,
        "rlimit",
        "setrlimit(RLIMIT_AS/RLIMIT_CPU) failed",
    )?;
    require_if_strict(
        strict,
        no_new_privs_applied,
        "no_new_privs",
        "PR_SET_NO_NEW_PRIVS failed",
    )
}

pub(super) fn verify_landlock_net_abi(
    strict: bool,
    has_net_port_rules: bool,
    detected_abi: u32,
) -> Result<(), IsolateFailure> {
    require_if_strict(
        strict && has_net_port_rules,
        detected_abi >= 4,
        "landlock",
        "Landlock ABI < 4 cannot enforce net_port_rules under Strict mode",
    )
}

pub(super) fn require_if_strict(
    enforce: bool,
    ok: bool,
    mechanism: &'static str,
    detail: &str,
) -> Result<(), IsolateFailure> {
    if enforce && !ok {
        return Err(IsolateFailure::SandboxViolation {
            mechanism,
            detail: detail.to_owned(),
            atom: FailureAtom::Lost,
        });
    }
    Ok(())
}

pub(super) fn check_sandbox_step(
    strict: bool,
    mechanism: &'static str,
    res: io::Result<bool>,
) -> Result<bool, IsolateFailure> {
    match res {
        Ok(enforced) => Ok(enforced),
        Err(err) if strict => Err(IsolateFailure::SandboxViolation {
            mechanism,
            detail: err.to_string(),
            atom: FailureAtom::Lost,
        }),
        Err(_) => Ok(false),
    }
}

pub(super) fn landlock_attr_size(eff_abi: u32) -> usize {
    if eff_abi >= 6 {
        24
    } else if eff_abi >= 4 {
        16
    } else {
        8
    }
}

pub(super) fn build_landlock_ruleset_attr(
    plan: &CompiledLandlockPlan,
    detected_abi: u32,
) -> Option<(u32, LandlockRulesetAttr, usize)> {
    let eff_abi = plan.abi.min(detected_abi);
    if eff_abi == 0 {
        return None;
    }
    let handled_access_fs = plan.handled_access_fs & landlock_fs_mask_for_abi(eff_abi);
    let handled_access_net = if eff_abi >= 4 {
        plan.handled_access_net
    } else {
        0
    };
    let scoped = if eff_abi >= 6 { plan.scoped } else { 0 };
    if handled_access_fs == 0 && handled_access_net == 0 && scoped == 0 {
        return None;
    }
    let attr = LandlockRulesetAttr {
        handled_access_fs,
        handled_access_net,
        scoped,
    };
    Some((eff_abi, attr, landlock_attr_size(eff_abi)))
}

pub(super) fn compute_path_access_mask(is_dir: bool, rule_access: u64, handled_fs: u64) -> u64 {
    if is_dir {
        rule_access & handled_fs
    } else {
        rule_access & LANDLOCK_FILE_ONLY_MASK & handled_fs
    }
}

pub(super) fn apply_landlock_ruleset(
    plan: &CompiledLandlockPlan,
    detected_abi: u32,
    strict: bool,
) -> io::Result<bool> {
    let Some((eff_abi, attr, attr_size)) = build_landlock_ruleset_attr(plan, detected_abi) else {
        return Ok(false);
    };
    #[expect(unsafe_code, reason = "creating Linux Landlock ruleset fd via syscall")]
    // SAFETY: `attr` is initialized stack storage and `attr_size <= size_of::<LandlockRulesetAttr>()`.
    let rs_raw = unsafe {
        syscall(
            SYS_LANDLOCK_CREATE_RULESET,
            &raw const attr,
            attr_size,
            0 as c_ulong,
        )
    };
    let rs_fd = check_rc(rs_raw as isize)? as c_int;
    #[expect(
        unsafe_code,
        reason = "wrapping freshly created Landlock ruleset fd in OwnedFd"
    )]
    // SAFETY: `rs_fd` is a uniquely owned valid ruleset fd.
    let rs_owned = unsafe { OwnedFd::from_raw_fd(rs_fd) };
    let rs_arg = c_long::from(rs_owned.as_raw_fd());
    for rule in &plan.path_rules {
        match add_landlock_path_rule(&rs_owned, rule, attr.handled_access_fs) {
            Ok(()) => {}
            Err(err) if !strict && err.raw_os_error() == Some(ENOENT) => {}
            Err(err) => return Err(err),
        }
    }
    if eff_abi >= 4 && attr.handled_access_net != 0 {
        for nr in &plan.net_port_rules {
            let nattr = LandlockNetPortAttr {
                allowed_access: nr.access_net & attr.handled_access_net,
                port: u64::from(nr.port),
            };
            #[expect(unsafe_code, reason = "adding LANDLOCK_RULE_NET_PORT rule to ruleset")]
            // SAFETY: `rs_arg` is a valid widened ruleset fd and `nattr` is initialized stack storage.
            check_rc(unsafe {
                syscall(
                    SYS_LANDLOCK_ADD_RULE,
                    rs_arg,
                    LANDLOCK_RULE_NET_PORT,
                    &raw const nattr,
                    0 as c_ulong,
                )
            } as isize)?;
        }
    }
    #[expect(
        unsafe_code,
        reason = "enforcing compiled Landlock ruleset on child thread"
    )]
    // SAFETY: `rs_arg` is a valid widened Landlock ruleset fd and `NO_NEW_PRIVS` is already set.
    check_rc_bool(unsafe { syscall(SYS_LANDLOCK_RESTRICT_SELF, rs_arg, 0 as c_ulong) } as isize)
}

fn add_landlock_path_rule(
    rs_owned: &OwnedFd,
    rule: &LandlockPathRule,
    handled_fs: u64,
) -> io::Result<()> {
    let Ok(cpath) = CString::new(rule.path.as_str()) else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "NUL in Landlock path",
        ));
    };
    #[expect(
        unsafe_code,
        reason = "opening Landlock rule path with O_PATH | O_CLOEXEC"
    )]
    // SAFETY: `cpath` is a valid NUL-terminated C string.
    let p_fd = check_rc(unsafe { open(cpath.as_ptr(), O_PATH | O_CLOEXEC) } as isize)? as c_int;
    #[expect(unsafe_code, reason = "wrapping O_PATH descriptor in RAII File")]
    // SAFETY: `p_fd` is a freshly opened uniquely owned `O_PATH` descriptor.
    let p_file = unsafe { File::from_raw_fd(p_fd) };
    // Query file type directly on the opened `O_PATH` descriptor (zero path TOCTOU, fail-closed).
    let is_dir = p_file.metadata()?.is_dir();
    let mask = compute_path_access_mask(is_dir, rule.access_fs, handled_fs);
    if mask == 0 {
        return Ok(());
    }
    let pattr = LandlockPathBeneathAttr {
        allowed_access: mask,
        parent_fd: p_file.as_raw_fd(),
    };
    let rs_arg = c_long::from(rs_owned.as_raw_fd());
    #[expect(
        unsafe_code,
        reason = "adding LANDLOCK_RULE_PATH_BENEATH rule to ruleset"
    )]
    // SAFETY: `rs_arg` is a valid widened ruleset fd and `pattr.parent_fd` is open in `p_file`.
    check_rc_unit(unsafe {
        syscall(
            SYS_LANDLOCK_ADD_RULE,
            rs_arg,
            LANDLOCK_RULE_PATH_BENEATH,
            &raw const pattr,
            0 as c_ulong,
        )
    } as isize)
}

pub(super) fn apply_seccomp_filter(insns: &[BpfInsn]) -> io::Result<bool> {
    let Ok(len) = u16::try_from(insns.len()) else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "seccomp filter too large",
        ));
    };
    let prog = SockFprog {
        len,
        _pad: [0; 3],
        filter: insns.as_ptr(),
    };
    #[expect(
        unsafe_code,
        reason = "installing verified cBPF seccomp filter on child process"
    )]
    // SAFETY: `prog` points to `insns` live for `prctl`, and `NO_NEW_PRIVS` is already set.
    check_rc_bool(unsafe {
        prctl(
            PR_SET_SECCOMP,
            SECCOMP_MODE_FILTER,
            (&raw const prog) as c_ulong,
            0,
            0,
        )
    } as isize)
}
