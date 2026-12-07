//! Regression tests for strict Landlock ABI `>= 3` (`LANDLOCK_ACCESS_FS_TRUNCATE`)
//! enforcement when filesystem path restrictions are active, plus seccomp
//! verification that path-based `truncate` syscalls remain denied.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::ffi_isolate::{
    AUDIT_ARCH_AARCH64, AUDIT_ARCH_X86_64, IsolateConfig, IsolateFailure, SECCOMP_RET_ERRNO_EPERM,
    SandboxEnforcement, SeccompArch, compile_sandbox_policy, compile_seccomp_filter,
    verify_and_eval_seccomp_bpf,
};

type TestRes = Result<(), Box<dyn Error>>;

const LANDLOCK_ACCESS_FS_TRUNCATE: u64 = 1 << 14;

#[test]
fn strict_sandbox_rejects_landlock_abi_below_3_when_fs_paths_restricted() -> TestRes {
    let mut read_strict = IsolateConfig::new("libdemo");
    read_strict.restrict.enforcement = SandboxEnforcement::Strict;
    read_strict.restrict.read_paths = vec!["/etc/hosts".to_owned()];

    for low_abi in [1, 2] {
        let err = compile_sandbox_policy(&read_strict, low_abi);
        assert!(
            matches!(
                &err,
                Err(IsolateFailure::SandboxViolation {
                    mechanism: "landlock",
                    detail,
                    ..
                }) if detail.contains("TRUNCATE")
            ),
            "Strict read_paths must reject Landlock ABI {low_abi}, got {err:?}"
        );
    }

    let mut write_strict = IsolateConfig::new("libdemo");
    write_strict.restrict.enforcement = SandboxEnforcement::Strict;
    write_strict.restrict.write_paths = vec!["/tmp/out".to_owned()];

    for low_abi in [1, 2] {
        let err = compile_sandbox_policy(&write_strict, low_abi);
        assert!(
            matches!(
                &err,
                Err(IsolateFailure::SandboxViolation {
                    mechanism: "landlock",
                    detail,
                    ..
                }) if detail.contains("TRUNCATE")
            ),
            "Strict write_paths must reject Landlock ABI {low_abi}, got {err:?}"
        );
    }

    // Positive controls: ABI >= 3 enforces TRUNCATE and succeeds for both read & write paths.
    let read_pol = compile_sandbox_policy(&read_strict, 3)?;
    assert_ne!(
        read_pol.landlock.handled_access_fs & LANDLOCK_ACCESS_FS_TRUNCATE,
        0
    );
    let write_pol = compile_sandbox_policy(&write_strict, 3)?;
    assert_ne!(
        write_pol.landlock.handled_access_fs & LANDLOCK_ACCESS_FS_TRUNCATE,
        0
    );
    Ok(())
}

#[test]
fn strict_without_fs_paths_and_best_effort_still_allow_abi_2_and_seccomp_denies_truncate() -> TestRes
{
    let mut strict_no_paths = IsolateConfig::new("libdemo");
    strict_no_paths.restrict.enforcement = SandboxEnforcement::Strict;
    for abi in [1, 2, 3] {
        let pol = compile_sandbox_policy(&strict_no_paths, abi)?;
        assert!(pol.landlock.path_rules.is_empty());
    }

    let mut best_effort_read = IsolateConfig::new("libdemo");
    best_effort_read.restrict.enforcement = SandboxEnforcement::BestEffort;
    best_effort_read.restrict.read_paths = vec!["/etc/hosts".to_owned()];
    let pol = compile_sandbox_policy(&best_effort_read, 2)?;
    assert_eq!(pol.landlock.abi, 2);

    // Path-based `truncate` syscall (x86_64 nr 76, aarch64 nr 45) must remain EPERM.
    let x86_filter = compile_seccomp_filter(&strict_no_paths, SeccompArch::X86_64)?;
    assert_eq!(
        verify_and_eval_seccomp_bpf(&x86_filter, AUDIT_ARCH_X86_64, 76)?,
        SECCOMP_RET_ERRNO_EPERM
    );
    let arm_filter = compile_seccomp_filter(&strict_no_paths, SeccompArch::Aarch64)?;
    assert_eq!(
        verify_and_eval_seccomp_bpf(&arm_filter, AUDIT_ARCH_AARCH64, 45)?,
        SECCOMP_RET_ERRNO_EPERM
    );
    Ok(())
}
