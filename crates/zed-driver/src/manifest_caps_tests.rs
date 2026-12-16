//! Unit tests for `manifest_caps`: capability grant translation, `MainLimits`
//! option parsing, workspace policy fallback (`package_root = None`), and
//! `MockPortHost` fixture spec parsing & error paths.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_diag::DiagBag;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_resolve::{Capability, GrantEntry, PackageManifest, UnitGraph, UnitId};
use zed_rt::{PortCaps, RtPortHost};
use zed_span::{FileId, SourceMap, Span};
use zed_syntax::parse_module;

use super::{
    apply_capability_grant, apply_mock_spec_line, build_mock_port_host, default_cli_caps,
    derive_manifest_runtime_policy, derive_workspace_runtime_policy, parse_manifest_limits,
};
use crate::unit_link::CompiledWorkspace;
use crate::workspace_loader::{LoadedUnit, LoadedWorkspace};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[test]
fn apply_capability_grant_and_manifest_limits_cover_all_branches() {
    let mut caps = PortCaps::deny_all();
    let missing_root = Path::new("/nonexistent_zed_manifest_root_cov_check");
    let empty_root = Path::new("");

    caps = apply_capability_grant(caps, &Capability::Named("stdio".to_owned()), missing_root);
    assert!(caps.stdin && caps.stdout && caps.stderr);

    let mut caps_main = PortCaps::deny_all();
    caps_main = apply_capability_grant(
        caps_main,
        &Capability::Port("MainArgs".to_owned()),
        missing_root,
    );
    assert!(caps_main.stdin && caps_main.stdout && caps_main.stderr);

    caps_main = apply_capability_grant(
        caps_main,
        &Capability::Port("Clock".to_owned()),
        missing_root,
    );
    assert!(caps_main.clock);

    caps_main = apply_capability_grant(
        caps_main,
        &Capability::Named("log".to_owned()),
        missing_root,
    );
    assert!(caps_main.log);

    let mut caps_log_port = PortCaps::deny_all();
    caps_log_port = apply_capability_grant(
        caps_log_port,
        &Capability::Port("Log".to_owned()),
        missing_root,
    );
    assert!(caps_log_port.log);

    // Files on nonexistent path hits canonicalize fallback; empty path hits allow_read/write Err.
    caps_main = apply_capability_grant(
        caps_main,
        &Capability::Port("Files".to_owned()),
        missing_root,
    );
    assert!(!caps_main.read_paths.is_empty());
    assert!(!caps_main.write_paths.is_empty());
    let empty_files = apply_capability_grant(
        PortCaps::deny_all(),
        &Capability::Port("Files".to_owned()),
        empty_root,
    );
    assert!(empty_files.read_paths.is_empty());

    caps_main = apply_capability_grant(
        caps_main,
        &Capability::Port("Socket".to_owned()),
        missing_root,
    );
    assert!(!caps_main.net_connect.is_empty() && !caps_main.net_listen.is_empty());

    caps_main = apply_capability_grant(
        caps_main,
        &Capability::Port("Process".to_owned()),
        missing_root,
    );
    assert!(!caps_main.proc_spawn.is_empty());

    caps_main = apply_capability_grant(
        caps_main,
        &Capability::Named("env".to_owned()),
        missing_root,
    );
    assert!(!caps_main.env_vars.is_empty());

    // Unknown capability is safely ignored.
    let unchanged = apply_capability_grant(
        PortCaps::deny_all(),
        &Capability::Foreign("c".to_owned()),
        missing_root,
    );
    assert_eq!(unchanged, PortCaps::deny_all());

    // parse_manifest_limits covers all 4 limit keys + invalid/ignored options.
    let limits = parse_manifest_limits(&[
        "max_steps_1234".to_owned(),
        "max_wall_ms_50".to_owned(),
        "max_heap_bytes_65536".to_owned(),
        "max_stack_depth_128".to_owned(),
        "max_steps_notanumber".to_owned(),
        "unrelated_option".to_owned(),
    ]);
    assert_eq!(limits.max_steps, Some(1234));
    assert_eq!(limits.max_wall_ns, Some(50_000_000));
    assert_eq!(limits.max_heap_bytes, Some(65_536));
    assert_eq!(limits.max_stack_depth, Some(128));
}

#[test]
fn derive_manifest_and_workspace_policies_cover_fallback_root() {
    let mut granted_caps = BTreeSet::new();
    granted_caps.insert(Capability::Named("stdio".to_owned()));
    granted_caps.insert(Capability::Port("Clock".to_owned()));
    granted_caps.insert(Capability::Port("Log".to_owned()));
    granted_caps.insert(Capability::Named("env".to_owned()));

    let mut manifest = PackageManifest::default();
    manifest.grants.push(GrantEntry {
        target: vec!["app".to_owned()],
        capabilities: granted_caps,
        span: Span::synthetic(),
    });
    manifest.options.push("max_steps_500".to_owned());

    let pol = derive_manifest_runtime_policy(&manifest, &[vec!["app".to_owned()]], Path::new("."));
    assert!(pol.from_manifest);
    assert!(pol.port_caps.clock && pol.port_caps.log && pol.port_caps.stdin);
    assert_eq!(pol.main_limits.max_steps, Some(500));

    // Workspace with manifest, 1 unit, and package_root == None triggers both map closure and fallback root.
    let mut u_interner = Interner::new();
    let sample_unit = LoadedUnit {
        id: UnitId(0),
        path: vec!["app".to_owned()],
        dotted: "app".to_owned(),
        disk_path: PathBuf::from("app.zed"),
        file_id: FileId(0),
        source: String::new(),
        parsed: parse_module(FileId(0), "", &mut u_interner),
        package_root: PathBuf::from("."),
        is_dependency: false,
        is_prelude: false,
        export_address: Digest::ZERO,
    };
    let loaded = LoadedWorkspace {
        package_root: None,
        manifest: Some(manifest),
        manifest_file_id: None,
        manifest_source: None,
        sources: SourceMap::new(),
        interner: u_interner,
        entry_unit: UnitId(0),
        units: vec![sample_unit],
        dep_roots: BTreeMap::new(),
        dep_manifests: BTreeMap::new(),
        graph: UnitGraph::default(),
        resolved: None,
        compile_order: Vec::new(),
        pin_mismatches: Vec::new(),
        diagnostics: DiagBag::new(),
        syntax_mode: zed_syntax::SyntaxMode::Legacy,
    };
    let ws_with_manifest = CompiledWorkspace {
        workspace: Some(loaded),
        linked_source: None,
        compiled: None,
        diagnostics: DiagBag::new(),
    };
    let ws_pol = derive_workspace_runtime_policy(&ws_with_manifest);
    assert!(ws_pol.from_manifest);
    assert_eq!(ws_pol.main_limits.max_steps, Some(500));

    // Malformed manifest inside a package root must fail closed (deny_all, from_manifest = true).
    let mut loaded_bad = ws_with_manifest.workspace.expect("loaded");
    loaded_bad.package_root = Some(PathBuf::from("/tmp/pkg"));
    loaded_bad.manifest = None;
    let ws_malformed = CompiledWorkspace {
        workspace: Some(loaded_bad),
        linked_source: None,
        compiled: None,
        diagnostics: DiagBag::new(),
    };
    let bad_pol = derive_workspace_runtime_policy(&ws_malformed);
    assert!(bad_pol.from_manifest);
    assert_eq!(bad_pol.port_caps, PortCaps::deny_all());

    // Single-file fallback workspace without manifest.
    let ws_none = CompiledWorkspace {
        workspace: None,
        linked_source: None,
        compiled: None,
        diagnostics: DiagBag::new(),
    };
    let cli_pol = derive_workspace_runtime_policy(&ws_none);
    assert!(!cli_pol.from_manifest);
    assert_eq!(cli_pol.port_caps, default_cli_caps());
}

#[test]
fn build_mock_port_host_and_spec_lines_cover_all_ok_and_error_paths() {
    // Default host with no spec file.
    let caps = default_cli_caps()
        .allow_read("/tmp")
        .expect("allow_read")
        .allow_write("/tmp")
        .expect("allow_write");
    let mut host = build_mock_port_host(caps.clone(), None).expect("default mock host");
    assert_eq!(
        host.stdin_read_line().expect("stdin"),
        Some("mock-line-1".to_owned())
    );

    // Missing spec file triggers io_err.
    assert!(
        build_mock_port_host(
            caps.clone(),
            Some(Path::new("/nonexistent_mock_spec_file.txt"))
        )
        .is_err()
    );

    // Valid spec file with comments, blank lines, stdin, clock, file, proc (exit 0, 7, and invalid 999).
    let tmp_path = std::env::temp_dir().join(format!(
        "zed_mock_spec_cov_{}_{}.txt",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let spec_text = concat!(
        "\n",
        "# comment line\n",
        "stdin=first\\nsecond\\n\n",
        "clock=1000,2000,10\n",
        "file:/tmp/sample.txt=hello\\nworld\n",
        "proc:/bin/echo|hi,there=0|ok_out\\n|ok_err\\n\n",
        "proc:/bin/false=7|out|err\n",
        "proc:/bin/badcode|arg1=999||fallback_exit\n",
    );
    fs::write(&tmp_path, spec_text).expect("write spec");
    let mut configured = build_mock_port_host(caps.clone(), Some(&tmp_path)).expect("load spec");
    let _ = fs::remove_file(&tmp_path);

    assert_eq!(
        configured.stdin_read_line().expect("line"),
        Some("first".to_owned())
    );
    let clk = configured.clock_now().expect("clock");
    assert_eq!(clk.wall_ns, 1000);
    assert_eq!(
        configured.file_read("/tmp/sample.txt").expect("read file"),
        b"hello\nworld"
    );

    // All error branches in apply_mock_spec_line.
    let mk = || build_mock_port_host(caps.clone(), None).expect("host");
    assert!(apply_mock_spec_line(mk(), "no_equals_sign").is_err());
    assert!(apply_mock_spec_line(mk(), "clock=1,2").is_err());
    assert!(apply_mock_spec_line(mk(), "clock=bad,2,3").is_err());
    assert!(apply_mock_spec_line(mk(), "clock=1,bad,3").is_err());
    assert!(apply_mock_spec_line(mk(), "clock=1,2,bad").is_err());
    assert!(apply_mock_spec_line(mk(), "file:=empty_path").is_err());
    assert!(apply_mock_spec_line(mk(), "proc:/bin/echo=not_an_int|out|err").is_err());
    assert!(apply_mock_spec_line(mk(), "unknown_key=val").is_err());
}

#[test]
fn audit_foreign_native_library_covers_manifest_waiver_and_missing_path() {
    use super::audit_foreign_native_library;

    let tmp_path = std::env::temp_dir().join(format!(
        "zed_ffi_ctor_cov_{}_{}.bin",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    // Non-native bytes fail closed on unrecognized format; also exercise manifest Some + missing path Err.
    fs::write(&tmp_path, b"ZED_NON_NATIVE_STUB").expect("write stub");
    let mut manifest = PackageManifest::default();
    manifest.options.push("waive_ffi_ctors=libfoo".to_owned());
    let err_fmt = audit_foreign_native_library(&tmp_path, false, Some(&manifest));
    assert!(err_fmt.is_err());
    let _ = fs::remove_file(&tmp_path);

    let err = audit_foreign_native_library(
        Path::new("/nonexistent_zed_ffi_ctor_audit_path.so"),
        false,
        None,
    );
    assert!(err.is_err());
}

#[test]
fn process_grant_blocks_cat_exfiltration_and_files_grant_protects_manifest_and_pins() {
    use zed_rt::{PortError, StdPortHost};

    let tmp_root = std::env::temp_dir().join(format!(
        "zed_mcap_sec_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&tmp_root).expect("create root");
    let secret_file = tmp_root.join("outside_secret.txt");
    fs::write(&secret_file, b"top-secret").expect("write secret");

    // 1. `port(Process)` without `port(Files)` must NEVER allow `/bin/cat` or `/usr/bin/cat`.
    let mut proc_manifest = PackageManifest::default();
    proc_manifest.grants.push(GrantEntry {
        target: vec!["app".to_owned()],
        capabilities: BTreeSet::from([Capability::Port("Process".to_owned())]),
        span: Span::synthetic(),
    });
    let proc_pol =
        derive_manifest_runtime_policy(&proc_manifest, &[vec!["app".to_owned()]], &tmp_root);
    assert!(
        proc_pol
            .port_caps
            .check_proc_spawn("/bin/echo", &[])
            .is_ok()
    );
    assert!(
        proc_pol
            .port_caps
            .check_proc_spawn("/bin/cat", &[])
            .is_err()
    );
    assert!(
        proc_pol
            .port_caps
            .check_proc_spawn("/usr/bin/cat", &[])
            .is_err()
    );
    let mut proc_host = StdPortHost::new(proc_pol.port_caps);
    assert!(matches!(
        proc_host.proc_run("/bin/cat", &[secret_file.display().to_string()], None),
        Err(PortError::PermissionDenied { .. })
    ));

    // 2. `port(Files)` allows package data writes, while protecting `zed.manifest` and `zed.pins`.
    let mut files_manifest = PackageManifest::default();
    files_manifest.grants.push(GrantEntry {
        target: vec!["app".to_owned()],
        capabilities: BTreeSet::from([Capability::Port("Files".to_owned())]),
        span: Span::synthetic(),
    });
    let files_pol =
        derive_manifest_runtime_policy(&files_manifest, &[vec!["app".to_owned()]], &tmp_root);
    let data_path = tmp_root.join("output.txt");
    let manifest_path = tmp_root.join("zed.manifest");
    let pins_path = tmp_root.join("zed.pins");
    fs::write(&manifest_path, b"version = \"0.1.0\";\n").expect("seed manifest");
    fs::write(&pins_path, b"").expect("seed pins");
    let mut fs_host = StdPortHost::new(files_pol.port_caps.clone());
    fs_host
        .file_write(&data_path.display().to_string(), b"ok")
        .expect("ordinary package file write allowed");
    assert!(matches!(
        files_pol
            .port_caps
            .check_write_path(&manifest_path.display().to_string()),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        fs_host.file_write(&manifest_path.display().to_string(), b"tampered"),
        Err(PortError::PermissionDenied { .. })
    ));
    assert!(matches!(
        fs_host.file_write(&pins_path.display().to_string(), b"tampered"),
        Err(PortError::PermissionDenied { .. })
    ));
    #[cfg(unix)]
    {
        let alias = tmp_root.join("sneaky.txt");
        std::os::unix::fs::symlink(&manifest_path, &alias).expect("symlink manifest");
        assert!(matches!(
            fs_host.file_write(&alias.display().to_string(), b"tampered"),
            Err(PortError::PermissionDenied { .. })
        ));
    }
    assert_eq!(
        fs::read(&manifest_path).expect("read manifest"),
        b"version = \"0.1.0\";\n"
    );
    let _ = fs::remove_dir_all(&tmp_root);
}
