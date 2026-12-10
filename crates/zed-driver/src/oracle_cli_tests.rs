//! Unit tests for `oracle_cli` helpers, `CapturingPortHost` forwarding, OOM
//! rollback, and parity error reporting (`R9-05/aot-cli-stdio`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, PortHost, Value};
use zed_rt::{MainLimits, PortCaps, RtContext, RtPortHost};
use zed_syntax::SyntaxMode;

use super::*;

#[test]
fn capturing_port_host_forwards_all_methods_and_flushes_on_drop() {
    let caps = PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        clock: true,
        ..PortCaps::default()
    };
    let (mut host, rx) = CapturingPortHost::new(caps);
    assert!(host.caps().stdout && host.caps().stderr);
    assert_eq!(host.stdin_read_line().unwrap(), None);
    assert_eq!(host.stdin_read_line_bounded(Some(8)).unwrap(), None);
    host.stdout_write(b"out!").unwrap();
    host.stderr_write(b"err!").unwrap();
    assert!(host.file_read("/missing").is_err());
    assert!(host.file_read_bounded("/missing", Some(8)).is_err());
    assert!(host.file_write("/missing", b"x").is_err());
    let _ = host.clock_now().unwrap();
    let _ = host.monotonic_ns_unchecked();
    drop(host);
    assert_eq!(rx.recv().unwrap(), (b"out!".to_vec(), b"err!".to_vec()));
}

#[test]
fn alloc_jit_main_args_handles_missing_syms_and_oom_rollback() {
    let empty = Interner::new();
    let mut rt = RtContext::new(64);
    let rec = alloc_jit_main_args(&mut rt, &empty, &["prog", "1"]).unwrap();
    rt.heap.release(rec).unwrap();
    assert_eq!(rt.heap.live_objects(), 0);

    let mut full = Interner::new();
    for name in ["args", "env", "stderr", "stdin", "stdout"] {
        full.intern(name);
    }
    let mut saw_err = false;
    let mut saw_ok = false;
    for limit in (0..=4096u64).step_by(8) {
        let mut oom = RtContext::with_limits(64, limit);
        match alloc_jit_main_args(&mut oom, &full, &["prog", "alpha", "beta"]) {
            Ok(w) => {
                saw_ok = true;
                oom.heap.release(w).unwrap();
            }
            Err(_) => {
                saw_err = true;
            }
        }
        assert_eq!(oom.heap.live_objects(), 0, "leaked at limit={limit}");
    }
    assert!(saw_err && saw_ok);
}

#[test]
fn oracle_cli_error_paths_unit_return_and_all_parity_mismatches() {
    let bad = compile_source_with_mode(
        "bad.zed",
        "main(m: MainArgs) { x = 1 + \"no\"; }",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .unwrap();
    assert!(bad.has_errors());
    assert_eq!(entry_arity(&bad, true), None);
    assert!(select_unit_zir(&bad, false).is_err());
    assert!(run_jit_with_cli_args(&bad, &RunConfig::default(), &["p"], None).is_err());
    assert!(
        verify_cli_differential_with_mode(
            "bad_cli",
            "main(m: MainArgs) { x = 1 + \"no\"; }",
            &["prog"],
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )
        .is_err()
    );

    // Explicit `()` return with empty `cli_args` exercises `Value::Unit`, `wref.is_unit()`,
    // `cli_args.first() == None`, and `cli_args.len() <= 1`.
    let unit_rep = verify_cli_differential_with_mode(
        "unit_cli_empty",
        "main(m: MainArgs) -> () { () }",
        &[],
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )
    .unwrap();
    assert_eq!(unit_rep.exit_code, 0);
    assert!(unit_rep.aot_stdout.is_empty());

    let mut str_unit = compile_source_with_mode(
        "str_k.zed",
        "main(m: MainArgs) -> Utf8String { m.args[1] else #outOfBounds -> \"d\" }",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .unwrap();
    let (k_out, k_err, k_code) =
        eval_kernel_cli(&mut str_unit, &["prog", "hi"], &OracleConfig::default()).unwrap();
    assert!(k_out.is_empty() && k_err.is_empty());
    assert_eq!(k_code, 0);

    // Missing `staged.residual` / `staged.elaborated` return `MissingEntry`.
    str_unit.staged.residual = None;
    assert!(matches!(
        select_unit_zir(&str_unit, true),
        Err(DriverError::MissingEntry)
    ));
    str_unit.staged.elaborated = None;
    assert!(matches!(
        select_unit_zir(&str_unit, false),
        Err(DriverError::MissingEntry)
    ));
    assert!(matches!(
        eval_kernel_cli(&mut str_unit, &["prog"], &OracleConfig::default()),
        Err(DriverError::MissingEntry)
    ));
    let mut no_main = compile_source_with_mode(
        "no_main.zed",
        "helper(x: int) -> int { x + 1 }",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .unwrap();
    assert!(matches!(
        eval_kernel_cli(&mut no_main, &["prog"], &OracleConfig::default()),
        Err(DriverError::MissingEntry)
    ));
    if let Some(res) = no_main.staged.residual.as_mut() {
        res.residual_module.entry = None;
    }
    assert_eq!(entry_arity(&no_main, true), None);
    assert!(matches!(
        run_jit_with_cli_args(&no_main, &RunConfig::default(), &["prog"], None),
        Err(DriverError::MissingEntry)
    ));
    assert!(run_jit_captured(&no_main, &["prog"], &OracleConfig::default(), true).is_err());
    assert!(
        verify_cli_differential_with_mode(
            "no_main_cli",
            "helper(x: int) -> int { x + 1 }",
            &["prog"],
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )
        .is_err()
    );

    // Unencodable AOT MainLimits (`u64::MAX` sentinel) exercises `emit_aot_for_unit?` error propagation.
    let unenc_cfg = OracleConfig {
        main_limits: MainLimits::unbounded().with_steps(u64::MAX),
        ..OracleConfig::default()
    };
    assert!(matches!(
        verify_cli_differential_with_mode(
            "unenc_caps_cli",
            "main(m: MainArgs) -> () { () }",
            &["prog"],
            &unenc_cfg,
            SyntaxMode::DotAssign,
        ),
        Err(DriverError::Codegen(
            zed_codegen::CodegenError::UnencodableCaps
        ))
    ));

    // 2-arg `main(a, b)` takes the non-1-arg branch and exercises `call_entry_owned?` arity error.
    let two_arg = compile_source_with_mode(
        "two_arg.zed",
        "main(a: int, b: int) -> int { a + b }\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .unwrap();
    assert_eq!(entry_arity(&two_arg, true), Some(2));
    assert!(run_jit_with_cli_args(&two_arg, &RunConfig::default(), &[], None).is_err());
    assert!(
        verify_cli_differential_with_mode(
            "two_arg_cli",
            "main(a: int, b: int) -> int { a + b }\n",
            &["prog"],
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )
        .is_err()
    );

    // `entry_meta` missing func/body-region fallback paths.
    let mut bad_zir = zed_zir::ZirModule::new();
    bad_zir.entry = Some(zed_zir::FuncId(99));
    assert_eq!(entry_meta(&bad_zir), None);
    let fid = bad_zir.funcs.push(zed_zir::FuncDef {
        name: zed_intern::SymId(0),
        body: zed_zir::RegionId(99),
        exported: true,
        span: zed_span::Span::synthetic(),
    });
    bad_zir.entry = Some(fid);
    assert_eq!(entry_meta(&bad_zir), None);

    // `KernelRtPortBridge::collect_output_bytes` handles both `Value::Str` and non-string entries cleanly.
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let at = zed_codegen::AtomTable::from_interner(&mut interner);
    let p = interner.intern("stdout");
    let mut bridge = KernelRtPortBridge::new(
        PortCaps::stdio(),
        MainLimits::unbounded(),
        at,
        &mut interner,
    );
    let _ = bridge.push(p, None, Value::Str("ok".to_owned()), &[], atoms);
    let _ = bridge.push(p, None, Value::Int(1.into()), &[], atoms);
    assert_eq!(bridge.collect_output_bytes(p), b"ok");

    // `check_aot_budget` covers pass and budget-exceeded error paths.
    assert!(check_aot_budget(false, 2_000_000, 1_000_000).is_ok());
    assert!(check_aot_budget(true, 500_000, 1_000_000).is_ok());
    assert!(check_aot_budget(true, 1_000_000, 1_000_000).is_err());

    // Exercise ALL 9 mismatch arms of `assert_cli_four_way_parity`.
    assert!(
        assert_cli_four_way_parity(
            (b"a", b"a", b"a", b"a"),
            (b"e", b"e", b"e", b"e"),
            (0, 0, 0, 0)
        )
        .is_ok()
    );
    let bad_outs = [
        (
            b"x".as_slice(),
            b"a".as_slice(),
            b"a".as_slice(),
            b"a".as_slice(),
        ),
        (b"a", b"a", b"x", b"a"),
        (b"a", b"a", b"a", b"x"),
    ];
    for o in bad_outs {
        assert!(assert_cli_four_way_parity(o, (b"", b"", b"", b""), (0, 0, 0, 0)).is_err());
    }
    let bad_errs = [
        (
            b"x".as_slice(),
            b"e".as_slice(),
            b"e".as_slice(),
            b"e".as_slice(),
        ),
        (b"e", b"e", b"x", b"e"),
        (b"e", b"e", b"e", b"x"),
    ];
    for e in bad_errs {
        assert!(assert_cli_four_way_parity((b"", b"", b"", b""), e, (0, 0, 0, 0)).is_err());
    }
    for c in [(1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)] {
        assert!(assert_cli_four_way_parity((b"", b"", b"", b""), (b"", b"", b"", b""), c).is_err());
    }
}

#[test]
fn manifest_caps_and_mock_spec_all_grants_and_error_paths() -> Result<(), Box<dyn std::error::Error>>
{
    use crate::manifest_caps::{build_mock_port_host, derive_manifest_runtime_policy};
    use std::collections::BTreeSet;
    use std::fs;
    use zed_resolve::{Capability, GrantEntry, PackageManifest};
    use zed_rt::RtPortHost;
    use zed_span::Span;

    let mut manifest = PackageManifest::default();
    manifest.grants.push(GrantEntry {
        target: vec!["app".to_owned()],
        capabilities: BTreeSet::from([
            Capability::Named("stdio".to_owned()),
            Capability::Port("MainArgs".to_owned()),
            Capability::Port("Clock".to_owned()),
            Capability::Named("log".to_owned()),
            Capability::Port("Log".to_owned()),
            Capability::Port("Files".to_owned()),
            Capability::Port("Socket".to_owned()),
            Capability::Port("Process".to_owned()),
            Capability::Named("env".to_owned()),
            Capability::Named("unknownCap".to_owned()),
        ]),
        span: Span::synthetic(),
    });
    manifest.options = vec![
        "max_steps_500".to_owned(),
        "max_wall_ms_25".to_owned(),
        "max_heap_bytes_4096".to_owned(),
        "max_stack_depth_64".to_owned(),
        "unrelated_opt".to_owned(),
    ];
    let dir = std::env::temp_dir().join(format!("zed_mcap_test_{}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let pol = derive_manifest_runtime_policy(&manifest, &[vec!["app".to_owned()]], &dir);
    assert!(pol.from_manifest);
    assert!(pol.port_caps.stdin && pol.port_caps.clock && pol.port_caps.log);
    assert!(!pol.port_caps.read_paths.is_empty() && !pol.port_caps.net_connect.is_empty());
    assert!(!pol.port_caps.proc_spawn.is_empty() && !pol.port_caps.env_vars.is_empty());
    assert_eq!(pol.main_limits.max_steps, Some(500));
    assert_eq!(pol.main_limits.max_wall_ns, Some(25_000_000));
    assert_eq!(pol.main_limits.max_heap_bytes, Some(4096));
    assert_eq!(pol.main_limits.max_stack_depth, Some(64));

    let spec = dir.join("mock.spec");
    fs::write(
        &spec,
        "# comment\n\nstdin=a\\nb\nclock=10,20,3\nfile:/sandbox/f=hi\\n\nproc:/bin/echo|x=0|ok|e\nproc:/bin/false|=2||err\n",
    )?;
    let caps = pol
        .port_caps
        .allow_read("/sandbox")?
        .allow_write("/sandbox")?;
    let host = build_mock_port_host(caps.clone(), Some(&spec))?;
    assert!(host.caps().clock);

    for bad in [
        "no_equals_line",
        "clock=1,2",
        "clock=bad,2,3",
        "clock=1,bad,3",
        "clock=1,2,bad",
        "proc:/bin/echo|a=notint|out|err",
        "unknown_key=val",
    ] {
        fs::write(&spec, bad)?;
        assert!(
            build_mock_port_host(caps.clone(), Some(&spec)).is_err(),
            "accepted {bad}"
        );
    }
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn kernel_port_bridge_sync_error_and_ext_paths() -> Result<(), Box<dyn std::error::Error>> {
    use crate::manifest_caps::build_mock_port_host;
    use zed_codegen::AtomTable;
    use zed_intern::Interner;
    use zed_kernel::{BuiltinAtoms, PortHost, Value};
    use zed_rt::port_net::{NetGrant, PortRange};
    use zed_rt::port_proc::ProcGrant;
    use zed_rt::{MainLimits, MemoryPortHost, PortCaps};
    use zed_zir::port_ops::*;

    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let at = AtomTable::from_interner(&mut interner);
    let p = interner.intern("p");
    let caps = PortCaps {
        stdin: true,
        clock: true,
        log: true,
        ..PortCaps::deny_all()
    }
    .allow_read("/sb")?
    .allow_write("/sb")?
    .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
    .allow_net_connect(NetGrant::loopback_v4(PortRange::any()));
    let host = MemoryPortHost::new(caps)
        .with_stdin("line1\n")
        .with_file("/sb/badutf8", [0xff, 0xfe])?;
    let mut br =
        KernelRtPortBridge::with_host(Box::new(host), MainLimits::unbounded(), at, &mut interner);
    let tx = br.begin_tx();
    br.rollback_tx(tx);
    let tx2 = br.begin_tx();
    let taken = br.take_tx(tx2);
    br.apply_committed(taken, atoms)?;
    assert!(br.read(p, &[]).is_err());
    assert!(br.sync(p, 0, &[], &[], atoms).is_ok());
    assert!(br.sync(p, 9999, &[], &[], atoms).is_err());

    let _ = br.sync(
        p,
        OP_STDIN_READ_BYTES,
        &[Value::Int((-1).into())],
        &[],
        atoms,
    )?;
    let _ = br.sync(
        p,
        OP_STDIN_READ_BYTES,
        &[Value::Int(100_000_000.into())],
        &[],
        atoms,
    )?;
    let _ = br.sync(p, OP_STDIN_READ_BYTES, &[Value::Int(4.into())], &[], atoms)?;
    let _ = br.sync(p, OP_STDIN_READ_LINE, &[], &[], atoms)?;
    let _ = br.sync(
        p,
        OP_FS_READ,
        &[Value::Str("/sb/badutf8".into())],
        &[],
        atoms,
    )?;
    let _ = br.sync(p, OP_FS_READ, &[Value::Int(1.into())], &[], atoms)?;
    let _ = br.sync(
        p,
        OP_FS_EXISTS,
        &[Value::Str("/sb/badutf8".into())],
        &[],
        atoms,
    )?;
    let _ = br.sync(p, OP_FS_LIST, &[Value::Str("/sb".into())], &[], atoms)?;
    let _ = br.sync(p, OP_CLOCK_NOW, &[], &[], atoms)?;
    let _ = br.sync(p, OP_CLOCK_WALL_NS, &[], &[], atoms)?;
    let _ = br.sync(p, OP_CLOCK_MONOTONIC_NS, &[], &[], atoms)?;
    let _ = br.sync(p, OP_LOG_WRITE, &[Value::Str("m".into())], &[], atoms)?;
    let _ = br.sync(
        p,
        OP_PROC_RUN,
        &[
            Value::Str("/bin/echo".into()),
            Value::Tuple(vec![Value::Str("a".into())]),
        ],
        &[],
        atoms,
    )?;
    let _ = br.sync(
        p,
        OP_PROC_RUN,
        &[Value::Str("/bin/echo".into()), Value::Int(1.into())],
        &[],
        atoms,
    )?;
    let _ = br.sync(p, OP_STORE_NEW, &[Value::Int((-2).into())], &[], atoms)?;
    let _ = br.sync(p, OP_STORE_NEW, &[Value::Int((-1).into())], &[], atoms)?;
    let _ = br.sync(
        p,
        OP_STORE_DELETE,
        &[
            Value::Int(99.into()),
            Value::Int(1.into()),
            Value::Str("k".into()),
        ],
        &[],
        atoms,
    )?;
    let _ = br.sync(p, OP_STORE_GEN, &[Value::Int(99.into())], &[], atoms)?;
    let _ = br.sync(
        p,
        OP_POLICY_TIMEOUT,
        &[Value::Int(0.into()), Value::Int(0.into())],
        &[],
        atoms,
    )?;
    let _ = br.sync(
        p,
        OP_POLICY_RETRY,
        &[
            Value::Int(1.into()),
            Value::Int(1.into()),
            Value::Int(0.into()),
            Value::Bool(false),
        ],
        &[],
        atoms,
    )?;
    let _ = br.sync(
        p,
        OP_POLICY_HEDGE,
        &[
            Value::Int(5.into()),
            Value::Int(2.into()),
            Value::Int(10.into()),
            Value::Bool(true),
        ],
        &[],
        atoms,
    )?;
    let _ = br.sync(
        p,
        OP_POLICY_BREAKER_CALL,
        &[
            Value::Int(99.into()),
            Value::Bool(true),
            Value::Int(0.into()),
        ],
        &[],
        atoms,
    )?;
    let _ = br.sync(
        p,
        OP_POLICY_RATE_ALLOW,
        &[Value::Int(99.into()), Value::Int(0.into())],
        &[],
        atoms,
    )?;
    let _ = br.sync(
        p,
        OP_POLICY_BOUND_PUSH,
        &[Value::Int(99.into()), Value::Int(1.into())],
        &[],
        atoms,
    )?;
    let _ = br.sync(p, OP_POLICY_BOUND_POP, &[Value::Int(99.into())], &[], atoms)?;
    let _ = br.lookup(p, &Value::Str("k".into()), &[], atoms);
    // Hit CapturingPortHost forwarding methods + finish_replay error + manifest_caps file error:
    let cap_all = PortCaps {
        stdin: true,
        stdout: true,
        stderr: true,
        clock: true,
        log: true,
        ..PortCaps::deny_all()
    }
    .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
    .allow_net_connect(NetGrant::loopback_v4(PortRange::any()))
    .allow_proc_spawn(ProcGrant::new("/bin/echo")?);
    let (mut cap, _rx) = crate::replay_host::CapturingPortHost::new(cap_all);
    let _ = cap.stdin_read_bytes_bounded(4);
    let _ = cap.file_exists("/nonexistent");
    let _ = cap.file_list("/nonexistent");
    let _ = cap.proc_run("/bin/echo", &["hi".to_owned()], None);
    let lis = cap.net_tcp_listen("127.0.0.1:0")?;
    let addr = cap.net_local_addr(lis)?;
    let cli = cap.net_tcp_connect(&addr)?;
    let srv = cap.net_tcp_accept(lis)?;
    let _ = cap.net_tcp_send(cli, b"hi")?;
    let _ = cap.net_tcp_recv(srv, 8)?;
    cap.net_close(cli)?;
    cap.net_close(srv)?;
    cap.net_close(lis)?;
    let u1 = cap.net_udp_bind("127.0.0.1:0")?;
    let u2 = cap.net_udp_bind("127.0.0.1:0")?;
    let u2a = cap.net_local_addr(u2)?;
    let _ = cap.net_udp_send_to(u1, &u2a, b"hi")?;
    let _ = cap.net_udp_recv_from(u2, 8)?;
    cap.net_close(u1)?;
    cap.net_close(u2)?;
    let _ = cap.log_write("m");
    drop(cap);

    let bad_spec =
        std::env::temp_dir().join(format!("zed_bad_file_spec_{}.txt", std::process::id()));
    std::fs::write(&bad_spec, "file:../outside=bad\n")?;
    assert!(build_mock_port_host(PortCaps::deny_all(), Some(&bad_spec)).is_err());
    let _ = std::fs::remove_file(&bad_spec);

    // Exhausted MainLimits in KernelRtPortBridge hits check_limits error & translate_builtin:
    let mut lim_br = KernelRtPortBridge::with_host(
        Box::new(MemoryPortHost::new(PortCaps::deny_all())),
        MainLimits::unbounded().with_steps(0),
        at,
        &mut interner,
    );
    let _ = lim_br.sync(p, OP_STORE_NEW, &[Value::Int(0.into())], &[], atoms)?;
    let _ = lim_br.sync(p, OP_FS_READ, &[Value::Str("/bad".into())], &[], atoms)?;
    // `finish_replay` with a ReplayMismatch verdict error:
    let (vtx, vrx) = std::sync::mpsc::channel();
    let _ = vtx.send(crate::replay_host::ReplayVerdict {
        stdout: Vec::new(),
        stderr: Vec::new(),
        events_consumed: 0,
        error: Some(zed_rt::PortError::ReplayMismatch {
            index: 0,
            detail: "mismatch".to_owned(),
        }),
    });
    let dummy_run = crate::pipeline::RunOutput {
        canonical: "unit".to_owned(),
        surface: "()".to_owned(),
        opt_stats: Default::default(),
        live_objects: 0,
    };
    assert!(crate::replay_host::finish_replay(dummy_run, vrx).is_err());
    Ok(())
}
