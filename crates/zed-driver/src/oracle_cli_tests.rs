//! Unit tests for `oracle_cli` helpers, `CapturingPortHost` forwarding, OOM
//! rollback, and parity error reporting (`R9-05/aot-cli-stdio`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Commutes, MemoryPorts, PortHost, Value};
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::{PortCaps, RtContext, RtPortHost};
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
    let (k_out, k_err, k_code) = eval_kernel_cli(&mut str_unit, &["prog", "hi"]).unwrap();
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
        eval_kernel_cli(&mut str_unit, &["prog"]),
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
        eval_kernel_cli(&mut no_main, &["prog"]),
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

    // Unencodable AOT PortCaps exercises `emit_aot_for_unit?` error propagation in differential oracle.
    let unenc_cfg = OracleConfig {
        port_caps: PortCaps::default()
            .allow_net_connect(NetGrant::loopback_v4(PortRange::single(8080))),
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

    // `collect_port_bytes` handles both `Value::Str` and non-string entries cleanly.
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let p = interner.intern("stdout");
    let mut mp = MemoryPorts::new();
    mp.add_output(p, Commutes::None, None);
    let _ = mp.push(p, None, Value::Str("ok".to_owned()), &[], atoms);
    let _ = mp.push(p, None, Value::Int(1.into()), &[], atoms);
    assert_eq!(collect_port_bytes(&mp, p), b"ok");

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
