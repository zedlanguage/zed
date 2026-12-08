//! End-to-end 4-way differential parity, stripped standalone `< 1 MB` AOT ELF
//! CLI/stdio execution, invalid-UTF-8 exit-2, `MainArgs` shadowing, and 0-arg
//! compatibility suite for `R9-05/aot-cli-stdio` (`design/03-06 §6.4`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::ffi::OsStr;
use std::fs;
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt as _;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::elab::stdio_push_port_sym;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    AotOutputMode, BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PortCaps,
    RunConfig, SyntaxMode, alloc_jit_main_args, build_aot, build_kernel_main_args,
    compile_source_with_mode, entry_arity, run_jit_with_cli_args,
    verify_cli_differential_with_mode, verify_differential,
};
use zed_intern::Interner;
use zed_rt::{MemoryPortHost, RtContext, RtPortHost};
use zed_syntax::ast::PushTarget;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-r9-aot-stdio-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const CANONICAL_BENCH_DOT_ASSIGN: &str = "\
parse_nonneg_int(s: Utf8String) -> int {
    if s == \"50000\" { 50000 } else if s == \"7\" { 7 } else { 10 }
}

run_bench(n: int) -> Utf8String {
    if n == 50000 { \"bench:50000\\n\" } else if n == 7 { \"bench:7\\n\" } else { \"bench:default\\n\" }
}

main(m: MainArgs) {
    raw_n = m.args[1] else #outOfBounds -> \"10\";
    n = parse_nonneg_int(raw_n);
    out = run_bench(n);
    m.stdout <- out;
}
";

#[test]
fn canonical_dot_assign_main_args_four_way_parity_and_standalone_elf() -> TestRes {
    let cfg = OracleConfig::default();

    let r_arg = verify_cli_differential_with_mode(
        "cli_bench_50000",
        CANONICAL_BENCH_DOT_ASSIGN,
        &["./bench", "50000"],
        &cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(r_arg.aot_stdout, b"bench:50000\n");
    assert!(r_arg.aot_stderr.is_empty());
    assert_eq!(r_arg.exit_code, 0);
    assert!(r_arg.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(r_arg.max_check_executions <= 1);

    // Default fallback via `m.args[1] else #outOfBounds -> "10"` when no user arg is passed.
    let r_def = verify_cli_differential_with_mode(
        "cli_bench_default",
        CANONICAL_BENCH_DOT_ASSIGN,
        &["./bench"],
        &cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(r_def.aot_stdout, b"bench:default\n");
    assert_eq!(r_def.exit_code, 0);

    // Also verify standalone ELF symbol denylist + `< 1 MB` directly on disk.
    let tmp = TmpDir::new("elf_denylist")?;
    let exe = tmp.0.join("bench_bin");
    let unit = compile_source_with_mode(
        "bench.zed",
        CANONICAL_BENCH_DOT_ASSIGN,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    assert_eq!(entry_arity(&unit, true), Some(1));
    let mut bcfg = BuildConfig::new(exe.clone());
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    bcfg.port_caps = PortCaps {
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    };
    bcfg.output_mode = AotOutputMode::PrintResult;
    let built = build_aot(&unit, &bcfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let out = Command::new(&exe).arg("7").output()?;
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(out.stdout, b"bench:7\n");
    assert!(out.stderr.is_empty());
    Ok(())
}

#[test]
fn sequential_stdout_stderr_pushes_arg0_and_ack_four_way_parity() -> TestRes {
    let dot_src = "\
main(m: MainArgs) {
    a0 = m.args[0] else #outOfBounds -> \"none\";
    a1 = m.args[1] else #outOfBounds -> \"d1\";
    a2 = m.args[2] else #outOfBounds -> \"d2\";
    ack = m.stdout <- a0;
    _ = ack;
    m.stdout <- \":\";
    m.stderr <- \"warn:\";
    m.stdout <- a1;
    m.stderr <- a2;
    m.stdout <- \"\\n\";
    m.stderr <- \"\\n\";
}
";
    let cfg = OracleConfig::default();
    let rep = verify_cli_differential_with_mode(
        "cli_seq_stdio",
        dot_src,
        &["myprog", "alpha", "beta"],
        &cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.aot_stdout, b"myprog:alpha\n");
    assert_eq!(rep.aot_stderr, b"warn:beta\n");
    assert_eq!(rep.exit_code, 0);

    // Legacy syntax mode with explicit `-> ()`, `m::stdout <-`, and `m::stderr <-`.
    let legacy_src = "\
main(m: MainArgs) -> () = {
    local a1 = m.args[1] else #outOfBounds -> \"legacy\";
    m::stdout <- a1;
    m::stderr <- \"err!\";
    ()
};
";
    let leg = verify_cli_differential_with_mode(
        "cli_legacy_stdio",
        legacy_src,
        &["prog", "hello-legacy"],
        &cfg,
        SyntaxMode::Legacy,
    )?;
    assert_eq!(leg.aot_stdout, b"hello-legacy");
    assert_eq!(leg.aot_stderr, b"err!");
    assert_eq!(leg.exit_code, 0);

    // Conditional branch pushes (`if` branches each minting a root port token cleanly).
    let branch_src = "\
main(m: MainArgs) {
    arg = m.args[1] else #outOfBounds -> \"no\";
    if arg == \"yes\" {
        m.stdout <- \"YES\\n\";
    } else {
        m.stderr <- \"NO\\n\";
    };
}
";
    let yes = verify_cli_differential_with_mode(
        "cli_branch_yes",
        branch_src,
        &["prog", "yes"],
        &cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(yes.aot_stdout, b"YES\n");
    assert!(yes.aot_stderr.is_empty());
    let no = verify_cli_differential_with_mode(
        "cli_branch_no",
        branch_src,
        &["prog", "other"],
        &cfg,
        SyntaxMode::DotAssign,
    )?;
    assert!(no.aot_stdout.is_empty());
    assert_eq!(no.aot_stderr, b"NO\n");

    // Sequential push -> one-armed `if` push -> trailing push (threads linear State token cleanly!).
    let thread_src = "\
main(m: MainArgs) {
    arg = m.args[1] else #outOfBounds -> \"off\";
    m.stdout <- \"[\";
    if arg == \"on\" {
        m.stdout <- \"MID\";
    };
    m.stdout <- \"]\\n\";
}
";
    let th_on = verify_cli_differential_with_mode(
        "cli_thread_on",
        thread_src,
        &["prog", "on"],
        &cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(th_on.aot_stdout, b"[MID]\n");
    let th_off = verify_cli_differential_with_mode(
        "cli_thread_off",
        thread_src,
        &["prog", "off"],
        &cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(th_off.aot_stdout, b"[]\n");
    Ok(())
}

#[test]
fn cli_exit_codes_failure_atoms_and_invalid_utf8_argv_exit_2() -> TestRes {
    let cfg = OracleConfig::default();

    // Explicit `int[0..=255]` exit status (no extra `int:42` printed to stdout).
    let code_src = "\
main(m: MainArgs) -> int {
    tag = m.args[1] else #outOfBounds -> \"none\";
    m.stdout <- tag;
    42
}
";
    let r_code = verify_cli_differential_with_mode(
        "cli_exit_42",
        code_src,
        &["prog", "ok"],
        &cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(r_code.aot_stdout, b"ok");
    assert_eq!(r_code.exit_code, 42);

    // Unhandled failure atom returns exit status 1 cleanly across all 4 tiers.
    let fail_src = "\
main(m: MainArgs) -> int | #boom {
    m.stderr <- \"failed\\n\";
    #boom
}
";
    let r_fail = verify_cli_differential_with_mode(
        "cli_fail_atom",
        fail_src,
        &["prog"],
        &cfg,
        SyntaxMode::DotAssign,
    )?;
    assert!(r_fail.aot_stdout.is_empty());
    assert_eq!(r_fail.aot_stderr, b"failed\n");
    assert_eq!(r_fail.exit_code, 1);

    // Non-UTF-8 OS `argv` bytes MUST exit with status `2` and zero stdout (`design/03-06 §6.4`).
    #[cfg(unix)]
    {
        let tmp = TmpDir::new("bad_utf8")?;
        let exe = tmp.0.join("utf8_bin");
        let unit = compile_source_with_mode(
            "utf8.zed",
            CANONICAL_BENCH_DOT_ASSIGN,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        let mut bcfg = BuildConfig::new(exe.clone());
        bcfg.strip = true;
        bcfg.emit_dwarf = false;
        bcfg.port_caps = PortCaps {
            stdout: true,
            stderr: true,
            ..PortCaps::default()
        };
        let _ = build_aot(&unit, &bcfg)?;
        let bad_arg = OsStr::from_bytes(b"\xff\xfe\xfd");
        let out = Command::new(&exe).arg(bad_arg).output()?;
        assert_eq!(
            out.status.code(),
            Some(2),
            "invalid UTF-8 argv must exit 2 per design/03-06 §6.4"
        );
        assert!(out.stdout.is_empty());
    }
    Ok(())
}

#[test]
fn user_struct_main_args_shadowing_and_zero_arg_compat() -> TestRes {
    // 1. User-defined `struct MainArgs` MUST cleanly shadow prelude `MainArgs`.
    let shadow_src = "\
struct MainArgs {
    tag: int,
}

read_tag(m: MainArgs) -> int = m.tag + 1;
main() -> int = read_tag(MainArgs(tag: 41));
";
    let rep = verify_differential("shadow_main_args", shadow_src, &OracleConfig::default())?;
    assert_eq!(rep.aot_canonical, "int:42");
    assert_eq!(rep.kernel_canonical, "int:42");

    // 2. Existing 0-arg `main()` PrintResult behavior stays 100% preserved.
    let zero_src = "main() -> int = 123;\n";
    let zrep = verify_differential("zero_arg_compat", zero_src, &OracleConfig::default())?;
    assert_eq!(zrep.aot_canonical, "int:123");

    // 3. Helper unit edges: `stdio_push_port_sym`, `alloc_jit_main_args`, `build_kernel_main_args`,
    //    `run_jit_with_cli_args` on 0-arg and non-int returning 1-arg programs, plus `CapturingPortHost`.
    let mut interner = Interner::new();
    let m_sym = interner.intern("m");
    let out_sym = interner.intern("stdout");
    let err_sym = interner.intern("stderr");
    let other_sym = interner.intern("files");
    assert_eq!(
        stdio_push_port_sym(
            &interner,
            &PushTarget {
                path: vec![out_sym],
                port: None,
                keys: vec![]
            }
        ),
        Some(out_sym)
    );
    assert_eq!(
        stdio_push_port_sym(
            &interner,
            &PushTarget {
                path: vec![m_sym, err_sym],
                port: None,
                keys: vec![]
            }
        ),
        Some(err_sym)
    );
    assert_eq!(
        stdio_push_port_sym(
            &interner,
            &PushTarget {
                path: vec![m_sym],
                port: Some(out_sym),
                keys: vec![]
            }
        ),
        Some(out_sym)
    );
    assert_eq!(
        stdio_push_port_sym(
            &interner,
            &PushTarget {
                path: vec![m_sym, other_sym],
                port: None,
                keys: vec![]
            }
        ),
        None
    );
    assert_eq!(
        stdio_push_port_sym(
            &interner,
            &PushTarget {
                path: vec![m_sym, m_sym, out_sym],
                port: None,
                keys: vec![]
            }
        ),
        None
    );
    assert_eq!(
        stdio_push_port_sym(
            &interner,
            &PushTarget {
                path: vec![m_sym, out_sym],
                port: None,
                keys: vec![zed_syntax::ast::ExprId(0)]
            }
        ),
        None
    );

    let kv = build_kernel_main_args(&mut interner, &["p", "a"]);
    assert!(matches!(kv, zed_kernel::Value::Record(_)));
    let mut rt = RtContext::new(64);
    let owned = alloc_jit_main_args(&mut rt, &interner, &["p", "a"])?;
    rt.heap.release(owned)?;
    assert_eq!(rt.heap.live_objects(), 0);

    // Non-int returning `main(m: MainArgs) -> Utf8String` suppresses neither print nor leaks.
    let str_src = "\
main(m: MainArgs) -> Utf8String {
    m.args[1] else #outOfBounds -> \"fallback\"
}
";
    let str_unit = compile_source_with_mode(
        "str_ret.zed",
        str_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let str_out = run_jit_with_cli_args(
        &str_unit,
        &RunConfig::default(),
        &["prog", "echoed"],
        Some(Box::new(MemoryPortHost::new(PortCaps::default()))),
    )?;
    assert_eq!(str_out.run.surface, "\"echoed\"");
    assert!(!str_out.suppress_return_print);
    assert_eq!(str_out.exit_code, 0);
    assert_eq!(str_out.run.live_objects, 0);

    // 0-arg through `run_jit_with_cli_args` exercises the 0-arg branch cleanly.
    let zero_unit = compile_source_with_mode(
        "z.zed",
        zero_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let z_out = run_jit_with_cli_args(&zero_unit, &RunConfig::default(), &[], None)?;
    assert!(!z_out.cli_entry);
    assert_eq!(z_out.run.surface, "123");

    // Owned `MainArgs` parameter (consumed by passing `m` to a helper function) has zero leaks in AOT & JIT!
    let pass_src = "\
emit_arg(m: MainArgs) {
    v = m.args[1] else #outOfBounds -> \"none\";
    m.stdout <- v;
}
main(m: MainArgs) {
    emit_arg(m);
}
";
    let pass_rep = verify_cli_differential_with_mode(
        "cli_owned_pass",
        pass_src,
        &["prog", "passed"],
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(pass_rep.aot_stdout, b"passed");
    assert_eq!(pass_rep.exit_code, 0);

    // Unstripped DWARF build of `main(m: MainArgs)` exercises DWARF debug extraction on the main shim.
    let dwarf_cfg = OracleConfig {
        strip_aot: false,
        ..OracleConfig::default()
    };
    let dwarf_rep = verify_cli_differential_with_mode(
        "cli_dwarf_main",
        pass_src,
        &["prog", "dbg"],
        &dwarf_cfg,
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(dwarf_rep.aot_stdout, b"dbg");
    assert_eq!(dwarf_rep.exit_code, 0);
    assert!(!RtPortHost::caps(&MemoryPortHost::new(PortCaps::default())).stdout);
    Ok(())
}
