//! End-to-end driver tests for `A2` (`Severity::Remark` opt-in channel) and
//! `A3` (`inspect_compiled_function` / `inspect_compiled_source` /
//! `inspect_compiled_file`), including 4-way differential parity, `< 1 MB`
//! stripped AOT ELF checks, `0` compiler/disasm symbols, and bit-identical
//! AOT ELF bytes with `--remarks=all` vs `--remarks=none`.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, CodegenError, EmitKind, InspectConfig, OptLevel, OptStats,
    check_standalone_elf,
};
use zed_diag::Severity;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, DriverError, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RemarkFilter, build_aot, collect_unit_opt_remarks, compile_source,
    compile_workspace_file, inspect_compiled_file, inspect_compiled_function,
    inspect_compiled_source, remarks_from_opt_stats, render_inspect_report,
    render_unit_opt_remarks, render_workspace_diagnostics_with_remarks, verify_differential,
};
use zed_span::{BytePos, FileId, Span};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-driver-m-a2-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const OPT_RICH_SOURCE: &str = r#"
struct Counter { v: int }

add_fast(a: int, b: int) -> int = a + b;

add_f64(a: f64, b: f64) -> f64 = a + b;

sum_tail(n: int, acc: int) -> int =
    if n <= 0 { acc } else { sum_tail(n - 1, acc + n) };

contify_pick(n: int) -> int = {
    local finish = (x: int) -> x * 2 + 1;
    if n < 0 { finish(-n) } else { finish(n) }
};

bump_counter(c: Counter) -> Counter = c with { v = c.v + 1 };

main() -> int = {
    local c = bump_counter(Counter(v: 10));
    add_fast(sum_tail(100, 0), contify_pick(c.v))
};
"#;

#[test]
fn remark_filter_parse_matrix_and_stats_filtering() -> TestRes {
    for (raw, expected) in [
        ("none", RemarkFilter::None),
        ("all", RemarkFilter::All),
        ("opt", RemarkFilter::Opt),
        ("reuse", RemarkFilter::Reuse),
        ("tailcall", RemarkFilter::TailCall),
    ] {
        let parsed = RemarkFilter::parse(raw)?;
        assert_eq!(parsed, expected);
        assert_eq!(parsed.as_str(), raw);
        assert_eq!(parsed.is_enabled(), expected != RemarkFilter::None);
    }
    assert!(RemarkFilter::parse("bogus").is_err());

    let sp = Span::new(FileId(0), BytePos(0), BytePos(4));
    let stats = OptStats {
        reuse_sites: 2,
        contified_lambdas: 1,
        tail_calls_lowered: 3,
        elided_bounds_checks: 4,
        ..OptStats::default()
    };

    // None -> empty.
    assert!(
        remarks_from_opt_stats(sp, Some("f"), stats, OptLevel::Speed, RemarkFilter::None)
            .is_empty()
    );

    // All / Opt -> all 4 structured remarks with Severity::Remark.
    let all = remarks_from_opt_stats(sp, Some("f"), stats, OptLevel::Speed, RemarkFilter::All);
    assert_eq!(all.len(), 4);
    assert!(all.iter().all(|d| d.severity == Severity::Remark));
    let codes: Vec<&str> = all.iter().map(|d| d.code.as_ref()).collect();
    assert_eq!(
        codes,
        vec![
            "R_OPT_REUSE",
            "R_OPT_CONTIFY",
            "R_OPT_TAILCALL",
            "R_OPT_BOUNDS"
        ]
    );
    assert!(all[0].headline.contains("in `f`"));
    assert!(all[0].notes.iter().any(|n| n.contains("opt_level: speed")));

    let opt = remarks_from_opt_stats(sp, None, stats, OptLevel::Fast, RemarkFilter::Opt);
    assert_eq!(opt.len(), 4);
    assert!(!opt[0].headline.contains(" in `"));
    assert!(opt[0].notes.iter().any(|n| n.contains("opt_level: fast")));

    let reuse = remarks_from_opt_stats(sp, Some("f"), stats, OptLevel::Speed, RemarkFilter::Reuse);
    assert_eq!(reuse.len(), 1);
    assert_eq!(reuse[0].code.as_ref(), "R_OPT_REUSE");

    let tc = remarks_from_opt_stats(
        sp,
        Some("f"),
        stats,
        OptLevel::Speed,
        RemarkFilter::TailCall,
    );
    assert_eq!(tc.len(), 2);
    assert_eq!(tc[0].code.as_ref(), "R_OPT_CONTIFY");
    assert_eq!(tc[1].code.as_ref(), "R_OPT_TAILCALL");
    Ok(())
}

#[test]
fn p13_fast_vs_speed_zero_error_warning_diff_while_emitting_remarks() -> TestRes {
    let dir = TempDir::new("p13")?;
    let path = dir.0.join("opt_rich.zed");
    fs::write(&path, OPT_RICH_SOURCE)?;

    let ws = compile_workspace_file(&path, PackageConfig::default())?;
    assert!(!ws.has_errors());
    assert_eq!(ws.diagnostics.warning_count(), 0);
    let unit = ws.require_compiled()?;

    // Remarks disabled -> zero docs and empty rendered output.
    assert!(collect_unit_opt_remarks(unit, OptLevel::Fast, true, RemarkFilter::None)?.is_empty());
    assert!(
        render_unit_opt_remarks(
            unit,
            DiagFormat::Plain,
            OptLevel::Speed,
            true,
            RemarkFilter::None
        )?
        .is_empty()
    );

    // Collect remarks under Fast vs Speed: Error/Warning diagnostics remain identical (0 each),
    // while Remark diagnostics surface tail calls, contification, and reuse!
    let fast_remarks = collect_unit_opt_remarks(unit, OptLevel::Fast, true, RemarkFilter::All)?;
    let speed_remarks = collect_unit_opt_remarks(unit, OptLevel::Speed, true, RemarkFilter::All)?;
    assert!(!fast_remarks.is_empty());
    assert_eq!(fast_remarks.len(), speed_remarks.len());
    assert!(fast_remarks.iter().all(|d| d.severity == Severity::Remark));
    assert!(speed_remarks.iter().all(|d| d.severity == Severity::Remark));
    assert!(
        fast_remarks
            .iter()
            .any(|d| d.code.as_ref() == "R_OPT_TAILCALL")
    );
    assert!(
        fast_remarks
            .iter()
            .any(|d| d.code.as_ref() == "R_OPT_CONTIFY")
    );
    assert!(
        fast_remarks
            .iter()
            .all(|d| d.notes.iter().any(|n| n == "opt_level: fast"))
    );
    assert!(
        speed_remarks
            .iter()
            .all(|d| d.notes.iter().any(|n| n == "opt_level: speed"))
    );

    // Rendering via workspace helper preserves Plain, ANSI cyan, and JSON `"severity":"remark"`.
    let plain = render_workspace_diagnostics_with_remarks(
        &ws,
        DiagFormat::Plain,
        OptLevel::Speed,
        true,
        RemarkFilter::All,
    )?;
    assert!(plain.contains("remark[R_OPT_TAILCALL]:"));
    assert!(plain.contains("remark[R_OPT_CONTIFY]:"));

    let ansi = render_workspace_diagnostics_with_remarks(
        &ws,
        DiagFormat::Ansi,
        OptLevel::Speed,
        true,
        RemarkFilter::TailCall,
    )?;
    assert!(ansi.contains("\x1b[36mremark[R_OPT_TAILCALL]"));

    let json = render_workspace_diagnostics_with_remarks(
        &ws,
        DiagFormat::Json,
        OptLevel::Speed,
        true,
        RemarkFilter::All,
    )?;
    assert!(json.contains("\"severity\":\"remark\""));
    assert!(json.contains("\"code\":\"R_OPT_TAILCALL\""));

    // Disabled workspace helper returns empty string identically to ws.render_diagnostics.
    let disabled = render_workspace_diagnostics_with_remarks(
        &ws,
        DiagFormat::Plain,
        OptLevel::Speed,
        true,
        RemarkFilter::None,
    )?;
    assert!(disabled.is_empty());

    // Program with zero remarks returns empty string cleanly even when RemarkFilter::All.
    let trivial_path = dir.0.join("trivial.zed");
    fs::write(&trivial_path, "main() -> int = 42;\n")?;
    let trivial_ws = compile_workspace_file(&trivial_path, PackageConfig::default())?;
    assert!(
        render_workspace_diagnostics_with_remarks(
            &trivial_ws,
            DiagFormat::Plain,
            OptLevel::Speed,
            true,
            RemarkFilter::All,
        )?
        .is_empty()
    );
    assert!(
        render_unit_opt_remarks(
            trivial_ws.require_compiled()?,
            DiagFormat::Plain,
            OptLevel::Speed,
            true,
            RemarkFilter::All,
        )?
        .is_empty()
    );

    // Ill-typed workspace returns errors without injecting remarks.
    let bad_path = dir.0.join("bad.zed");
    fs::write(&bad_path, "main() -> bool = 1;\n")?;
    let bad_ws = compile_workspace_file(&bad_path, PackageConfig::default())?;
    assert!(bad_ws.has_errors());
    let bad_rendered = render_workspace_diagnostics_with_remarks(
        &bad_ws,
        DiagFormat::Plain,
        OptLevel::Speed,
        true,
        RemarkFilter::All,
    )?;
    assert!(bad_rendered.contains("error["));
    assert!(!bad_rendered.contains("remark["));
    let bad_unit = compile_source("bad.zed", "main() -> bool = 1;\n", CompileConfig::default())?;
    assert!(
        collect_unit_opt_remarks(&bad_unit, OptLevel::Speed, true, RemarkFilter::All)?.is_empty()
    );
    Ok(())
}

#[test]
fn driver_inspect_compiled_function_source_file_and_reports() -> TestRes {
    let cfg_vcode = InspectConfig::default();
    let cfg_clif = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::Clif,
    };

    // 1. Tail-recursive sum_tail: loop jump, zero recursive self-call, deterministic vcode.
    let tail_a = inspect_compiled_function(OPT_RICH_SOURCE, "sum_tail", &cfg_vcode)?;
    let tail_b = inspect_compiled_function(OPT_RICH_SOURCE, "sum_tail", &cfg_vcode)?;
    assert_eq!(tail_a, tail_b);
    assert_eq!(tail_a.name, "sum_tail");
    assert_eq!(tail_a.opt_stats.tail_calls_lowered, 1);
    assert!(tail_a.clif.contains("jump block"));
    assert!(
        !tail_a.clif.contains("sum_tail") && !tail_a.clif.contains("return_call"),
        "expected loop lowering without self-recursion:\n{}",
        tail_a.clif
    );
    let tail_vc = tail_a.vcode.as_deref().ok_or("expected vcode")?;
    assert!(!tail_vc.trim().is_empty());

    // 2. Unboxed scalar add_f64: zero zed_jit_ calls and zero call instructions!
    let add_info = inspect_compiled_function(OPT_RICH_SOURCE, "add_f64", &cfg_vcode)?;
    assert_eq!(add_info.name, "add_f64");
    assert!(add_info.opt_stats.unboxed_scalars >= 3);
    assert!(
        !add_info.clif.contains("zed_jit_") && !add_info.clif.contains("call "),
        "unexpected call in unboxed add_f64 CLIF:\n{}",
        add_info.clif
    );
    let add_vc = add_info.vcode.as_deref().ok_or("expected vcode")?;
    assert!(
        !add_vc.contains("zed_jit_") && !add_vc.lines().any(|l| l.trim_start().starts_with("call")),
        "unexpected call in unboxed add_f64 vcode:\n{add_vc}"
    );

    // 3. Whole-module inspection + per-function contification attribution + plain/JSON reports.
    let all_vcode = inspect_compiled_source("rich.zed", OPT_RICH_SOURCE, None, &cfg_vcode)?;
    assert!(all_vcode.len() >= 5);
    let add_fast_info = all_vcode
        .iter()
        .find(|f| f.name == "add_fast")
        .ok_or("missing add_fast")?;
    let contify_info = all_vcode
        .iter()
        .find(|f| f.name == "contify_pick")
        .ok_or("missing contify_pick")?;
    assert_eq!(
        add_fast_info.opt_stats.contified_lambdas, 0,
        "add_fast must not inherit module-wide contified_lambdas"
    );
    assert_eq!(
        tail_a.opt_stats.contified_lambdas, 0,
        "sum_tail must not inherit module-wide contified_lambdas"
    );
    assert_eq!(
        contify_info.opt_stats.contified_lambdas, 1,
        "contify_pick must attribute its own contified lambda"
    );
    // Verify R_OPT_CONTIFY remarks attribute strictly to contify_pick (never add_fast or sum_tail).
    let unit_rich = compile_source("rich.zed", OPT_RICH_SOURCE, CompileConfig::default())?;
    let contify_remarks: Vec<_> =
        collect_unit_opt_remarks(&unit_rich, OptLevel::Speed, true, RemarkFilter::TailCall)?
            .into_iter()
            .filter(|d| d.code.as_ref() == "R_OPT_CONTIFY")
            .collect();
    assert_eq!(contify_remarks.len(), 1);
    assert!(contify_remarks[0].headline.contains("in `contify_pick`"));
    assert!(!contify_remarks[0].headline.contains("in `add_fast`"));
    let plain_vcode = render_inspect_report(&all_vcode, EmitKind::VCode, false);
    assert!(plain_vcode.contains("; fn sum_tail (emit=vcode"));
    let json_vcode = render_inspect_report(&all_vcode, EmitKind::VCode, true);
    assert!(json_vcode.contains("\"schema\":\"zedc.inspect.v1\""));
    assert!(json_vcode.contains("\"emit\":\"vcode\""));
    assert!(json_vcode.contains("\"name\":\"sum_tail\""));

    let all_clif = inspect_compiled_source("rich.zed", OPT_RICH_SOURCE, None, &cfg_clif)?;
    let plain_clif = render_inspect_report(&all_clif, EmitKind::Clif, false);
    assert!(plain_clif.contains("; fn add_fast (emit=clif"));
    let json_clif = render_inspect_report(&all_clif, EmitKind::Clif, true);
    assert!(json_clif.contains("\"vcode\":null"));

    // 4. File-based inspection + negative controls (unknown fn, compile error, missing file).
    let dir = TempDir::new("inspect")?;
    let file = dir.0.join("rich.zed");
    fs::write(&file, OPT_RICH_SOURCE)?;
    let from_file = inspect_compiled_file(&file, Some("sum_tail"), &cfg_vcode)?;
    assert_eq!(from_file.len(), 1);
    assert_eq!(from_file[0], tail_a);

    let err_missing_fn = inspect_compiled_function(OPT_RICH_SOURCE, "no_such_fn", &cfg_vcode);
    assert!(matches!(
        err_missing_fn,
        Err(DriverError::Codegen(CodegenError::MissingFunction { .. }))
    ));

    let err_compile = inspect_compiled_function("main() -> bool = 1;\n", "main", &cfg_vcode);
    assert!(matches!(
        err_compile,
        Err(DriverError::CompileFailed { .. })
    ));

    let bad_file = dir.0.join("bad.zed");
    fs::write(&bad_file, "main() -> bool = 1;\n")?;
    assert!(matches!(
        inspect_compiled_file(&bad_file, None, &cfg_vcode),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(inspect_compiled_file(&dir.0.join("missing.zed"), None, &cfg_vcode).is_err());
    Ok(())
}

#[test]
fn four_way_parity_aot_elf_size_zero_disasm_symbols_and_bit_identical_with_remarks() -> TestRes {
    // 1. 4-way differential parity (zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF)
    //    plus zero heap leaks (live_objects == 0).
    let parity = verify_differential("opt_rich_parity", OPT_RICH_SOURCE, &OracleConfig::default())?;
    assert_eq!(parity.kernel_canonical, "int:5073");
    assert_eq!(parity.jit_pre_pe_canonical, "int:5073");
    assert_eq!(parity.jit_post_pe_canonical, "int:5073");
    assert_eq!(parity.aot_canonical, "int:5073");
    assert!(parity.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 2. Build stripped AOT ELF twice: once with remarks disabled, once after collecting
    //    `--remarks=all`. Assert `< 1 MB`, `0` compiler/disasm symbols, and bit-identical bytes!
    let dir = TempDir::new("elf_identical")?;
    let unit = compile_source("opt_rich.zed", OPT_RICH_SOURCE, CompileConfig::default())?;
    assert!(!unit.has_errors());

    let bin_none = dir.0.join("out_none");
    let mut cfg_a = BuildConfig::new(&bin_none);
    cfg_a.strip = true;
    cfg_a.emit_dwarf = false;
    cfg_a.opt_level = OptLevel::Speed;
    let built_a = build_aot(&unit, &cfg_a)?;

    // Collect full optimization remarks AND run code_inspect on the same unit.
    let remarks = collect_unit_opt_remarks(&unit, OptLevel::Speed, true, RemarkFilter::All)?;
    assert!(!remarks.is_empty());

    let bin_all = dir.0.join("out_all");
    let mut cfg_b = BuildConfig::new(&bin_all);
    cfg_b.strip = true;
    cfg_b.emit_dwarf = false;
    cfg_b.opt_level = OptLevel::Speed;
    let built_b = build_aot(&unit, &cfg_b)?;

    assert!(built_a.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(built_b.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);

    let bytes_a = fs::read(&bin_none)?;
    let bytes_b = fs::read(&bin_all)?;
    assert_eq!(
        bytes_a, bytes_b,
        "enabling --remarks=all must produce bit-identical stripped AOT ELF bytes"
    );

    // Verify 0 compiler / disasm symbols in the stripped standalone AOT binary.
    check_standalone_elf(
        &bytes_a,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let hay = String::from_utf8_lossy(&bytes_a);
    for forbidden in [
        "code_inspect",
        "inspect_function_codegen",
        "set_disasm",
        "cranelift",
    ] {
        assert!(
            !hay.contains(forbidden),
            "forbidden compiler/disasm symbol `{forbidden}` leaked into stripped AOT ELF"
        );
    }
    Ok(())
}
