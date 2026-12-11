//! End-to-end `R9-00b/repl-futamura` verification suite for the pure-Zed
//! inverse-Futamura four-mode REPL modules (`futamura_parse`, `futamura_zir`,
//! `futamura_native`, `futamura`, `futamura_bench`, `futamura_dispatch`, `repl`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    compile_source_with_mode, format_source_with_mode, inspect_elf64, run_jit,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed_r9_repl_futamura_{tag}_{}_{id}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
    fn path(&self) -> &Path {
        &self.path
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn read_tooling_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/tooling")
        .join(rel);
    Ok(fs::read_to_string(&path)?)
}

fn read_composed_futamura() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in [
        "repl/futamura_parse.zed",
        "repl/futamura_parse_expr.zed",
        "repl/futamura_zir.zed",
        "repl/futamura_zir_wx.zed",
        "repl/futamura_native.zed",
        "repl/futamura.zed",
        "repl/futamura_redef.zed",
        "repl/futamura_bench.zed",
    ] {
        out.push_str(&read_tooling_file(rel)?);
        out.push('\n');
    }
    Ok(out)
}

fn read_full_repl_stack() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in [
        "repl/parse.zed",
        "repl/session.zed",
        "repl/session_commit.zed",
        "repl.zed",
    ] {
        out.push_str(&read_tooling_file(rel)?);
        out.push('\n');
    }
    out.push_str(&read_composed_futamura()?);
    out.push_str(&read_tooling_file("repl/futamura_dispatch.zed")?);
    out.push('\n');
    Ok(out)
}

fn zed_bytes_literal(text: &str) -> String {
    let items: Vec<String> = text.bytes().map(|b| b.to_string()).collect();
    format!("Bytes({})", items.join(", "))
}

fn run_zed_canonical(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] leaked objects");
    Ok(out.canonical)
}

fn has_macho_lc_rpath(bytes: &[u8]) -> bool {
    if bytes.len() < 32
        || u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) != 0xfeed_facf
    {
        return false;
    }
    let ncmds = u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]) as usize;
    let mut off = 32usize;
    for _ in 0..ncmds {
        if off + 8 > bytes.len() {
            break;
        }
        let cmd = u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
        let sz = u32::from_le_bytes([
            bytes[off + 4],
            bytes[off + 5],
            bytes[off + 6],
            bytes[off + 7],
        ]) as usize;
        if cmd == 0x8000_001c {
            return true;
        }
        if sz < 8 {
            break;
        }
        off = off.saturating_add(sz);
    }
    false
}

fn assert_4way_and_stripped_elf(
    tag: &str,
    src: &str,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert!(
        jit_out.live_objects == 0 && jit_out.canonical == expected,
        "[{tag}] JIT mismatch"
    );
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        rep.kernel_canonical == expected
            && rep.jit_pre_pe_canonical == expected
            && rep.jit_post_pe_canonical == expected
            && rep.aot_canonical == expected
    );
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(
        !extract_elf_symbol_records(&obj.bytes)?.is_empty()
            && extract_elf_rpaths(&obj.bytes)?.is_empty()
    );
    let tmp = TempDirGuard::new(tag)?;
    let mut link_cfg = LinkConfig::new(tmp.path().join(tag));
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] leaked compiler symbol `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty() && !has_macho_lc_rpath(&elf_bytes));
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success() && String::from_utf8(out.stdout)?.trim() == expected);
    Ok(linked.size_bytes)
}

#[test]
fn r9_repl_futamura_modules_parse_format_and_check_uniform_blocks() -> TestRes {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    for rel in [
        "repl.zed",
        "repl/futamura_parse.zed",
        "repl/futamura_parse_expr.zed",
        "repl/futamura_zir.zed",
        "repl/futamura_zir_wx.zed",
        "repl/futamura_native.zed",
        "repl/futamura.zed",
        "repl/futamura_redef.zed",
        "repl/futamura_bench.zed",
        "repl/futamura_dispatch.zed",
    ] {
        let src = read_tooling_file(rel)?;
        let loc = src.lines().count();
        assert!(
            loc <= 500,
            "[{rel}] {loc} LOC exceeds 500-LOC module budget"
        );
        let fmt1 = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        let fmt2 = format_source_with_mode(rel, &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "[{rel}] formatter not idempotent"
        );
    }
    let parse_pair = format!(
        "{}\n{}\n",
        read_tooling_file("repl/futamura_parse.zed")?,
        read_tooling_file("repl/futamura_parse_expr.zed")?
    );
    let zir_pair = format!(
        "{}\n{}\n",
        read_tooling_file("repl/futamura_zir.zed")?,
        read_tooling_file("repl/futamura_zir_wx.zed")?
    );
    for (rel, src) in [
        ("repl.zed", read_tooling_file("repl.zed")?),
        ("repl/futamura_parse+expr.zed", parse_pair),
        ("repl/futamura_zir+wx.zed", zir_pair),
    ] {
        let mut interner = Interner::new();
        let (parsed, _, typed) = check_module_source_with_config(
            FileId(0),
            &src,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(
            parsed.errors.is_empty() && typed.diags.is_empty(),
            "[{rel}] check failed"
        );
    }
    let full = read_full_repl_stack()?;
    let mut interner = Interner::new();
    let (parsed, _, typed) =
        check_module_source_with_config(FileId(0), &full, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty() && typed.diags.is_empty(),
        "composed check failed: {:?} {:?}",
        parsed.errors,
        typed.diags
    );
    Ok(())
}

const UNIFIED_4WAY_DRIVER: &str = r#"
main() -> (int, int, int, int) = {
    fn_src = Bytes(102, 110, 40, 120, 41, 32, 61, 32, 120, 32, 42, 32, 54, 32, 43, 32, 54);
    pv = match fparse_compile_source(fn_src, 0, 0, false) {
        #invalidZir -> 0,
        pkt -> match fzir_check_four_mode_parity_src(fn_src, fzir_from_packet(pkt), 6, 768) {
            #invalidZir -> 0, #capDenied -> 0, #divByZero -> 0, #parityMismatch -> 0,
            v -> if v.agreed { v.val } else { 0 },
        },
    };
    (fparse_self_check(), fzir_self_check(), rfut_self_check(), pv)
};
"#;

#[test]
fn r9_repl_futamura_4way_parity_and_stripped_aot_elf_hygiene() -> TestRes {
    let parse_src = format!(
        "{}\n{}\n",
        read_tooling_file("repl/futamura_parse.zed")?,
        read_tooling_file("repl/futamura_parse_expr.zed")?
    );
    let zir_src = format!(
        "{}\n{}\n",
        read_tooling_file("repl/futamura_zir.zed")?,
        read_tooling_file("repl/futamura_zir_wx.zed")?
    );
    let facade_src = read_tooling_file("repl.zed")?;
    let composed = read_composed_futamura()?;
    let _ = assert_4way_and_stripped_elf(
        "r9_rfut_parse",
        &format!("{parse_src}\nmain() -> int = fparse_self_check();\n"),
        "int:42",
    )?;
    let _ = assert_4way_and_stripped_elf(
        "r9_rfut_zir",
        &format!("{zir_src}\nmain() -> int = fzir_self_check();\n"),
        "int:42",
    )?;
    let _ = assert_4way_and_stripped_elf(
        "r9_rfut_engine",
        &format!("{composed}\nmain() -> int = rfut_self_check();\n"),
        "int:42",
    )?;
    let _ = assert_4way_and_stripped_elf(
        "r9_rfut_facade",
        &format!("{facade_src}\nmain() -> int = repl_facade_self_check();\n"),
        "int:42",
    )?;
    let _ = assert_4way_and_stripped_elf(
        "r9_rfut_unified",
        &format!("{composed}\n{UNIFIED_4WAY_DRIVER}"),
        "tuple:(int:42,int:42,int:42,int:42)",
    )?;
    Ok(())
}

#[test]
fn r9_repl_futamura_live_rust_driver_four_mode_equivalence() -> TestRes {
    let composed = read_composed_futamura()?;
    let cases: [(&str, &str, i64, &str); 7] = [
        ("arith_expr", "6 * 7", 0, "main() -> int = 6 * 7;\n"),
        (
            "affine_fn",
            "fn(x) = x * 3 + 2",
            10,
            "f(x: int) -> int = x * 3 + 2;\nmain() -> int = f(10);\n",
        ),
        (
            "branch_true",
            "p -> if p < 5 then p * 10 else p * 2 + 1",
            3,
            "f(p: int) -> int = if p < 5 { p * 10 } else { p * 2 + 1 };\nmain() -> int = f(3);\n",
        ),
        (
            "branch_false",
            "/* comment */ q -> if q < 5 then q * 10 else q * 2 + 1",
            7,
            "f(q: int) -> int = if q < 5 { q * 10 } else { q * 2 + 1 };\nmain() -> int = f(7);\n",
        ),
        (
            "euclid_div_mod",
            "fn(n) = (n div 3) * 100 + (n mod 3)",
            -7,
            "f(n: int) -> int = (n div 3) * 100 + (n mod 3);\nmain() -> int = f(-7);\n",
        ),
        (
            "lazy_if_zero_safe",
            "fn(x) = if x == 0 then 0 else 42 div x",
            0,
            "f(x: int) -> int = if x == 0 { 0 } else { (42 div x) else #divByZero -> -1 };\nmain() -> int = f(0);\n",
        ),
        (
            "lazy_if_nonzero_div",
            "fn(x) = if x == 0 then 0 else 42 div x",
            6,
            "f(x: int) -> int = if x == 0 { 0 } else { (42 div x) else #divByZero -> -1 };\nmain() -> int = f(6);\n",
        ),
    ];
    for (tag, repl_expr, arg0, rust_zed_prog) in cases {
        let rep = verify_differential_with_mode(
            &format!("live_{tag}"),
            rust_zed_prog,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            rep.kernel_canonical == rep.jit_pre_pe_canonical
                && rep.kernel_canonical == rep.jit_post_pe_canonical
                && rep.kernel_canonical == rep.aot_canonical
                && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES
        );
        let lit = zed_bytes_literal(repl_expr);
        let driver = format!(
            "main() -> int = match fparse_compile_source({lit}, 0, 0, false) {{ #invalidZir -> -999999, pkt -> match fzir_check_four_mode_parity_src({lit}, fzir_from_packet(pkt), {arg0}, 768) {{ #invalidZir -> -999998, #capDenied -> -999997, #divByZero -> -999996, #parityMismatch -> -999995, v -> if v.agreed {{ v.val }} else {{ -999994 }} }} }};\n"
        );
        assert_eq!(
            run_zed_canonical(&format!("fut_{tag}"), &format!("{composed}\n{driver}"))?,
            rep.kernel_canonical,
            "[{tag}] mismatch"
        );
    }
    Ok(())
}

#[test]
fn r9_repl_futamura_ieee754_div0_and_alpha_invariance() -> TestRes {
    let composed = read_composed_futamura()?;
    let (f_neg0, f_pos0, f_nan) = (
        zed_bytes_literal("fneg0"),
        zed_bytes_literal("fneg(fneg0)"),
        zed_bytes_literal("fnan"),
    );
    let (div0, div0_taken) = (
        zed_bytes_literal("fn(x) = 42 div x"),
        zed_bytes_literal("fn(x) = if x == 0 then 42 div x else 9"),
    );
    let (br_a, br_b) = (
        zed_bytes_literal("p -> if p < 5 then p * 10 else p * 2 + 1"),
        zed_bytes_literal("/* alpha */ q -> if q < 5 then q * 10 else q * 2 + 1"),
    );
    let edge_driver = format!(
        r#"
main() -> (int, int, int, int, int) = {{
    neg0_ok = match fparse_compile_source({f_neg0}, 0, 0, false) {{ #invalidZir -> 0, p -> match fzir_check_four_mode_parity_src({f_neg0}, fzir_from_packet(p), 0, 768) {{ #invalidZir -> 0, #capDenied -> 0, #divByZero -> 0, #parityMismatch -> 0, v -> if v.agreed && v.ty_tag == 5 && v.val == 0 && v.val_hi == 2147483648 {{ 1 }} else {{ 0 }} }} }};
    pos0_ok = match fparse_compile_source({f_pos0}, 0, 0, false) {{ #invalidZir -> 0, p -> match fzir_check_four_mode_parity_src({f_pos0}, fzir_from_packet(p), 0, 768) {{ #invalidZir -> 0, #capDenied -> 0, #divByZero -> 0, #parityMismatch -> 0, v -> if v.agreed && v.ty_tag == 5 && v.val == 0 && v.val_hi == 0 {{ 1 }} else {{ 0 }} }} }};
    nan_ok = match fparse_compile_source({f_nan}, 0, 0, false) {{ #invalidZir -> 0, p -> match fzir_check_four_mode_parity_src({f_nan}, fzir_from_packet(p), 0, 768) {{ #invalidZir -> 0, #capDenied -> 0, #divByZero -> 0, #parityMismatch -> 0, v -> if v.agreed && v.ty_tag == 5 && v.val == 1 && v.val_hi == 2146959360 {{ 1 }} else {{ 0 }} }} }};
    div0_ok = match fparse_compile_source({div0}, 0, 0, false) {{ #invalidZir -> 0, p -> match fzir_check_four_mode_parity_src({div0}, fzir_from_packet(p), 0, 768) {{ #divByZero -> 1, _ -> 0 }} }};
    div0_t_ok = match fparse_compile_source({div0_taken}, 0, 0, false) {{ #invalidZir -> 0, p -> match fzir_check_four_mode_parity_src({div0_taken}, fzir_from_packet(p), 0, 768) {{ #divByZero -> 1, _ -> 0 }} }};
    ha = match fparse_compile_source({br_a}, 0, 0, false) {{ #invalidZir -> -1, p -> p.alpha_hash }};
    hb = match fparse_compile_source({br_b}, 0, 0, false) {{ #invalidZir -> -2, p -> p.alpha_hash }};
    (neg0_ok, pos0_ok, nan_ok, div0_ok + div0_t_ok, if ha > 0 && ha == hb {{ 1 }} else {{ 0 }})
}};
"#
    );
    assert_eq!(
        run_zed_canonical("fut_ieee_and_div0", &format!("{composed}\n{edge_driver}"))?,
        "tuple:(int:1,int:1,int:1,int:2,int:1)"
    );
    Ok(())
}

#[test]
fn r9_repl_futamura_command_parsing_and_thresholds() -> TestRes {
    let full = read_full_repl_stack()?;
    let lits = [
        ":mode auto",
        ":mode interp",
        ":mode jit",
        ":mode turbo",
        ":mode   ",
        ":zir fn(x) = x * 3 + 2",
        ":eval-zir 0",
        ":compile-zir 0",
        ":eval-zir xyz",
        ":parity 6 * 7",
        ":redef 0 fn(x) = x * 4 + 1",
        ":undo",
        ":doc CompileDag",
        ":unknown-cmd",
    ];
    let b: Vec<String> = lits.iter().map(|s| zed_bytes_literal(s)).collect();
    let driver = format!(
        r#"
main() -> (int, int) = {{
    p1 = match fparse_command({0}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 7 && c.mode_arg == 0 {{ 1 }} else {{ 0 }} }};
    p2 = match fparse_command({1}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 7 && c.mode_arg == 1 {{ 1 }} else {{ 0 }} }};
    p3 = match fparse_command({2}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 7 && c.mode_arg == 2 {{ 1 }} else {{ 0 }} }};
    p4 = match fparse_command({3}) {{ #invalidMode -> 1, _ -> 0 }};
    p5 = match fparse_command({4}) {{ #missingArg -> 1, _ -> 0 }};
    p6 = match fparse_command({5}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 8 && c.has_arg {{ 1 }} else {{ 0 }} }};
    p7 = match fparse_command({6}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 9 && c.num_arg == 0 {{ 1 }} else {{ 0 }} }};
    p8 = match fparse_command({7}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 10 && c.num_arg == 0 {{ 1 }} else {{ 0 }} }};
    p9 = match fparse_command({8}) {{ #invalidArg -> 1, _ -> 0 }};
    p10 = match fparse_command({9}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 11 && c.has_arg {{ 1 }} else {{ 0 }} }};
    p11 = match fparse_command({10}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 12 && c.num_arg == 0 && c.has_arg {{ 1 }} else {{ 0 }} }};
    p12 = match fparse_command({11}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 6 {{ 1 }} else {{ 0 }} }};
    p13 = match fparse_command({13}) {{ #unknownCommand -> 1, _ -> 0 }};
    d_ez = match repl_dispatch_futamura_command({6}, 256, 42, 1, 5, true, 0) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, #capDenied -> 0, r -> if r.cmd_kind == 9 && r.val == 42 {{ 1 }} else {{ 0 }} }};
    d_cz = match repl_dispatch_futamura_command({7}, 768, 42, 1, 5, true, 0) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, #capDenied -> 0, r -> if r.cmd_kind == 10 {{ 1 }} else {{ 0 }} }};
    d_mj = match repl_dispatch_futamura_command({2}, 768, 0, 1, 0, false, 0) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, #capDenied -> 0, r -> if r.cmd_kind == 7 {{ 1 }} else {{ 0 }} }};
    d_doc = match repl_dispatch_futamura_command({12}, 0, 0, 0, 0, true, 5) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, #capDenied -> 0, r -> if r.cmd_kind == 2 && r.doc_code == 5 {{ 1 }} else {{ 0 }} }};
    t_tiny = match rfut_jit_threshold(0, 40, 11, 1) {{ #invalidConfig -> -1, v -> v }};
    t_bal = match rfut_jit_threshold(1, 40, 11, 1) {{ #invalidConfig -> -1, v -> v }};
    t_thru = match rfut_jit_threshold(2, 40, 11, 1) {{ #invalidConfig -> -1, v -> v }};
    t_play = match rfut_jit_threshold(3, 40, 11, 1) {{ #invalidConfig -> -1, v -> v }};
    t_bad = match rfut_jit_threshold(1, 40, 5, 5) {{ #invalidConfig -> 1, _ -> 0 }};
    (p1+p2+p3+p4+p5+p6+p7+p8+p9+p10+p11+p12+p13+d_ez+d_cz+d_mj+d_doc, if t_tiny == 16 && t_bal == 4 && t_play == 2 && t_thru == 1 && t_bad == 1 {{ 1 }} else {{ 0 }})
}};
"#,
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13]
    );
    assert_eq!(
        run_zed_canonical("fut_cmd_thresh", &format!("{full}\n{driver}"))?,
        "tuple:(int:17,int:1)"
    );
    Ok(())
}

const TIERING_REDEF_UNDO_DRIVER: &str = r#"
local un_s(r: FutamuraSession | #invalidSlot | #invalidConfig | #capDenied | #fnRemoved | #invalidMode | #emptyHistory, fb: FutamuraSession) -> FutamuraSession =
    match r { #invalidSlot -> fb, #invalidConfig -> fb, #capDenied -> fb, #fnRemoved -> fb, #invalidMode -> fb, #emptyHistory -> fb, st -> st };

local un_c(r: FutamuraCallOut | #invalidSlot | #fnRemoved | #capDenied | #invalidZir | #divByZero, fb: FutamuraSession) -> FutamuraSession =
    match r { #invalidSlot -> fb, #fnRemoved -> fb, #capDenied -> fb, #invalidZir -> fb, #divByZero -> fb, o -> o.session };

main() -> (int, int, int, int) = {
    s0 = match rfut_session_new(16, 1, 0, 768) { #invalidConfig -> rfut_build_sized_session(1), st -> st };
    s1 = un_s(rfut_define_fn(s0, 0, 1001, 501, 3, 2, 0), s0);
    s2 = un_s(rfut_define_fn(s1, 1, 1002, 502, 5, 1, 0), s1);
    s3 = un_s(rfut_add_binding(s2, 0, 32), s2);
    s4 = un_s(rfut_add_binding(s3, 1, 51), s3);
    s5 = un_s(rfut_add_binding(s4, -1, 99), s4);
    c1 = rfut_call_slot(s5, 0, 10); s6 = un_c(c1, s5);
    c2 = rfut_call_slot(s6, 0, 10); s7 = un_c(c2, s6);
    c3 = rfut_call_slot(s7, 0, 10); s8 = un_c(c3, s7);
    c4 = rfut_call_slot(s8, 0, 10); s9 = un_c(c4, s8);
    promo_ok = match c1 { #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, #invalidZir -> 0, #divByZero -> 0, o1 ->
        match c2 { #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, #invalidZir -> 0, #divByZero -> 0, o2 ->
            match c3 { #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, #invalidZir -> 0, #divByZero -> 0, o3 ->
                match c4 { #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, #invalidZir -> 0, #divByZero -> 0, o4 ->
                    if o1.val == 32 && o1.exec_tier == 0 && !o1.promoted && o2.val == 32 && o2.exec_tier == 0 && !o2.promoted
                        && o3.val == 32 && o3.exec_tier == 1 && o3.promoted && o4.val == 32 && o4.exec_tier == 1 && !o4.promoted
                        && o4.session.native_compiles == 1 && o4.session.active_code_pages == 1 && rfut_verify_reconciled(o4.session) { 1 } else { 0 }
                }
            }
        }
    };
    si0 = un_s(rfut_set_mode(s9, 1), s9);
    si1 = un_c(rfut_call_slot(si0, 1, 10), si0);
    si2 = un_c(rfut_call_slot(si1, 1, 10), si1);
    ci3 = rfut_call_slot(si2, 1, 10); si3 = un_c(ci3, si2);
    sj0 = un_s(rfut_set_mode(si3, 2), si3);
    sj1 = un_s(rfut_define_fn(sj0, 2, 1003, 503, 2, 10, 0), sj0);
    mode_ok = match ci3 {
        #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, #invalidZir -> 0, #divByZero -> 0,
        o -> if o.exec_tier == 0 && !o.promoted && o.val == 51 && sj1.active_code_pages == 2 && sj1.native_compiles == 2 { 1 } else { 0 },
    };
    sa = un_s(rfut_set_mode(sj1, 0), sj1);
    r_cp1 = rfut_redef_fn(sa, 0, 1001, 501, 3, 2, 0);
    sa1 = match r_cp1 { #invalidSlot -> sa, #fnRemoved -> sa, #capDenied -> sa, o -> o.session };
    r_cp2 = rfut_redef_fn(sa1, 0, 2001, 501, 4, 1, 0);
    sa2 = match r_cp2 { #invalidSlot -> sa1, #fnRemoved -> sa1, #capDenied -> sa1, o -> o.session };
    c_after_cp2 = rfut_call_slot(sa2, 0, 10); sa3 = un_c(c_after_cp2, sa2);
    su2 = un_s(rfut_undo_redef(sa3), sa3);
    c_after_undo2 = rfut_call_slot(su2, 0, 10); su2b = un_c(c_after_undo2, su2);
    r_cp3 = rfut_redef_fn(su2b, 0, 3001, 999, 6, 0, 0);
    sa4 = match r_cp3 { #invalidSlot -> su2b, #fnRemoved -> su2b, #capDenied -> su2b, o -> o.session };
    su3 = un_s(rfut_undo_redef(sa4), sa4);
    empty_u = match rfut_undo_redef(su3) { #emptyHistory -> 1, _ -> 0 };
    redef_ok = match r_cp1 { #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, o1 ->
        match r_cp2 { #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, o2 ->
            match c_after_cp2 { #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, #invalidZir -> 0, #divByZero -> 0, v2 ->
                match c_after_undo2 { #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, #invalidZir -> 0, #divByZero -> 0, vu ->
                    match r_cp3 { #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, o3 ->
                        if o1.checkpoint == 1 && !o1.swapped && !o1.recompiled && o1.dropped == 0
                            && o2.checkpoint == 2 && o2.swapped && o2.dropped == 0 && o2.clean_preserved == 3
                            && v2.val == 41 && vu.val == 32 && o3.checkpoint == 3 && o3.dropped == 1 && o3.clean_preserved == 2
                            && su3.live_bindings == 3 && su3.dropped_bindings == 0 && empty_u == 1
                            && rfut_verify_reconciled(sa2) && rfut_verify_reconciled(sa4) && rfut_verify_reconciled(su3)
                        { 1 } else { 0 }
                    }
                }
            }
        }
    };
    srem = un_s(rfut_remove_fn(su3, 0), su3);
    rem_call = match rfut_call_slot(srem, 0, 10) { #fnRemoved -> 1, _ -> 0 };
    rem_redef = match rfut_redef_fn(srem, 0, 4001, 501, 1, 0, 0) { #fnRemoved -> 1, _ -> 0 };
    rem_ok = if rem_call == 1 && rem_redef == 1 && srem.live_bindings == 2 && srem.active_code_pages == 1 && rfut_verify_reconciled(srem) { 1 } else { 0 };
    (promo_ok, mode_ok, redef_ok, rem_ok)
};
"#;

#[test]
fn r9_repl_futamura_adaptive_tiering_redef_undo_remove() -> TestRes {
    let full = read_full_repl_stack()?;
    assert_eq!(
        run_zed_canonical(
            "fut_tier_redef",
            &format!("{full}\n{TIERING_REDEF_UNDO_DRIVER}")
        )?,
        "tuple:(int:1,int:1,int:1,int:1)"
    );
    Ok(())
}

#[test]
fn r9_repl_futamura_adversarial_security_caps_zir_wx() -> TestRes {
    let full = read_full_repl_stack()?;
    let lits = [
        ":mode auto",
        ":mode jit",
        ":mode turbo",
        ":mode!auto",
        ":compile-zir 0",
        "fn(x) = if secret < x then 1 else 2",
        "fn(x) = secret div x",
        "fn(x) = secret mod x",
    ];
    let b: Vec<String> = lits.iter().map(|s| zed_bytes_literal(s)).collect();
    let driver = format!(
        r#"
main() -> (int, int, int, int) = {{
    good = fzir_build_affine_fn(3, 2, 0);
    a1 = match fzir_eval_zir(good, 5, 255, 3) {{ #capDenied -> 1, _ -> 0 }};
    a2 = match fzir_lower_to_wx_page(good, 1, 0, 1, 1, 256) {{ #capDenied -> 1, _ -> 0 }};
    a3 = match fzir_verify_module(good with {{ required_caps = 64 }}, 768) {{ #capDenied -> 1, _ -> 0 }};
    a4 = match fzir_verify_module(good with {{ required_caps = 2048 }}, 1023) {{ #capDenied -> 1, _ -> 0 }};
    a5 = match repl_dispatch_futamura_command({0}, 255, 0, 1, 0, false, 0) {{ #capDenied -> 1, _ -> 0 }};
    a6 = match repl_dispatch_futamura_command({4}, 256, 0, 1, 0, false, 0) {{ #capDenied -> 1, _ -> 0 }};
    a7 = match repl_dispatch_futamura_command({1}, 256, 0, 1, 0, false, 0) {{ #capDenied -> 1, _ -> 0 }};
    a8 = match repl_dispatch_futamura_command({2}, 768, 0, 1, 0, false, 0) {{ #invalidScript -> 1, _ -> 0 }};
    a9 = match repl_dispatch_futamura_command({3}, 768, 0, 1, 0, false, 0) {{ #invalidScript -> 1, _ -> 0 }};
    b_ops_bad = [1, 0, 99, 0, 2, 12]; b_aa_fwd = [0, 3, 5, 2, 2, 4]; b_ops_noret = [1, 0, 4, 0, 2, 2];
    b1 = match fzir_verify_module(good with {{ ops = b_ops_bad, alpha_hash = fzir_compute_alpha_hash(b_ops_bad, good.arg_a, good.arg_b, 1, 1) }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    b2 = match fzir_verify_module(good with {{ arg_a = b_aa_fwd, alpha_hash = fzir_compute_alpha_hash(good.ops, b_aa_fwd, good.arg_b, 1, 1) }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    b3 = match fzir_verify_module(good with {{ ops = b_ops_noret, alpha_hash = fzir_compute_alpha_hash(b_ops_noret, good.arg_a, good.arg_b, 1, 1) }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    b4 = match fzir_verify_module(good with {{ rc_drops = 3 }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    b5 = match fzir_verify_module(good with {{ rc_drops = 7 }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    b6 = match fzir_verify_module(good with {{ alpha_hash = good.alpha_hash + 1 }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    b7 = match fzir_verify_module(good with {{ rc_allocs = 0, rc_drops = 0, rc_live_out = 0 }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    b8_m = good with {{ ops = [0, 12], arg_a = [7, 0], arg_b = [0, 0], ret_ty = 5, node_ranks = [0, 1], rank_from = [0], rank_to = [1], alpha_hash = fzir_compute_alpha_hash([0, 12], [7, 0], [0, 0], 1, 5), rc_allocs = 2, rc_drops = 1 }};
    b8 = match fzir_verify_module(b8_m, 768) {{ #invalidZir -> 1, _ -> 0 }};
    b9_m = good with {{ ops = [10, 0, 2, 12], arg_a = [0, 1, 0, 2], arg_b = [2147483648, 0, 1, 0], ret_ty = 1, node_ranks = [0, 1, 2, 3], rank_from = [0, 1, 2], rank_to = [2, 2, 3], alpha_hash = fzir_compute_alpha_hash([10, 0, 2, 12], [0, 1, 0, 2], [2147483648, 0, 1, 0], 1, 1), rc_allocs = 4, rc_drops = 3 }};
    b9 = match fzir_verify_module(b9_m, 768) {{ #invalidZir -> 1, _ -> 0 }};
    ev: Vec(int) = [];
    c1 = match fzir_verify_module(good with {{ node_ranks = [0, 1, 2, 3, 4, 2] }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    cv = match fzir_verify_module(good with {{ node_ranks = [5, 4, 3, 2, 1, 0], rank_from = ev, rank_to = ev }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    c2 = match fparse_compile_source({5}, 0, 1, false) {{ #invalidZir -> 0, p -> match fzir_verify_module(fzir_from_packet(p), 768) {{ #capDenied -> 1, _ -> 0 }} }};
    c3 = match fparse_compile_source({5}, 0, 2, true) {{ #invalidZir -> 0, p -> match fzir_verify_module(fzir_from_packet(p), 768) {{ #capDenied -> 1, _ -> 0 }} }};
    c4 = match fparse_compile_source({6}, 0, 2, true) {{ #invalidZir -> 0, p -> match fzir_verify_module(fzir_from_packet(p), 768) {{ #capDenied -> 1, _ -> 0 }} }};
    c5 = match fparse_compile_source({7}, 0, 2, true) {{ #invalidZir -> 0, p -> match fzir_verify_module(fzir_from_packet(p), 768) {{ #capDenied -> 1, _ -> 0 }} }};
    sealed = match fzir_lower_to_wx_page(good, 1, 0, 1, 1, 768) {{ #invalidZir -> FzirWxPage(page_id: 0, slot_id: 0, version: 0, epoch: 0, state: 0, alpha_hash: 0, sig_hash: 0, required_caps: 0, param_count: 0, ret_ty: 1, code_ops: ev, code_a: ev, code_b: ev, code_checksum: 0), #capDenied -> FzirWxPage(page_id: 0, slot_id: 0, version: 0, epoch: 0, state: 0, alpha_hash: 0, sig_hash: 0, required_caps: 0, param_count: 0, ret_ty: 1, code_ops: ev, code_a: ev, code_b: ev, code_checksum: 0), pg -> pg }};
    d1 = match fzn_exec_page(sealed with {{ state = 0 }}, 5, 768, 4) {{ #invalidZir -> 1, _ -> 0 }};
    d2 = match fzn_exec_page(sealed with {{ state = 2 }}, 5, 768, 4) {{ #invalidZir -> 1, _ -> 0 }};
    d3 = match fzn_exec_page(sealed with {{ code_a = [0, 99, 0, 2, 2, 4] }}, 5, 768, 4) {{ #invalidZir -> 1, _ -> 0 }};
    (a1+a2+a3+a4+a5+a6+a7+a8+a9, b1+b2+b3+b4+b5+b6+b7+b8+b9, c1+cv+c2+c3+c4+c5, d1+d2+d3)
}};
"#,
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]
    );
    assert_eq!(
        run_zed_canonical("fut_adv_abcd", &format!("{full}\n{driver}"))?,
        "tuple:(int:9,int:9,int:6,int:3)"
    );
    Ok(())
}

#[test]
fn r9_repl_futamura_adversarial_parser_lookup_and_undo_p03() -> TestRes {
    let full = read_full_repl_stack()?;
    let deep = format!("{}1{}", "(".repeat(70), ")".repeat(70));
    let lits = [
        "if 1 == 1 then fneg0 else 2",
        "if fneg0 then 1 else 2",
        "fneg(42)",
        "-fneg0",
        "fneg0 + 1",
        "(1 < 2) + 3",
        "12345678901234567890",
        &deep,
    ];
    let b: Vec<String> = lits.iter().map(|s| zed_bytes_literal(s)).collect();
    let driver = format!(
        r#"
main() -> int = {{
    fk = [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25];
    fv = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]; sk = [10, 11, 12, 13];
    e1 = if fzir_lookup_slot_o1(fk, fv, 10, 10) == -2 {{ 1 }} else {{ 0 }};
    e2 = if fzir_lookup_slot_o1(fk, fv, 15, -5) == -2 {{ 1 }} else {{ 0 }};
    e3 = if fzir_lookup_slot_o1(fk, fv, 15, 999) == -2 {{ 1 }} else {{ 0 }};
    es = if fzir_lookup_slot_o1(sk, fv, 15, 10) == -2 && fzir_lookup_alpha_o1(fk, sk, 15, 10) == -2 {{ 1 }} else {{ 0 }};
    e4 = match fparse_compile_source({0}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    e5 = match fparse_compile_source({1}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    e6 = match fparse_compile_source({2}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    e7 = match fparse_compile_source({3}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    e8 = match fparse_compile_source({4}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    e9 = match fparse_compile_source({5}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    e10 = match fparse_compile_source({6}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    e11 = match fparse_compile_source({7}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    sr0 = match rfut_session_new(8, 1, 0, 768) {{ #invalidConfig -> rfut_build_sized_session(1), st -> st }};
    bu = match rfut_add_binding(sr0, 0, 1) {{ #invalidSlot -> 1, _ -> 0 }};
    sr1 = match rfut_define_fn(sr0, 0, 11, 22, 2, 1, 0) {{ #invalidSlot -> sr0, #invalidConfig -> sr0, #capDenied -> sr0, st -> st }};
    sr2 = match rfut_define_fn(sr1, 1, 12, 23, 3, 1, 0) {{ #invalidSlot -> sr1, #invalidConfig -> sr1, #capDenied -> sr1, st -> st }};
    sr2b = match rfut_add_binding(sr2, 0, 10) {{ #invalidSlot -> sr2, st -> st }};
    sr2c = match rfut_add_binding(sr2b, 1, 20) {{ #invalidSlot -> sr2b, st -> st }};
    sr2n = match rfut_compile_slot_native(sr2c, 0) {{ #invalidSlot -> sr2c, #fnRemoved -> sr2c, #capDenied -> sr2c, st -> st }};
    opid = sr2n.next_page_id;
    sr3 = match rfut_redef_fn(sr2n, 0, 33, 22, 5, 0, 0) {{ #invalidSlot -> sr2n, #fnRemoved -> sr2n, #capDenied -> sr2n, o -> o.session }};
    sr3b = match rfut_add_binding(sr3, -1, 77) {{ #invalidSlot -> sr3, st -> st }};
    sr4 = match rfut_compile_slot_native(sr3b, 1) {{ #invalidSlot -> sr3b, #fnRemoved -> sr3b, #capDenied -> sr3b, st -> st }};
    sr5 = match rfut_undo_redef(sr4) {{ #emptyHistory -> sr4, #capDenied -> sr4, st -> st }};
    fpid = sr5.next_page_id > opid + 1 && sr5.live_bindings == 3 && rfut_verify_reconciled(sr5);
    sg1 = match rfut_redef_fn(sr5, 0, 44, 99, 6, 0, 0) {{ #invalidSlot -> sr5, #fnRemoved -> sr5, #capDenied -> sr5, o -> o.session }};
    sg2 = match rfut_add_binding(sg1, -1, 88) {{ #invalidSlot -> sg1, st -> st }};
    sg3 = match rfut_remove_fn(sg2, 1) {{ #invalidSlot -> sg2, #capDenied -> sg2, st -> st }};
    bt = match rfut_add_binding(sg3, 1, 99) {{ #invalidSlot -> 1, _ -> 0 }};
    sg4 = match rfut_undo_redef(sg3) {{ #emptyHistory -> sg3, #capDenied -> sg3, st -> st }};
    su_ok = rfut_verify_reconciled(sg4) && sg4.live_bindings == 3 && sg4.bind_state.len == sg4.bind_slot.len;
    sgr = match rfut_redef_fn(sg4, 0, 55, 22, 7, 0, 0) {{ #invalidSlot -> sg4, #fnRemoved -> sg4, #capDenied -> sg4, o -> o.session }};
    ud = match rfut_undo_redef(sgr with {{ granted_caps = 256 }}) {{ #capDenied -> 1, _ -> 0 }};
    sgd = match rfut_define_fn(sgr, 0, 66, 777, 1, 0, 0) {{ #invalidSlot -> sgr, #invalidConfig -> sgr, #capDenied -> sgr, st -> st }};
    dc = match rfut_undo_redef(sgd) {{ #emptyHistory -> 1, _ -> 0 }};
    dok = rfut_verify_reconciled(sgd) && sgd.live_bindings == 2 && dc == 1;
    e1+e2+e3+es+e4+e5+e6+e7+e8+e9+e10+e11+(if bu==1 && bt==1 && fpid && su_ok && ud==1 && dok {{ 2 }} else {{ 0 }})
}};
"#,
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]
    );
    assert_eq!(
        run_zed_canonical("fut_adv_e", &format!("{full}\n{driver}"))?,
        "int:14"
    );
    Ok(())
}

const P16_WPD_REGRESSIONS_DRIVER: &str = r#"
local un_s(r: FutamuraSession | #invalidSlot | #invalidConfig | #capDenied | #fnRemoved | #invalidMode | #emptyHistory, fb: FutamuraSession) -> FutamuraSession =
    match r { #invalidSlot -> fb, #invalidConfig -> fb, #capDenied -> fb, #fnRemoved -> fb, #invalidMode -> fb, #emptyHistory -> fb, st -> st };

main() -> (bool, int, int, int, int) = {
    s0 = match rfut_session_new(8, 1, 0, 768) { #invalidConfig -> rfut_build_sized_session(1), st -> st };
    s1 = un_s(rfut_define_fn(s0, 0, 111, 222, 2, 1, 0), s0);
    // P1-8: monotonic version across redef -> undo -> add_binding (bind_ver == 3).
    r8 = match rfut_redef_fn(s1, 0, 112, 223, 3, 1, 0) { #invalidSlot -> s1, #fnRemoved -> s1, #capDenied -> s1, o -> o.session };
    u8 = un_s(rfut_undo_redef(r8), r8);
    b8 = un_s(rfut_add_binding(u8, 0, 5), u8);
    bv8 = b8.bind_ver[b8.bind_ver.len - 1] else #outOfBounds -> -1;
    // P1-9: dropped_bindings decremented back to 0 on undo + verified.
    s9 = un_s(rfut_add_binding(s1, 0, 42), s1);
    r9 = match rfut_redef_fn(s9, 0, 112, 223, 3, 1, 0) { #invalidSlot -> s9, #fnRemoved -> s9, #capDenied -> s9, o -> o.session };
    u9 = un_s(rfut_undo_redef(r9), r9);
    p19_ok = u9.live_bindings == 1 && u9.dropped_bindings == 0 && rfut_verify_reconciled(u9);
    // NEW-P1-1: binding added at v2 after sig-redef is dropped on undo (bind_state[0]==2, live==0, dropped==1).
    rn1 = match rfut_redef_fn(s1, 0, 112, 223, 3, 1, 0) { #invalidSlot -> s1, #fnRemoved -> s1, #capDenied -> s1, o -> o.session };
    bn1 = un_s(rfut_add_binding(rn1, 0, 77), rn1);
    un1 = un_s(rfut_undo_redef(bn1), bn1);
    bs0 = un1.bind_state[0] else #outOfBounds -> -1;
    np11_ok = bs0 == 2 && un1.live_bindings == 0 && un1.dropped_bindings == 1 && rfut_verify_reconciled(un1);
    // P1-10: 4-slot 8-binding indexed drop/restore counts match exact expected counts.
    t0 = loop i {
        while i < 4; initial .cur = s0;
        d = un_s(rfut_define_fn(cur, i, 200 + i, 300 + i, 2, i, 0), cur);
        d1 = un_s(rfut_add_binding(d, i, i * 10 + 1), d);
        cur' = un_s(rfut_add_binding(d1, i, i * 10 + 2), d1);
    }.cur;
    tr = rfut_redef_fn(t0, 2, 999, 888, 4, 0, 0);
    tr_s = match tr { #invalidSlot -> t0, #fnRemoved -> t0, #capDenied -> t0, o -> o.session };
    tr_d = match tr { #invalidSlot -> -1, #fnRemoved -> -1, #capDenied -> -1, o -> o.dropped };
    tu = un_s(rfut_undo_redef(tr_s), tr_s);
    p110_ok = tr_d == 2 && tr_s.live_bindings == 6 && tr_s.dropped_bindings == 2 && tu.live_bindings == 8 && tu.dropped_bindings == 0 && rfut_verify_reconciled(tu);
    // P1-12: profile 0 (Tiny, N*=12) does not promote by call 3; profile 2 (Throughput, N*=1) promotes on call 1.
    pt0 = match rfut_session_new(8, 0, 0, 768) { #invalidConfig -> s0, st -> st };
    pt1 = un_s(rfut_define_fn(pt0, 0, 111, 222, 2, 1, 0), pt0);
    pc1 = match rfut_call_slot(pt1, 0, 1) { #invalidSlot -> pt1, #fnRemoved -> pt1, #capDenied -> pt1, #invalidZir -> pt1, #divByZero -> pt1, o -> o.session };
    pc2 = match rfut_call_slot(pc1, 0, 1) { #invalidSlot -> pc1, #fnRemoved -> pc1, #capDenied -> pc1, #invalidZir -> pc1, #divByZero -> pc1, o -> o.session };
    pc3_p = match rfut_call_slot(pc2, 0, 1) { #invalidSlot -> true, #fnRemoved -> true, #capDenied -> true, #invalidZir -> true, #divByZero -> true, o -> o.promoted };
    ph0 = match rfut_session_new(8, 2, 0, 768) { #invalidConfig -> s0, st -> st };
    ph1 = un_s(rfut_define_fn(ph0, 0, 111, 222, 2, 1, 0), ph0);
    ph_p = match rfut_call_slot(ph1, 0, 1) { #invalidSlot -> false, #fnRemoved -> false, #capDenied -> false, #invalidZir -> false, #divByZero -> false, o -> o.promoted };
    p112_ok = !pc3_p && ph_p;
    // P1-1: native_compiles == active_code_pages + reclaimed_pages across native define -> redef -> remove.
    pn0 = un_s(rfut_set_mode(s0, 2), s0);
    pn1 = un_s(rfut_define_fn(pn0, 0, 111, 222, 2, 1, 0), pn0);
    pn2 = match rfut_redef_fn(pn1, 0, 112, 222, 3, 1, 0) { #invalidSlot -> pn1, #fnRemoved -> pn1, #capDenied -> pn1, o -> o.session };
    pn3 = un_s(rfut_remove_fn(pn2, 0), pn2);
    p11_ok = rfut_verify_reconciled(pn1) && rfut_verify_reconciled(pn2) && rfut_verify_reconciled(pn3) && pn3.native_compiles == pn3.active_code_pages + pn3.reclaimed_pages;
    (bv8 == 3 && p19_ok && np11_ok && p110_ok && p112_ok && p11_ok, bv8, u9.dropped_bindings, bs0, tr_d)
};
"#;

#[test]
fn r9_repl_futamura_p16_wpd_regressions_and_mutation_control() -> TestRes {
    let composed = read_composed_futamura()?;
    assert_eq!(
        run_zed_canonical(
            "fut_wpd_regs",
            &format!("{composed}\n{P16_WPD_REGRESSIONS_DRIVER}")
        )?,
        "tuple:(bool:true,int:3,int:0,int:2,int:2)"
    );
    // P1-1 mutation control: setting retire = 0 on overwrite in futamura.zed breaks native_compiles == active + reclaimed!
    let needle = "retire = if old.defined && old.page_id > 0 then 1 else 0;";
    assert!(
        composed.contains(needle),
        "missing futamura.zed retire needle"
    );
    let mutated = composed.replacen(needle, "retire = 0;", 1);
    let drv = r#"
main() -> bool = match rfut_session_new(8, 1, 2, 768) {
    #invalidConfig -> true,
    s0 -> match rfut_define_fn(s0, 0, 111, 222, 2, 1, 0) {
        #invalidSlot -> true, #invalidConfig -> true, #capDenied -> true,
        s1 -> match rfut_define_fn(s1, 0, 112, 222, 3, 1, 0) {
            #invalidSlot -> true, #invalidConfig -> true, #capDenied -> true,
            s2 -> rfut_verify_reconciled(s2),
        },
    },
};
"#;
    assert_eq!(
        run_zed_canonical("fut_wpd_mut", &format!("{mutated}\n{drv}"))?,
        "bool:false"
    );
    Ok(())
}
