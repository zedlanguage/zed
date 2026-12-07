//! End-to-end `R9-00b/repl-futamura` verification suite for the pure-Zed
//! inverse-Futamura four-mode REPL modules:
//! - `zed/tooling/repl/futamura_parse.zed` (structured `:mode`, `:zir`, `:eval-zir`,
//!   `:compile-zir`, `:parity`, `:redef`, `:undo` command parser + canonical alpha-invariant
//!   source-to-ZIR front-end)
//! - `zed/tooling/repl/futamura_zir.zed` (mandatory Rule-3 pre-splice ZIR verifier,
//!   direct ZIR evaluator M1/M3, W^X native code-page lowerer/executor M2/M4,
//!   four-mode parity oracle, and zero-alloc `O(1)` open-addressed slot/hash lookup)
//! - `zed/tooling/repl/futamura.zed` (`LiveCodeTable`, `FutamuraSession`, profile-calibrated
//!   adaptive tiering `N_jit*`, Checkpoints 1/2/3 live `:redef` with `O(1)` clean-binding
//!   preservation, atomic `:undo`, tombstoned `#fnRemoved` removal, leak-free reconciliation)
//! - `zed/tooling/repl.zed` (minimal additive `EvalCap`/`LivePatchCap` & Futamura dispatch hooks)

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source};
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    format_source, inspect_elf64, run_jit, verify_differential,
};
use zed_intern::Interner;
use zed_span::FileId;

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
    let p = read_tooling_file("repl/futamura_parse.zed")?;
    let z = read_tooling_file("repl/futamura_zir.zed")?;
    let f = read_tooling_file("repl/futamura.zed")?;
    Ok(format!("{p}\n{z}\n{f}\n"))
}

fn read_full_repl_stack() -> Result<String, Box<dyn Error>> {
    let rp = read_tooling_file("repl/parse.zed")?;
    let rs = read_tooling_file("repl/session.zed")?;
    let rf = read_tooling_file("repl.zed")?;
    let fut = read_composed_futamura()?;
    Ok(format!("{rp}\n{rs}\n{rf}\n{fut}\n"))
}

fn zed_bytes_literal(text: &str) -> String {
    let items: Vec<String> = text.bytes().map(|b| b.to_string()).collect();
    format!("Bytes({})", items.join(", "))
}

fn run_zed_canonical(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::default())?;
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
    if bytes.len() < 32 {
        return false;
    }
    let magic = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    if magic != 0xfeed_facf {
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
    let unit = compile_source(tag, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "[{tag}] leaked objects in JIT");
    assert_eq!(jit_out.canonical, expected, "[{tag}] JIT output mismatch");

    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] Pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] Post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT ELF mismatch");
    assert!(
        rep.max_check_executions <= 1,
        "[{tag}] expected <= 1 check execution, got {}",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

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
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] explicit stripped ELF {} B >= 1 MB",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let lower = sym_name.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !lower.contains(bad),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty() && !has_macho_lc_rpath(&elf_bytes),
        "[{tag}] host rpath leaked into stripped AOT binary"
    );
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT binary failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);
    eprintln!(
        "[r9_repl_futamura] {tag}: stripped AOT ELF = {} B (< 1 MB), 0 compiler symbols, 0 rpaths",
        linked.size_bytes
    );
    Ok(linked.size_bytes)
}

#[test]
fn r9_repl_futamura_modules_parse_format_and_check_uniform_blocks() -> TestRes {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    for rel in [
        "repl.zed",
        "repl/futamura_parse.zed",
        "repl/futamura_zir.zed",
        "repl/futamura.zed",
    ] {
        let src = read_tooling_file(rel)?;
        let loc = src.lines().count();
        assert!(
            loc <= 500,
            "[{rel}] {loc} LOC exceeds 500-LOC module budget"
        );
        let mut interner = Interner::new();
        let (parsed, _resolved, typed) = check_module_source(FileId(0), &src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "[{rel}] parse errors: {:?}",
            parsed.errors
        );
        assert!(
            typed.diags.is_empty(),
            "[{rel}] uniform-block diagnostics: {:?}",
            typed.diags
        );
        let fmt1 = format_source(rel, &src)?;
        let fmt2 = format_source(rel, &fmt1.formatted)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "[{rel}] formatter not idempotent"
        );
    }

    // Verify full 6-module REPL + inverse-Futamura stack composes with zero collisions.
    let full = read_full_repl_stack()?;
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), &full, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "composed parse errors: {:?}",
        parsed.errors
    );
    assert!(
        typed.diags.is_empty(),
        "composed check diagnostics: {:?}",
        typed.diags
    );
    Ok(())
}

#[test]
fn r9_repl_futamura_4way_parity_and_stripped_aot_elf_hygiene() -> TestRes {
    let parse_src = read_tooling_file("repl/futamura_parse.zed")?;
    let zir_src = read_tooling_file("repl/futamura_zir.zed")?;
    let fut_src = read_tooling_file("repl/futamura.zed")?;
    let facade_src = read_tooling_file("repl.zed")?;

    let sz_parse = assert_4way_and_stripped_elf(
        "r9_rfut_parse",
        &format!("{parse_src}\nmain() -> int = fparse_self_check();\n"),
        "int:42",
    )?;
    let sz_zir = assert_4way_and_stripped_elf(
        "r9_rfut_zir",
        &format!("{zir_src}\nmain() -> int = fzir_self_check();\n"),
        "int:42",
    )?;
    let sz_fut = assert_4way_and_stripped_elf(
        "r9_rfut_engine",
        &format!("{fut_src}\nmain() -> int = rfut_self_check();\n"),
        "int:42",
    )?;
    let sz_facade = assert_4way_and_stripped_elf(
        "r9_rfut_facade",
        &format!("{facade_src}\nmain() -> int = repl_facade_self_check();\n"),
        "int:42",
    )?;

    let composed = read_composed_futamura()?;
    let unified_driver = r#"
local pkt_to_mod(p: FparseZirPacket) -> FzirModule =
    FzirModule(
        ops: p.ops, arg_a: p.arg_a, arg_b: p.arg_b, param_count: p.param_count, ret_ty: p.ret_ty,
        sig_hash: p.sig_hash, alpha_hash: p.alpha_hash, required_caps: p.required_caps,
        taint_level: p.taint_level, reads_secret: p.reads_secret, cryptosafe: p.cryptosafe,
        rc_allocs: p.rc_allocs, rc_dups: p.rc_dups, rc_drops: p.rc_drops, rc_live_out: p.rc_live_out,
        node_ranks: p.node_ranks, rank_from: p.rank_from, rank_to: p.rank_to, verified: false,
    );

main() -> (int, int, int, int) = {
    local fn_src = Bytes(102, 110, 40, 120, 41, 32, 61, 32, 120, 32, 42, 32, 54, 32, 43, 32, 54);
    local pv = match fparse_compile_source(fn_src, 0, 0, false) {
        #invalidZir -> 0,
        pkt -> match fzir_check_four_mode_parity(pkt_to_mod(pkt), 6, 768) {
            #invalidZir -> 0, #capDenied -> 0, #divByZero -> 0, #parityMismatch -> 0,
            v -> if v.agreed && v.live_objects == 0 { v.val } else { 0 },
        },
    };
    (fparse_self_check(), fzir_self_check(), rfut_self_check(), pv)
};
"#;
    let sz_unified = assert_4way_and_stripped_elf(
        "r9_rfut_unified",
        &format!("{composed}\n{unified_driver}"),
        "tuple:(int:42,int:42,int:42,int:42)",
    )?;
    eprintln!(
        "[r9_repl_futamura] stripped ELFs: parse={sz_parse}B zir={sz_zir}B engine={sz_fut}B facade={sz_facade}B unified={sz_unified}B"
    );
    Ok(())
}

#[test]
fn r9_repl_futamura_live_rust_driver_four_mode_equivalence() -> TestRes {
    let composed = read_composed_futamura()?;

    // Concrete REPL expressions & functions verified through BOTH pure-Zed 4-mode `:parity`
    // (M1 == M2_native == M3 == M4) AND live Rust `zed-driver::verify_differential`
    // (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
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
        // 1. Live Rust 4-way oracle (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`).
        let rep = verify_differential(
            &format!("live_{tag}"),
            rust_zed_prog,
            &OracleConfig::default(),
        )?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

        // 2. Pure-Zed inverse-Futamura 4-mode `:parity` (M1 == M2_native == M3 == M4).
        let lit = zed_bytes_literal(repl_expr);
        let driver = format!(
            r#"
local pkt_to_mod(p: FparseZirPacket) -> FzirModule =
    FzirModule(
        ops: p.ops, arg_a: p.arg_a, arg_b: p.arg_b, param_count: p.param_count, ret_ty: p.ret_ty,
        sig_hash: p.sig_hash, alpha_hash: p.alpha_hash, required_caps: p.required_caps,
        taint_level: p.taint_level, reads_secret: p.reads_secret, cryptosafe: p.cryptosafe,
        rc_allocs: p.rc_allocs, rc_dups: p.rc_dups, rc_drops: p.rc_drops, rc_live_out: p.rc_live_out,
        node_ranks: p.node_ranks, rank_from: p.rank_from, rank_to: p.rank_to, verified: false,
    );

main() -> int = match fparse_compile_source({lit}, 0, 0, false) {{
    #invalidZir -> -999999,
    pkt -> match fzir_check_four_mode_parity(pkt_to_mod(pkt), {arg0}, 768) {{
        #invalidZir -> -999998, #capDenied -> -999997, #divByZero -> -999996, #parityMismatch -> -999995,
        v -> if v.agreed && v.live_objects == 0 {{ v.val }} else {{ -999994 }},
    }},
}};
"#
        );
        let fut_out = run_zed_canonical(&format!("fut_{tag}"), &format!("{composed}\n{driver}"))?;
        assert_eq!(
            fut_out, rep.kernel_canonical,
            "[{tag}] REPL 4-mode `:parity` diverged from live Rust 4-way oracle"
        );
    }

    // Verify IEEE-754 `-0.0` / `fneg(-0.0) == +0.0` / `NaN` bit patterns & `#divByZero` across M1..M4.
    let f_neg0 = zed_bytes_literal("fneg0");
    let f_pos0 = zed_bytes_literal("fneg(fneg0)");
    let f_nan = zed_bytes_literal("fnan");
    let div0 = zed_bytes_literal("fn(x) = 42 div x");
    let div0_taken = zed_bytes_literal("fn(x) = if x == 0 then 42 div x else 9");
    let br_a = zed_bytes_literal("p -> if p < 5 then p * 10 else p * 2 + 1");
    let br_b = zed_bytes_literal("/* alpha */ q -> if q < 5 then q * 10 else q * 2 + 1");
    let edge_driver = format!(
        r#"
local pkt_to_mod(p: FparseZirPacket) -> FzirModule =
    FzirModule(
        ops: p.ops, arg_a: p.arg_a, arg_b: p.arg_b, param_count: p.param_count, ret_ty: p.ret_ty,
        sig_hash: p.sig_hash, alpha_hash: p.alpha_hash, required_caps: p.required_caps,
        taint_level: p.taint_level, reads_secret: p.reads_secret, cryptosafe: p.cryptosafe,
        rc_allocs: p.rc_allocs, rc_dups: p.rc_dups, rc_drops: p.rc_drops, rc_live_out: p.rc_live_out,
        node_ranks: p.node_ranks, rank_from: p.rank_from, rank_to: p.rank_to, verified: false,
    );

main() -> (int, int, int, int, int) = {{
    local neg0_ok = match fparse_compile_source({f_neg0}, 0, 0, false) {{
        #invalidZir -> 0,
        p -> match fzir_check_four_mode_parity(pkt_to_mod(p), 0, 768) {{
            #invalidZir -> 0, #capDenied -> 0, #divByZero -> 0, #parityMismatch -> 0,
            v -> if v.agreed && v.ty_tag == 5 && v.val == 0 && v.val_hi == 2147483648 {{ 1 }} else {{ 0 }},
        }},
    }};
    local pos0_ok = match fparse_compile_source({f_pos0}, 0, 0, false) {{
        #invalidZir -> 0,
        p -> match fzir_check_four_mode_parity(pkt_to_mod(p), 0, 768) {{
            #invalidZir -> 0, #capDenied -> 0, #divByZero -> 0, #parityMismatch -> 0,
            v -> if v.agreed && v.ty_tag == 5 && v.val == 0 && v.val_hi == 0 {{ 1 }} else {{ 0 }},
        }},
    }};
    local nan_ok = match fparse_compile_source({f_nan}, 0, 0, false) {{
        #invalidZir -> 0,
        p -> match fzir_check_four_mode_parity(pkt_to_mod(p), 0, 768) {{
            #invalidZir -> 0, #capDenied -> 0, #divByZero -> 0, #parityMismatch -> 0,
            v -> if v.agreed && v.ty_tag == 5 && v.val == 1 && v.val_hi == 2146959360 {{ 1 }} else {{ 0 }},
        }},
    }};
    local div0_ok = match fparse_compile_source({div0}, 0, 0, false) {{
        #invalidZir -> 0,
        p -> match fzir_check_four_mode_parity(pkt_to_mod(p), 0, 768) {{
            #divByZero -> 1, _ -> 0,
        }},
    }};
    local div0_t_ok = match fparse_compile_source({div0_taken}, 0, 0, false) {{
        #invalidZir -> 0,
        p -> match fzir_check_four_mode_parity(pkt_to_mod(p), 0, 768) {{
            #divByZero -> 1, _ -> 0,
        }},
    }};
    local ha = match fparse_compile_source({br_a}, 0, 0, false) {{ #invalidZir -> -1, p -> p.alpha_hash }};
    local hb = match fparse_compile_source({br_b}, 0, 0, false) {{ #invalidZir -> -2, p -> p.alpha_hash }};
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
fn r9_repl_futamura_adaptive_tiering_redef_undo_and_commands() -> TestRes {
    let full = read_full_repl_stack()?;
    let c_mode_auto = zed_bytes_literal(":mode auto");
    let c_mode_interp = zed_bytes_literal(":mode interp");
    let c_mode_jit = zed_bytes_literal(":mode jit");
    let c_mode_bad = zed_bytes_literal(":mode turbo");
    let c_mode_mis = zed_bytes_literal(":mode   ");
    let c_zir = zed_bytes_literal(":zir fn(x) = x * 3 + 2");
    let c_eval_zir = zed_bytes_literal(":eval-zir 0");
    let c_comp_zir = zed_bytes_literal(":compile-zir 0");
    let c_eval_bad = zed_bytes_literal(":eval-zir xyz");
    let c_parity = zed_bytes_literal(":parity 6 * 7");
    let c_redef = zed_bytes_literal(":redef 0 fn(x) = x * 4 + 1");
    let c_undo = zed_bytes_literal(":undo");
    let c_doc = zed_bytes_literal(":doc CompileDag");
    let c_unk = zed_bytes_literal(":unknown-cmd");

    let driver = format!(
        r#"
local un_s(r: FutamuraSession | #invalidSlot | #invalidConfig | #capDenied | #fnRemoved | #invalidMode | #emptyHistory, fb: FutamuraSession) -> FutamuraSession =
    match r {{
        #invalidSlot -> fb, #invalidConfig -> fb, #capDenied -> fb,
        #fnRemoved -> fb, #invalidMode -> fb, #emptyHistory -> fb,
        st -> st,
    }};

main() -> (int, int, int, int, int, int) = {{
    // 1. Structured command parsing & facade dispatch (incl. hyphens & delegation).
    local p1 = match fparse_command({c_mode_auto}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 7 && c.mode_arg == 0 {{ 1 }} else {{ 0 }} }};
    local p2 = match fparse_command({c_mode_interp}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 7 && c.mode_arg == 1 {{ 1 }} else {{ 0 }} }};
    local p3 = match fparse_command({c_mode_jit}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 7 && c.mode_arg == 2 {{ 1 }} else {{ 0 }} }};
    local p4 = match fparse_command({c_mode_bad}) {{ #invalidMode -> 1, _ -> 0 }};
    local p5 = match fparse_command({c_mode_mis}) {{ #missingArg -> 1, _ -> 0 }};
    local p6 = match fparse_command({c_zir}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 8 && c.has_arg {{ 1 }} else {{ 0 }} }};
    local p7 = match fparse_command({c_eval_zir}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 9 && c.num_arg == 0 {{ 1 }} else {{ 0 }} }};
    local p8 = match fparse_command({c_comp_zir}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 10 && c.num_arg == 0 {{ 1 }} else {{ 0 }} }};
    local p9 = match fparse_command({c_eval_bad}) {{ #invalidArg -> 1, _ -> 0 }};
    local p10 = match fparse_command({c_parity}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 11 && c.has_arg {{ 1 }} else {{ 0 }} }};
    local p11 = match fparse_command({c_redef}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 12 && c.num_arg == 0 && c.has_arg {{ 1 }} else {{ 0 }} }};
    local p12 = match fparse_command({c_undo}) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #invalidMode -> 0, #invalidArg -> 0, c -> if c.kind == 6 {{ 1 }} else {{ 0 }} }};
    local p13 = match fparse_command({c_unk}) {{ #unknownCommand -> 1, _ -> 0 }};
    local d_ez = match repl_dispatch_futamura_command({c_eval_zir}, 256, 42, 1, 5, true, 0) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, #capDenied -> 0, r -> if r.cmd_kind == 9 && r.val == 42 {{ 1 }} else {{ 0 }} }};
    local d_cz = match repl_dispatch_futamura_command({c_comp_zir}, 768, 42, 1, 5, true, 0) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, #capDenied -> 0, r -> if r.cmd_kind == 10 {{ 1 }} else {{ 0 }} }};
    local d_mjit = match repl_dispatch_futamura_command({c_mode_jit}, 768, 0, 1, 0, false, 0) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, #capDenied -> 0, r -> if r.cmd_kind == 7 {{ 1 }} else {{ 0 }} }};
    local d_doc = match repl_dispatch_futamura_command({c_doc}, 0, 0, 0, 0, true, 5) {{ #invalidScript -> 0, #unknownCommand -> 0, #missingArg -> 0, #notFound -> 0, #capDenied -> 0, r -> if r.cmd_kind == 2 && r.doc_code == 5 {{ 1 }} else {{ 0 }} }};
    local cmd_score = p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13 + d_ez + d_cz + d_mjit + d_doc;

    // 2. Profile-calibrated adaptive tiering N_jit* across all 4 ReactivityProfiles.
    local t_tiny = match rfut_jit_threshold(0, 40, 11, 1) {{ #invalidConfig -> -1, v -> v }};
    local t_bal = match rfut_jit_threshold(1, 40, 11, 1) {{ #invalidConfig -> -1, v -> v }};
    local t_thru = match rfut_jit_threshold(2, 40, 11, 1) {{ #invalidConfig -> -1, v -> v }};
    local t_play = match rfut_jit_threshold(3, 40, 11, 1) {{ #invalidConfig -> -1, v -> v }};
    local t_bad = match rfut_jit_threshold(1, 40, 5, 5) {{ #invalidConfig -> 1, _ -> 0 }};
    local thresh_ok = if t_tiny == 16 && t_bal == 4 && t_play == 2 && t_thru == 1 && t_bad == 1 {{ 1 }} else {{ 0 }};

    // 3. `:mode auto` cold interpretation -> seamless promotion at call N_jit* = 3 with bit-exact results.
    local s0 = match rfut_session_new(16, 1, 0, 768) {{ #invalidConfig -> rfut_build_sized_session(1), st -> st }};
    local s1 = un_s(rfut_define_fn(s0, 0, 1001, 501, 3, 2, 0, 3), s0);
    local s2 = un_s(rfut_define_fn(s1, 1, 1002, 502, 5, 1, 0, 3), s1);
    local s3 = un_s(rfut_add_binding(s2, 0, 32), s2);
    local s4 = un_s(rfut_add_binding(s3, 1, 51), s3);
    local s5 = un_s(rfut_add_binding(s4, -1, 99), s4);
    local c1 = rfut_call_slot(s5, 0, 10);
    local s6 = match c1 {{ #invalidSlot -> s5, #fnRemoved -> s5, #capDenied -> s5, o -> o.session }};
    local c2 = rfut_call_slot(s6, 0, 10);
    local s7 = match c2 {{ #invalidSlot -> s6, #fnRemoved -> s6, #capDenied -> s6, o -> o.session }};
    local c3 = rfut_call_slot(s7, 0, 10);
    local s8 = match c3 {{ #invalidSlot -> s7, #fnRemoved -> s7, #capDenied -> s7, o -> o.session }};
    local c4 = rfut_call_slot(s8, 0, 10);
    local s9 = match c4 {{ #invalidSlot -> s8, #fnRemoved -> s8, #capDenied -> s8, o -> o.session }};
    local promo_ok = match c1 {{ #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, o1 ->
        match c2 {{ #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, o2 ->
            match c3 {{ #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, o3 ->
                match c4 {{ #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, o4 ->
                    if o1.val == 32 && o1.exec_tier == 0 && !o1.promoted
                        && o2.val == 32 && o2.exec_tier == 0 && !o2.promoted
                        && o3.val == 32 && o3.exec_tier == 1 && o3.promoted
                        && o4.val == 32 && o4.exec_tier == 1 && !o4.promoted
                        && o4.session.native_compiles == 1 && o4.session.active_code_pages == 1
                        && rfut_verify_reconciled(o4.session) {{ 1 }} else {{ 0 }}
                }}
            }}
        }}
    }};

    // 4. `:mode interp` stays interpreted past N_jit*; `:mode jit` splices immediately.
    local si0 = un_s(rfut_set_mode(s9, 1), s9);
    local ci1 = rfut_call_slot(si0, 1, 10);
    local si1 = match ci1 {{ #invalidSlot -> si0, #fnRemoved -> si0, #capDenied -> si0, o -> o.session }};
    local ci2 = rfut_call_slot(si1, 1, 10);
    local si2 = match ci2 {{ #invalidSlot -> si1, #fnRemoved -> si1, #capDenied -> si1, o -> o.session }};
    local ci3 = rfut_call_slot(si2, 1, 10);
    local si3 = match ci3 {{ #invalidSlot -> si2, #fnRemoved -> si2, #capDenied -> si2, o -> o.session }};
    local sj0 = un_s(rfut_set_mode(si3, 2), si3);
    local sj1 = un_s(rfut_define_fn(sj0, 2, 1003, 503, 2, 10, 0, 10), sj0);
    local mode_ok = match ci3 {{
        #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0,
        o -> if o.exec_tier == 0 && !o.promoted && o.val == 51
            && sj1.active_code_pages == 2 && sj1.native_compiles == 2 {{ 1 }} else {{ 0 }},
    }};

    // 5. Live `:redef` Checkpoints 1, 2, 3 + atomic `:undo` + leak-free reconciliation.
    local sa = un_s(rfut_set_mode(sj1, 0), sj1);
    local r_cp1 = rfut_redef_fn(sa, 0, 1001, 501, 3, 2, 0);
    local sa1 = match r_cp1 {{ #invalidSlot -> sa, #fnRemoved -> sa, #capDenied -> sa, o -> o.session }};
    local r_cp2 = rfut_redef_fn(sa1, 0, 2001, 501, 4, 1, 0);
    local sa2 = match r_cp2 {{ #invalidSlot -> sa1, #fnRemoved -> sa1, #capDenied -> sa1, o -> o.session }};
    local c_after_cp2 = rfut_call_slot(sa2, 0, 10);
    local sa3 = match c_after_cp2 {{ #invalidSlot -> sa2, #fnRemoved -> sa2, #capDenied -> sa2, o -> o.session }};
    local su2 = un_s(rfut_undo_redef(sa3), sa3);
    local c_after_undo2 = rfut_call_slot(su2, 0, 10);
    local su2b = match c_after_undo2 {{ #invalidSlot -> su2, #fnRemoved -> su2, #capDenied -> su2, o -> o.session }};
    local r_cp3 = rfut_redef_fn(su2b, 0, 3001, 999, 6, 0, 0);
    local sa4 = match r_cp3 {{ #invalidSlot -> su2b, #fnRemoved -> su2b, #capDenied -> su2b, o -> o.session }};
    local su3 = un_s(rfut_undo_redef(sa4), sa4);
    local empty_u = match rfut_undo_redef(su3) {{ #emptyHistory -> 1, _ -> 0 }};
    local redef_ok = match r_cp1 {{ #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, o1 ->
        match r_cp2 {{ #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, o2 ->
            match c_after_cp2 {{ #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, v2 ->
                match c_after_undo2 {{ #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, vu ->
                    match r_cp3 {{ #invalidSlot -> 0, #fnRemoved -> 0, #capDenied -> 0, o3 ->
                        if o1.checkpoint == 1 && !o1.swapped && !o1.recompiled && o1.dropped == 0
                            && o2.checkpoint == 2 && o2.swapped && o2.dropped == 0 && o2.clean_preserved == 3
                            && v2.val == 41 && vu.val == 32
                            && o3.checkpoint == 3 && o3.dropped == 1 && o3.clean_preserved == 2
                            && su3.live_bindings == 3 && empty_u == 1
                            && rfut_verify_reconciled(sa2) && rfut_verify_reconciled(sa4) && rfut_verify_reconciled(su3)
                        {{ 1 }} else {{ 0 }}
                    }}
                }}
            }}
        }}
    }};

    // 6. `:remove` tombstones slot (`#fnRemoved`), drops bindings, drains retired W^X page.
    local srem = un_s(rfut_remove_fn(su3, 0), su3);
    local rem_call = match rfut_call_slot(srem, 0, 10) {{ #fnRemoved -> 1, _ -> 0 }};
    local rem_redef = match rfut_redef_fn(srem, 0, 4001, 501, 1, 0, 0) {{ #fnRemoved -> 1, _ -> 0 }};
    local rem_ok = if rem_call == 1 && rem_redef == 1 && srem.live_bindings == 2
        && srem.active_code_pages == 1 && rfut_verify_reconciled(srem) {{ 1 }} else {{ 0 }};

    (cmd_score, thresh_ok, promo_ok, mode_ok, redef_ok, rem_ok)
}};
"#
    );
    assert_eq!(
        run_zed_canonical("fut_tier_redef_undo", &format!("{full}\n{driver}"))?,
        "tuple:(int:17,int:1,int:1,int:1,int:1,int:1)"
    );
    Ok(())
}

#[test]
fn r9_repl_futamura_adversarial_security_and_verifier_fail_closed() -> TestRes {
    let full = read_full_repl_stack()?;
    let c_mode = zed_bytes_literal(":mode auto");
    let c_mode_jit = zed_bytes_literal(":mode jit");
    let c_mode_bad = zed_bytes_literal(":mode turbo");
    let c_mode_nosep = zed_bytes_literal(":mode!auto");
    let c_comp = zed_bytes_literal(":compile-zir 0");
    let sec_expr = zed_bytes_literal("fn(x) = if secret < x then 1 else 2");
    let sec_div = zed_bytes_literal("fn(x) = secret div x");
    let sec_mod = zed_bytes_literal("fn(x) = secret mod x");
    let bad_if = zed_bytes_literal("if 1 == 1 then fneg0 else 2");
    let bad_if_cond = zed_bytes_literal("if fneg0 then 1 else 2");
    let bad_fneg_int = zed_bytes_literal("fneg(42)");
    let bad_neg_flt = zed_bytes_literal("-fneg0");
    let bad_add_flt = zed_bytes_literal("fneg0 + 1");
    let bad_add_bool = zed_bytes_literal("(1 < 2) + 3");
    let bad_bigint = zed_bytes_literal("12345678901234567890");
    let deep_parens = zed_bytes_literal(&format!("{}1{}", "(".repeat(70), ")".repeat(70)));
    let driver = format!(
        r#"
local pkt_to_mod(p: FparseZirPacket) -> FzirModule =
    FzirModule(
        ops: p.ops, arg_a: p.arg_a, arg_b: p.arg_b, param_count: p.param_count, ret_ty: p.ret_ty,
        sig_hash: p.sig_hash, alpha_hash: p.alpha_hash, required_caps: p.required_caps,
        taint_level: p.taint_level, reads_secret: p.reads_secret, cryptosafe: p.cryptosafe,
        rc_allocs: p.rc_allocs, rc_dups: p.rc_dups, rc_drops: p.rc_drops, rc_live_out: p.rc_live_out,
        node_ranks: p.node_ranks, rank_from: p.rank_from, rank_to: p.rank_to, verified: false,
    );

main() -> (int, int, int, int, int) = {{
    local good = fzir_build_affine_fn(3, 2, 0);

    // Group A (9 checks): Missing EvalCap/LivePatchCap, cap escalation, OOB mask, `:mode jit` cap & validation.
    local a1 = match fzir_eval_zir(good, 5, 255, 3) {{ #capDenied -> 1, _ -> 0 }};
    local a2 = match fzir_lower_to_wx_page(good, 1, 0, 1, 1, 256) {{ #capDenied -> 1, _ -> 0 }};
    local a3 = match fzir_verify_module(good with {{ required_caps = 64 }}, 768) {{ #capDenied -> 1, _ -> 0 }};
    local a4 = match fzir_verify_module(good with {{ required_caps = 2048 }}, 1023) {{ #capDenied -> 1, _ -> 0 }};
    local a5 = match repl_dispatch_futamura_command({c_mode}, 255, 0, 1, 0, false, 0) {{ #capDenied -> 1, _ -> 0 }};
    local a6 = match repl_dispatch_futamura_command({c_comp}, 256, 0, 1, 0, false, 0) {{ #capDenied -> 1, _ -> 0 }};
    local a7 = match repl_dispatch_futamura_command({c_mode_jit}, 256, 0, 1, 0, false, 0) {{ #capDenied -> 1, _ -> 0 }};
    local a8 = match repl_dispatch_futamura_command({c_mode_bad}, 768, 0, 1, 0, false, 0) {{ #invalidScript -> 1, _ -> 0 }};
    local a9 = match repl_dispatch_futamura_command({c_mode_nosep}, 768, 0, 1, 0, false, 0) {{ #invalidScript -> 1, _ -> 0 }};

    // Group B (9 checks): Forged alpha_hash + valid-hash unknown op, forward SSA ref, missing Ret,
    // RC leak, RC double-free, all-zero RC, mismatched ret_ty, float+int type mismatch.
    local b_ops_bad = [1, 0, 99, 0, 2, 12];
    local b_aa_fwd = [0, 3, 5, 2, 2, 4];
    local b_ops_noret = [1, 0, 4, 0, 2, 2];
    local b1 = match fzir_verify_module(good with {{ ops = b_ops_bad, alpha_hash = fzir_compute_alpha_hash(b_ops_bad, good.arg_a, good.arg_b, 1, 1) }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    local b2 = match fzir_verify_module(good with {{ arg_a = b_aa_fwd, alpha_hash = fzir_compute_alpha_hash(good.ops, b_aa_fwd, good.arg_b, 1, 1) }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    local b3 = match fzir_verify_module(good with {{ ops = b_ops_noret, alpha_hash = fzir_compute_alpha_hash(b_ops_noret, good.arg_a, good.arg_b, 1, 1) }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    local b4 = match fzir_verify_module(good with {{ rc_drops = 3 }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    local b5 = match fzir_verify_module(good with {{ rc_drops = 7 }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    local b6 = match fzir_verify_module(good with {{ alpha_hash = good.alpha_hash + 1 }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    local b7 = match fzir_verify_module(good with {{ rc_allocs = 0, rc_drops = 0, rc_live_out = 0 }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    local b8_ops = [0, 12];
    local b8_aa = [7, 0];
    local b8_ab = [0, 0];
    local b8_m = good with {{ ops = b8_ops, arg_a = b8_aa, arg_b = b8_ab, ret_ty = 5, node_ranks = [0, 1], rank_from = [0], rank_to = [1], alpha_hash = fzir_compute_alpha_hash(b8_ops, b8_aa, b8_ab, 1, 5), rc_allocs = 2, rc_drops = 1 }};
    local b8 = match fzir_verify_module(b8_m, 768) {{ #invalidZir -> 1, _ -> 0 }};
    local b9_ops = [10, 0, 2, 12];
    local b9_aa = [0, 1, 0, 2];
    local b9_ab = [2147483648, 0, 1, 0];
    local b9_m = good with {{ ops = b9_ops, arg_a = b9_aa, arg_b = b9_ab, ret_ty = 1, node_ranks = [0, 1, 2, 3], rank_from = [0, 1, 2], rank_to = [2, 2, 3], alpha_hash = fzir_compute_alpha_hash(b9_ops, b9_aa, b9_ab, 1, 1), rc_allocs = 4, rc_drops = 3 }};
    local b9 = match fzir_verify_module(b9_m, 768) {{ #invalidZir -> 1, _ -> 0 }};

    // Group C (6 checks): Cyclic + vacuous-empty TraceOrderCert, #untrusted->#secret, @cryptosafe Select/div/mod.
    local c1 = match fzir_verify_module(good with {{ node_ranks = [0, 1, 2, 3, 4, 2] }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    local ev: Vec(int) = [];
    local c_vac = match fzir_verify_module(good with {{ node_ranks = [5, 4, 3, 2, 1, 0], rank_from = ev, rank_to = ev }}, 768) {{ #invalidZir -> 1, _ -> 0 }};
    local c2 = match fparse_compile_source({sec_expr}, 0, 1, false) {{
        #invalidZir -> 0,
        p -> match fzir_verify_module(pkt_to_mod(p), 768) {{ #capDenied -> 1, _ -> 0 }},
    }};
    local c3 = match fparse_compile_source({sec_expr}, 0, 2, true) {{
        #invalidZir -> 0,
        p -> match fzir_verify_module(pkt_to_mod(p), 768) {{ #capDenied -> 1, _ -> 0 }},
    }};
    local c4 = match fparse_compile_source({sec_div}, 0, 2, true) {{
        #invalidZir -> 0,
        p -> match fzir_verify_module(pkt_to_mod(p), 768) {{ #capDenied -> 1, _ -> 0 }},
    }};
    local c5 = match fparse_compile_source({sec_mod}, 0, 2, true) {{
        #invalidZir -> 0,
        p -> match fzir_verify_module(pkt_to_mod(p), 768) {{ #capDenied -> 1, _ -> 0 }},
    }};

    // Group D (3 checks): Unsealed RW W^X page, retired W^X page, tampered native code checksum.
    local sealed = match fzir_lower_to_wx_page(good, 1, 0, 1, 1, 768) {{
        #invalidZir -> FzirWxPage(page_id: 0, slot_id: 0, version: 0, epoch: 0, state: 0, alpha_hash: 0, sig_hash: 0, required_caps: 0, param_count: 0, ret_ty: 1, code_ops: ev, code_a: ev, code_b: ev, code_checksum: 0),
        #capDenied -> FzirWxPage(page_id: 0, slot_id: 0, version: 0, epoch: 0, state: 0, alpha_hash: 0, sig_hash: 0, required_caps: 0, param_count: 0, ret_ty: 1, code_ops: ev, code_a: ev, code_b: ev, code_checksum: 0),
        pg -> pg,
    }};
    local d1 = match fzir_exec_wx_page(sealed with {{ state = 0 }}, 5, 768, 4) {{ #invalidZir -> 1, _ -> 0 }};
    local d2 = match fzir_exec_wx_page(sealed with {{ state = 2 }}, 5, 768, 4) {{ #invalidZir -> 1, _ -> 0 }};
    local d3 = match fzir_exec_wx_page(sealed with {{ code_a = [0, 99, 0, 2, 2, 4] }}, 5, 768, 4) {{ #invalidZir -> 1, _ -> 0 }};

    // Group E (14 checks): O(1) lookup len/mask/neg/overflow, front-end type/depth/int18 guards,
    // and P0-3 undo/reconciliation + fresh page_id + capDenied + add_binding guards.
    local full_k = [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25];
    local full_v = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1];
    local short_k = [10, 11, 12, 13];
    local e1 = if fzir_lookup_slot_o1(full_k, full_v, 10, 10) == -2 {{ 1 }} else {{ 0 }};
    local e2 = if fzir_lookup_slot_o1(full_k, full_v, 15, -5) == -2 {{ 1 }} else {{ 0 }};
    local e3 = if fzir_lookup_slot_o1(full_k, full_v, 15, 999) == -2 {{ 1 }} else {{ 0 }};
    local e_short = if fzir_lookup_slot_o1(short_k, full_v, 15, 10) == -2 && fzir_lookup_alpha_o1(full_k, short_k, 15, 10) == -2 {{ 1 }} else {{ 0 }};
    local e4 = match fparse_compile_source({bad_if}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    local e_ic = match fparse_compile_source({bad_if_cond}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    local e_fn = match fparse_compile_source({bad_fneg_int}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    local e_nf = match fparse_compile_source({bad_neg_flt}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    local e_af = match fparse_compile_source({bad_add_flt}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    local e_ab = match fparse_compile_source({bad_add_bool}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    local e_bi = match fparse_compile_source({bad_bigint}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};
    local e_dp = match fparse_compile_source({deep_parens}, 0, 0, false) {{ #invalidZir -> 1, _ -> 0 }};

    // P0-3 session undo/reconciliation regressions:
    // (1) body-only redef + add_binding + undo preserves new binding & reconciles;
    // (2) sig-change redef(0) + add_binding + remove(1) + undo keeps slot 1 dropped, restores slot 0, preserves bind_state len;
    // (3) native slot undo allocates fresh page_id; (4) undo without LivePatchCap -> #capDenied;
    // (5) add_binding on undefined/tombstoned slot -> #invalidSlot; (6) define_fn sig-change drops bindings.
    local sr0 = match rfut_session_new(8, 1, 0, 768) {{ #invalidConfig -> rfut_build_sized_session(1), st -> st }};
    local bad_bind_undef = match rfut_add_binding(sr0, 0, 1) {{ #invalidSlot -> 1, _ -> 0 }};
    local sr1 = match rfut_define_fn(sr0, 0, 11, 22, 2, 1, 0, 4) {{ #invalidSlot -> sr0, #invalidConfig -> sr0, #capDenied -> sr0, st -> st }};
    local sr2 = match rfut_define_fn(sr1, 1, 12, 23, 3, 1, 0, 4) {{ #invalidSlot -> sr1, #invalidConfig -> sr1, #capDenied -> sr1, st -> st }};
    local sr2b = match rfut_add_binding(sr2, 0, 10) {{ #invalidSlot -> sr2, st -> st }};
    local sr2c = match rfut_add_binding(sr2b, 1, 20) {{ #invalidSlot -> sr2b, st -> st }};
    local sr2n = match rfut_compile_slot_native(sr2c, 0) {{ #invalidSlot -> sr2c, #fnRemoved -> sr2c, #capDenied -> sr2c, st -> st }};
    local orig_next_pid = sr2n.next_page_id;
    local sr3 = match rfut_redef_fn(sr2n, 0, 33, 22, 5, 0, 0) {{ #invalidSlot -> sr2n, #fnRemoved -> sr2n, #capDenied -> sr2n, o -> o.session }};
    local sr3b = match rfut_add_binding(sr3, -1, 77) {{ #invalidSlot -> sr3, st -> st }};
    local sr4 = match rfut_compile_slot_native(sr3b, 1) {{ #invalidSlot -> sr3b, #fnRemoved -> sr3b, #capDenied -> sr3b, st -> st }};
    local sr5 = match rfut_undo_redef(sr4) {{ #emptyHistory -> sr4, #capDenied -> sr4, st -> st }};
    local fresh_pid_ok = sr5.next_page_id > orig_next_pid + 1 && sr5.live_bindings == 3 && rfut_verify_reconciled(sr5);
    // Sig-change redef(0) + add_binding + remove(1) + undo:
    local sg1 = match rfut_redef_fn(sr5, 0, 44, 99, 6, 0, 0) {{ #invalidSlot -> sr5, #fnRemoved -> sr5, #capDenied -> sr5, o -> o.session }};
    local sg2 = match rfut_add_binding(sg1, -1, 88) {{ #invalidSlot -> sg1, st -> st }};
    local sg3 = match rfut_remove_fn(sg2, 1) {{ #invalidSlot -> sg2, #capDenied -> sg2, st -> st }};
    local bad_bind_tomb = match rfut_add_binding(sg3, 1, 99) {{ #invalidSlot -> 1, _ -> 0 }};
    local sg4 = match rfut_undo_redef(sg3) {{ #emptyHistory -> sg3, #capDenied -> sg3, st -> st }};
    local sig_undo_ok = rfut_verify_reconciled(sg4) && sg4.live_bindings == 3 && sg4.bind_state.len == sg4.bind_slot.len;
    // Undo without LivePatchCap fails closed #capDenied; define_fn with new sig drops bindings & clears undo:
    local sg_re = match rfut_redef_fn(sg4, 0, 55, 22, 7, 0, 0) {{ #invalidSlot -> sg4, #fnRemoved -> sg4, #capDenied -> sg4, o -> o.session }};
    local undo_denied = match rfut_undo_redef(sg_re with {{ granted_caps = 256 }}) {{ #capDenied -> 1, _ -> 0 }};
    local sg_def = match rfut_define_fn(sg_re, 0, 66, 777, 1, 0, 0, 4) {{ #invalidSlot -> sg_re, #invalidConfig -> sg_re, #capDenied -> sg_re, st -> st }};
    local def_cleared = match rfut_undo_redef(sg_def) {{ #emptyHistory -> 1, _ -> 0 }};
    local def_ok = rfut_verify_reconciled(sg_def) && sg_def.live_bindings == 2 && def_cleared == 1;
    local e_p03 = if bad_bind_undef == 1 && bad_bind_tomb == 1 && fresh_pid_ok && sig_undo_ok && undo_denied == 1 && def_ok {{ 2 }} else {{ 0 }};

    (
        a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9,
        b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9,
        c1 + c_vac + c2 + c3 + c4 + c5,
        d1 + d2 + d3,
        e1 + e2 + e3 + e_short + e4 + e_ic + e_fn + e_nf + e_af + e_ab + e_bi + e_dp + e_p03,
    )
}};
"#
    );
    assert_eq!(
        run_zed_canonical("fut_adversarial_41", &format!("{full}\n{driver}"))?,
        "tuple:(int:9,int:9,int:6,int:3,int:14)"
    );
    Ok(())
}
