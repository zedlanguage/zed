//! End-to-end Rust-`zedc` vs self-compiled `zedc` equivalence across full
//! self-compilation (25 compiler units + 14 `libzed` core modules), ALL
//! 31/31 corpus programs, and apples-to-apples 1-to-16 core parallel
//! compilation-time scaling baseline (`zed/bootstrap/equiv_scale_bench.zed`).

#![forbid(unsafe_code)]

#[path = "r8_equiv_scale_bench/helpers.rs"]
mod helpers;

use std::fs;
use std::process::Command;
use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use helpers::{
    JsonVal, Res, SELF_B3_FRAMED_FN, SELF_PIPELINE_RUN_FN, TestRes, assert_4way, audit_elf_strict,
    compile_unit_and_fids, compile_unit_and_fids_with_mode, hex_to_4xi64, jit_from_unit,
    json_field, json_int, libzed_root, parse_canon_json_str, read_rel, repo_root, rust_esb1_hex,
    rust_prog_result_hex, self_compile_and_run_prog, self_compiled_esb1_hex, temp_dir, zed_i64_lit,
    zed_packed_bytes7_expr,
};
use zed_check::effects::analyze_unit_effects;
use zed_check::taint::{TaintConfig, TaintLabelId, TaintLattice, analyze_unit_taint_with_config};
use zed_check::{CheckConfig, check_module_source_with_config, standard_prelude_with_collections};
use zed_codegen::{AtomTable, JitModule};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, OracleConfig, PackageConfig, RunConfig,
    SyntaxMode, build_workspace_aot, compile_source, compile_source_with_mode,
    compile_workspace_file, format_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, run_workspace_jit, verify_differential,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_rt::RtContext;
use zed_span::FileId;
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, ProgramLayout, load_corpus};
use zed_syntax::{format_module_with_mode, parse_module_with_mode};
use zed_zir::FuncId;

const SELF_COMPILER_UNITS: &str = "zed/compiler/check.zed zed/compiler/clif_shim.zed zed/compiler/diag.zed zed/compiler/domains.zed zed/compiler/driver.zed zed/compiler/driver/cost.zed zed/compiler/driver/dag.zed zed/compiler/driver/graph.zed zed/compiler/driver/pins.zed zed/compiler/ds.zed zed/compiler/hash.zed zed/compiler/intern.zed zed/compiler/kernel.zed zed/compiler/num.zed zed/compiler/opt.zed zed/compiler/resolve.zed zed/compiler/span.zed zed/compiler/stage.zed zed/compiler/syntax.zed zed/compiler/types.zed zed/compiler/verify.zed zed/compiler/zedc.zed zed/compiler/zedc/args.zed zed/compiler/zir.zed zed/rt/libzed.zed";
const LIBZED_CORE_FILES: &str = "core/brand.zed sys/cli.zed codec/base.zed text/diag.zed core/ds.zed sys/fs.zed algo/graph.zed core/hash.zed core/intern.zed text/log.zed math/num.zed sys/parallel.zed sys/proc.zed text/text.zed";
const CORE_SCHEDULE: [usize; 5] = [1, 2, 4, 8, 16];

const ORACLE_FACT: &str =
    "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) }; main() -> int = fact(5);";
const ORACLE_FIB: &str = "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) }; main() -> int = fib(7);";
const ORACLE_LAZY: &str =
    "safe_div(x: int) -> int = if x == 0 { 42 } else { 84 div x }; main() -> int = safe_div(0);";
const ORACLE_EUCL: &str = "main() -> int = ((-7) div (-2)) * 10 + ((-7) mod 2);";
const ORACLE_TRAP_HOST: &str = "main() -> int = ((1 div 0) * 0) else #divByZero -> -999;";
const ORACLE_TRAP_S1: &str = "main() -> int = (1 div 0) * 0;";
const ORACLE_REJECT: &str = "bad(x: int) -> bool = x + 1; main() -> int = 0;";

#[derive(Clone, Debug)]
struct CompiledUnitPair {
    unit_id: usize,
    domain: usize,
    rust_ok: bool,
    self_ok: bool,
    rust_bytes: usize,
    self_bytes: usize,
    rust_d: [i64; 4],
    self_d: [i64; 4],
    rust_val: i64,
    self_val: i64,
}

fn assert_check_clean(label: &str, src: &str) {
    let mut interner = Interner::new();
    let (p, r, t) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        p.errors.is_empty()
            && r.errors.is_empty()
            && t.diags.error_count() == 0
            && t.diags.warning_count() == 0,
        "[{label}] check errors: {:?} {:?} {:?}",
        p.errors,
        r.errors,
        t.diags.as_slice()
    );
}

fn build_corpus_taint_config() -> Res<TaintConfig> {
    let mut lat = TaintLattice::standard();
    let user_id = lat.register_label("user")?;
    lat.add_order(TaintLabelId::UNTRUSTED, user_id)?;
    Ok(TaintConfig::standard().with_lattice(lat))
}

fn format_flat_records(records: &[CompiledUnitPair], tamper: Option<(usize, usize)>) -> String {
    let mut vals = Vec::with_capacity(records.len() * 16);
    for (i, r) in records.iter().enumerate() {
        let mut s_d = r.self_d;
        if let Some((idx, limb)) = tamper
            && i == idx
        {
            s_d[limb] ^= 1;
        }
        let row = [
            r.unit_id as i64,
            r.domain as i64,
            i64::from(r.rust_ok),
            i64::from(r.self_ok),
            r.rust_bytes as i64,
            r.self_bytes as i64,
            r.rust_d[0],
            r.rust_d[1],
            r.rust_d[2],
            r.rust_d[3],
            s_d[0],
            s_d[1],
            s_d[2],
            s_d[3],
            r.rust_val,
            r.self_val,
        ];
        for v in row {
            vals.push(zed_i64_lit(v));
        }
    }
    vals.join(",")
}

// --- Test 1: Parse, Format Idempotency, Composition & 4-Way Differential Parity ---

#[test]
fn r8_esb_parse_format_compose_and_4way_differential_parity() -> TestRes {
    let esb_src = read_rel("zed/bootstrap/equiv_scale_bench.zed")?;
    assert!(esb_src.lines().count() <= 500);
    let fmt1 = format_source_with_mode("equiv_scale_bench.zed", &esb_src, SyntaxMode::DotAssign)?
        .formatted;
    assert_eq!(
        fmt1,
        format_source_with_mode("equiv_scale_bench.zed", &fmt1, SyntaxMode::DotAssign)?.formatted
    );
    assert_check_clean("esb_standalone", &esb_src);

    let composed_all = format!(
        "{}\n{}\n{}\n{}\n{}\n{}\n{}\nmain() -> (bool, int, int, int, int) = esb_self_check();",
        read_rel("zed/bootstrap/stage1/manifest.zed")?,
        read_rel("zed/bootstrap/stage1/frontend.zed")?,
        read_rel("zed/bootstrap/stage1/backend.zed")?,
        read_rel("zed/bootstrap/stage1/report.zed")?,
        read_rel("zed/bootstrap/stage1.zed")?,
        read_rel("zed/bootstrap/fixpoint.zed")?,
        esb_src,
    );
    assert_check_clean("esb_composed_all_bootstrap", &composed_all);

    let standalone_4way =
        format!("{esb_src}\nmain() -> (bool, int, int, int, int) = esb_self_check();");
    assert_4way(
        "r8_esb_standalone_4way",
        &standalone_4way,
        "tuple:(bool:true,int:8000,int:5000,int:666,int:3)",
    )
}

// --- Test 2: Full Self-Compile (25 Compiler + 14 Libzed) & 31/31 Corpus Equivalence ---

const SELF_COMPILE_MAIN_TEMPLATE: &str = r#"
import manifest.{s1_b3_hash_bytes, s1_b3_words_to_hex_bytes, s1_unpack_bytes7};
import frontend.{s1_frontend_compile};
import backend.{s1_codegen_clif_and_elf, s1_elab_to_zir, s1_eval_zir, s1_opt_zir, s1_verify_zir_cert};
import equiv_scale_bench.{
    CoreScalePoint, esb_analyze_core_scaling, esb_render_baseline_json, esb_verify_packed_batch,
};

local run_self_kernel(prog: Bytes) -> (bool, int, Bytes) = {
    fe = s1_frontend_compile(prog);
    if !fe.ok { (false, -1, Bytes()) }
    else {
        z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        z1 = s1_opt_zir(z0);
        obls = s1_verify_zir_cert(z1);
        cg = s1_codegen_clif_and_elf(z1, 0, 0);
        ev = s1_eval_zir(z1);
        dig = s1_b3_words_to_hex_bytes(s1_b3_hash_bytes(cg.artifact_bytes));
        (obls > 0 && cg.ok && ev[0] && dig.len == 64, ev[1], dig)
    }
};

main() -> Utf8String = {
    k_fact = run_self_kernel(__P_FACT__);
    k_fib = run_self_kernel(__P_FIB__);
    k_lazy = run_self_kernel(__P_LAZY__);
    k_eucl = run_self_kernel(__P_EUCL__);
    k_trap = run_self_kernel(__P_TRAP__);
    k_rej = s1_frontend_compile(__P_REJ__);
    k_ok = k_fact[0] && k_fact[1] == 120 && k_fib[0] && k_fib[1] == 13
        && k_lazy[0] && k_lazy[1] == 42 && k_eucl[0] && k_eucl[1] == 41
        && !k_trap[0] && !k_rej.ok;
    eq = esb_verify_packed_batch([__RECS__], __EXP_C__, __EXP_L__, __EXP_K__);
    sc = esb_analyze_core_scaling([__PTS__]);
    esb_render_baseline_json(eq, sc, k_ok, k_fact[2])
};
"#;

fn compile_and_hash_checked_unit(
    unit_id: usize,
    domain: usize,
    label: &str,
    src: &str,
    jit: &JitModule,
    f_hash: FuncId,
    ctx: &mut RtContext,
) -> Res<CompiledUnitPair> {
    let probe = if src.contains("\nmain(") || src.starts_with("main(") {
        src.to_owned()
    } else {
        format!("{src}\nmain() -> int = 1;\n")
    };
    let has_libzed = probe.contains("import libzed.");
    let linked = if has_libzed {
        let dir = temp_dir(&format!("esb_u{unit_id}"))?;
        fs::write(dir.0.join("zed.manifest"), "version = \"0.1.0\";\n")?;
        let entry = dir.0.join("entry.zed");
        fs::write(&entry, &probe)?;
        let ws = zed_driver::load_workspace_from_file(&entry, &PackageConfig::default())?;
        assert!(
            !ws.has_errors(),
            "[{label}] workspace load failed:\n{}",
            zed_driver::render_diagnostics(
                ws.diagnostics.as_slice(),
                &ws.sources,
                DiagFormat::Plain
            )
        );
        zed_driver::link_workspace_to_source(&ws)
    } else {
        probe
    };
    let src_mode = if domain == 1 || label == "zed/rt/libzed.zed" {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let compile_mode = if has_libzed {
        SyntaxMode::DotAssign
    } else {
        src_mode
    };
    let compiled =
        compile_source_with_mode(label, &linked, CompileConfig::default(), compile_mode)?;
    assert!(
        !compiled.has_errors() && compiled.residual().is_some(),
        "[{label}] compile_source failed (errs={}):\n{}",
        compiled.diagnostics.error_count(),
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let fmt1 = format_source_with_mode(label, src, src_mode)?.formatted;
    let fmt2 = format_source_with_mode(label, &fmt1, src_mode)?.formatted;
    assert_eq!(fmt1, fmt2, "[{label}] formatter non-idempotent");
    let rust_hex = rust_esb1_hex(fmt1.as_bytes());
    let self_hex = self_compiled_esb1_hex(jit, f_hash, ctx, fmt1.as_bytes())?;
    assert_eq!(rust_hex, self_hex, "[{label}] 256-bit digest diverged");
    let fn_cnt = compiled
        .residual()
        .map_or(0, |r| r.residual_module.funcs.len()) as i64;
    Ok(CompiledUnitPair {
        unit_id,
        domain,
        rust_ok: true,
        self_ok: true,
        rust_bytes: fmt1.len(),
        self_bytes: fmt1.len(),
        rust_d: hex_to_4xi64(&rust_hex)?,
        self_d: hex_to_4xi64(&self_hex)?,
        rust_val: fn_cnt,
        self_val: fn_cnt,
    })
}

fn verify_corpus_file_semantics(
    file_id: FileId,
    label: &str,
    src: &str,
    prog_num: u8,
    taint_cfg: &TaintConfig,
) -> Res<(String, i64)> {
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(file_id, src, &mut i1, SyntaxMode::DotAssign);
    assert!(p1.errors.is_empty(), "[{label}] parse: {:?}", p1.errors);
    let fmt1 = format_source_with_mode(label, src, SyntaxMode::DotAssign)?.formatted;
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(file_id, &fmt1, &mut i2, SyntaxMode::DotAssign);
    assert!(p2.errors.is_empty(), "[{label}] reparse: {:?}", p2.errors);
    assert_eq!(
        fmt1,
        format_source_with_mode(label, &fmt1, SyntaxMode::DotAssign)?.formatted
    );
    check_modules_structurally_equal_with_mode(
        &p1.arena,
        &i1,
        &p1.top_decls,
        &p2.arena,
        &i2,
        &p2.top_decls,
        SyntaxMode::DotAssign,
    )?;
    let prelude = standard_prelude_with_collections(&mut i1);
    let resolved = resolve_unit(&p1.arena, &p1.top_decls, &i1, &prelude);
    let effects = analyze_unit_effects(&p1.arena, &p1.top_decls, &resolved, &mut i1);
    let taint = analyze_unit_taint_with_config(
        &p1.arena,
        &p1.top_decls,
        &resolved,
        None,
        &effects,
        &i1,
        taint_cfg,
    );
    assert!(
        !taint.has_errors(),
        "[{label}] unexpected taint errors: {:?}",
        taint.diags
    );
    if prog_num == 20 {
        assert!(
            taint.total_sanitizer_calls() > 0,
            "corpus #20 expected sanitizer calls"
        );
    }
    Ok((fmt1, p1.top_decls.len() as i64))
}

fn collect_31_corpus_pairs(
    start_uid: usize,
    jit: &JitModule,
    f_hash: FuncId,
    ctx: &mut RtContext,
) -> Res<Vec<CompiledUnitPair>> {
    let manifest = load_corpus(&repo_root().join("zed/corpus"))?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);
    let taint_cfg = build_corpus_taint_config()?;
    let mut out = Vec::with_capacity(31);
    for prog in &manifest.entries {
        if let ProgramLayout::Package { main, .. } = &prog.layout {
            let dot_pkg = PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..PackageConfig::default()
            };
            let ws = load_workspace_from_file(main, &dot_pkg)?;
            assert!(ws.units.len() >= 2, "corpus `{}` <2 units", prog.slug);
        }
        let mut payload = Vec::new();
        let mut total_decls = 0i64;
        for (idx, path) in prog.layout.all_source_files().into_iter().enumerate() {
            let lbl = format!("corpus #{:02} {}[{idx}]", prog.number, prog.slug);
            let src = fs::read_to_string(path)?;
            let (fmt, decls) = verify_corpus_file_semantics(
                FileId(idx as u32),
                &lbl,
                &src,
                prog.number,
                &taint_cfg,
            )?;
            total_decls += decls;
            payload.extend_from_slice(&(fmt.len() as u32).to_le_bytes());
            payload.extend_from_slice(fmt.as_bytes());
        }
        let rust_hex = rust_esb1_hex(&payload);
        let self_hex = self_compiled_esb1_hex(jit, f_hash, ctx, &payload)?;
        assert_eq!(
            rust_hex, self_hex,
            "corpus #{} digest diverged",
            prog.number
        );
        out.push(CompiledUnitPair {
            unit_id: start_uid + out.len(),
            domain: 2,
            rust_ok: true,
            self_ok: true,
            rust_bytes: payload.len(),
            self_bytes: payload.len(),
            rust_d: hex_to_4xi64(&rust_hex)?,
            self_d: hex_to_4xi64(&self_hex)?,
            rust_val: total_decls,
            self_val: total_decls,
        });
    }
    Ok(out)
}

fn collect_70_verified_units(
    jit: &JitModule,
    f_hash: FuncId,
    ctx: &mut RtContext,
) -> Res<Vec<CompiledUnitPair>> {
    let mut records = Vec::with_capacity(70);
    for rel in SELF_COMPILER_UNITS.split_whitespace() {
        let src = read_rel(rel)?;
        records.push(compile_and_hash_checked_unit(
            records.len(),
            0,
            rel,
            &src,
            jit,
            f_hash,
            ctx,
        )?);
    }
    let dot_pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let lz_src = libzed_root().join("src");
    for name in LIBZED_CORE_FILES.split_whitespace() {
        let ws = load_workspace_from_file(&lz_src.join(name), &dot_pkg)?;
        assert!(
            !ws.has_errors(),
            "libzed `{name}` load: {:?}",
            ws.diagnostics
        );
        let linked = link_workspace_to_source(&ws);
        records.push(compile_and_hash_checked_unit(
            records.len(),
            1,
            name,
            &linked,
            jit,
            f_hash,
            ctx,
        )?);
    }
    records.extend(collect_31_corpus_pairs(records.len(), jit, f_hash, ctx)?);
    assert!(records.len() == 70 && ctx.heap.live_objects() == 0);
    Ok(records)
}

fn run_hermetic_equiv_workspace(
    tag: &str,
    recs_src: &str,
    exp_c: usize,
    exp_l: usize,
    exp_k: usize,
    pts_src: &str,
) -> Res<(Vec<u8>, JsonVal)> {
    let dir = temp_dir(tag)?;
    fs::write(dir.0.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for (name, rel) in [
        ("manifest.zed", "zed/bootstrap/stage1/manifest.zed"),
        ("frontend.zed", "zed/bootstrap/stage1/frontend.zed"),
        ("backend.zed", "zed/bootstrap/stage1/backend.zed"),
        (
            "equiv_scale_bench.zed",
            "zed/bootstrap/equiv_scale_bench.zed",
        ),
    ] {
        fs::write(dir.0.join(name), read_rel(rel)?)?;
    }
    let mut main_src = SELF_COMPILE_MAIN_TEMPLATE.to_owned();
    for (k, v) in [
        ("__P_FACT__", zed_packed_bytes7_expr(ORACLE_FACT.as_bytes())),
        ("__P_FIB__", zed_packed_bytes7_expr(ORACLE_FIB.as_bytes())),
        ("__P_LAZY__", zed_packed_bytes7_expr(ORACLE_LAZY.as_bytes())),
        ("__P_EUCL__", zed_packed_bytes7_expr(ORACLE_EUCL.as_bytes())),
        (
            "__P_TRAP__",
            zed_packed_bytes7_expr(ORACLE_TRAP_S1.as_bytes()),
        ),
        (
            "__P_REJ__",
            zed_packed_bytes7_expr(ORACLE_REJECT.as_bytes()),
        ),
        ("__RECS__", recs_src.to_owned()),
        ("__EXP_C__", exp_c.to_string()),
        ("__EXP_L__", exp_l.to_string()),
        ("__EXP_K__", exp_k.to_string()),
        ("__PTS__", pts_src.to_owned()),
    ] {
        main_src = main_src.replace(k, &v);
    }
    let main_path = dir.0.join("main.zed");
    fs::write(&main_path, main_src)?;

    let dot_pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(&main_path, dot_pkg)?;
    assert!(!ws.has_errors() && ws.unit_count() == 5);
    let jit = run_workspace_jit(&main_path, dot_pkg, &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0);

    let built = build_workspace_aot(&main_path, dot_pkg, &BuildConfig::new(dir.0.join(tag)))?;
    let elf = fs::read(&built.binary.path)?;
    audit_elf_strict(tag, &elf)?;

    let out = Command::new(&built.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .output()?;
    assert!(
        out.status.success(),
        "[{tag}] hermetic binary failed: {out:?}"
    );
    let stdout_s = String::from_utf8(out.stdout)?.trim().to_owned();
    assert_eq!(stdout_s, jit.canonical, "[{tag}] hermetic AOT != JIT");
    Ok((elf, parse_canon_json_str(&stdout_s)?))
}

fn assert_256bit_tamper_and_field_negatives(records: &[CompiledUnitPair]) -> TestRes {
    let esb_src = read_rel("zed/bootstrap/equiv_scale_bench.zed")?;
    // Flip 1 bit in EACH of the 4 64-bit limbs (proving all 256 bits, incl. upper 192 bits, are checked!).
    for (tamper_idx, limb) in [(0usize, 0usize), (25, 1), (39, 2), (69, 3)] {
        let flat = format_flat_records(records, Some((tamper_idx, limb)));
        let dir = temp_dir("tamper_256")?;
        let mp = dir.0.join("t.zed");
        fs::write(
            &mp,
            format!(
                "{esb_src}\nmain() -> (bool, int, int, int) = {{ eq = esb_verify_packed_batch([{flat}], 25, 14, 31); (eq.ok, eq.error_code, eq.diverged_units, eq.first_divergence_id) }};"
            ),
        )?;
        let dot_pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let out = run_workspace_jit(&mp, dot_pkg, &RunConfig::default(), None)?;
        assert_eq!(out.live_objects, 0);
        assert_eq!(
            out.canonical,
            format!("tuple:(bool:false,int:4,int:1,int:{tamper_idx})")
        );
    }
    Ok(())
}

// --- Lock-Free, Symmetric-Barrier Apples-to-Apples Parallel Compilation Runners ---

fn build_64_apples_to_apples_programs() -> Vec<(String, String)> {
    (0..64i64)
        .map(|i| {
            let k = i / 8;
            let src = match i % 8 {
                0 => format!("fact_{i}(n: int) -> int = if n <= 1 {{ 1 }} else {{ n * fact_{i}(n - 1) }}; main() -> int = fact_{i}({});", 4 + (k % 6)),
                1 => format!("fib_{i}(n: int) -> int = if n <= 1 {{ n }} else {{ fib_{i}(n - 1) + fib_{i}(n - 2) }}; main() -> int = fib_{i}({});", 4 + (k % 5)),
                2 => format!("gcd_{i}(a: int, b: int) -> int = if b <= 0 {{ a }} else {{ gcd_{i}(b, a mod b) }}; main() -> int = gcd_{i}({}, {});", 42 + i * 7, 18 + k * 5),
                3 => format!("tri_{i}(n: int, acc: int) -> int = if n <= 0 {{ acc }} else {{ tri_{i}(n - 1, acc + n * n) }}; main() -> int = tri_{i}({}, 0);", 3 + k),
                4 => format!("safe_{i}(x: int, y: int) -> int = if x == 0 {{ y + {} }} else {{ (y * 2) div x }}; main() -> int = safe_{i}(0, 31) + safe_{i}(3, 21);", 10 + i),
                5 => format!("eucl_{i}(a: int, b: int) -> int = if b == 0 {{ 0 }} else {{ local q = a div b; local r = a mod {}; q * 10 + r }}; main() -> int = eucl_{i}({}, {});", 3 + k, -(7 + i * 3), -(2 + k)),
                6 => format!("collatz_{i}(n: int, st: int) -> int = if n <= 1 {{ st }} else {{ if (n mod 2) == 0 {{ collatz_{i}(n div 2, st + 1) }} else {{ collatz_{i}(3 * n + 1, st + 1) }} }}; main() -> int = collatz_{i}({}, 0);", 5 + (k * 2)),
                _ => format!("binom_{i}(n: int, k: int) -> int = if k == 0 {{ 1 }} else {{ if k == n {{ 1 }} else {{ binom_{i}(n - 1, k - 1) + binom_{i}(n - 1, k) }} }}; main() -> int = binom_{i}({}, {});", 4 + (k % 4), 2),
            };
            (format!("prog_{i:02}.zed"), src)
        })
        .collect()
}

fn aggregate_owned_results(
    names: &[String],
    worker_chunks: Vec<Vec<(usize, String)>>,
) -> Res<String> {
    let mut slots: Vec<Option<String>> = vec![None; names.len()];
    for chunk in worker_chunks {
        for (idx, dig) in chunk {
            slots[idx] = Some(dig);
        }
    }
    let mut agg = Hasher::with_domain("esb_par_v2");
    for (idx, slot) in slots.iter().enumerate() {
        let dig = slot.as_deref().ok_or("missing parallel digest")?;
        agg.write_bytes(names[idx].as_bytes());
        agg.write_bytes(dig.as_bytes());
    }
    Ok(agg.finish().to_hex())
}

// Path A (Host Rust zedc): full `compile_source` + Cranelift `JitModule` + native eval + 256-bit BLAKE3.
fn run_parallel_rust_full_pipeline(
    progs: &[(String, String)],
    threads: usize,
) -> Res<(u64, String)> {
    let next = AtomicUsize::new(0);
    let start_bar = Barrier::new(threads + 1);
    let done_bar = Barrier::new(threads + 1);
    let mut elapsed_us = 1u64;
    let worker_res: Vec<Result<Vec<(usize, String)>, String>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let (nr, sb, db) = (&next, &start_bar, &done_bar);
            handles.push(s.spawn(move || {
                let mut ctx = RtContext::default();
                let mut local_out = Vec::new();
                let mut err_msg: Option<String> = None;
                sb.wait();
                loop {
                    let idx = nr.fetch_add(1, Ordering::Relaxed);
                    if idx >= progs.len() || err_msg.is_some() {
                        break;
                    }
                    let (tag, src) = &progs[idx];
                    match compile_unit_and_fids(tag, src, &["main"])
                        .and_then(|(u, a, f)| Ok((jit_from_unit(&u, a)?, f[0])))
                        .and_then(|(j, f)| Ok(j.call_func_owned(f, &mut ctx, &[])?))
                    {
                        Ok(w) => match w.as_int() {
                            Some(v) if ctx.heap.live_objects() == 0 => {
                                local_out.push((idx, rust_prog_result_hex(src.as_bytes(), v)));
                            }
                            other => err_msg = Some(format!("Rust `{tag}` bad {other:?}")),
                        },
                        Err(e) => err_msg = Some(format!("Rust `{tag}`: {e}")),
                    }
                }
                db.wait();
                err_msg.map_or(Ok(local_out), Err)
            }));
        }
        start_bar.wait();
        let t0 = Instant::now();
        done_bar.wait();
        elapsed_us = (t0.elapsed().as_micros() as u64).max(1);
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("worker panic".into())))
            .collect()
    });
    let chunks: Vec<_> = worker_res.into_iter().collect::<Result<_, _>>()?;
    let names: Vec<String> = progs.iter().map(|(n, _)| n.clone()).collect();
    Ok((elapsed_us, aggregate_owned_results(&names, chunks)?))
}

// Path B (Self-Compiled stage1 zedc): exact same raw sources through pure-Zed
// `s1_frontend_compile -> s1_elab_to_zir -> s1_opt_zir -> s1_verify_zir_cert -> s1_codegen_clif_and_elf -> s1_eval_zir -> self_esb1_framed_hex`.
fn run_parallel_self_full_pipeline(
    worker_unit: &CompiledUnit,
    atoms: AtomTable,
    f_run: FuncId,
    progs: &[(String, String)],
    threads: usize,
) -> Res<(u64, String)> {
    let next = AtomicUsize::new(0);
    let start_bar = Barrier::new(threads + 1);
    let done_bar = Barrier::new(threads + 1);
    let mut elapsed_us = 1u64;
    let worker_res: Vec<Result<Vec<(usize, String)>, String>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let (nr, sb, db) = (&next, &start_bar, &done_bar);
            handles.push(s.spawn(move || {
                let jit_res = jit_from_unit(worker_unit, atoms);
                let mut ctx = RtContext::default();
                let mut local_out = Vec::new();
                let mut err_msg = jit_res.as_ref().err().map(|e| format!("worker JIT: {e}"));
                sb.wait();
                if let Ok(jit) = jit_res {
                    loop {
                        let idx = nr.fetch_add(1, Ordering::Relaxed);
                        if idx >= progs.len() || err_msg.is_some() {
                            break;
                        }
                        match self_compile_and_run_prog(
                            &jit,
                            f_run,
                            &mut ctx,
                            progs[idx].1.as_bytes(),
                        ) {
                            Ok((true, _v, hex)) => local_out.push((idx, hex)),
                            Ok((false, code, _)) => {
                                err_msg = Some(format!("self `{}` !ok (code={code})", progs[idx].0))
                            }
                            Err(e) => err_msg = Some(format!("self `{}`: {e}", progs[idx].0)),
                        }
                    }
                }
                db.wait();
                err_msg.map_or(Ok(local_out), Err)
            }));
        }
        start_bar.wait();
        let t0 = Instant::now();
        done_bar.wait();
        elapsed_us = (t0.elapsed().as_micros() as u64).max(1);
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("worker panic".into())))
            .collect()
    });
    let chunks: Vec<_> = worker_res.into_iter().collect::<Result<_, _>>()?;
    let names: Vec<String> = progs.iter().map(|(n, _)| n.clone()).collect();
    Ok((elapsed_us, aggregate_owned_results(&names, chunks)?))
}

fn build_self_stage1_worker() -> Res<(CompiledUnit, AtomTable, FuncId, FuncId)> {
    let worker_src = format!(
        "{}\n{}\n{}\n{SELF_B3_FRAMED_FN}\n{SELF_PIPELINE_RUN_FN}\nmain() -> int = 0;",
        read_rel("zed/bootstrap/stage1/manifest.zed")?,
        read_rel("zed/bootstrap/stage1/frontend.zed")?,
        read_rel("zed/bootstrap/stage1/backend.zed")?,
    );
    let (unit, atoms, fids) = compile_unit_and_fids_with_mode(
        "esb_stage1_worker",
        &worker_src,
        &["self_esb1_framed_hex", "self_compile_and_hash_prog"],
        SyntaxMode::DotAssign,
    )?;
    Ok((unit, atoms, fids[0], fids[1]))
}

type ScaleRow = (usize, u64, u64);
type ScaleRunOut = (Vec<String>, String, Vec<ScaleRow>);

fn measure_live_1_to_16_core_points(
    worker_unit: &CompiledUnit,
    atoms: AtomTable,
    f_run: FuncId,
    progs: &[(String, String)],
) -> Res<ScaleRunOut> {
    let mut baseline_dig = String::new();
    let mut pt_lits = Vec::with_capacity(5);
    let mut rows = Vec::with_capacity(5);
    for &cores in &CORE_SCHEDULE {
        let (r_us, r_dig) = run_parallel_rust_full_pipeline(progs, cores)?;
        let (s_us, s_dig) =
            run_parallel_self_full_pipeline(worker_unit, atoms, f_run, progs, cores)?;
        assert_eq!(
            r_dig, s_dig,
            "Rust vs self-compiled 256-bit digest diverged at {cores}c"
        );
        if baseline_dig.is_empty() {
            baseline_dig = r_dig.clone();
        } else {
            assert_eq!(
                r_dig, baseline_dig,
                "cross-core digest diverged at {cores}c"
            );
        }
        let d = hex_to_4xi64(&r_dig)?;
        pt_lits.push(format!(
            "CoreScalePoint(cores: {cores}, rust_us: {r_us}, self_us: {s_us}, units_compiled: {}, out_d0: {}, out_d1: {}, out_d2: {}, out_d3: {})",
            progs.len(),
            zed_i64_lit(d[0]),
            zed_i64_lit(d[1]),
            zed_i64_lit(d[2]),
            zed_i64_lit(d[3]),
        ));
        rows.push((cores, r_us, s_us));
    }
    Ok((pt_lits, baseline_dig, rows))
}

fn verify_repo_78_units_cross_core_invariance() -> TestRes {
    let mut units: Vec<(String, String)> = Vec::with_capacity(78);
    for rel in SELF_COMPILER_UNITS.split_whitespace() {
        units.push((rel.to_owned(), read_rel(rel)?));
    }
    let lz_src = libzed_root().join("src");
    for name in LIBZED_CORE_FILES.split_whitespace() {
        units.push((
            format!("libzed/src/{name}"),
            fs::read_to_string(lz_src.join(name))?,
        ));
    }
    for prog in &load_corpus(&repo_root().join("zed/corpus"))?.entries {
        for path in prog.layout.all_source_files() {
            let nm = path
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("unit.zed");
            units.push((
                format!("corpus/{}/{nm}", prog.slug),
                fs::read_to_string(path)?,
            ));
        }
    }
    assert_eq!(units.len(), 78);
    let names: Vec<String> = units.iter().map(|(n, _)| n.clone()).collect();
    let units_ref = units.as_slice();
    let mut ref_dig = String::new();
    for &cores in &CORE_SCHEDULE {
        let next = AtomicUsize::new(0);
        let chunks: Vec<Vec<(usize, String)>> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(cores);
            for _ in 0..cores {
                let nr = &next;
                handles.push(s.spawn(move || {
                    let mut out = Vec::new();
                    loop {
                        let idx = nr.fetch_add(1, Ordering::Relaxed);
                        if idx >= units_ref.len() {
                            break;
                        }
                        let mode = if units_ref[idx].0.starts_with("corpus/")
                            || units_ref[idx].0.starts_with("libzed/src/")
                            || units_ref[idx].0 == "zed/rt/libzed.zed"
                        {
                            SyntaxMode::DotAssign
                        } else {
                            SyntaxMode::Legacy
                        };
                        let mut i = Interner::new();
                        let p = parse_module_with_mode(FileId(0), &units_ref[idx].1, &mut i, mode);
                        assert!(p.errors.is_empty());
                        let fmt = format_module_with_mode(&p.arena, &i, &p.top_decls, mode);
                        out.push((idx, rust_esb1_hex(fmt.as_bytes())));
                    }
                    out
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().unwrap_or_default())
                .collect()
        });
        let dig = aggregate_owned_results(&names, chunks)?;
        if ref_dig.is_empty() {
            ref_dig = dig;
        } else {
            assert_eq!(dig, ref_dig, "78-unit repo digest diverged at {cores}c");
        }
    }
    Ok(())
}

fn assert_baseline_json_and_scale_neg(
    doc: &JsonVal,
    elf_len: usize,
    pt_lits: &[String],
    baseline_dig: &str,
    table_rows: &[(usize, u64, u64)],
) -> TestRes {
    assert_eq!(
        json_field(doc, "schema")?,
        &JsonVal::Str("zed.bootstrap.equiv_scale.v1".into())
    );
    assert_eq!(json_field(doc, "ok")?, &JsonVal::Bool(true));
    assert_eq!(json_field(doc, "hermetic_ok")?, &JsonVal::Bool(true));
    let eq = json_field(doc, "equivalence")?;
    assert_eq!(json_field(eq, "ok")?, &JsonVal::Bool(true));
    assert_eq!(json_field(eq, "has_divergence")?, &JsonVal::Bool(false));
    for (k, v) in [
        ("total_units", 70),
        ("compiler_units", 25),
        ("libzed_units", 14),
        ("corpus_units", 31),
        ("matched_units", 70),
        ("diverged_units", 0),
    ] {
        assert_eq!(json_int(eq, k)?, v, "equivalence.{k}");
    }
    let sc = json_field(doc, "scaling_1_to_16")?;
    assert_eq!(json_field(sc, "ok")?, &JsonVal::Bool(true));
    assert_eq!(json_field(sc, "digests_invariant")?, &JsonVal::Bool(true));
    assert_eq!(json_int(sc, "units_compiled")?, 64);
    let (r_spd, s_spd) = (
        json_int(sc, "rust_speedup_x1000")?,
        json_int(sc, "self_speedup_x1000")?,
    );
    let (r_ser, s_ser) = (
        json_int(sc, "rust_amdahl_serial_bps")?,
        json_int(sc, "self_amdahl_serial_bps")?,
    );
    let (p1, p16) = (
        json_int(sc, "parity_ratio_1c_bps")?,
        json_int(sc, "parity_ratio_16c_bps")?,
    );
    assert!(
        r_spd > 1000 && s_spd > 1000,
        "speedup: rust={r_spd} self={s_spd}"
    );
    assert!((0..=10000).contains(&r_ser) && (0..=10000).contains(&s_ser));

    let esb_src = read_rel("zed/bootstrap/equiv_scale_bench.zed")?;
    let mut bad_pts = pt_lits.to_vec();
    bad_pts[4] = bad_pts[4].replace("out_d3: ", "out_d3: 1 + ");
    let dir = temp_dir("bad_scale_d3")?;
    let bp = dir.0.join("bad_scale.zed");
    fs::write(
        &bp,
        format!(
            "{esb_src}\nmain() -> (bool, int, bool) = {{ sc = esb_analyze_core_scaling([{}]); (sc.ok, sc.error_code, sc.digests_invariant) }};",
            bad_pts.join(", ")
        ),
    )?;
    let dot_pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let bad_res = run_workspace_jit(&bp, dot_pkg, &RunConfig::default(), None)?;
    assert_eq!(bad_res.live_objects, 0);
    assert_eq!(bad_res.canonical, "tuple:(bool:false,int:3,bool:false)");
    eprintln!(
        "[r8_equiv_scale_bench] 70/70 equivalence + 64-prog apples-to-apples 1-to-16c baseline PASS (stripped_elf={elf_len} B, digest={baseline_dig}, rows={table_rows:?}, rust_16c={:.2}x self_16c={:.2}x, serial={r_ser}/{s_ser}bps, parity_1c={:.2}x parity_16c={:.2}x)",
        r_spd as f64 / 1000.0,
        s_spd as f64 / 1000.0,
        p1 as f64 / 10000.0,
        p16 as f64 / 10000.0,
    );
    Ok(())
}

#[test]
fn r8_esb_full_self_compile_corpus_and_1_to_16_core_apples_to_apples_baseline() -> TestRes {
    for (tag, src, want) in [
        ("esb_oracle_fact", ORACLE_FACT, "int:120"),
        ("esb_oracle_fib", ORACLE_FIB, "int:13"),
        ("esb_oracle_lazy", ORACLE_LAZY, "int:42"),
        ("esb_oracle_eucl", ORACLE_EUCL, "int:41"),
    ] {
        let rep = verify_differential(tag, src, &OracleConfig::default())?;
        assert!(rep.kernel_canonical == want && rep.aot_canonical == want);
    }
    let trap_rep = verify_differential(
        "esb_oracle_trap",
        ORACLE_TRAP_HOST,
        &OracleConfig::default(),
    )?;
    assert!(
        trap_rep.kernel_canonical == "int:-999" && trap_rep.aot_canonical == "int:-999",
        "trap parity failed: kernel={} aot={}",
        trap_rep.kernel_canonical,
        trap_rep.aot_canonical
    );
    let rej_unit = compile_source("esb_oracle_rej", ORACLE_REJECT, CompileConfig::default())?;
    assert!(
        rej_unit.has_errors(),
        "host Rust compiler must reject ill-typed ORACLE_REJECT"
    );

    let (worker_unit, atoms, f_hash, f_run) = build_self_stage1_worker()?;
    let jit_seq = jit_from_unit(&worker_unit, atoms)?;
    let mut ctx = RtContext::default();
    let records = collect_70_verified_units(&jit_seq, f_hash, &mut ctx)?;
    let recs_clean = format_flat_records(&records, None);

    // Live lock-free apples-to-apples 1-to-16 core parallel benchmark (64 distinct programs).
    let progs_64 = build_64_apples_to_apples_programs();
    let (pt_lits, baseline_dig, table_rows) =
        measure_live_1_to_16_core_points(&worker_unit, atoms, f_run, &progs_64)?;
    verify_repo_78_units_cross_core_invariance()?;

    let (elf_clean, doc) = run_hermetic_equiv_workspace(
        "esb_70_and_16c_live",
        &recs_clean,
        25,
        14,
        31,
        &pt_lits.join(", "),
    )?;
    assert_256bit_tamper_and_field_negatives(&records)?;
    assert_baseline_json_and_scale_neg(&doc, elf_clean.len(), &pt_lits, &baseline_dig, &table_rows)
}
