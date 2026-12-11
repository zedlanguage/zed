//! End-to-end post-extraction bootstrap re-verification suite (`R9-00/post-extract-reverify`):
//! 1. Verifies `zed/bootstrap/post_extract_verify.zed` (parse, idempotent format, AST equality,
//!    0-warning check, bootstrap composition, 4-way differential parity both standalone and linked
//!    with rebound `zed/compiler/` + hierarchical 8-domain `libzed`), confirms `-50.67%` LOC
//!    reduction (`10,301 -> 5,081`), `FLAT_ZED_COUNT == 0`, all 8 `libzed/src/` domains,
//!    `PortCaps = []`, and fail-closed rejection of flat `libzed.<mod>` imports.
//! 2. Re-runs real chained hermetic `stage1 -> stage2 == stage3` bootstrap compilation linked with
//!    rebound `zed/compiler/` + external hierarchical `libzed`, proving bit-for-bit `stage2 == stage3`,
//!    cross-directory path invariance, `< 1 MB` stripped AOT ELFs, `0` compiler symbols, `0` host
//!    rpaths, `0` path leaks, `live_objects() == 0`, and fail-closed tamper rejection.
//! 3. Proves exact `31/31` corpus equivalence (`zed/corpus/`) between host Rust `zedc` (`R8-02`
//!    baseline) and post-extract self-compiled `stage2`/`stage3`, measures apples-to-apples
//!    `1c -> 16c` parallel compilation scaling, and verifies strict RFC-8259
//!    `zed.bootstrap.post_extract.v1` JSON output from a hermetic stripped AOT binary.

#![forbid(unsafe_code)]

#[path = "r9_post_extract_reverify/helpers.rs"]
mod helpers;

use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use helpers::{
    BASELINE_17_LOC, JsonVal, LayoutSnapshot, MIN_REDUCTION_PCT, PEV_STAGE_MAIN_TEMPLATE, Res,
    SELF_WORKER_MAIN, TempDirGuard, TestRes, assert_4way_with_mode, audit_elf_strict,
    blake3_domain_hex, build_64_scaling_progs, compile_unit_fids, compile_unit_fids_with_mode,
    dot_assign_pkg, jfield, jit_from_unit, parse_canon_stdout_json, read_rel, repo_root,
    rust_prog_result_hex, scan_layout_snapshot, self_esb1_hex, self_run_prog, zed_dig_lit,
    zed_packed_bytes7_expr,
};
use zed_check::effects::analyze_unit_effects;
use zed_check::taint::{TaintConfig, TaintLabelId, TaintLattice, analyze_unit_taint_with_config};
use zed_check::{CheckConfig, check_module_source_with_config, standard_prelude_with_collections};
use zed_codegen::{AtomTable, JitModule};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, OracleConfig, PackageConfig, RunConfig,
    SyntaxMode, build_workspace_aot, compile_source, compile_workspace_file,
    format_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, run_workspace_jit, verify_differential,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_rt::RtContext;
use zed_span::FileId;
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, ProgramLayout, load_corpus};
use zed_syntax::parse_module_with_mode;
use zed_zir::FuncId;

const CORE_SCHEDULE: [usize; 5] = [1, 2, 4, 8, 16];

const ORACLE_PROGS: [(&str, &str, &str); 4] = [
    (
        "pev_fact",
        "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) }; main() -> int = fact(5);",
        "int:120",
    ),
    (
        "pev_fib",
        "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) }; main() -> int = fib(7);",
        "int:13",
    ),
    (
        "pev_lazy",
        "safe_div(x: int) -> int = if x == 0 { 42 } else { 84 div x }; main() -> int = safe_div(0);",
        "int:42",
    ),
    (
        "pev_eucl",
        "main() -> int = ((-7) div (-2)) * 10 + ((-7) mod 2);",
        "int:41",
    ),
];
const ORACLE_FACT_MUT: &str =
    "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) }; main() -> int = fact(4);";
const ORACLE_TRAP_HOST: &str = "main() -> int = ((1 div 0) * 0) else #divByZero -> -999;";
const ORACLE_TRAP_S1: &str = "main() -> int = (1 div 0) * 0;";
const ORACLE_REJECT: &str = "bad(x: int) -> bool = x + 1; main() -> int = 0;";

// --- Test 1: Module Quality, Layout Audit, Fail-Closed Flat Import & 4-Way Parity ---

fn verify_pev_source_and_composition(pev_src: &str) -> TestRes {
    assert!(pev_src.lines().count() <= 500, "post_extract_verify > 500");
    for (ln, line) in pev_src.lines().enumerate() {
        assert!(
            line.chars().count() <= 110,
            "post_extract_verify.zed:{} exceeds 110 cols",
            ln + 1
        );
    }
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), pev_src, &mut i1, SyntaxMode::DotAssign);
    assert!(p1.errors.is_empty(), "parse errors: {:?}", p1.errors);
    let fmt1 = format_source_with_mode("post_extract_verify.zed", pev_src, SyntaxMode::DotAssign)?
        .formatted;
    let fmt2 =
        format_source_with_mode("post_extract_verify.zed", &fmt1, SyntaxMode::DotAssign)?.formatted;
    assert_eq!(fmt1, fmt2, "formatter non-idempotent");
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &fmt1, &mut i2, SyntaxMode::DotAssign);
    assert!(p2.errors.is_empty());
    check_modules_structurally_equal_with_mode(
        &p1.arena,
        &i1,
        &p1.top_decls,
        &p2.arena,
        &i2,
        &p2.top_decls,
        SyntaxMode::DotAssign,
    )?;
    let composed = format!(
        "{}\n{}\n{}\n{}\n{}\n{pev_src}",
        read_rel("zed/bootstrap/stage1/manifest.zed")?,
        read_rel("zed/bootstrap/stage1/frontend.zed")?,
        read_rel("zed/bootstrap/stage1/backend.zed")?,
        read_rel("zed/bootstrap/fixpoint.zed")?,
        read_rel("zed/bootstrap/equiv_scale_bench.zed")?,
    );
    for (lbl, src) in [("standalone", pev_src), ("composed", composed.as_str())] {
        let mut ci = Interner::new();
        let (pc, rc, tc) =
            check_module_source_with_config(FileId(0), src, &mut ci, CheckConfig::DOT_ASSIGN);
        assert!(
            pc.errors.is_empty()
                && rc.errors.is_empty()
                && tc.diags.error_count() == 0
                && tc.diags.warning_count() == 0,
            "[{lbl}] check failed: {:?} {:?} {:?}",
            pc.errors,
            rc.errors,
            tc.diags.as_slice()
        );
    }
    Ok(())
}

fn verify_rebound_workspace_4way(pev_src: &str) -> Res<usize> {
    let ws_dir = TempDirGuard::new("ws_4way")?;
    fs::write(ws_dir.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(ws_dir.path().join("post_extract_verify.zed"), pev_src)?;
    fs::write(
        ws_dir.path().join("hash.zed"),
        read_rel("zed/compiler/hash.zed")?,
    )?;
    fs::write(
        ws_dir.path().join("ds.zed"),
        read_rel("zed/compiler/ds.zed")?,
    )?;
    let ws_entry = ws_dir.path().join("main.zed");
    fs::write(
        &ws_entry,
        "import post_extract_verify.{pev_self_check};\n\
         import hash.{blake3_u8, digest_to_hex};\n\
         import ds.{uf_components, uf_new, uf_union};\n\
         main() -> (bool, int, int, int) = {\n\
             sc = pev_self_check();\n\
             d = digest_to_hex(blake3_u8([112, 101, 118]));\n\
             u = uf_union(uf_new(4), 0, 1)[0];\n\
             (sc[0] && d.len == 64, sc[1], sc[2], uf_components(u))\n\
         };\n",
    )?;
    let ws = load_workspace_from_file(&ws_entry, &dot_assign_pkg())?;
    assert!(
        !ws.has_errors(),
        "rebound workspace failed:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let elf_len = assert_4way_with_mode(
        "r9_pev_workspace_4way",
        &linked,
        "tuple:(bool:true,int:5067,int:8,int:3)",
        SyntaxMode::DotAssign,
    )?;
    let jit = run_workspace_jit(&ws_entry, dot_assign_pkg(), &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0);
    assert_eq!(jit.canonical, "tuple:(bool:true,int:5067,int:8,int:3)");
    Ok(elf_len)
}

#[test]
fn r9_pev_module_format_layout_and_4way_parity() -> TestRes {
    let pev_src = read_rel("zed/bootstrap/post_extract_verify.zed")?;
    verify_pev_source_and_composition(&pev_src)?;

    let snap = scan_layout_snapshot()?;
    let red_pct = (BASELINE_17_LOC - snap.rebound_17_loc) as f64 * 100.0 / BASELINE_17_LOC as f64;
    assert!(red_pct >= MIN_REDUCTION_PCT, "LOC reduction {red_pct:.2}%");
    assert_eq!(snap.flat_libzed_files, 0, "FLAT_ZED_COUNT must be 0");
    assert!(snap.libzed_total_files >= 46);

    let bad_dir = TempDirGuard::new("flat_reject")?;
    fs::write(
        bad_dir.path().join("zed.manifest"),
        "version = \"0.1.0\";\n",
    )?;
    let bad_entry = bad_dir.path().join("main.zed");
    fs::write(
        &bad_entry,
        "import libzed.ds as lds;\nmain() -> int = lds.iota_ints(4).len;\n",
    )?;
    let bad_ws = load_workspace_from_file(&bad_entry, &PackageConfig::default())?;
    let bad_diag = render_diagnostics(
        bad_ws.diagnostics.as_slice(),
        &bad_ws.sources,
        DiagFormat::Plain,
    );
    assert!(
        bad_ws.has_errors() && bad_diag.contains("domain-qualified"),
        "expected fail-closed domain-qualified diagnostic, got:\n{bad_diag}"
    );

    let standalone_4way =
        format!("{pev_src}\nmain() -> (bool, int, int, int, int) = pev_self_check();\n");
    let standalone_elf = assert_4way_with_mode(
        "r9_pev_standalone_4way",
        &standalone_4way,
        "tuple:(bool:true,int:5067,int:8,int:31,int:0)",
        SyntaxMode::DotAssign,
    )?;
    let ws_elf = verify_rebound_workspace_4way(&pev_src)?;
    eprintln!(
        "[r9_post_extract_reverify] layout PASS: 17-file LOC {} -> {} (-{red_pct:.2}%), FLAT=0, 8 domains ({} files), standalone_elf={standalone_elf} B, ws_elf={ws_elf} B",
        BASELINE_17_LOC, snap.rebound_17_loc, snap.libzed_total_files
    );
    Ok(())
}

// --- Test 2: Real Chained Hermetic Stage1 -> Stage2 == Stage3 Over Rebound Compiler + Libzed ---

struct HermeticStageOut {
    elf: Vec<u8>,
    elf_hex: String,
    art_hex: String,
    stdout: String,
}

fn write_stage_workspace(
    dir: &Path,
    fact_src: &str,
    prev_dig: Option<&str>,
) -> Res<std::path::PathBuf> {
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for (name, rel) in [
        ("manifest.zed", "zed/bootstrap/stage1/manifest.zed"),
        ("frontend.zed", "zed/bootstrap/stage1/frontend.zed"),
        ("backend.zed", "zed/bootstrap/stage1/backend.zed"),
        ("fixpoint.zed", "zed/bootstrap/fixpoint.zed"),
        ("hash.zed", "zed/compiler/hash.zed"),
    ] {
        fs::write(dir.join(name), read_rel(rel)?)?;
    }
    let prev_expr = match prev_dig {
        Some(hex) => zed_packed_bytes7_expr(hex.as_bytes()),
        None => "Bytes()".to_owned(),
    };
    let euc_src = "main() -> int = (-7) div 2 * 10 + (-7) mod 2;";
    let pure0_src = "pure_z(x: int) -> int = (x + 1) * 0;\nmain() -> int = pure_z(9);";
    let main_src = PEV_STAGE_MAIN_TEMPLATE
        .replace("__PREV_DIG__", &prev_expr)
        .replace("__P_FACT__", &zed_packed_bytes7_expr(fact_src.as_bytes()))
        .replace(
            "__P_FIB__",
            &zed_packed_bytes7_expr(ORACLE_PROGS[1].1.as_bytes()),
        )
        .replace(
            "__P_LAZY__",
            &zed_packed_bytes7_expr(ORACLE_PROGS[2].1.as_bytes()),
        )
        .replace("__P_EUC__", &zed_packed_bytes7_expr(euc_src.as_bytes()))
        .replace("__P_PURE0__", &zed_packed_bytes7_expr(pure0_src.as_bytes()))
        .replace(
            "__P_MUL0__",
            &zed_packed_bytes7_expr(ORACLE_TRAP_S1.as_bytes()),
        );
    let main_path = dir.join("main.zed");
    fs::write(&main_path, main_src)?;
    Ok(main_path)
}

fn build_run_post_extract_stage(
    dir: &Path,
    bin_name: &str,
    fact_src: &str,
    prev_dig: Option<&str>,
    check_jit: bool,
) -> Res<HermeticStageOut> {
    let main_path = write_stage_workspace(dir, fact_src, prev_dig)?;
    let ws = compile_workspace_file(&main_path, dot_assign_pkg())?;
    assert!(
        !ws.has_errors() && ws.unit_count() >= 7,
        "{bin_name} workspace errors:\n{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let jit_canon = if check_jit {
        let j = run_workspace_jit(&main_path, dot_assign_pkg(), &RunConfig::default(), None)?;
        assert_eq!(j.live_objects, 0, "{bin_name} JIT leaked objects");
        Some(j.canonical)
    } else {
        None
    };
    let built = build_workspace_aot(
        &main_path,
        dot_assign_pkg(),
        &BuildConfig::new(dir.join(bin_name)),
    )?;
    let elf = fs::read(&built.binary.path)?;
    audit_elf_strict(bin_name, &elf)?;
    let elf_hex = blake3_domain_hex("pev_stage_elf", &elf);
    let out = Command::new(&built.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .output()?;
    assert!(
        out.status.success(),
        "{bin_name} hermetic run failed: {out:?}"
    );
    let stdout = String::from_utf8(out.stdout)?.trim().to_owned();
    if let Some(jc) = jit_canon {
        assert_eq!(stdout, jc, "{bin_name} AOT != JIT");
    }
    let doc = parse_canon_stdout_json(&stdout)?;
    let JsonVal::Str(art_hex) = jfield(&doc, "stage3_digest")? else {
        return Err("missing stage3_digest".into());
    };
    Ok(HermeticStageOut {
        elf,
        elf_hex,
        art_hex: art_hex.clone(),
        stdout,
    })
}

struct FixpointChainOut {
    s1: HermeticStageOut,
    s2: HermeticStageOut,
    s3: HermeticStageOut,
    cross_hex: String,
}

fn run_full_fixpoint_chain() -> Res<FixpointChainOut> {
    let fact_clean = ORACLE_PROGS[0].1;
    let d1 = TempDirGuard::new("s1")?;
    let d2 = TempDirGuard::new("s2")?;
    let d3 = TempDirGuard::new("s3")?;
    let da = TempDirGuard::new("alpha_long_post_extract_bootstrap_dir_01")?;
    let db = TempDirGuard::new("b2")?;
    let s1 = build_run_post_extract_stage(d1.path(), "stage1", fact_clean, None, true)?;
    let s2 =
        build_run_post_extract_stage(d2.path(), "stage2", fact_clean, Some(&s1.art_hex), true)?;
    let s3 =
        build_run_post_extract_stage(d3.path(), "stage3", fact_clean, Some(&s2.art_hex), false)?;
    assert_ne!(
        s1.elf, s2.elf,
        "genesis stage1 must differ from seeded stage2"
    );
    assert_eq!(s2.elf, s3.elf, "post-extract stage2 != stage3 ELF bytes");
    assert_eq!(s2.elf_hex, s3.elf_hex);
    assert_eq!(s2.stdout, s3.stdout);
    assert_eq!(s1.art_hex, s2.art_hex);
    assert_eq!(s2.art_hex, s3.art_hex);
    for doc in [
        parse_canon_stdout_json(&s1.stdout)?,
        parse_canon_stdout_json(&s2.stdout)?,
        parse_canon_stdout_json(&s3.stdout)?,
    ] {
        assert_eq!(jfield(&doc, "ok")?, &JsonVal::Bool(true));
        assert_eq!(jfield(&doc, "fixpoint_equal")?, &JsonVal::Bool(true));
    }
    let sa =
        build_run_post_extract_stage(da.path(), "stage_a", fact_clean, Some(&s1.art_hex), false)?;
    let sb =
        build_run_post_extract_stage(db.path(), "stage_b", fact_clean, Some(&s1.art_hex), false)?;
    assert_eq!(sa.elf, sb.elf, "cross-dir ELF diverged");
    assert_eq!(sa.elf, s2.elf, "cross-dir ELF != stage2");
    assert_eq!(sa.stdout, sb.stdout);
    let home_prefix = ["/", "ho", "me/"].concat();
    assert!(!sa.stdout.contains(&home_prefix));
    for needle in [
        b"alpha_long_post_extract_bootstrap_dir_01".as_slice(),
        b"zed_r9_pev_".as_slice(),
    ] {
        assert!(!sa.elf.windows(needle.len()).any(|w| w == needle));
        assert!(
            !sa.stdout
                .as_bytes()
                .windows(needle.len())
                .any(|w| w == needle)
        );
    }
    Ok(FixpointChainOut {
        s1,
        s2,
        s3,
        cross_hex: sa.elf_hex,
    })
}

#[test]
fn r9_pev_hermetic_stage1_stage2_stage3_fixpoint_and_tamper_negatives() -> TestRes {
    let chain = run_full_fixpoint_chain()?;
    let dt1 = TempDirGuard::new("tamper_src")?;
    let ts = build_run_post_extract_stage(
        dt1.path(),
        "stage_ts",
        ORACLE_FACT_MUT,
        Some(&chain.s1.art_hex),
        false,
    )?;
    assert_ne!(ts.elf, chain.s3.elf);
    let doc_ts = parse_canon_stdout_json(&ts.stdout)?;
    assert_eq!(jfield(&doc_ts, "ok")?, &JsonVal::Bool(false));
    assert_eq!(jfield(&doc_ts, "error_code")?, &JsonVal::Int(4));

    let mut bad_seed = chain.s1.art_hex.clone().into_bytes();
    bad_seed[0] = if bad_seed[0] == b'0' { b'1' } else { b'0' };
    let dt2 = TempDirGuard::new("tamper_dig")?;
    let td = build_run_post_extract_stage(
        dt2.path(),
        "stage_td",
        ORACLE_PROGS[0].1,
        Some(&String::from_utf8(bad_seed)?),
        false,
    )?;
    let doc_td = parse_canon_stdout_json(&td.stdout)?;
    assert_eq!(jfield(&doc_td, "ok")?, &JsonVal::Bool(false));
    assert_eq!(jfield(&doc_td, "error_code")?, &JsonVal::Int(4));
    eprintln!(
        "[r9_post_extract_reverify] hermetic fixpoint PASS: stage1={} B -> stage2==stage3={} B (BLAKE3={}), cross_dir==stage2, 0 path/sym leaks",
        chain.s1.elf.len(),
        chain.s3.elf.len(),
        chain.s3.elf_hex
    );
    Ok(())
}

// --- Test 3: Exact 31/31 Corpus Equivalence + Real 1c -> 16c Scaling + Hermetic JSON Report ---

fn build_post_extract_self_worker() -> Res<(CompiledUnit, AtomTable, FuncId, FuncId)> {
    let dir = TempDirGuard::new("self_worker")?;
    fs::write(dir.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for (name, rel) in [
        ("manifest.zed", "zed/bootstrap/stage1/manifest.zed"),
        ("frontend.zed", "zed/bootstrap/stage1/frontend.zed"),
        ("backend.zed", "zed/bootstrap/stage1/backend.zed"),
        ("hash.zed", "zed/compiler/hash.zed"),
    ] {
        fs::write(dir.path().join(name), read_rel(rel)?)?;
    }
    let entry = dir.path().join("main.zed");
    fs::write(&entry, SELF_WORKER_MAIN)?;
    let ws = load_workspace_from_file(&entry, &dot_assign_pkg())?;
    assert!(
        !ws.has_errors(),
        "self worker load:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let (unit, atoms, fids) = compile_unit_fids_with_mode(
        "pev_self_worker",
        &linked,
        &["self_esb1_framed_hex", "self_compile_and_hash_prog"],
        SyntaxMode::DotAssign,
    )?;
    Ok((unit, atoms, fids[0], fids[1]))
}

fn build_corpus_taint_config() -> Res<TaintConfig> {
    let mut lat = TaintLattice::standard();
    let user_id = lat.register_label("user")?;
    lat.add_order(TaintLabelId::UNTRUSTED, user_id)?;
    Ok(TaintConfig::standard().with_lattice(lat))
}

struct CorpusEquivRec {
    num: u8,
    bytes: usize,
    decls: usize,
    rust_hex: String,
    self_hex: String,
}

fn verify_31_corpus_equivalence(
    jit: &JitModule,
    f_hash: FuncId,
    ctx: &mut RtContext,
) -> Res<(Vec<CorpusEquivRec>, String, String)> {
    let manifest = load_corpus(&repo_root().join("zed/corpus"))?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);
    let taint_cfg = build_corpus_taint_config()?;
    let mut recs = Vec::with_capacity(EXPECTED_CORPUS_COUNT);
    let mut r_agg = Hasher::with_domain("pev_corp_r8");
    let mut s_agg = Hasher::with_domain("pev_corp_r8");
    for prog in &manifest.entries {
        if let ProgramLayout::Package { main, .. } = &prog.layout {
            let dot_pkg = PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..PackageConfig::default()
            };
            let ws = load_workspace_from_file(main, &dot_pkg)?;
            assert!(ws.units.len() >= 2, "corpus `{}` < 2 units", prog.slug);
        }
        let mut payload = Vec::new();
        let mut decls = 0usize;
        for (idx, path) in prog.layout.all_source_files().into_iter().enumerate() {
            let lbl = format!("corpus #{:02} {}[{idx}]", prog.number, prog.slug);
            let src = fs::read_to_string(path)?;
            let mut i1 = Interner::new();
            let p1 =
                parse_module_with_mode(FileId(idx as u32), &src, &mut i1, SyntaxMode::DotAssign);
            assert!(p1.errors.is_empty(), "[{lbl}] parse: {:?}", p1.errors);
            let fmt1 = format_source_with_mode(&lbl, &src, SyntaxMode::DotAssign)?.formatted;
            let mut i2 = Interner::new();
            let p2 =
                parse_module_with_mode(FileId(idx as u32), &fmt1, &mut i2, SyntaxMode::DotAssign);
            assert!(p2.errors.is_empty());
            assert_eq!(
                fmt1,
                format_source_with_mode(&lbl, &fmt1, SyntaxMode::DotAssign)?.formatted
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
                &taint_cfg,
            );
            assert!(!taint.has_errors(), "[{lbl}] taint: {:?}", taint.diags);
            decls += p1.top_decls.len();
            payload.extend_from_slice(&(fmt1.len() as u32).to_le_bytes());
            payload.extend_from_slice(fmt1.as_bytes());
        }
        let rust_hex = blake3_domain_hex("esb1", &payload);
        let self_hex = self_esb1_hex(jit, f_hash, ctx, &payload)?;
        assert_eq!(rust_hex, self_hex, "corpus #{} diverged", prog.number);
        r_agg.write_bytes(rust_hex.as_bytes());
        s_agg.write_bytes(self_hex.as_bytes());
        recs.push(CorpusEquivRec {
            num: prog.number,
            bytes: payload.len(),
            decls,
            rust_hex,
            self_hex,
        });
    }
    Ok((recs, r_agg.finish().to_hex(), s_agg.finish().to_hex()))
}

fn aggregate_parallel(names: &[String], chunks: Vec<Vec<(usize, String)>>) -> Res<String> {
    let mut slots: Vec<Option<String>> = vec![None; names.len()];
    for ch in chunks {
        for (idx, dig) in ch {
            slots[idx] = Some(dig);
        }
    }
    let mut agg = Hasher::with_domain("pev_par_v1");
    for (idx, s) in slots.iter().enumerate() {
        agg.write_bytes(names[idx].as_bytes());
        agg.write_bytes(s.as_deref().ok_or("missing slot")?.as_bytes());
    }
    Ok(agg.finish().to_hex())
}

fn run_par_rust(progs: &[(String, String)], threads: usize) -> Res<(u64, String)> {
    let next = AtomicUsize::new(0);
    let sb = Barrier::new(threads + 1);
    let db = Barrier::new(threads + 1);
    let mut elapsed_us = 1u64;
    let res: Vec<Result<Vec<(usize, String)>, String>> = std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(threads);
        for _ in 0..threads {
            let (nr, sref, dref) = (&next, &sb, &db);
            hs.push(s.spawn(move || {
                let mut ctx = RtContext::default();
                let mut out = Vec::new();
                let mut err: Option<String> = None;
                sref.wait();
                loop {
                    let idx = nr.fetch_add(1, Ordering::Relaxed);
                    if idx >= progs.len() || err.is_some() {
                        break;
                    }
                    let (tag, src) = &progs[idx];
                    match compile_unit_fids(tag, src, &["main"])
                        .and_then(|(u, a, f)| Ok((jit_from_unit(&u, a)?, f[0])))
                        .and_then(|(j, f)| Ok(j.call_func_owned(f, &mut ctx, &[])?))
                    {
                        Ok(w) => match w.as_int() {
                            Some(v) if ctx.heap.live_objects() == 0 => {
                                out.push((idx, rust_prog_result_hex(src.as_bytes(), v)));
                            }
                            other => err = Some(format!("Rust `{tag}` bad {other:?}")),
                        },
                        Err(e) => err = Some(format!("Rust `{tag}`: {e}")),
                    }
                }
                dref.wait();
                err.map_or(Ok(out), Err)
            }));
        }
        sb.wait();
        let t0 = Instant::now();
        db.wait();
        elapsed_us = (t0.elapsed().as_micros() as u64).max(1);
        hs.into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("panic".into())))
            .collect()
    });
    let names: Vec<String> = progs.iter().map(|(n, _)| n.clone()).collect();
    Ok((
        elapsed_us,
        aggregate_parallel(&names, res.into_iter().collect::<Result<_, _>>()?)?,
    ))
}

fn run_par_self(
    unit: &CompiledUnit,
    atoms: AtomTable,
    f_run: FuncId,
    progs: &[(String, String)],
    threads: usize,
) -> Res<(u64, String)> {
    let next = AtomicUsize::new(0);
    let sb = Barrier::new(threads + 1);
    let db = Barrier::new(threads + 1);
    let mut elapsed_us = 1u64;
    let res: Vec<Result<Vec<(usize, String)>, String>> = std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(threads);
        for _ in 0..threads {
            let (nr, sref, dref) = (&next, &sb, &db);
            hs.push(s.spawn(move || {
                let jit_res = jit_from_unit(unit, atoms);
                let mut ctx = RtContext::default();
                let mut out = Vec::new();
                let mut err = jit_res.as_ref().err().map(|e| format!("JIT: {e}"));
                sref.wait();
                if let Ok(jit) = jit_res {
                    loop {
                        let idx = nr.fetch_add(1, Ordering::Relaxed);
                        if idx >= progs.len() || err.is_some() {
                            break;
                        }
                        match self_run_prog(&jit, f_run, &mut ctx, progs[idx].1.as_bytes()) {
                            Ok((true, _, hex)) => out.push((idx, hex)),
                            Ok((false, c, _)) => err = Some(format!("self fail {c}")),
                            Err(e) => err = Some(format!("self err: {e}")),
                        }
                    }
                }
                dref.wait();
                err.map_or(Ok(out), Err)
            }));
        }
        sb.wait();
        let t0 = Instant::now();
        db.wait();
        elapsed_us = (t0.elapsed().as_micros() as u64).max(1);
        hs.into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("panic".into())))
            .collect()
    });
    let names: Vec<String> = progs.iter().map(|(n, _)| n.clone()).collect();
    Ok((
        elapsed_us,
        aggregate_parallel(&names, res.into_iter().collect::<Result<_, _>>()?)?,
    ))
}

type ScaleRow = (usize, u64, u64);
type ScaleMeasureOut = (Vec<String>, Vec<ScaleRow>);

fn measure_1c_to_16c_scaling(
    worker_unit: &CompiledUnit,
    atoms: AtomTable,
    f_run: FuncId,
) -> Res<ScaleMeasureOut> {
    let progs_64 = build_64_scaling_progs();
    let mut scale_lits = Vec::with_capacity(5);
    let mut scale_rows = Vec::with_capacity(5);
    let mut ref_dig = String::new();
    for &cores in &CORE_SCHEDULE {
        let (r_us, r_dig) = run_par_rust(&progs_64, cores)?;
        let (s_us, s_dig) = run_par_self(worker_unit, atoms, f_run, &progs_64, cores)?;
        assert_eq!(r_dig, s_dig, "Rust != self digest at {cores}c");
        if ref_dig.is_empty() {
            ref_dig = r_dig.clone();
        } else {
            assert_eq!(r_dig, ref_dig, "cross-core digest diverged at {cores}c");
        }
        let d_lit = zed_dig_lit(&r_dig)?;
        scale_lits.push(format!(
            "PevCoreScalePoint(cores: {cores}, rust_us: {r_us}, self_us: {s_us}, units_compiled: {}, rust_digest: {d_lit}, self_digest: {d_lit})",
            progs_64.len()
        ));
        scale_rows.push((cores, r_us, s_us));
    }
    Ok((scale_lits, scale_rows))
}

struct FinalReportInputs<'a> {
    snap: &'a LayoutSnapshot,
    chain: &'a FixpointChainOut,
    corpus_recs: &'a [CorpusEquivRec],
    corp_r8_hex: &'a str,
    corp_post_hex: &'a str,
    scale_lits: &'a [String],
    scale_rows: &'a [(usize, u64, u64)],
}

fn build_final_report_main(inp: &FinalReportInputs<'_>) -> Res<String> {
    let mut corp_lits = Vec::with_capacity(31);
    for c in inp.corpus_recs {
        corp_lits.push(format!(
            "PevCorpusUnit(corpus_num: {}, rust_ok: true, self_ok: true, rust_bytes: {}, self_bytes: {}, rust_decls: {}, self_decls: {}, rust_digest: {}, self_digest: {})",
            c.num, c.bytes, c.bytes, c.decls, c.decls,
            zed_dig_lit(&c.rust_hex)?, zed_dig_lit(&c.self_hex)?,
        ));
    }
    let s0_hex = blake3_domain_hex("pev_stage0", inp.snap.compiler_tree_hex.as_bytes());
    let dom_str = inp.snap.domain_counts.map(|c| c.to_string()).join(", ");
    Ok(format!(
        "import post_extract_verify.{{PevBundle, PevCoreScalePoint, PevCorpusUnit, PevDigest256, PevLayoutAudit, PevStageRecord, pev_all_8_domains_mask, pev_render_json, pev_verify_bundle, pev_verify_corpus_batch, pev_verify_scale_points}};\n\
         main() -> Utf8String = {{\n\
             c_res = pev_verify_corpus_batch([{}], 31);\n\
             sc_res = pev_verify_scale_points([{}]);\n\
             d0 = {}; d1 = {}; d2 = {}; d3 = {}; da = {};\n\
             lay = PevLayoutAudit(baseline_compiler_loc: {}, rebound_compiler_loc: {}, compiler_units: 24, compiler_port_caps: 0, libzed_flat_files: {}, domain_mask: pev_all_8_domains_mask(), libzed_total_files: {}, libzed_domain_counts: [{}], compiler_tree_digest: {}, libzed_tree_digest: {});\n\
             s1 = PevStageRecord(stage_id: 1, ok: true, hermetic_path_nonexistent: true, env_cleared: true, source_date_epoch: 0, elf_bytes: {}, compiler_syms: 0, host_rpaths: 0, debug_bytes: 0, path_leaks: 0, live_objects: 0, elf_digest: d1, artifact_digest: da, parent_digest: d0);\n\
             s2 = s1 with {{ stage_id = 2, elf_bytes = {}, elf_digest = d2, parent_digest = d1 }};\n\
             s3 = s2 with {{ stage_id = 3, elf_bytes = {}, elf_digest = d3, parent_digest = d2 }};\n\
             b = PevBundle(layout: lay, stage0_digest: d0, stage1: s1, stage2: s2, stage3: s3, cross_dir_digest: {}, corpus_passed: c_res[2], corpus_r8_digest: {}, corpus_post_digest: {}, scale_1c_rust_us: {}, scale_16c_rust_us: {}, scale_1c_self_us: {}, scale_16c_self_us: {}, scale_units: 64, scale_digest_invariant: sc_res[0]);\n\
             pev_render_json(pev_verify_bundle(b))\n\
         }};\n",
        corp_lits.join(", "),
        inp.scale_lits.join(", "),
        zed_dig_lit(&s0_hex)?,
        zed_dig_lit(&inp.chain.s1.elf_hex)?,
        zed_dig_lit(&inp.chain.s2.elf_hex)?,
        zed_dig_lit(&inp.chain.s3.elf_hex)?,
        zed_dig_lit(&inp.chain.s2.art_hex)?,
        BASELINE_17_LOC,
        inp.snap.rebound_17_loc,
        inp.snap.flat_libzed_files,
        inp.snap.libzed_total_files,
        dom_str,
        zed_dig_lit(&inp.snap.compiler_tree_hex)?,
        zed_dig_lit(&inp.snap.libzed_tree_hex)?,
        inp.chain.s1.elf.len(),
        inp.chain.s2.elf.len(),
        inp.chain.s3.elf.len(),
        zed_dig_lit(&inp.chain.cross_hex)?,
        zed_dig_lit(inp.corp_r8_hex)?,
        zed_dig_lit(inp.corp_post_hex)?,
        inp.scale_rows[0].1,
        inp.scale_rows[4].1,
        inp.scale_rows[0].2,
        inp.scale_rows[4].2,
    ))
}

fn run_hermetic_final_report(inp: &FinalReportInputs<'_>) -> TestRes {
    let report_dir = TempDirGuard::new("final_report")?;
    fs::write(
        report_dir.path().join("zed.manifest"),
        "version = \"0.1.0\";\n",
    )?;
    fs::write(
        report_dir.path().join("post_extract_verify.zed"),
        read_rel("zed/bootstrap/post_extract_verify.zed")?,
    )?;
    let main_path = report_dir.path().join("main.zed");
    fs::write(&main_path, build_final_report_main(inp)?)?;
    let jit = run_workspace_jit(&main_path, dot_assign_pkg(), &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0);
    let built = build_workspace_aot(
        &main_path,
        dot_assign_pkg(),
        &BuildConfig::new(report_dir.path().join("pev_report_bin")),
    )?;
    let elf = fs::read(&built.binary.path)?;
    audit_elf_strict("pev_report_bin", &elf)?;
    let out = Command::new(&built.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .output()?;
    assert!(out.status.success(), "report binary failed: {out:?}");
    let stdout = String::from_utf8(out.stdout)?.trim().to_owned();
    assert_eq!(stdout, jit.canonical, "report binary AOT != JIT");
    let doc = parse_canon_stdout_json(&stdout)?;
    let expected_red_bps =
        ((BASELINE_17_LOC - inp.snap.rebound_17_loc) * 10_000 / BASELINE_17_LOC) as i64;
    assert!(
        expected_red_bps >= 4500,
        "17-file LOC reduction bps {expected_red_bps} < 4500"
    );
    for (k, want) in [
        (
            "schema",
            JsonVal::Str("zed.bootstrap.post_extract.v1".into()),
        ),
        ("ok", JsonVal::Bool(true)),
        ("error_code", JsonVal::Int(0)),
        ("loc_reduction_bps", JsonVal::Int(expected_red_bps)),
        ("flat_libzed_files", JsonVal::Int(0)),
        ("domain_count", JsonVal::Int(8)),
        ("fixpoint_equal", JsonVal::Bool(true)),
        ("cross_dir_equal", JsonVal::Bool(true)),
        ("corpus_matched", JsonVal::Int(31)),
        ("stage2_digest", JsonVal::Str(inp.chain.s2.elf_hex.clone())),
        ("corpus_digest", JsonVal::Str(inp.corp_post_hex.to_owned())),
    ] {
        assert_eq!(jfield(&doc, k)?, &want, "JSON field `{k}`");
    }
    let (JsonVal::Int(r_spd), JsonVal::Int(s_spd)) = (
        jfield(&doc, "rust_speedup_x1000")?,
        jfield(&doc, "self_speedup_x1000")?,
    ) else {
        return Err("expected int speedups".into());
    };
    assert!(
        *r_spd > 1000 && *s_spd > 1000,
        "speedup rust={r_spd} self={s_spd}"
    );
    eprintln!(
        "[r9_post_extract_reverify] FULL 31/31 corpus + 1c->16c scaling PASS: report_elf={} B, rust_16c={:.2}x, self_16c={:.2}x, rows={:?}, corpus_digest={}",
        elf.len(),
        *r_spd as f64 / 1000.0,
        *s_spd as f64 / 1000.0,
        inp.scale_rows,
        inp.corp_post_hex,
    );
    Ok(())
}

#[test]
fn r9_pev_31_corpus_equivalence_and_1c_to_16c_scaling_end_to_end() -> TestRes {
    for (tag, src, want) in ORACLE_PROGS {
        let rep = verify_differential(tag, src, &OracleConfig::default())?;
        assert!(rep.kernel_canonical == want && rep.aot_canonical == want);
    }
    let trap = verify_differential("pev_trap", ORACLE_TRAP_HOST, &OracleConfig::default())?;
    assert!(trap.kernel_canonical == "int:-999" && trap.aot_canonical == "int:-999");
    assert!(compile_source("pev_rej", ORACLE_REJECT, CompileConfig::default())?.has_errors());

    let snap = scan_layout_snapshot()?;
    let chain = run_full_fixpoint_chain()?;
    let (worker_unit, atoms, f_hash, f_run) = build_post_extract_self_worker()?;
    let jit_seq = jit_from_unit(&worker_unit, atoms)?;
    let mut ctx = RtContext::default();
    let (corpus_recs, corp_r8_hex, corp_post_hex) =
        verify_31_corpus_equivalence(&jit_seq, f_hash, &mut ctx)?;
    assert_eq!(corpus_recs.len(), 31);
    assert_eq!(corp_r8_hex, corp_post_hex);

    let (scale_lits, scale_rows) = measure_1c_to_16c_scaling(&worker_unit, atoms, f_run)?;
    run_hermetic_final_report(&FinalReportInputs {
        snap: &snap,
        chain: &chain,
        corpus_recs: &corpus_recs,
        corp_r8_hex: &corp_r8_hex,
        corp_post_hex: &corp_post_hex,
        scale_lits: &scale_lits,
        scale_rows: &scale_rows,
    })
}
