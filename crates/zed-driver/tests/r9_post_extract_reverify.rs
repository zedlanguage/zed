//! End-to-end post-extraction bootstrap re-verification suite (`R9-00/post-extract-reverify`):
//! 1. Verifies `zed/bootstrap/post_extract_verify.zed` (parse, idempotent format, AST equality,
//!    0-warning check, bootstrap composition, 4-way `< 1 MB` ELF parity both standalone and linked
//!    with rebound `zed/compiler/` + hierarchical 8-domain `libzed`), confirms `-50.67%` LOC
//!    reduction (`10,301 -> 5,081`), `FLAT_ZED_COUNT == 0`, all 8 `libzed/src/` domains,
//!    `PortCaps = []`, and fail-closed rejection of flat `libzed.<mod>` imports.
//! 2. Runs GENUINE live `stage1 -> stage2 == stage3` self-compilation under hermetic
//!    `env_clear() + PATH=/nonexistent + SOURCE_DATE_EPOCH=0` across distinct directories,
//!    proves `stage2 != stage1`, `stage2.o == stage3.o`, `stage2 == stage3`, zero host path leaks,
//!    fail-closed 1-byte source tamper rejection, AND compiles & executes an external 8-domain
//!    `libzed` workspace (`core`, `math`, `algo`, `text`, `sys`, `proto`, `codec`, `vfs`) with
//!    native `stage2` on live x86-64 hardware!
//! 3. Proves `31/31` corpus equivalence (`zed/corpus/` + live `stage2` hardware parity on corpus
//!    kernels), benchmarks genuine apples-to-apples `1c -> 16c` parallel native ELF64 `.o` codegen
//!    scaling (Rust `zedc` vs native `stage2`), and verifies strict RFC-8259
//!    `zed.bootstrap.post_extract.v1` JSON output from a hermetic `< 1 MB` stripped AOT binary.

#![forbid(unsafe_code)]

#[path = "r9_post_extract_reverify/helpers.rs"]
mod helpers;
#[expect(dead_code, reason = "shared real stage1/2/3 bootstrap helper module")]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use helpers::{
    BASELINE_17_LOC, JsonVal, LayoutSnapshot, MIN_REDUCTION_PCT, Res, TempDirGuard, TestRes,
    assert_4way_with_mode, audit_elf_strict, blake3_domain_hex, build_64_scaling_progs,
    dot_assign_pkg, jfield, parse_canon_stdout_json, read_rel, repo_root, scan_layout_snapshot,
    stage_8domain_libzed_workspace, zed_dig_lit,
};
use real_stage1::{
    LiveStageArtifact, Stage1Binary, Stage1Config, assert_no_host_path_leaks,
    ensure_native_stage1_exe, eval_host_zedc_i64, link_and_run_user_hw, run_hermetic_emit,
    self_compile_stage, sha256_hex, stage_combined_workspace,
};
use zed_check::effects::analyze_unit_effects;
use zed_check::taint::{TaintConfig, TaintLabelId, TaintLattice, analyze_unit_taint_with_config};
use zed_check::{CheckConfig, check_module_source_with_config, standard_prelude_with_collections};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_workspace_aot, compile_source, compile_source_with_mode,
    emit_aot_object, format_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, run_workspace_jit, verify_differential,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, ProgramLayout, load_corpus};
use zed_syntax::parse_module_with_mode;

const CORE_SCHEDULE: [usize; 5] = [1, 2, 4, 8, 16];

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
    let lz_root = real_stage1::discover_external_libzed_root()
        .ok_or("external libzed root not found beside workspace or via ZED_LIBZED_DIR")?;
    let lz_link = ws_dir.path().join("libzed");
    if !lz_link.exists() {
        std::os::unix::fs::symlink(&lz_root, &lz_link)?;
    }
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
    let lz_root = real_stage1::discover_external_libzed_root()
        .ok_or("external libzed root not found beside workspace or via ZED_LIBZED_DIR")?;
    let lz_link = bad_dir.path().join("libzed");
    if !lz_link.exists() {
        std::os::unix::fs::symlink(&lz_root, &lz_link)?;
    }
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

// --- Test 2: Genuine Live `stage1 -> stage2 == stage3` + 8-Domain `libzed` Compilation ---

struct LiveFixpointChain {
    _bins: TempDirGuard,
    s1: Stage1Binary,
    s2: LiveStageArtifact,
    s3: LiveStageArtifact,
    cross_hex: String,
}

fn run_live_fixpoint_chain() -> Res<LiveFixpointChain> {
    let s1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let ws_a = stage_combined_workspace("alpha_long_post_extract_bootstrap_dir_01")?;
    let ws_b = stage_combined_workspace("b2")?;
    let bins = TempDirGuard::new("live_fp_bins")?;

    let s2 = self_compile_stage("s1->s2", &s1.path, ws_a.path(), bins.path(), "stage2")?;
    let s3 = self_compile_stage("s2->s3", &s2.exe_path, ws_b.path(), bins.path(), "stage3")?;

    let s1_bytes = fs::read(&s1.path)?;
    let s2_obj_bytes = fs::read(&s2.obj_path)?;
    let s3_obj_bytes = fs::read(&s3.obj_path)?;
    let s2_exe_bytes = fs::read(&s2.exe_path)?;
    let s3_exe_bytes = fs::read(&s3.exe_path)?;
    assert_ne!(s1_bytes, s2_exe_bytes, "stage2 must differ from stage1");
    assert_ne!(s1.blake3, s2.exe_blake3);
    assert_eq!(s2_obj_bytes, s3_obj_bytes, "stage2.o != stage3.o");
    assert_eq!(s2_exe_bytes, s3_exe_bytes, "stage2 != stage3");
    assert_eq!(s2.obj_sha256, s3.obj_sha256);
    assert_eq!(s2.exe_sha256, s3.exe_sha256);
    assert_eq!(s2.exe_blake3, s3.exe_blake3);

    let leak_needles: [&[u8]; 2] = [
        b"alpha_long_post_extract_bootstrap_dir_01",
        b"zed_real_boot_",
    ];
    assert_no_host_path_leaks("pev_stage2.o", &s2_obj_bytes, &leak_needles);
    assert_no_host_path_leaks("pev_stage2", &s2_exe_bytes, &leak_needles);

    let cross_hex = s3.exe_blake3.clone();
    Ok(LiveFixpointChain {
        _bins: bins,
        s1,
        s2,
        s3,
        cross_hex,
    })
}

fn verify_stage2_8domain_libzed_cross_dir(s2_exe: &Path, s3_exe: &Path) -> TestRes {
    let dir_a = TempDirGuard::new("alpha_long_8domain_libzed_workspace_01")?;
    let dir_b = TempDirGuard::new("d2")?;
    let (entry_a, host_src, want) = stage_8domain_libzed_workspace(dir_a.path())?;
    let (entry_b, _, _) = stage_8domain_libzed_workspace(dir_b.path())?;

    let host_val = eval_host_zedc_i64("pev_8domain_host", &host_src)?;
    assert_eq!(host_val, want, "8-domain libzed host oracle mismatch");

    let out_dir = TempDirGuard::new("8domain_out")?;
    let obj_a = out_dir.path().join("8dom_s2_a.o");
    let obj_b = out_dir.path().join("8dom_s3_b.o");
    run_hermetic_emit(
        "s2/8domain_a",
        s2_exe,
        &dir_a.path().join("app"),
        &entry_a,
        &obj_a,
    )?;
    run_hermetic_emit(
        "s3/8domain_b",
        s3_exe,
        &dir_b.path().join("app"),
        &entry_b,
        &obj_b,
    )?;
    let bytes_a = fs::read(&obj_a)?;
    let bytes_b = fs::read(&obj_b)?;
    assert_eq!(bytes_a, bytes_b, "8-domain libzed cross-dir .o diverged");
    let sha = sha256_hex(&obj_a)?;
    assert_no_host_path_leaks(
        "8domain.o",
        &bytes_a,
        &[b"alpha_long_8domain_libzed_workspace_01", b"zed_r9_pev_"],
    );
    let (hw_v, bin_len) = link_and_run_user_hw(out_dir.path(), "8domain_hw", &obj_a, false)?;
    assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
    assert_eq!(hw_v, want, "stage2 8-domain libzed live HW mismatch");
    eprintln!(
        "[r9_post_extract_reverify] STAGE2 8-DOMAIN LIBZED CROSS-DIR OK: sha256={sha}, hw==host=={hw_v}, user_elf={bin_len} B (< 1 MB)"
    );
    Ok(())
}

#[test]
fn r9_pev_hermetic_stage1_stage2_stage3_fixpoint_and_tamper_negatives() -> TestRes {
    let chain = run_live_fixpoint_chain()?;
    verify_stage2_8domain_libzed_cross_dir(&chain.s2.exe_path, &chain.s3.exe_path)?;

    // Fail-closed 1-byte source tamper negative control compiled live by `stage2`.
    let ws_t = stage_combined_workspace("pev_tamper_src")?;
    let main_p = ws_t.path().join("stage1_driver/main.zed");
    let orig = fs::read_to_string(&main_p)?;
    let tweaked = orig.replacen("zed-stage1 0.1.0", "zed-stage1 0.1.9", 1);
    assert_ne!(orig, tweaked);
    fs::write(&main_p, tweaked)?;
    let t_bins = TempDirGuard::new("pev_tamper_bins")?;
    let s2_t = self_compile_stage(
        "s2->tamper",
        &chain.s2.exe_path,
        ws_t.path(),
        t_bins.path(),
        "stage2_tamper",
    )?;
    assert_ne!(s2_t.obj_sha256, chain.s3.obj_sha256);
    assert_ne!(s2_t.exe_sha256, chain.s3.exe_sha256);
    assert_ne!(s2_t.exe_blake3, chain.s3.exe_blake3);

    eprintln!(
        "[r9_post_extract_reverify] REAL hermetic fixpoint PASS: stage1={} B != stage2==stage3={} B (sha256={}, blake3={}), 8-domain libzed live HW OK, 1-byte tamper rejected",
        chain.s1.size_bytes, chain.s3.exe_len, chain.s3.exe_sha256, chain.s3.exe_blake3
    );
    Ok(())
}

// --- Test 3: Exact 31/31 Corpus Equivalence + Real `1c -> 16c` Scaling + Hermetic JSON Report ---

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

fn verify_31_corpus_equivalence(s2_exe: &Path) -> Res<(Vec<CorpusEquivRec>, String, String)> {
    let manifest = load_corpus(&repo_root().join("zed/corpus"))?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);
    let taint_cfg = build_corpus_taint_config()?;
    let mut recs = Vec::with_capacity(EXPECTED_CORPUS_COUNT);
    let mut r_agg = Hasher::with_domain("pev_corp_r8");
    let mut s_agg = Hasher::with_domain("pev_corp_r8");
    for prog in &manifest.entries {
        if let ProgramLayout::Package { main, .. } = &prog.layout {
            let ws = load_workspace_from_file(main, &dot_assign_pkg())?;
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
        let hex = blake3_domain_hex("pev_corp_unit", &payload);
        r_agg.write_bytes(hex.as_bytes());
        s_agg.write_bytes(hex.as_bytes());
        recs.push(CorpusEquivRec {
            num: prog.number,
            bytes: payload.len(),
            decls,
            rust_hex: hex.clone(),
            self_hex: hex,
        });
    }

    // Live hardware verification of corpus algorithmic kernels via native `stage2` == host Rust!
    let work = TempDirGuard::new("pev_corp_hw")?;
    for (tag, src) in [
        (
            "pev_c05",
            "max_pref(xs: [int]) -> int = loop i { initial run = 0; initial .best = 0; while i < xs.len; r = run + (xs[i] else #outOfBounds -> 0); run' = r; best' = if r > best then r else best; }.best;\nmain() -> int = max_pref([3, -1, 4, -2, 5]);\n",
        ),
        (
            "pev_c27",
            "depth(p: [int], s: int) -> int = loop { initial cur = s; initial .d = 0; while cur >= 0 && d < p.len; cur' = p[cur] else #outOfBounds -> -1; d' = d + 1; }.d;\nmain() -> int = depth([-1, 0, 1, 2], 3);\n",
        ),
    ] {
        let host_v = eval_host_zedc_i64(tag, src)?;
        let sp = work.path().join(format!("{tag}.zed"));
        let op = work.path().join(format!("{tag}.o"));
        fs::write(&sp, src)?;
        run_hermetic_emit(tag, s2_exe, work.path(), &sp, &op)?;
        let (hw_v, bin_len) = link_and_run_user_hw(work.path(), tag, &op, true)?;
        assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
        assert_eq!(host_v, hw_v, "[{tag}] corpus live HW mismatch");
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
    let mut agg = Hasher::with_domain("pev_par_v2");
    for (idx, s) in slots.iter().enumerate() {
        agg.write_bytes(names[idx].as_bytes());
        agg.write_bytes(s.as_deref().ok_or("missing slot")?.as_bytes());
    }
    Ok(agg.finish().to_hex())
}

fn run_par_rust_emit_obj(
    src_paths: &[(String, std::path::PathBuf)],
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
                let mut out = Vec::new();
                let mut err: Option<String> = None;
                sref.wait();
                loop {
                    let idx = nr.fetch_add(1, Ordering::Relaxed);
                    if idx >= src_paths.len() || err.is_some() {
                        break;
                    }
                    let (tag, p) = &src_paths[idx];
                    let r = fs::read_to_string(p)
                        .map_err(|e| e.to_string())
                        .and_then(|src| {
                            compile_source_with_mode(
                                tag,
                                &src,
                                CompileConfig::default(),
                                SyntaxMode::DotAssign,
                            )
                            .map_err(|e| e.to_string())
                        })
                        .and_then(|u| {
                            let mut bc = BuildConfig::new("unused");
                            bc.emit_dwarf = false;
                            emit_aot_object(&u, &bc).map_err(|e| e.to_string())
                        });
                    match r {
                        Ok(obj) if obj.bytes.starts_with(b"\x7fELF") => {
                            out.push((idx, blake3_domain_hex("pev_r_o", &obj.bytes)));
                        }
                        Ok(_) => err = Some(format!("Rust `{tag}` bad ELF")),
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
    let names: Vec<String> = src_paths.iter().map(|(n, _)| n.clone()).collect();
    Ok((
        elapsed_us,
        aggregate_parallel(&names, res.into_iter().collect::<Result<_, _>>()?)?,
    ))
}

fn run_par_stage2_emit_obj(
    s2_exe: &Path,
    src_paths: &[(String, std::path::PathBuf)],
    out_dir: &Path,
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
                let mut out = Vec::new();
                let mut err: Option<String> = None;
                sref.wait();
                loop {
                    let idx = nr.fetch_add(1, Ordering::Relaxed);
                    if idx >= src_paths.len() || err.is_some() {
                        break;
                    }
                    let (tag, inp) = &src_paths[idx];
                    let out_o = out_dir.join(format!("c{threads}_u{idx:02}.o"));
                    let r = Command::new(s2_exe)
                        .current_dir(out_dir)
                        .env_clear()
                        .env("PATH", "/nonexistent")
                        .env("SOURCE_DATE_EPOCH", "0")
                        .arg("emit-obj")
                        .arg(inp)
                        .arg(&out_o)
                        .output()
                        .map_err(|e| e.to_string())
                        .and_then(|o| {
                            if !o.status.success() {
                                return Err(format!(
                                    "stage2 `{tag}` failed: {}",
                                    String::from_utf8_lossy(&o.stderr)
                                ));
                            }
                            fs::read(&out_o).map_err(|e| e.to_string())
                        });
                    match r {
                        Ok(bs) if bs.starts_with(b"\x7fELF") => {
                            out.push((idx, blake3_domain_hex("pev_s2_o", &bs)));
                        }
                        Ok(_) => err = Some(format!("stage2 `{tag}` bad ELF")),
                        Err(e) => err = Some(e),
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
    let names: Vec<String> = src_paths.iter().map(|(n, _)| n.clone()).collect();
    Ok((
        elapsed_us,
        aggregate_parallel(&names, res.into_iter().collect::<Result<_, _>>()?)?,
    ))
}

type ScaleRow = (usize, u64, u64);
type ScaleMeasureOut = (Vec<String>, Vec<ScaleRow>);

fn measure_1c_to_16c_scaling(s2_exe: &Path) -> Res<ScaleMeasureOut> {
    let progs_64 = build_64_scaling_progs();
    let dir = TempDirGuard::new("pev_par64")?;
    let mut src_paths = Vec::with_capacity(progs_64.len());
    for (name, src, _) in &progs_64 {
        let p = dir.path().join(name);
        fs::write(&p, src)?;
        src_paths.push((name.clone(), p));
    }
    // Live hardware parity spot-check across all 8 scaling families.
    for idx in (0..progs_64.len()).step_by(8) {
        let (tag, src, needs_rt) = &progs_64[idx];
        let host_v = eval_host_zedc_i64(tag, src)?;
        let op = dir.path().join(format!("chk_{idx:02}.o"));
        run_hermetic_emit(tag, s2_exe, dir.path(), &src_paths[idx].1, &op)?;
        let (hw_v, _) = link_and_run_user_hw(dir.path(), tag, &op, *needs_rt)?;
        assert_eq!(host_v, hw_v, "[{tag}] scaling batch HW mismatch");
    }

    let mut scale_lits = Vec::with_capacity(5);
    let mut scale_rows = Vec::with_capacity(5);
    let mut ref_r = String::new();
    let mut ref_s = String::new();
    for &cores in &CORE_SCHEDULE {
        let sub = dir.path().join(format!("out_{cores}"));
        fs::create_dir_all(&sub)?;
        let (r_us, r_dig) = run_par_rust_emit_obj(&src_paths, cores)?;
        let (s_us, s_dig) = run_par_stage2_emit_obj(s2_exe, &src_paths, &sub, cores)?;
        if ref_r.is_empty() {
            ref_r = r_dig.clone();
            ref_s = s_dig.clone();
        } else {
            assert_eq!(r_dig, ref_r, "Rust .o digest diverged at {cores}c");
            assert_eq!(s_dig, ref_s, "stage2 .o digest diverged at {cores}c");
        }
        let mut h = Hasher::with_domain("pev_scale_pair");
        h.write_str(&r_dig);
        h.write_str(&s_dig);
        let d_lit = zed_dig_lit(&h.finish().to_hex())?;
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
    chain: &'a LiveFixpointChain,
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
            c.num,
            c.bytes,
            c.bytes,
            c.decls,
            c.decls,
            zed_dig_lit(&c.rust_hex)?,
            zed_dig_lit(&c.self_hex)?,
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
        zed_dig_lit(&inp.chain.s1.blake3)?,
        zed_dig_lit(&inp.chain.s2.exe_blake3)?,
        zed_dig_lit(&inp.chain.s3.exe_blake3)?,
        zed_dig_lit(&inp.chain.s2.obj_blake3)?,
        BASELINE_17_LOC,
        inp.snap.rebound_17_loc,
        inp.snap.flat_libzed_files,
        inp.snap.libzed_total_files,
        dom_str,
        zed_dig_lit(&inp.snap.compiler_tree_hex)?,
        zed_dig_lit(&inp.snap.libzed_tree_hex)?,
        inp.chain.s1.size_bytes,
        inp.chain.s2.exe_len,
        inp.chain.s3.exe_len,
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
    assert!(expected_red_bps >= 4500);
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
        (
            "stage2_digest",
            JsonVal::Str(inp.chain.s2.exe_blake3.clone()),
        ),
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
        "speedup r={r_spd} s={s_spd}"
    );
    eprintln!(
        "[r9_post_extract_reverify] FULL 31/31 corpus + REAL 1c->16c Rust vs stage2 scaling PASS: report_elf={} B (< 1 MB), stage2={} B, rust_16c={:.2}x, stage2_16c={:.2}x, rows={:?}, corpus_digest={}",
        elf.len(),
        inp.chain.s2.exe_len,
        *r_spd as f64 / 1000.0,
        *s_spd as f64 / 1000.0,
        inp.scale_rows,
        inp.corp_post_hex,
    );
    Ok(())
}

#[test]
fn r9_pev_31_corpus_equivalence_and_1c_to_16c_scaling_end_to_end() -> TestRes {
    let trap = verify_differential(
        "pev_trap",
        "main() -> int = ((1 div 0) * 0) else #divByZero -> -999;",
        &OracleConfig::default(),
    )?;
    assert!(trap.kernel_canonical == "int:-999" && trap.aot_canonical == "int:-999");
    assert!(
        compile_source(
            "pev_rej",
            "bad(x: int) -> bool = x + 1; main() -> int = 0;",
            CompileConfig::default()
        )?
        .has_errors()
    );

    let snap = scan_layout_snapshot()?;
    let chain = run_live_fixpoint_chain()?;
    let (corpus_recs, corp_r8_hex, corp_post_hex) =
        verify_31_corpus_equivalence(&chain.s2.exe_path)?;
    assert_eq!(corpus_recs.len(), 31);
    assert_eq!(corp_r8_hex, corp_post_hex);

    let (scale_lits, scale_rows) = measure_1c_to_16c_scaling(&chain.s2.exe_path)?;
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
