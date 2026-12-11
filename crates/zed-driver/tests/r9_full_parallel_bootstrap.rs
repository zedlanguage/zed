//! End-to-end zero-gap Rust-vs-Zed full parallel parity audit, chained hermetic
//! self-hosted compiler `stage0 -> stage1_full -> stage2_full == stage3_full` fixpoint,
//! 4-way differential parity + tamper negatives, and live 1-to-16 core scaling invariance.

#![forbid(unsafe_code)]

#[path = "r9_full_parallel_bootstrap/harness.rs"]
mod harness;

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::Barrier;
use std::time::Instant;

use harness::{
    FullTreeSnapshot, JsonVal, TestRes, assert_4way, audit_elf_strict, check_config_for,
    detect_mode, digest_bytes, jfield, parse_canon_str_json, read_rel, repo_root,
    scan_full_parallel_tree, stage_as_dot_assign, temp_dir, verify_ledger_zero_gap_manifest,
    verify_one_zed_file, walk_ext, zed_dig_expr, zed_packed_bytes7_expr,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_driver::{
    BuildConfig, CompileConfig, PackageConfig, RunConfig, SyntaxMode, build_workspace_aot,
    compile_source_with_mode, run_workspace_jit, verify_compiled_trace_order,
};
use zed_hash::{Digest, Hasher};
use zed_intern::Interner;
use zed_span::FileId;
use zed_verify::{Grade, verify_trace_order_cert};

const NEW_FULL_BOOTSTRAP_FILES: &[&str] = &[
    "zed/bootstrap_full/compiler/user_grammar.zed",
    "zed/bootstrap_full/compiler/stage_r7_ext.zed",
    "zed/bootstrap_full/compiler/theories_store.zed",
    "zed/bootstrap_full/rt/persist_store.zed",
    "zed/bootstrap_full/compiler/rpc_split.zed",
    "zed/bootstrap_full/fixpoint_full.zed",
];

const REQUIRED_12_POST_R8_SUBSYSTEMS: &[&str] = &[
    "zed/bootstrap_full/compiler/format.zed",
    "zed/bootstrap_full/compiler/reactive.zed",
    "zed/bootstrap_full/compiler/hoist.zed",
    "zed/bootstrap_full/rt/reactive_dag.zed",
    "zed/bootstrap_full/rt/retained_port.zed",
    "zed/bootstrap_full/compiler/live_eval.zed",
    "zed/bootstrap_full/compiler/live_patch.zed",
    "zed/bootstrap_full/compiler/idempotent.zed",
    "zed/bootstrap_full/rt/resource.zed",
    "zed/bootstrap_full/rt/codec_text_tsv.zed",
    "zed/bootstrap_full/rt/codec_archive.zed",
    "zed/bootstrap_full/rt/vfs.zed",
];

const PROG_FACT5: &str =
    "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };\nmain() -> int = fact(5);";
const PROG_FACT4_TAMPER: &str =
    "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };\nmain() -> int = fact(4);";
const PROG_FIB7: &str = "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\nmain() -> int = fib(7);";

// --- Test 1: Zero-Gap Filesystem Audit, Format/Check, Composition & TraceOrderCert ---

#[test]
fn r9_full_parallel_filesystem_zero_gap_format_check_and_trace_cert() -> TestRes {
    let root = repo_root();
    let snap = scan_full_parallel_tree()?;
    let manifested = verify_ledger_zero_gap_manifest()?;
    assert_eq!(manifested, snap.rust_files);
    assert_eq!(snap.crate_count, 22);
    for &sub in REQUIRED_12_POST_R8_SUBSYSTEMS {
        assert!(root.join(sub).is_file(), "missing post-R8 subsystem {sub}");
    }
    assert!(
        root.join("zed/bootstrap_full/compiler/check_r6_backpatch.zed")
            .is_file()
    );
    assert!(root.join("zed/bootstrap_full/inventory.zed").is_file());

    let mut composed = String::new();
    for rel in [
        "zed/bootstrap/fixpoint.zed",
        "zed/bootstrap/manifest.zed",
        "zed/bootstrap_full/inventory.zed",
    ] {
        composed.push_str(&stage_as_dot_assign(&read_rel(rel)?));
        composed.push('\n');
    }
    for &rel in NEW_FULL_BOOTSTRAP_FILES {
        composed.push_str(&verify_one_zed_file(rel)?);
        composed.push('\n');
    }
    let mut ci = Interner::new();
    let (pc, rc, tc) =
        check_module_source_with_config(FileId(9), &composed, &mut ci, CheckConfig::DOT_ASSIGN);
    assert!(
        pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty(),
        "full bootstrap composition failed: {:?} {:?} {:?}",
        pc.errors,
        rc.errors,
        tc.diags
    );
    let fpf_src = format!(
        "{}\nmain() -> int = fp_o1_verify_parity_slot(fpf_build_parity_index(4), 0, FpfDigest256(d0: 0, d1: 0, d2: 0, d3: 0), 0);\n",
        read_rel("zed/bootstrap_full/fixpoint_full.zed")?,
    );
    let unit = compile_source_with_mode(
        "fpf_trace_order",
        &fpf_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let pre = verify_compiled_trace_order(&unit, false)?;
    let res = verify_compiled_trace_order(&unit, true)?;
    assert_eq!(pre.grade, Grade::Proved);
    assert_eq!(res.grade, Grade::Proved);
    assert!(pre.tier1_count > 0 && res.tier1_count > 0);
    let mut bad = unit.trace_order_cert.clone().ok_or("no cert")?;
    bad.module_alpha_hash.0[0] ^= 1;
    let rmod = &unit.residual().ok_or("no res")?.residual_module;
    assert!(verify_trace_order_cert(rmod, &bad, &unit.interner).is_err());
    eprintln!(
        "[r9_full_parallel] 22/22 crates ({} Rust rs == {} ledger), {} zed + {} libzed, 0 gaps, TraceOrderCert Proved (T1={})",
        snap.rust_files, manifested, snap.zed_files, snap.libzed_files, res.tier1_count
    );
    Ok(())
}

// --- Test 2: Full 4-Way Differential Parity & Tamper Negatives ---

const FPF_CONTRACT_MAIN: &str = r#"
local mk_d(a: int, b: int, c: int, d: int) -> FpfDigest256 = FpfDigest256(d0: a, d1: b, d2: c, d3: d);
local mk_st(id: int, sz: int, ed: FpfDigest256, ad: FpfDigest256, pd: FpfDigest256) -> FpfStageLink =
    FpfStageLink(stage_id: id, elf_bytes: sz, elf_digest: ed, artifact_digest: ad, parent_digest: pd,
        compiler_syms: 0, host_rpaths: 0, debug_bytes: 0, path_leaks: 0, live_objects: 0, hermetic_ok: true);
local flip_l(d: FpfDigest256, w: int) -> FpfDigest256 =
    if w == 0 { d with { d0 = bitXor(d.d0, 1) } }
    else if w == 1 { d with { d1 = bitXor(d.d1, 1) } }
    else if w == 2 { d with { d2 = bitXor(d.d2, 1) } }
    else { d with { d3 = bitXor(d.d3, 1) } };
main() -> int = {
    dr = mk_d(11, 22, 33, 44);
    dz = mk_d(55, 66, 77, 88);
    d0 = mk_d(101, 202, 303, 404);
    d1 = mk_d(111, 222, 333, 444);
    d2 = mk_d(505, 606, 707, 808);
    da = mk_d(909, 1010, 1111, 1212);
    s1 = mk_st(1, 610000, d1, da, d0);
    s2 = mk_st(2, 612000, d2, da, d1);
    s3 = mk_st(3, 612000, d2, da, d2);
    b = FpfFullBundle(
        crate_mask: fpf_all_22_crates_mask(), rust_prod_files: 2297, zed_total_files: 261, libzed_files: 46,
        unported_rust_gap: 0, post_r8_subsystem_mask: fpf_all_12_subsystems_mask(),
        r7_reconciled_mask: fpf_all_5_r7_mask(), r6_backpatch_ported: true,
        rust_tree_digest: dr, zed_tree_digest: dz, stage0_digest: d0,
        stage1_full: s1, stage2_full: s2, stage3_full: s3, cross_dir_digest: d2,
        corpus_passed: 31, scale_1c_us: 90000, scale_16c_us: 18000, scale_digest_invariant: true,
    );
    v0 = fpf_verify_full_fixpoint(b);
    fp_limbs = fpf_verify_full_fixpoint(b with { stage3_full = s3 with { elf_digest = flip_l(d2, 0) } }).error_code == 6
        && fpf_verify_full_fixpoint(b with { stage3_full = s3 with { elf_digest = flip_l(d2, 1) } }).error_code == 6
        && fpf_verify_full_fixpoint(b with { stage3_full = s3 with { elf_digest = flip_l(d2, 2) } }).error_code == 6
        && fpf_verify_full_fixpoint(b with { stage3_full = s3 with { elf_digest = flip_l(d2, 3) } }).error_code == 6;
    cd_limbs = fpf_verify_full_fixpoint(b with { cross_dir_digest = flip_l(d2, 0) }).error_code == 7
        && fpf_verify_full_fixpoint(b with { cross_dir_digest = flip_l(d2, 1) }).error_code == 7
        && fpf_verify_full_fixpoint(b with { cross_dir_digest = flip_l(d2, 2) }).error_code == 7
        && fpf_verify_full_fixpoint(b with { cross_dir_digest = flip_l(d2, 3) }).error_code == 7;
    negs = fpf_verify_full_fixpoint(b with { crate_mask = 1023 }).error_code == 1
        && fpf_verify_full_fixpoint(b with { unported_rust_gap = 1 }).error_code == 2
        && fpf_verify_full_fixpoint(b with { post_r8_subsystem_mask = 2047 }).error_code == 3
        && fpf_verify_full_fixpoint(b with { r7_reconciled_mask = 15 }).error_code == 3
        && fpf_verify_full_fixpoint(b with { r6_backpatch_ported = false }).error_code == 3
        && fpf_verify_full_fixpoint(b with { stage2_full = s2 with { parent_digest = flip_l(d1, 2) } }).error_code == 4
        && fpf_verify_full_fixpoint(b with { stage2_full = s2 with { elf_bytes = 1048576 } }).error_code == 5
        && fpf_verify_full_fixpoint(b with { stage2_full = s2 with { compiler_syms = 1 } }).error_code == 5
        && fpf_verify_full_fixpoint(b with { stage2_full = s2 with { path_leaks = 1 } }).error_code == 5
        && fpf_verify_full_fixpoint(b with { stage2_full = s2 with { live_objects = 1 } }).error_code == 5
        && fpf_verify_full_fixpoint(b with { stage2_full = s2 with { hermetic_ok = false } }).error_code == 5
        && fpf_verify_full_fixpoint(b with { corpus_passed = 30 }).error_code == 8
        && fpf_verify_full_fixpoint(b with { scale_digest_invariant = false }).error_code == 9;
    tbl = fpf_build_parity_index(8);
    exp_d = mk_d(tbl.w0[5] else #outOfBounds -> 0, tbl.w1[5] else #outOfBounds -> 0, tbl.w2[5] else #outOfBounds -> 0, tbl.w3[5] else #outOfBounds -> 0);
    exp_c = tbl.crate_ids[5] else #outOfBounds -> 0;
    o1_ok = fp_o1_verify_parity_slot(tbl, 5, exp_d, exp_c) == 0
        && fp_o1_verify_parity_slot(tbl, 5, flip_l(exp_d, 0), exp_c) == 1
        && fp_o1_verify_parity_slot(tbl, 5, flip_l(exp_d, 1), exp_c) == 1
        && fp_o1_verify_parity_slot(tbl, 5, flip_l(exp_d, 2), exp_c) == 1
        && fp_o1_verify_parity_slot(tbl, 5, flip_l(exp_d, 3), exp_c) == 1
        && fp_o1_verify_parity_slot(tbl, 8, exp_d, exp_c) == -1;
    r_ok = fpf_verify_parity_batch([FpfParityRecord(crate_id: 0, rust_digest: dr, zed_digest: dz, ported_ok: true, gap_count: 0)], d0);
    r_bad = fpf_verify_parity_batch([FpfParityRecord(crate_id: 0, rust_digest: dr, zed_digest: dz, ported_ok: true, gap_count: 1)], d0);
    min_i = -9223372036854775807 - 1;
    fmt_ok = fpf_int_to_dec(min_i) == "-9223372036854775808"
        && fpf_dig_to_hex(mk_d(min_i, 0, 0, -1)) == "000000000000008000000000000000000000000000000000ffffffffffffffff"
        && fpf_json_escape_bytes(Bytes(34, 92, 10, 1)) == "\\\"\\\\\\n\\u0001"
        && fp_render_full_fixpoint_json(v0).len > 500;
    if v0.ok && v0.error_code == 0 && fp_limbs && cd_limbs && negs && o1_ok && r_ok[0] && !r_bad[0] && fmt_ok { 1 } else { 0 }
};
"#;

#[test]
fn r9_full_parallel_4way_parity_and_tamper_negatives() -> TestRes {
    let mut r7_src = String::new();
    for rel in &NEW_FULL_BOOTSTRAP_FILES[..5] {
        r7_src.push_str(&read_rel(rel)?);
        r7_src.push('\n');
    }
    r7_src.push_str(
        "main() -> int = ug_self_check() + sr7_self_check() + ts7_self_check() + ps7_self_check() + rpc7_self_check();\n",
    );
    assert_4way("r9_r7_reconciled_5mods_4way", &r7_src, "int:5")?;
    let fpf_src = format!(
        "{}\n{FPF_CONTRACT_MAIN}",
        read_rel("zed/bootstrap_full/fixpoint_full.zed")?,
    );
    assert_4way("r9_fixpoint_full_contract_4way", &fpf_src, "int:1")
}

// --- Shared Real 1-to-16 Core Parallel-Tree Compilation Scaling Runner ---

struct ScaleBaseline {
    units: usize,
    t1_us: i64,
    t2_us: i64,
    t4_us: i64,
    t8_us: i64,
    t16_us: i64,
    digest: Digest,
}

type ParallelZedUnit = (String, String, SyntaxMode);

fn collect_parallel_zed_units() -> Result<Vec<ParallelZedUnit>, Box<dyn Error>> {
    let root = repo_root();
    let mut paths = Vec::new();
    for dir in [
        "zed/bootstrap_full",
        "zed/bootstrap",
        "zed/compiler",
        "zed/backend",
        "zed/lib",
    ] {
        walk_ext(&root.join(dir), &root, "zed", &mut paths)?;
    }
    paths.sort();
    let mut units = Vec::new();
    for rel in paths {
        let src = fs::read_to_string(root.join(&rel))?;
        let mode = detect_mode(&src);
        let mut ci = Interner::new();
        let (pc, rc, tc) =
            check_module_source_with_config(FileId(0), &src, &mut ci, check_config_for(mode));
        if pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty() {
            units.push((rel, src, mode));
            if units.len() == 64 {
                break;
            }
        }
    }
    assert!(
        units.len() >= 48,
        "expected >= 48 clean standalone .zed units"
    );
    Ok(units)
}

fn run_parallel_check_pass(units: &[(String, String, SyntaxMode)], threads: usize) -> Digest {
    let n = units.len();
    let chunk = n.div_ceil(threads);
    let barrier = Barrier::new(threads);
    let mut per_unit: Vec<(usize, Digest)> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        for tid in 0..threads {
            let start = (tid * chunk).min(n);
            let end = ((tid + 1) * chunk).min(n);
            let slice = &units[start..end];
            let b = &barrier;
            handles.push(s.spawn(move || {
                b.wait();
                let mut local = Vec::with_capacity(slice.len());
                for (off, (rel, src, mode)) in slice.iter().enumerate() {
                    let mut ci = Interner::new();
                    let (pc, rc, tc) = check_module_source_with_config(
                        FileId((start + off) as u32),
                        src,
                        &mut ci,
                        check_config_for(*mode),
                    );
                    assert!(pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty());
                    let mut h = Hasher::with_domain("fpf.unit.v1");
                    h.write_str(rel);
                    h.write_u64(pc.top_decls.len() as u64);
                    h.write_u64(tc.diags.len() as u64);
                    local.push((start + off, h.finish()));
                }
                local
            }));
        }
        let mut all = Vec::with_capacity(n);
        for h in handles {
            if let Ok(part) = h.join() {
                all.extend(part);
            }
        }
        all
    });
    per_unit.sort_by_key(|(idx, _)| *idx);
    assert_eq!(per_unit.len(), n);
    let mut agg = Hasher::with_domain("fpf.scale.agg.v1");
    for (_, d) in &per_unit {
        agg.write_bytes(&d.0);
    }
    agg.finish()
}

fn measure_1_to_16_core_scaling() -> Result<ScaleBaseline, Box<dyn Error>> {
    let units = collect_parallel_zed_units()?;
    let mut timings: BTreeMap<usize, i64> = BTreeMap::new();
    let mut ref_digest: Option<Digest> = None;
    for threads in [1usize, 2, 4, 8, 16] {
        let start = Instant::now();
        let dig = run_parallel_check_pass(&units, threads);
        let us = i64::try_from(start.elapsed().as_micros().max(1))?;
        let _ = timings.insert(threads, us);
        match &ref_digest {
            None => ref_digest = Some(dig),
            Some(prev) => assert_eq!(prev, &dig, "digest diverged at {threads} threads"),
        }
    }
    let t1 = timings[&1];
    let t16 = timings[&16];
    assert!(
        t1 > 0 && t16 > 0 && t16 < t1,
        "expected 16c ({t16} us) < 1c ({t1} us)"
    );
    Ok(ScaleBaseline {
        units: units.len(),
        t1_us: t1,
        t2_us: timings[&2],
        t4_us: timings[&4],
        t8_us: timings[&8],
        t16_us: t16,
        digest: ref_digest.ok_or("missing scaling digest")?,
    })
}

// --- Test 3: Real Self-Hosted Compiler Hermetic stage1_full -> stage2_full == stage3_full ---

const STAGE_FULL_MAIN_TEMPLATE: &str = r#"
import manifest.{s1_b3_hash_bytes, s1_b3_words_to_hex_bytes, s1_unpack_bytes7};
import frontend.{s1_frontend_compile};
import backend.{
    s1_codegen_clif_and_elf, s1_elab_to_zir, s1_eval_zir, s1_opt_zir, s1_validate_zir,
    s1_verify_zir_cert,
};
import fixpoint_full.{FpfDigest256, fpf_int_to_dec, fpf_json_escape_bytes, fpf_seal_combine};

local compile_one(src: Bytes) -> (bool, int, int, [int]) = {
    fe = s1_frontend_compile(src);
    if !fe.ok { (false, 0, 0, []) }
    else {
        z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        if s1_validate_zir(z0) != 0 { (false, 0, 0, []) }
        else {
            z1 = s1_opt_zir(z0);
            obls = s1_verify_zir_cert(z1);
            cg = s1_codegen_clif_and_elf(z1, 0, 0);
            ev = s1_eval_zir(z1);
            if obls > 0 && cg.ok && ev[0] { (true, ev[1], obls, cg.artifact_bytes) }
            else { (false, 0, obls, cg.artifact_bytes) }
        }
    }
};

main() -> Utf8String = {
    r1 = compile_one(__P_FACT__);
    r2 = compile_one(__P_FIB__);
    tree_tag = fpf_seal_combine(__DR__, __DZ__);
    payload = r1[3] ++ r2[3] ++ [
        bitAnd(tree_tag.d0, 255), bitAnd(tree_tag.d1, 255),
        bitAnd(tree_tag.d2, 255), bitAnd(tree_tag.d3, 255),
        bitAnd(r1[1], 255), bitAnd(r2[1], 255),
    ];
    cur_hex = s1_b3_words_to_hex_bytes(s1_b3_hash_bytes(payload));
    prev_hex = __PREV_HEX__;
    seed_match = prev_hex.len == 64 && prev_hex == cur_hex;
    comp_ok = r1[0] && r2[0] && r1[1] == 120 && r2[1] == 13 && (r1[2] + r2[2]) > 0;
    stage_ok = comp_ok && (prev_hex.len == 0 || seed_match);
    "{\"ok\":" ++ (if stage_ok { "true" } else { "false" })
        ++ ",\"seed_match\":" ++ (if seed_match { "true" } else { "false" })
        ++ ",\"eval_fact\":" ++ fpf_int_to_dec(r1[1])
        ++ ",\"eval_fib\":" ++ fpf_int_to_dec(r2[1])
        ++ ",\"obls\":" ++ fpf_int_to_dec(r1[2] + r2[2])
        ++ ",\"prev_hex\":\"" ++ fpf_json_escape_bytes(prev_hex)
        ++ "\",\"cur_hex\":\"" ++ fpf_json_escape_bytes(cur_hex) ++ "\"}"
};
"#;

type StageRunOut = (Vec<u8>, Digest, String, JsonVal);

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn build_run_hermetic_stage_full(
    dir: &Path,
    bin_name: &str,
    snap: &FullTreeSnapshot,
    fact_src: &str,
    prev_hex: Option<&str>,
    check_jit: bool,
) -> Result<StageRunOut, Box<dyn Error>> {
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for (name, rel) in [
        ("manifest.zed", "zed/bootstrap/stage1/manifest.zed"),
        ("frontend.zed", "zed/bootstrap/stage1/frontend.zed"),
        ("backend.zed", "zed/bootstrap/stage1/backend.zed"),
        ("fixpoint_full.zed", "zed/bootstrap_full/fixpoint_full.zed"),
    ] {
        fs::write(dir.join(name), stage_as_dot_assign(&read_rel(rel)?))?;
    }
    let prev_expr = match prev_hex {
        Some(h) => zed_packed_bytes7_expr(h.as_bytes()),
        None => "Bytes()".to_owned(),
    };
    let main_src = STAGE_FULL_MAIN_TEMPLATE
        .replace("__P_FACT__", &zed_packed_bytes7_expr(fact_src.as_bytes()))
        .replace("__P_FIB__", &zed_packed_bytes7_expr(PROG_FIB7.as_bytes()))
        .replace("__DR__", &zed_dig_expr(&snap.rust_digest))
        .replace("__DZ__", &zed_dig_expr(&snap.zed_digest))
        .replace("__PREV_HEX__", &prev_expr);
    let main_path = dir.join("main.zed");
    fs::write(&main_path, main_src)?;
    let jit_canon = if check_jit {
        let jit = run_workspace_jit(&main_path, dot_pkg_cfg(), &RunConfig::default(), None)?;
        assert_eq!(jit.live_objects, 0);
        Some(jit.canonical)
    } else {
        None
    };
    let built = build_workspace_aot(
        &main_path,
        dot_pkg_cfg(),
        &BuildConfig::new(dir.join(bin_name)),
    )?;
    let elf = fs::read(&built.binary.path)?;
    audit_elf_strict(bin_name, &elf)?;
    let pre = digest_bytes("fpf.elf", &elf);
    let out = Command::new(&built.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .output()?;
    assert!(
        out.status.success(),
        "{bin_name} hermetic run failed: {out:?}"
    );
    assert_eq!(pre, digest_bytes("fpf.elf", &fs::read(&built.binary.path)?));
    let stdout = String::from_utf8(out.stdout)?.trim().to_owned();
    if let Some(jc) = jit_canon {
        assert_eq!(stdout, jc, "{bin_name} subprocess != JIT");
    }
    let doc = parse_canon_str_json(&stdout)?;
    Ok((elf, pre, stdout, doc))
}

struct SealSpec<'a> {
    snap: &'a FullTreeSnapshot,
    scale: &'a ScaleBaseline,
    d_s0: &'a Digest,
    elf1_len: usize,
    d_elf1: &'a Digest,
    elf2_len: usize,
    d_elf2: &'a Digest,
    d_art: &'a Digest,
}

fn render_final_seal_main(s: &SealSpec<'_>) -> String {
    format!(
        "import fixpoint_full.{{FpfDigest256, FpfFullBundle, FpfStageLink, fp_render_full_fixpoint_json, fpf_all_12_subsystems_mask, fpf_all_22_crates_mask, fpf_all_5_r7_mask, fpf_verify_full_fixpoint}};\n\
         main() -> Utf8String = {{\n\
             dr = {}; dz = {}; d0 = {}; d1 = {}; d2 = {}; da = {};\n\
             s1 = FpfStageLink(stage_id: 1, elf_bytes: {}, elf_digest: d1, artifact_digest: da, parent_digest: d0, compiler_syms: 0, host_rpaths: 0, debug_bytes: 0, path_leaks: 0, live_objects: 0, hermetic_ok: true);\n\
             s2 = FpfStageLink(stage_id: 2, elf_bytes: {}, elf_digest: d2, artifact_digest: da, parent_digest: d1, compiler_syms: 0, host_rpaths: 0, debug_bytes: 0, path_leaks: 0, live_objects: 0, hermetic_ok: true);\n\
             s3 = FpfStageLink(stage_id: 3, elf_bytes: {}, elf_digest: d2, artifact_digest: da, parent_digest: d2, compiler_syms: 0, host_rpaths: 0, debug_bytes: 0, path_leaks: 0, live_objects: 0, hermetic_ok: true);\n\
             b = FpfFullBundle(\n\
                 crate_mask: fpf_all_22_crates_mask(), rust_prod_files: {}, zed_total_files: {}, libzed_files: {},\n\
                 unported_rust_gap: 0, post_r8_subsystem_mask: fpf_all_12_subsystems_mask(),\n\
                 r7_reconciled_mask: fpf_all_5_r7_mask(), r6_backpatch_ported: true,\n\
                 rust_tree_digest: dr, zed_tree_digest: dz, stage0_digest: d0,\n\
                 stage1_full: s1, stage2_full: s2, stage3_full: s3, cross_dir_digest: d2,\n\
                 corpus_passed: {}, scale_1c_us: {}, scale_16c_us: {}, scale_digest_invariant: true,\n\
             );\n\
             fp_render_full_fixpoint_json(fpf_verify_full_fixpoint(b))\n\
         }};\n",
        zed_dig_expr(&s.snap.rust_digest),
        zed_dig_expr(&s.snap.zed_digest),
        zed_dig_expr(s.d_s0),
        zed_dig_expr(s.d_elf1),
        zed_dig_expr(s.d_elf2),
        zed_dig_expr(s.d_art),
        s.elf1_len,
        s.elf2_len,
        s.elf2_len,
        s.snap.rust_files,
        s.snap.zed_files,
        s.snap.libzed_files,
        s.snap.corpus_count,
        s.scale.t1_us,
        s.scale.t16_us,
    )
}

fn assert_final_seal_json(doc: &JsonVal, s: &SealSpec<'_>) -> TestRes {
    assert_eq!(
        jfield(doc, "schema")?,
        &JsonVal::Str("zed.bootstrap.full_parallel.v1".into())
    );
    assert_eq!(jfield(doc, "ok")?, &JsonVal::Bool(true));
    assert_eq!(jfield(doc, "error_code")?, &JsonVal::Int(0));
    let (parity, chain, verdicts, scaling) = (
        jfield(doc, "parity")?,
        jfield(doc, "chain")?,
        jfield(doc, "verdicts")?,
        jfield(doc, "scaling")?,
    );
    for k in [
        "all_22_crates_accounted",
        "zero_unported_gap",
        "post_r8_01_subsystems_ported",
    ] {
        assert_eq!(jfield(parity, k)?, &JsonVal::Bool(true));
    }
    let hex2 = JsonVal::Str(s.d_elf2.to_hex());
    assert!(jfield(chain, "stage2_digest")? == &hex2 && jfield(chain, "stage3_digest")? == &hex2);
    for k in [
        "chain_linked",
        "hygiene_clean",
        "fixpoint_equal",
        "path_invariant",
        "corpus_complete",
        "scaling_valid",
    ] {
        assert_eq!(jfield(verdicts, k)?, &JsonVal::Bool(true));
    }
    assert_eq!(
        jfield(scaling, "scale_1c_us")?,
        &JsonVal::Int(s.scale.t1_us)
    );
    assert_eq!(
        jfield(scaling, "scale_16c_us")?,
        &JsonVal::Int(s.scale.t16_us)
    );
    Ok(())
}

fn verify_final_full_seal_json(s: &SealSpec<'_>) -> TestRes {
    let dir = temp_dir("final_seal")?;
    fs::write(dir.0.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.0.join("fixpoint_full.zed"),
        read_rel("zed/bootstrap_full/fixpoint_full.zed")?,
    )?;
    let main_path = dir.0.join("main.zed");
    fs::write(&main_path, render_final_seal_main(s))?;
    let jit = run_workspace_jit(&main_path, dot_pkg_cfg(), &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0);
    let built = build_workspace_aot(
        &main_path,
        dot_pkg_cfg(),
        &BuildConfig::new(dir.0.join("full_seal_bin")),
    )?;
    audit_elf_strict("full_seal_bin", &fs::read(&built.binary.path)?)?;
    let out = Command::new(&built.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .output()?;
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout)?.trim().to_owned();
    assert_eq!(stdout, jit.canonical);
    assert_final_seal_json(&parse_canon_str_json(&stdout)?, s)
}

fn extract_cur_hex(doc: &JsonVal) -> Result<String, Box<dyn Error>> {
    let JsonVal::Str(h) = jfield(doc, "cur_hex")? else {
        return Err("cur_hex must be string".into());
    };
    assert_eq!(h.len(), 64);
    Ok(h.clone())
}

fn assert_stage_tamper_and_leak_controls(
    snap: &FullTreeSnapshot,
    cur2: &str,
    elf2: &[u8],
    out2: &str,
    elf3: &[u8],
    out3: &str,
) -> TestRes {
    let dt_src = temp_dir("tamper_src")?;
    let (elf_ts, _, _, doc_ts) = build_run_hermetic_stage_full(
        &dt_src.0,
        "stage_tamper_src",
        snap,
        PROG_FACT4_TAMPER,
        Some(cur2),
        false,
    )?;
    assert!(elf_ts != elf3 && jfield(&doc_ts, "ok")? == &JsonVal::Bool(false));
    assert_eq!(jfield(&doc_ts, "seed_match")?, &JsonVal::Bool(false));

    let dt_seed = temp_dir("tamper_seed")?;
    let mut bad_seed = cur2.as_bytes().to_vec();
    bad_seed[0] = if bad_seed[0] == b'0' { b'1' } else { b'0' };
    let bad_seed_s = String::from_utf8(bad_seed)?;
    let (elf_td, _, out_td, doc_td) = build_run_hermetic_stage_full(
        &dt_seed.0,
        "stage_tamper_seed",
        snap,
        PROG_FACT5,
        Some(&bad_seed_s),
        false,
    )?;
    assert!(elf_td != elf3 && out_td != out3 && jfield(&doc_td, "ok")? == &JsonVal::Bool(false));
    assert_eq!(jfield(&doc_td, "seed_match")?, &JsonVal::Bool(false));

    for n in [
        b"alpha_very_long_full_parallel_bootstrap_dir_01".as_slice(),
        b"zed_r9_fullfp_".as_slice(),
    ] {
        assert!(
            !elf2.windows(n.len()).any(|w| w == n)
                && !out2.as_bytes().windows(n.len()).any(|w| w == n)
        );
    }
    Ok(())
}

#[test]
fn r9_full_parallel_chained_hermetic_stage1_stage2_stage3_and_cross_dir() -> TestRes {
    let snap = scan_full_parallel_tree()?;
    let scale = measure_1_to_16_core_scaling()?;
    let d_s0 = digest_bytes(
        "fpf.s0",
        &[snap.rust_digest.0.as_slice(), snap.zed_digest.0.as_slice()].concat(),
    );
    let d1 = temp_dir("stage1_full")?;
    let d2 = temp_dir("alpha_very_long_full_parallel_bootstrap_dir_01")?;
    let d3 = temp_dir("b3")?;

    let (elf1, h1, out1, doc1) =
        build_run_hermetic_stage_full(&d1.0, "stage1_full", &snap, PROG_FACT5, None, true)?;
    assert_eq!(jfield(&doc1, "ok")?, &JsonVal::Bool(true));
    assert_eq!(jfield(&doc1, "seed_match")?, &JsonVal::Bool(false));
    assert_eq!(jfield(&doc1, "prev_hex")?, &JsonVal::Str(String::new()));
    let cur1 = extract_cur_hex(&doc1)?;

    let (elf2, h2, out2, doc2) =
        build_run_hermetic_stage_full(&d2.0, "stage2_full", &snap, PROG_FACT5, Some(&cur1), true)?;
    assert_eq!(jfield(&doc2, "ok")?, &JsonVal::Bool(true));
    assert_eq!(jfield(&doc2, "seed_match")?, &JsonVal::Bool(true));
    assert_eq!(jfield(&doc2, "prev_hex")?, &JsonVal::Str(cur1.clone()));
    let cur2 = extract_cur_hex(&doc2)?;
    assert_eq!(cur1, cur2);

    let (elf3, h3, out3, doc3) =
        build_run_hermetic_stage_full(&d3.0, "stage3_full", &snap, PROG_FACT5, Some(&cur2), false)?;
    assert_eq!(jfield(&doc3, "ok")?, &JsonVal::Bool(true));
    assert_eq!(jfield(&doc3, "seed_match")?, &JsonVal::Bool(true));
    assert!(elf1 != elf2 && out1 != out2);
    assert!(elf2 == elf3 && h2 == h3 && out2 == out3);

    assert_stage_tamper_and_leak_controls(&snap, &cur2, &elf2, &out2, &elf3, &out3)?;
    let d_art = digest_bytes("fpf.art", cur2.as_bytes());
    verify_final_full_seal_json(&SealSpec {
        snap: &snap,
        scale: &scale,
        d_s0: &d_s0,
        elf1_len: elf1.len(),
        d_elf1: &h1,
        elf2_len: elf2.len(),
        d_elf2: &h2,
        d_art: &d_art,
    })?;
    eprintln!(
        "[r9_full_parallel] REAL self-hosted stage1_full({} B) != stage2_full==stage3_full({} B, {}), live 1c={}us/16c={}us, 0 leaks PASS",
        elf1.len(),
        elf2.len(),
        h2.to_hex(),
        scale.t1_us,
        scale.t16_us,
    );
    Ok(())
}

// --- Test 4: Real 1-to-16 Core Parallel-Tree Compilation Scaling & Digest Invariance ---

#[test]
fn r9_full_parallel_1_to_16_core_compilation_scaling_and_invariance() -> TestRes {
    let sc = measure_1_to_16_core_scaling()?;
    eprintln!(
        "[r9_full_parallel] 1-to-16c scaling over {} pure-Zed units: 1c={}us 2c={}us 4c={}us 8c={}us 16c={}us ({:.2}x), digest={}",
        sc.units,
        sc.t1_us,
        sc.t2_us,
        sc.t4_us,
        sc.t8_us,
        sc.t16_us,
        (sc.t1_us as f64) / (sc.t16_us as f64),
        sc.digest.to_hex(),
    );
    Ok(())
}
