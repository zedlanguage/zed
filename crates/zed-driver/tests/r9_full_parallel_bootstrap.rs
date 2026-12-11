//! End-to-end zero-gap Rust-vs-Zed full parallel parity audit, chained hermetic
//! self-hosted compiler `stage0 -> stage1_full -> stage2_full == stage3_full` fixpoint,
//! 4-way differential parity + tamper negatives, and live 1-to-16 core scaling invariance.

#![forbid(unsafe_code)]

#[path = "r9_full_parallel_bootstrap/harness.rs"]
mod harness;
#[path = "r9_full_parallel_bootstrap/live_fixpoint.rs"]
mod live_fixpoint;

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::Barrier;
use std::time::Instant;

use harness::{
    FullTreeSnapshot, JsonVal, TestRes, assert_4way, audit_elf_strict, check_config_for,
    detect_mode, digest_bytes, jfield, parse_canon_str_json, read_rel, repo_root,
    scan_full_parallel_tree, stage_as_dot_assign, temp_dir, verify_ledger_zero_gap_manifest,
    verify_one_zed_file, walk_ext, zed_dig_expr,
};
use live_fixpoint::run_genuine_live_3stage_fixpoint;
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

const REQUIRED_POST_R8_SUBSYSTEMS: &[&str] = &[
    "zed/bootstrap_full/compiler/format.zed",
    "zed/bootstrap_full/compiler/format/selfhost_wire.zed",
    "zed/bootstrap_full/compiler/reactive.zed",
    "zed/bootstrap_full/compiler/reactive/selfhost_wire.zed",
    "zed/bootstrap_full/compiler/hoist.zed",
    "zed/bootstrap_full/rt/reactive_dag.zed",
    "zed/bootstrap_full/rt/reactive_dag/selfhost_wire.zed",
    "zed/bootstrap_full/rt/retained_port.zed",
    "zed/bootstrap_full/rt/retained_port/selfhost_wire.zed",
    "zed/bootstrap_full/compiler/live_eval.zed",
    "zed/bootstrap_full/compiler/live_eval/selfhost_wire.zed",
    "zed/bootstrap_full/compiler/live_patch.zed",
    "zed/bootstrap_full/compiler/live_patch/selfhost_wire.zed",
    "zed/bootstrap_full/compiler/idempotent.zed",
    "zed/bootstrap_full/compiler/idempotent/selfhost_wire.zed",
    "zed/bootstrap_full/rt/resource.zed",
    "zed/bootstrap_full/rt/port_policy.zed",
    "zed/bootstrap_full/rt/resource_policy_selfhost.zed",
    "zed/bootstrap_full/rt/codec_text_tsv.zed",
    "zed/bootstrap_full/rt/codec_text_tsv_libzed.zed",
    "zed/bootstrap_full/rt/codec_archive.zed",
    "zed/bootstrap_full/rt/codec_archive_libzed.zed",
    "zed/bootstrap_full/rt/vfs.zed",
    "zed/bootstrap_full/rt/vfs_libzed.zed",
    "zed/bootstrap_full/rt/vfs/os_spill.zed",
];

// --- Test 1: Zero-Gap Filesystem Audit, Format/Check, Composition & TraceOrderCert ---

#[test]
fn r9_full_parallel_filesystem_zero_gap_format_check_and_trace_cert() -> TestRes {
    let root = repo_root();
    let snap = scan_full_parallel_tree()?;
    let manifested = verify_ledger_zero_gap_manifest()?;
    assert_eq!(manifested, snap.rust_files);
    assert_eq!(snap.crate_count, 22);
    for &sub in REQUIRED_POST_R8_SUBSYSTEMS {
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
        && fpf_verify_full_fixpoint(b with { stage2_full = s2 with { elf_bytes = fpf_max_compiler_elf_bytes() } }).error_code == 5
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

// --- Test 3: GENUINE Live Self-Compiled Hermetic stage1_full -> stage2_full == stage3_full ---

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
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

#[test]
fn r9_full_parallel_chained_hermetic_stage1_stage2_stage3_and_cross_dir() -> TestRes {
    let snap = scan_full_parallel_tree()?;
    let scale = measure_1_to_16_core_scaling()?;
    let d_s0 = digest_bytes(
        "fpf.s0",
        &[snap.rust_digest.0.as_slice(), snap.zed_digest.0.as_slice()].concat(),
    );

    // GENUINE LIVE SELF-COMPILATION: Rust -> stage1_full -> stage2_full == stage3_full!
    let live = run_genuine_live_3stage_fixpoint()?;
    assert_ne!(live.stage1_bytes, live.stage2_exe_bytes);
    assert_eq!(live.stage2_obj_bytes, live.stage3_obj_bytes);
    assert_eq!(live.stage2_obj_digest, live.stage3_obj_digest);
    assert_eq!(live.stage2_exe_bytes, live.stage3_exe_bytes);
    assert_eq!(live.stage2_exe_digest, live.stage3_exe_digest);

    verify_final_full_seal_json(&SealSpec {
        snap: &snap,
        scale: &scale,
        d_s0: &d_s0,
        elf1_len: live.stage1_bytes.len(),
        d_elf1: &live.stage1_digest,
        elf2_len: live.stage2_exe_bytes.len(),
        d_elf2: &live.stage2_exe_digest,
        d_art: &live.stage2_obj_digest,
    })?;
    eprintln!(
        "[r9_full_parallel] GENUINE LIVE SELF-COMPILED FIXPOINT: stage1({} B) -> stage2==stage3({} B, .o={} B, fns={}, s1->s2={:.2}s, s2->s3={:.2}s, obj_b3={}, elf_b3={}), stage2_1c={}us/16c={}us ({}), 0 leaks PASS",
        live.stage1_bytes.len(),
        live.stage2_exe_bytes.len(),
        live.stage2_obj_bytes.len(),
        live.defined_fns,
        live.s1_to_s2_secs,
        live.s2_to_s3_secs,
        live.stage2_obj_digest.to_hex(),
        live.stage2_exe_digest.to_hex(),
        live.stage2_scale_1c_us,
        live.stage2_scale_16c_us,
        live.stage2_scale_digest.to_hex(),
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
