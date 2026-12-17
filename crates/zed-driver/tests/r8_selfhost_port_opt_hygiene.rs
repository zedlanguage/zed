//! Per-file rules, CanonFmt stability, `Mirrors:` coverage of `crates/zed-opt/src/`, 100%
//! transitive runtime reachability, and grouped zero-diagnostic typechecks for the DotAssign port
//! in `zed/selfhost/opt/`.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};

use helpers::{TestRes, check_file_hygiene, opt_dir, opt_module, typecheck_modules, zed_files};
use zed_driver::SyntaxMode;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

/// Cohesive top-level subsystem prefixes partition all `zed/selfhost/opt/**/*.zed` files so every
/// group typechecks a tight transitive closure well under 30 s even in debug builds.
const SUBSYSTEM_GROUPS: [&[&str]; 15] = [
    &["ad_opt"],
    &[
        "bilinear_lower",
        "bv_peephole",
        "hoist",
        "inline_small",
        "int_interval_prop",
        "lib",
    ],
    &[
        "const_map_lower",
        "contify_scc",
        "converge",
        "cross_fn_fuse",
        "gamma_refine",
        "inline_leaf",
        "interproc_arr_domain",
        "interproc_sroa",
        "loop_nest_opt",
        "loop_record_sroa",
        "theta_licm",
        "theta_unpack_state",
    ],
    &["egraph"],
    &["fold_plan", "intrinsic_vec"],
    &["fuse"],
    &["laws"],
    &[
        "ml_view",
        "online_reduce_fuse",
        "quant_gemm_fuse",
        "vmap_batch_lift",
    ],
    &["newton_fix", "strategy"],
    &["par_fork_plan", "placement"],
    &["proof_catalog", "rpc_cut"],
    &["r3_cov_opt"],
    &["rec_dp", "rec_dp_affine", "rec_fuse", "reuse"],
    &["slp_vec", "stream_fuse", "vectorize"],
    &["symbolic"],
];

/// Non-hygiene runtime differential test suites whose embedded Zed glues root reachability.
const RUNTIME_TEST_SUITES: [&str; 25] = [
    "r8_selfhost_port_opt_core.rs",
    "r8_selfhost_port_opt_symbolic.rs",
    "r8_selfhost_port_opt_egraph.rs",
    "r8_selfhost_port_opt_passes.rs",
    "r8_selfhost_port_opt_laws_fuse.rs",
    "r8_selfhost_port_opt_converge.rs",
    "r8_selfhost_port_opt_stream_rec.rs",
    "r8_selfhost_port_opt_cov.rs",
    "r8_selfhost_port_opt_scaling.rs",
    "r8_delta_sync_res_ver_opt.rs",
    "r10_mop_verify_and_lemire_parity/selfhost_rules.rs",
    "r10_wave_o4a_slp_vec.rs",
    "r10_wave_o2_contify_scc.rs",
    "r10_wave_o8_refine_licm.rs",
    "r10_wave_o12_scalar_returns.rs",
    "r10_wave_o4b_inline_fastpaths.rs",
    "r10_wave_o23_loop_vec_par.rs",
    "r10_compiler_pushdown_ml_selfhost_zir.rs",
    "r10_compiler_pushdown_ml_selfhost_quant.rs",
    "r10_compiler_pushdown_ml_selfhost_reduce.rs",
    "r10_compiler_pushdown_ml_selfhost_vmap.rs",
    "r10_wave_o17_ml_f64_fastpaths.rs",
    "r10_wave_o24_cross_fn_fusion.rs",
    "r10_const_map_zero_alloc.rs",
    "r10_ump3a_interproc_sroa_selfhost.rs",
];

fn opt_src_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../zed-opt/src")
}

/// Returns every `.rs` file under `dir`, recursively, relative to `crates/zed-opt/src/`.
fn rust_files(dir: &Path, out: &mut BTreeSet<String>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_files(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            let rel = path.strip_prefix(opt_src_dir())?;
            out.insert(rel.to_string_lossy().replace('\\', "/"));
        }
    }
    Ok(())
}

/// Parses `src`, formats it canonically, and asserts no change, idempotence, and an unchanged AST.
fn check_canon_fmt(rel: &str, src: &str) -> TestRes {
    let mode = SyntaxMode::DotAssign;
    let mut int1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert!(
        canon.formatted == again.formatted,
        "{rel}: CanonFmt not idempotent"
    );
    let mut int2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut int2, mode);
    assert!(p2.errors.is_empty(), "{rel}: formatted: {:?}", p2.errors);
    let (d1, d2) = (&p1.top_decls, &p2.top_decls);
    check_modules_structurally_equal_with_mode(&p1.arena, &int1, d1, &p2.arena, &int2, d2, mode)
        .map_err(|m| format!("{rel}: AST drift after CanonFmt: {m:?}"))?;
    assert!(!canon.changed, "{rel}: CanonFmt drift");
    Ok(())
}

/// Extracts every `opt.<mod>` module path referenced by `import opt....` lines in `src`.
fn extract_opt_imports(src: &str, out: &mut BTreeSet<String>) {
    for line in src.lines() {
        let trimmed = line.trim().trim_start_matches('"');
        let Some(rest) = trimmed.strip_prefix("import ") else {
            continue;
        };
        let Some(after) = rest.strip_prefix("opt.") else {
            continue;
        };
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .unwrap_or(after.len());
        let raw = after[..end].trim_end_matches('.');
        if !raw.is_empty() {
            out.insert(format!("opt.{raw}"));
        }
    }
}

#[test]
fn every_opt_file_meets_hygiene_rules_and_has_no_canon_fmt_drift() -> TestRes {
    let base = opt_dir();
    let files = zed_files(&base)?;
    assert!(
        files.len() >= 300,
        "only {} .zed files under zed/selfhost/opt/",
        files.len()
    );
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        check_canon_fmt(&rel, &src)?;
    }
    Ok(())
}

#[test]
fn every_zed_opt_rust_file_is_mirrored_by_a_zed_module() -> TestRes {
    let mut rust = BTreeSet::new();
    rust_files(&opt_src_dir(), &mut rust)?;
    let mut mirrored = BTreeSet::new();
    for path in zed_files(&opt_dir())? {
        let src = fs::read_to_string(&path)?;
        let header = src.lines().take_while(|l| l.starts_with("//!"));
        for line in header {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-opt/src/") {
                    mirrored.insert(rel.trim_end_matches('.').to_owned());
                }
            }
        }
    }
    let missing: Vec<&String> = rust
        .iter()
        .filter(|r| {
            !mirrored.contains(*r)
                && !matches!(
                    r.as_str(),
                    "fold_plan_lower_cov_tests.rs"
                        | "laws/compact_plans_tests.rs"
                        | "laws/cryptosafe_tests.rs"
                        | "slp_vec_tests.rs"
                        | "contify_scc_tests.rs"
                        | "cross_fn_fuse/cov_p_tests.rs"
                        | "gamma_tuple_split_tests.rs"
                        | "lib_const_fold_tests.rs"
                        | "theta_acc_arr_tests.rs"
                        | "const_map_lower_tests.rs"
                        | "const_map_lower_tests_b.rs"
                )
        })
        .collect();
    assert!(
        missing.is_empty(),
        "Rust files with no `Mirrors:` module: {missing:?}"
    );
    let stale: Vec<&String> = mirrored.iter().filter(|r| !rust.contains(*r)).collect();
    assert!(
        stale.is_empty(),
        "`Mirrors:` lines naming missing Rust files: {stale:?}"
    );
    Ok(())
}

#[test]
fn every_opt_module_is_transitively_reachable_from_runtime_tests() -> TestRes {
    let base = opt_dir();
    let files = zed_files(&base)?;
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    for path in &files {
        let m = opt_module(path)?;
        let src = fs::read_to_string(path)?;
        let mut imps = BTreeSet::new();
        extract_opt_imports(&src, &mut imps);
        edges.insert(m.clone(), imps);
        all_mods.insert(m);
    }
    let tests_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    let mut roots = BTreeSet::new();
    for file in RUNTIME_TEST_SUITES {
        let src = fs::read_to_string(tests_dir.join(file))?;
        extract_opt_imports(&src, &mut roots);
    }
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for r in roots {
        if all_mods.contains(&r) && visited.insert(r.clone()) {
            queue.push_back(r);
        }
    }
    while let Some(cur) = queue.pop_front() {
        if let Some(nexts) = edges.get(&cur) {
            for nxt in nexts {
                if all_mods.contains(nxt) && visited.insert(nxt.clone()) {
                    queue.push_back(nxt.clone());
                }
            }
        }
    }
    let unreached: Vec<&String> = all_mods.iter().filter(|m| !visited.contains(*m)).collect();
    assert!(
        unreached.is_empty(),
        "unreached opt modules ({} of {}): {unreached:?}",
        unreached.len(),
        all_mods.len()
    );
    Ok(())
}

/// Typechecks all `.zed` files belonging to `SUBSYSTEM_GROUPS[group]` and ensures every file in
/// `zed/selfhost/opt/` is covered by exactly one group.
fn typecheck_group(group: usize) -> TestRes {
    let base = opt_dir();
    let files = zed_files(&base)?;
    let matches_group = |rel: &str, prefixes: &[&str]| -> bool {
        prefixes.iter().any(|p| {
            rel == format!("{p}.zed")
                || rel.starts_with(&format!("{p}/"))
                || rel.starts_with(&format!("{p}_"))
                || rel.starts_with(&format!("{p}2_"))
                || rel.starts_with(&format!("{p}3_"))
                || rel.starts_with(&format!("{p}4_"))
                || rel.starts_with(&format!("{p}5_"))
        })
    };
    if group == 0 {
        for path in &files {
            let rel = path
                .strip_prefix(&base)?
                .to_string_lossy()
                .replace('\\', "/");
            let hits = SUBSYSTEM_GROUPS
                .iter()
                .filter(|g| matches_group(&rel, g))
                .count();
            assert_eq!(
                hits, 1,
                "{rel}: must match exactly one subsystem typecheck group (matched {hits})"
            );
        }
    }
    let slice: Vec<PathBuf> = files
        .into_iter()
        .filter(|path| {
            path.strip_prefix(&base)
                .map(|r| {
                    matches_group(
                        &r.to_string_lossy().replace('\\', "/"),
                        SUBSYSTEM_GROUPS[group],
                    )
                })
                .unwrap_or(false)
        })
        .collect();
    assert!(!slice.is_empty(), "empty typecheck group {group}");
    typecheck_modules(&format!("tc{group}"), &slice)
}

/// Generates one `#[test]` per `name => group;` row.
macro_rules! typecheck_tests {
    ($($name:ident => $group:expr;)*) => { $(#[test] fn $name() -> TestRes { typecheck_group($group) })* };
}

typecheck_tests! {
    typecheck_opt_group_00_ad_opt => 0;
    typecheck_opt_group_01_bilinear_hoist_lib => 1;
    typecheck_opt_group_02_converge => 2;
    typecheck_opt_group_03_egraph => 3;
    typecheck_opt_group_04_fold_plan_intrinsic => 4;
    typecheck_opt_group_05_fuse => 5;
    typecheck_opt_group_06_laws => 6;
    typecheck_opt_group_07_ml_pushdown => 7;
    typecheck_opt_group_08_newton_strategy => 8;
    typecheck_opt_group_09_par_fork_placement => 9;
    typecheck_opt_group_10_proof_catalog_rpc => 10;
    typecheck_opt_group_11_r3_cov => 11;
    typecheck_opt_group_12_rec_fuse_reuse => 12;
    typecheck_opt_group_13_stream_vectorize => 13;
    typecheck_opt_group_14_symbolic => 14;
}
