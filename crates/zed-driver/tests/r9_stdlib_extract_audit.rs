#![forbid(unsafe_code)]
//! Automated verification suite for `R9-00/stdlib-extract-audit`:
//!
//! 1. Verifies `libzed/docs/extract_plan.md` accounts for 100% of all 17
//!    baseline self-hosted `zed/compiler/*.zed` modules (forward-compatible
//!    with additional compiler modules and downstream LOC reduction) plus
//!    `zed/rt/libzed.zed` (standalone zero-dependency runtime).
//! 2. Verifies every category and reference system in
//!    `docs/reference_software.md` is explicitly mapped into `libzed`.
//! 3. Verifies all 8 target `R9-00` push-down packages (`incremental`, `peg`,
//!    `fixpoint`, `egraph`, `tensor_ad`, `cache`, `diff_patch`, `json_rpc`)
//!    have zero overlap with the 14 `R8-00` `bootstrap-core-v0.1` modules and
//!    `zed/prelude/`, zero compiler dependencies, least-privilege pure
//!    `PortCaps = []` boundaries, `@cost(#required)` complexity contracts,
//!    exact footprint-reduction math, and strict public hygiene.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_hash::FastHashSet;

type TestRes = Result<(), Box<dyn Error>>;

const REQUIRED_PUSHDOWN_PACKAGES: [&str; 8] = [
    "algo/incremental",
    "algo/peg",
    "algo/fixpoint",
    "algo/egraph",
    "math/tensor_ad",
    "sys/cache",
    "algo/diff_patch",
    "proto/json_rpc",
];

const EXPECTED_COMPILER_MODULES: [&str; 17] = [
    "check",
    "clif_shim",
    "diag",
    "domains",
    "ds",
    "hash",
    "intern",
    "kernel",
    "num",
    "opt",
    "resolve",
    "span",
    "stage",
    "syntax",
    "types",
    "verify",
    "zir",
];

const EXPECTED_R8_BOOTSTRAP_MODULES: [&str; 14] = [
    "core/brand",
    "sys/cli",
    "codec/base",
    "text/diag",
    "core/ds",
    "sys/fs",
    "algo/graph",
    "core/hash",
    "core/intern",
    "text/log",
    "math/num",
    "sys/parallel",
    "sys/proc",
    "text/text",
];

const EXPECTED_R8_DEP_NAMES: [&str; 14] = [
    "brand", "cli", "codec", "diag", "ds", "fs", "graph", "hash", "intern", "log", "num",
    "parallel", "proc", "text",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn discover_libzed_root() -> Result<PathBuf, Box<dyn Error>> {
    if let Some(raw) = std::env::var_os("ZED_LIBZED_DIR") {
        let candidate = PathBuf::from(raw);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
        return Err(format!(
            "ZED_LIBZED_DIR `{}` does not contain `zed.manifest`",
            candidate.display()
        )
        .into());
    }
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in ["../../../libzed", "../../libzed"] {
        let candidate = manifest_dir.join(rel);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
    }
    Err("libzed root not found: set ZED_LIBZED_DIR or place `libzed/` beside workspace".into())
}

fn list_zed_rel_stems(root: &Path) -> Result<Vec<String>, Box<dyn Error>> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir)? {
            let path = entry?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.is_file()
                && path.extension().and_then(|e| e.to_str()) == Some("zed")
                && let Ok(rel) = path.strip_prefix(root)
            {
                let rel_str = rel.to_string_lossy().replace('\\', "/");
                if let Some(stem) = rel_str.strip_suffix(".zed") {
                    out.push(stem.to_owned());
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

fn parse_comma_usize(raw: &str) -> Result<usize, Box<dyn Error>> {
    let cleaned: String = raw
        .trim()
        .trim_start_matches('~')
        .chars()
        .filter(|&c| c != ',')
        .collect();
    Ok(cleaned.parse::<usize>()?)
}

fn find_hygiene_violation(text: &str) -> Option<String> {
    let lower = text.to_ascii_lowercase();
    let sub_pairs: &[(&str, &str)] = &[
        ("/", "home/"),
        ("/", "users/"),
        ("zed-", "impl"),
        ("zed-dev-", "dag"),
        ("single source ", "of truth"),
        ("russian ", "doll"),
    ];
    for &(a, b) in sub_pairs {
        let pat = format!("{a}{b}");
        if lower.contains(&pat) {
            return Some(pat);
        }
    }
    let word_pairs: &[(&str, &str)] = &[
        ("go", "lden"),
        ("se", "am"),
        ("se", "ams"),
        ("ga", "te"),
        ("ga", "tes"),
        ("ga", "ted"),
        ("ga", "ting"),
        ("leve", "rage"),
        ("leve", "raged"),
        ("leve", "raging"),
        ("guard", "rail"),
        ("guard", "rails"),
        ("fall", "back"),
        ("open", "ai"),
        ("anth", "ropic"),
        ("clau", "de"),
        ("gemi", "ni"),
        ("cod", "ex"),
        ("op", "us"),
        ("son", "net"),
        ("fa", "ble"),
        ("car", "bon"),
        ("as", "tra"),
        ("g", "pt"),
    ];
    let banned_words: Vec<String> = word_pairs.iter().map(|(a, b)| format!("{a}{b}")).collect();
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
        for word in &banned_words {
            if tok == word {
                return Some(word.clone());
            }
        }
    }
    None
}

fn parse_section_table_rows<'a>(doc: &'a str, section_heading: &str) -> Vec<Vec<&'a str>> {
    let mut in_section = false;
    let mut rows = Vec::new();
    for line in doc.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("## ") {
            if in_section {
                break;
            }
            in_section = trimmed == section_heading;
            continue;
        }
        if !in_section || !trimmed.starts_with('|') {
            continue;
        }
        let cols: Vec<&str> = trimmed
            .trim_matches('|')
            .split('|')
            .map(str::trim)
            .collect();
        if cols.is_empty() || cols[0] == "#" || cols[0].chars().all(|c| c == '-' || c == ':') {
            continue;
        }
        if cols[0].parse::<usize>().is_ok() {
            rows.push(cols);
        }
    }
    rows
}

#[test]
fn r9_extract_plan_covers_all_compiler_runtime_and_reference_software() -> TestRes {
    let root = repo_root();
    let libzed = discover_libzed_root()?;
    let plan = fs::read_to_string(libzed.join("docs/extract_plan.md"))?;

    // 1. Verify all 17 baseline `zed/compiler/*.zed` modules exist on disk
    //    (forward-compatible with future additions such as `driver.zed`/`zedc.zed`)
    //    and reconcile Section 2 baseline audit arithmetic without locking live disk LOC
    //    (so `R8-02` and `R9-00/zedc-rebind` can freely modify/shrink `zed/compiler/*.zed`).
    let on_disk_compiler = list_zed_rel_stems(&root.join("zed/compiler"))?;
    let on_disk_compiler_set: FastHashSet<&str> =
        on_disk_compiler.iter().map(String::as_str).collect();
    for &stem in &EXPECTED_COMPILER_MODULES {
        assert!(
            on_disk_compiler_set.contains(stem),
            "expected baseline compiler module `zed/compiler/{stem}.zed` missing on disk"
        );
    }

    let audit_rows = parse_section_table_rows(
        &plan,
        "## 2. Exhaustive Audit of All 17 `zed/compiler/*.zed` Modules & `zed/rt/libzed.zed`",
    );
    assert_eq!(
        audit_rows.len(),
        18,
        "expected 18 audited rows (17 compiler + zed/rt/libzed.zed), got {}",
        audit_rows.len()
    );

    let mut seen_paths = FastHashSet::default();
    let mut total_plan_loc = 0_usize;
    let mut runtime_plan_loc = 0_usize;
    let mut total_saved_loc = 0_usize;
    for cols in &audit_rows {
        assert!(cols.len() >= 7, "malformed audit row: {cols:?}");
        let rel = cols[1].trim_matches('`');
        assert!(
            seen_paths.insert(rel.to_owned()),
            "duplicate audit row `{rel}`"
        );
        let plan_loc = parse_comma_usize(cols[2])?;
        let actual_loc = fs::read_to_string(root.join(rel))?.lines().count();
        assert!(actual_loc > 0, "cataloged module `{rel}` is empty on disk");
        assert!(plan_loc > 0, "cataloged module `{rel}` has 0 baseline LOC");
        let saved = parse_comma_usize(cols[6])?;
        assert!(
            saved <= plan_loc,
            "projected LOC saved ({saved}) exceeds baseline LOC ({plan_loc}) for `{rel}`"
        );
        if rel == "zed/rt/libzed.zed" {
            assert_eq!(
                saved, 0,
                "zed/rt/libzed.zed must remain zero-dep (0 LOC removed)"
            );
            runtime_plan_loc = plan_loc;
        } else {
            total_plan_loc += plan_loc;
            total_saved_loc += saved;
        }
    }
    for &stem in &EXPECTED_COMPILER_MODULES {
        let rel = format!("zed/compiler/{stem}.zed");
        assert!(seen_paths.contains(&rel), "missing `{rel}` in audit table");
    }
    assert!(
        seen_paths.contains("zed/rt/libzed.zed"),
        "missing `zed/rt/libzed.zed` in audit table"
    );
    assert_eq!(
        total_plan_loc, 10_301,
        "Section 2 compiler baseline LOC drifted from narrative (10,301)"
    );
    assert_eq!(
        total_plan_loc + runtime_plan_loc,
        10_796,
        "Section 2 compiler+runtime baseline LOC drifted from narrative (10,796)"
    );
    assert_eq!(
        total_saved_loc, 5_346,
        "Section 2 projected LOC saved drifted from narrative (5,346)"
    );
    assert_eq!(
        total_plan_loc - total_saved_loc,
        4_955,
        "Section 2 retained compiler LOC drifted from narrative (4,955)"
    );
    assert!(
        total_saved_loc * 100 >= total_plan_loc * 45,
        "projected compiler reduction {total_saved_loc}/{total_plan_loc} < 45%"
    );
    assert!(plan.contains("`~3,125` LOC") && plan.contains("`~2,221` LOC"));
    assert_eq!(3_125 + 2_221, total_saved_loc);

    // 2. Verify every category and reference software entry in `docs/reference_software.md`
    //    is explicitly referenced in `extract_plan.md`.
    let ref_doc = fs::read_to_string(root.join("docs/reference_software.md"))?;
    let mut ref_categories = 0_usize;
    let mut ref_projects = 0_usize;
    for line in ref_doc.lines() {
        let trimmed = line.trim();
        if let Some(cat) = trimmed.strip_prefix("## ") {
            ref_categories += 1;
            assert!(
                plan.contains(cat),
                "extract_plan.md missing reference_software.md category `{cat}`"
            );
        } else if let Some(rest) = trimmed.strip_prefix("### ") {
            let proj = rest.split_once(". ").map_or(rest, |(_, name)| name).trim();
            ref_projects += 1;
            assert!(
                plan.contains(proj),
                "extract_plan.md missing reference_software.md project `{proj}`"
            );
        }
    }
    assert!(ref_categories >= 1 && ref_projects >= 1);
    Ok(())
}

#[test]
fn r9_extract_plan_pushdown_packages_disjoint_pure_and_reconciled() -> TestRes {
    let root = repo_root();
    let libzed = discover_libzed_root()?;
    let plan = fs::read_to_string(libzed.join("docs/extract_plan.md"))?;

    // 1. Verify all 14 R8-00 bootstrap core modules exist on disk (subset check,
    //    forward-compatible when `R9-00/libzed-pushdown` adds the 8 new packages to `libzed/src/`)
    //    and verify zero overlap against the fixed 14-module R8-00 core & `zed/prelude/*.zed`.
    let r8_on_disk = list_zed_rel_stems(&libzed.join("src"))?;
    let r8_on_disk_set: FastHashSet<&str> = r8_on_disk.iter().map(String::as_str).collect();
    assert!(
        r8_on_disk.iter().all(|rel| rel.contains('/')),
        "expected zero flat top-level libzed/src/*.zed modules, found {r8_on_disk:?}"
    );
    for &core_mod in &EXPECTED_R8_BOOTSTRAP_MODULES {
        assert!(
            r8_on_disk_set.contains(core_mod),
            "R8-00 bootstrap core module `libzed/src/{core_mod}.zed` missing on disk"
        );
    }
    let prelude_stems = list_zed_rel_stems(&root.join("zed/prelude"))?;

    let expected_r8_set: FastHashSet<&str> = EXPECTED_R8_BOOTSTRAP_MODULES.into_iter().collect();
    let expected_dep_set: FastHashSet<&str> = EXPECTED_R8_DEP_NAMES.into_iter().collect();
    let prelude_set: FastHashSet<&str> = prelude_stems.iter().map(String::as_str).collect();
    let mut seen_r9 = FastHashSet::default();
    for pkg in REQUIRED_PUSHDOWN_PACKAGES {
        assert!(seen_r9.insert(pkg), "duplicate R9-00 package `{pkg}`");
        assert!(
            !expected_r8_set.contains(pkg),
            "R9-00 package `{pkg}` overlaps existing R8-00 module `libzed/src/{pkg}.zed`"
        );
        let leaf = pkg.rsplit('/').next().unwrap_or(pkg);
        assert!(
            !prelude_set.contains(leaf),
            "R9-00 package `{pkg}` overlaps embedded `zed/prelude/{leaf}.zed`"
        );
        let full_path = format!("libzed/src/{pkg}.zed");
        assert!(
            plan.contains(&full_path),
            "extract_plan.md missing package `{full_path}`"
        );
    }

    // 2. Verify Section 5 consolidation table covers all 8 packages, pure `PortCaps = []`,
    //    zero compiler dependencies, PMU scaling drivers, and exact LOC reconciliation.
    let summary_rows = parse_section_table_rows(
        &plan,
        "## 5. Consolidation Summary & Execution Verification Matrix (`R9-00`)",
    );
    assert_eq!(summary_rows.len(), 8, "expected 8 rows in Section 5 table");
    let mut sum_pkg_saved = 0_usize;
    let mut table_pkgs = FastHashSet::default();
    for cols in &summary_rows {
        assert!(cols.len() >= 7, "malformed Section 5 row: {cols:?}");
        let pkg_path = cols[1].trim_matches('`');
        let deps = cols[2].trim_matches('`');
        let caps = cols[3];
        assert!(
            !deps.contains("zed/compiler") && !deps.contains("zed/tooling"),
            "package `{pkg_path}` must have zero compiler/tooling dependencies: `{deps}`"
        );
        assert!(
            caps.contains("Pure (`[]`)"),
            "package `{pkg_path}` must declare pure `PortCaps = []`, found `{caps}`"
        );
        for dep in deps.split(',').map(str::trim) {
            assert!(
                expected_dep_set.contains(dep),
                "package `{pkg_path}` dependency `{dep}` is not in R8-00 bootstrap core"
            );
        }
        table_pkgs.insert(pkg_path.to_owned());
        sum_pkg_saved += parse_comma_usize(cols[6])?;
    }
    for pkg in REQUIRED_PUSHDOWN_PACKAGES {
        let want = format!("libzed/src/{pkg}.zed");
        assert!(table_pkgs.contains(&want), "Section 5 missing `{want}`");
    }
    assert_eq!(
        sum_pkg_saved, 2221,
        "Section 5 R9-00 push-down LOC sum ({sum_pkg_saved}) drifted from narrative (2,221)"
    );

    // 3. Verify mandatory architectural & verification clauses are present.
    for required_clause in [
        "Zero compiler dependencies",
        "PortCaps = []",
        "@cost(#required)",
        "ExpectZero",
        "MustAllocate",
        "R9-00/libzed-pushdown",
        "R9-00/zedc-rebind",
        "R9-00/post-extract-reverify",
        "stage2 == stage3",
        "live_objects() == 0",
    ] {
        assert!(
            plan.contains(required_clause),
            "extract_plan.md missing mandatory clause `{required_clause}`"
        );
    }
    Ok(())
}

#[test]
fn r9_extract_plan_public_hygiene_and_manifest_integrity() -> TestRes {
    let libzed = discover_libzed_root()?;
    let plan_path = libzed.join("docs/extract_plan.md");
    let plan = fs::read_to_string(&plan_path)?;
    assert!(
        plan.lines().count() >= 120,
        "extract_plan.md unexpectedly short ({} lines)",
        plan.lines().count()
    );
    if let Some(hit) = find_hygiene_violation(&plan) {
        return Err(format!("hygiene violation `{hit}` in {}", plan_path.display()).into());
    }

    // Confirm `bootstrap_manifest.md` and `zed.manifest` keep explicit least-privilege grants
    // (`fs`, `proc/env`, `stdio/clock/log`, `pmu`) with zero grants added for pure push-down packages.
    let manifest = fs::read_to_string(libzed.join("zed.manifest"))?;
    let expected_grants = "grants = \"src.sys.fs: fs; src.sys.proc: proc, env; src.text.log: stdio, clock, log; src.sys.pmu: pmu;\"";
    assert!(
        manifest.contains(expected_grants),
        "libzed/zed.manifest grants drifted from `{expected_grants}`:\n{manifest}"
    );
    assert!(
        plan.contains("`src/text/log.zed` (`stdio, clock, log`)")
            && plan.contains("`src/sys/pmu.zed` (`pmu`)"),
        "extract_plan.md capability table out of sync with libzed/zed.manifest"
    );
    for pkg in REQUIRED_PUSHDOWN_PACKAGES {
        let dotted = format!("src.{}", pkg.replace('/', "."));
        assert!(
            !manifest.contains(&format!("{dotted}:")),
            "pure push-down package `{dotted}` must not receive capability grants in zed.manifest"
        );
    }
    let bootstrap = fs::read_to_string(libzed.join("docs/bootstrap_manifest.md"))?;
    assert!(bootstrap.contains("R8-00/libzed-audit"));
    if let Some(hit) = find_hygiene_violation(&bootstrap) {
        return Err(format!("hygiene violation `{hit}` in bootstrap_manifest.md").into());
    }
    Ok(())
}
