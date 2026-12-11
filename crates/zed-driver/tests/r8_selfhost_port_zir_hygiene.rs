//! Per-file rules, CanonFmt stability, `Mirrors:` coverage of `crates/zed-zir/src/`, and grouped
//! zero-diagnostic typechecks for the DotAssign port in `zed/selfhost/zir/`.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use helpers::{TestRes, check_file_hygiene, typecheck_modules, zed_files, zir_dir};
use zed_driver::{
    DocSiteConfig, SyntaxMode, extract_doc_workspace, format_doc_issue, verify_doc_workspace,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

/// Number of typecheck groups; each group must finish in under 60 s in a debug build.
const TC_GROUPS: usize = 8;

fn zir_src_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../zed-zir/src")
}

/// Returns every `.rs` file under `dir`, recursively, relative to `crates/zed-zir/src/`.
fn rust_files(dir: &Path, out: &mut BTreeSet<String>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_files(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            let rel = path.strip_prefix(zir_src_dir())?;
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

#[test]
fn every_zir_file_meets_hygiene_rules_and_has_no_canon_fmt_drift() -> TestRes {
    let base = zir_dir();
    let files = zed_files(&base)?;
    assert!(
        files.len() >= 500,
        "only {} .zed files under zed/selfhost/zir/",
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
fn every_zed_zir_rust_file_is_mirrored_by_a_zed_module() -> TestRes {
    let mut rust = BTreeSet::new();
    rust_files(&zir_src_dir(), &mut rust)?;
    // `lib.rs` holds only `mod` declarations and `pub use` re-exports; Zed has no re-export
    // construct, so no module can mirror it.
    rust.remove("lib.rs");
    let mut mirrored = BTreeSet::new();
    for path in zed_files(&zir_dir())? {
        let src = fs::read_to_string(&path)?;
        let header = src.lines().take_while(|l| l.starts_with("//!"));
        for line in header {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-zir/src/") {
                    mirrored.insert(rel.trim_end_matches('.').to_owned());
                }
            }
        }
    }
    let missing: Vec<&String> = rust.iter().filter(|r| !mirrored.contains(*r)).collect();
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
fn every_zir_module_passes_strict_zeddoc_verification() -> TestRes {
    let cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        document_private: true,
        strict_links: true,
    };
    let ws = extract_doc_workspace(&zir_dir(), cfg)?;
    assert_eq!(
        ws.modules.len(),
        551,
        "expected all 551 zed/selfhost/zir modules"
    );
    let report = verify_doc_workspace(&ws, SyntaxMode::DotAssign)?;
    assert!(
        report.errors.is_empty(),
        "ZedDoc strict-links verification failed ({} errors):\n{}",
        report.errors.len(),
        report
            .errors
            .iter()
            .take(20)
            .map(format_doc_issue)
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(
        report.links_checked > 25_000,
        "unexpectedly few checked doc links: {}",
        report.links_checked
    );
    Ok(())
}

/// Typechecks the `group`-th of `TC_GROUPS` contiguous slices of the sorted file list.
fn typecheck_group(group: usize) -> TestRes {
    let files = zed_files(&zir_dir())?;
    let per = files.len().div_ceil(TC_GROUPS);
    let lo = (group * per).min(files.len());
    let hi = ((group + 1) * per).min(files.len());
    typecheck_modules(&format!("tc{group}"), &files[lo..hi])
}

/// Generates one `#[test]` per `name => group;` row.
macro_rules! typecheck_tests {
    ($($name:ident => $group:expr;)*) => { $(#[test] fn $name() -> TestRes { typecheck_group($group) })* };
}

typecheck_tests! {
    typecheck_zir_group_0 => 0;
    typecheck_zir_group_1 => 1;
    typecheck_zir_group_2 => 2;
    typecheck_zir_group_3 => 3;
    typecheck_zir_group_4 => 4;
    typecheck_zir_group_5 => 5;
    typecheck_zir_group_6 => 6;
    typecheck_zir_group_7 => 7;
}
