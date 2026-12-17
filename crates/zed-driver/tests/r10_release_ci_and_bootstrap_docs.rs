//! Static CI & documentation integrity tests for `.github/workflows/release-v0.0.1.yml`,
//! `docs/BOOTSTRAPPING.md`, and `docs/RELEASE_NOTES_v0.0.1.md`, plus fail-closed
//! negative controls.

#![forbid(unsafe_code)]

#[path = "r10_release_ci_and_bootstrap_docs/validators.rs"]
mod validators;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use validators::{
    CheckRes, EXPECTED_SELFHOST_SUITES, EXPECTED_SEVEN_TARGETS, MAX_DOC_LINES,
    validate_doc_hygiene, validate_release_workflow, validate_workflow_yaml_structure,
};

fn repo_root() -> CheckRes<PathBuf> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .map(Path::to_path_buf)
        .ok_or_else(|| "unable to locate workspace root".to_owned())
}

fn read_repo_file(rel: &str) -> CheckRes<String> {
    let path = repo_root()?.join(rel);
    fs::read_to_string(&path).map_err(|e| format!("failed to read {}: {e}", path.display()))
}

fn pinned_rust_channel() -> CheckRes<String> {
    let text = read_repo_file("rust-toolchain.toml")?;
    for line in text.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("channel")
            && let Some((_, rhs)) = rest.split_once('=')
        {
            return Ok(rhs.trim().trim_matches('"').to_owned());
        }
    }
    Err("rust-toolchain.toml missing `channel = \"...\"`".into())
}

fn check_external_yaml_parser_if_installed(workflow_path: &Path) -> CheckRes {
    let py = Command::new("python3")
        .args([
            "-c",
            "import sys, yaml; d = yaml.safe_load(open(sys.argv[1])); assert isinstance(d, dict) and 'jobs' in d",
        ])
        .arg(workflow_path)
        .output();
    if let Ok(out) = py
        && !out.status.success()
    {
        let stderr = String::from_utf8_lossy(&out.stderr);
        if !stderr.contains("ModuleNotFoundError") {
            return Err(format!("PyYAML rejected workflow YAML:\n{stderr}"));
        }
    }
    Ok(())
}

#[test]
fn t01_release_workflow_yaml_and_seven_target_contract() -> CheckRes {
    let channel = pinned_rust_channel()?;
    let rel = ".github/workflows/release-v0.0.1.yml";
    let yaml = read_repo_file(rel)?;
    validate_release_workflow(&yaml, &channel)?;
    check_external_yaml_parser_if_installed(&repo_root()?.join(rel))?;

    // Cross-check workflow matches existing `ci.yml` checkout/toolchain conventions.
    let ci_yaml = read_repo_file(".github/workflows/ci.yml")?;
    assert!(ci_yaml.contains(&channel), "ci.yml toolchain drift");
    assert!(ci_yaml.contains("actions/checkout@v5"));
    assert!(yaml.contains("actions/checkout@v5"));
    assert!(yaml.contains("ZED_LIBZED_DIR: ${{ github.workspace }}/libzed"));
    Ok(())
}

#[test]
fn t02_bootstrapping_and_release_notes_docs_content_and_hygiene() -> CheckRes {
    let boot = read_repo_file("docs/BOOTSTRAPPING.md")?;
    validate_doc_hygiene("docs/BOOTSTRAPPING.md", &boot)?;
    for req in [
        "rust-bootstrap-v0.1",
        "96d04e55267b5d28ba0c5eeb716d9fdf40fb6660",
        "stage0",
        "stage1",
        "stage2 == stage3",
        "SHA-256",
        "BLAKE3",
        "PATH=/nonexistent",
        "https://github.com/ZedPL/zedc",
        "https://zedpl.org/",
        "lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean",
        "SHA256SUMS.txt",
        "wasm-validate",
        "wasmtime",
    ] {
        assert!(
            boot.contains(req),
            "docs/BOOTSTRAPPING.md missing required content `{req}`"
        );
    }
    for &(tid, art, _) in EXPECTED_SEVEN_TARGETS {
        assert!(
            boot.contains(tid) && boot.contains(art),
            "docs/BOOTSTRAPPING.md missing target `{tid}` / artifact `{art}`"
        );
    }
    for &suite in EXPECTED_SELFHOST_SUITES {
        assert!(
            boot.contains(suite),
            "docs/BOOTSTRAPPING.md missing selfhost suite `{suite}`"
        );
    }

    let notes = read_repo_file("docs/RELEASE_NOTES_v0.0.1.md")?;
    validate_doc_hygiene("docs/RELEASE_NOTES_v0.0.1.md", &notes)?;
    for req in [
        "v0.0.1",
        "SHA256SUMS.txt",
        "rust-bootstrap-v0.1",
        "96d04e55267b5d28ba0c5eeb716d9fdf40fb6660",
        "stage2 == stage3",
        "Universal Partial Evaluation",
        "https://zedpl.org/",
        "https://github.com/ZedPL/zedc",
    ] {
        assert!(
            notes.contains(req),
            "docs/RELEASE_NOTES_v0.0.1.md missing required content `{req}`"
        );
    }
    for &(tid, art, _) in EXPECTED_SEVEN_TARGETS {
        assert!(
            notes.contains(tid) && notes.contains(art),
            "docs/RELEASE_NOTES_v0.0.1.md missing target `{tid}` / artifact `{art}`"
        );
    }
    Ok(())
}

#[test]
fn t04_docs_readme_links_canonical_github_wiki_and_no_duplicate_docs_wiki() -> CheckRes {
    assert!(
        !repo_root()?.join("docs/wiki").exists(),
        "docs/wiki/ must not be duplicated inside zedc; wiki docs live exclusively in ZedPL/zedc.wiki.git"
    );
    let docs_readme = read_repo_file("docs/README.md")?;
    validate_doc_hygiene("docs/README.md", &docs_readme)?;
    for req in [
        "https://github.com/ZedPL/zedc/wiki",
        "https://github.com/ZedPL/zedc/wiki/Solving-the-Multicore-Dilemma",
        "https://github.com/ZedPL/zedc/wiki/Zed-Features",
        "https://github.com/ZedPL/zedc/wiki/Partial-Evaluation",
        "https://github.com/ZedPL/zedc/wiki/Unified-Memory-Plan",
        "https://github.com/ZedPL/zedc/wiki/Motivations-and-Design-Philosophy-Behind-Zed",
        "https://github.com/ZedPL/zedc/wiki/Bootstrapping",
        "https://github.com/ZedPL/zedc/wiki/Fuzzing-and-Concolic-Testing",
        "BOOTSTRAPPING.md",
        "RELEASE_NOTES_v0.0.1.md",
        "TODO.md",
    ] {
        assert!(
            docs_readme.contains(req),
            "docs/README.md missing canonical wiki or docs link `{req}`"
        );
    }
    Ok(())
}

#[test]
fn t03_workflow_and_doc_validators_reject_defects_fail_closed() -> CheckRes {
    let channel = pinned_rust_channel()?;
    let good_yaml = read_repo_file(".github/workflows/release-v0.0.1.yml")?;

    // Workflow negative controls: every defect MUST fail closed.
    assert!(validate_workflow_yaml_structure("name: x\n\tbad: 1\n").is_err());
    assert!(
        validate_workflow_yaml_structure(
            "name: ${{ unclosed\non: push\npermissions: {}\njobs: {}\n"
        )
        .is_err()
    );
    let missing_target = good_yaml.replace("- target_id: aarch64-windows", "- target_id: removed");
    assert!(validate_release_workflow(&missing_target, &channel).is_err());
    let missing_wasi = good_yaml.replace("wasm-validate", "noop");
    assert!(validate_release_workflow(&missing_wasi, &channel).is_err());
    let missing_sums = good_yaml.replace("SHA256SUMS.txt", "NONE.txt");
    assert!(validate_release_workflow(&missing_sums, &channel).is_err());
    let leaked_path = format!("{good_yaml}\n# {}alice/build\n", concat!("/ho", "me/"));
    assert!(validate_release_workflow(&leaked_path, &channel).is_err());
    let retired_runner = good_yaml.replace("macos-15-intel", "macos-13");
    assert!(validate_release_workflow(&retired_runner, &channel).is_err());
    let missing_part10 =
        good_yaml.replacen("zed/tests/selfhost_suite_part10", "zed/tests/removed", 1);
    assert!(validate_release_workflow(&missing_part10, &channel).is_err());
    let missing_wasi_part9 =
        good_yaml.replace("zed/tests/selfhost_suite_part9", "zed/tests/removed");
    assert!(validate_release_workflow(&missing_wasi_part9, &channel).is_err());
    let missing_bench =
        good_yaml.replace("zed/tests/selfhost_bench_suite/b0[1-8]_*.zed", "removed");
    assert!(validate_release_workflow(&missing_bench, &channel).is_err());

    // Doc hygiene negative controls: every hygiene violation MUST fail closed.
    let too_long = "clean line\n".repeat(MAX_DOC_LINES + 1);
    assert!(validate_doc_hygiene("too_long.md", &too_long).is_err());
    assert!(
        validate_doc_hygiene(
            "home.md",
            &format!("path {}dev/zed\n", concat!("/ho", "me/"))
        )
        .is_err()
    );
    assert!(
        validate_doc_hygiene(
            "org.md",
            &format!("https://github.com/{}zed\n", concat!("zed", "language/"))
        )
        .is_err()
    );
    assert!(
        validate_doc_hygiene(
            "vendor.md",
            &format!("authored with {}\n", concat!("clau", "de"))
        )
        .is_err()
    );
    assert!(validate_doc_hygiene("ring.md", "legacy milestone R8-02 completed\n").is_err());
    assert!(validate_doc_hygiene("fence.md", "```bash\necho hi\n").is_err());
    assert!(validate_doc_hygiene("math.md", "broken formula $x + y\n").is_err());
    assert!(
        validate_doc_hygiene("ok.md", "valid math $x + y = z$\n\n```bash\necho ok\n```\n").is_ok()
    );
    Ok(())
}
