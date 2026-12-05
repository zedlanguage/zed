//! Edge-case coverage tests for `agent_elf`, `agent_targets`, `agent_size`
//! non-UTF8/ELF paths, and workspace `fix_plan_workspace`.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    EditOp, EditOptions, PackageConfig, QueryMode, RepairSafety, ToolchainReadiness,
    compile_workspace_file, edit_file, edit_source, find_target_spec, fix_plan_workspace,
    hash_source_hex, inspect_elf64, query_source, render_targets_report, size_path, size_source,
    validate_target_with_toolchain,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-agent-elf-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn targets_elf_and_workspace_fix_plan_edges() -> TestRes {
    assert_eq!(
        find_target_spec("#c_library").map(|t| t.id),
        Some("c-library")
    );
    assert!(find_target_spec("nonexistent").is_none());
    assert!(render_targets_report(false).contains("c-library"));
    assert!(render_targets_report(true).contains("\"no_silent_fallback\":true"));

    // ELF64 malformed/truncated/wrong-class error branches.
    let mut wrong_class = [0u8; 64];
    wrong_class[..4].copy_from_slice(b"\x7fELF");
    wrong_class[4] = 1;
    wrong_class[5] = 1;
    assert!(inspect_elf64(&wrong_class).is_err());

    let mut bad_hdr = [0u8; 64];
    bad_hdr[..4].copy_from_slice(b"\x7fELF");
    bad_hdr[4] = 2;
    bad_hdr[5] = 1;
    bad_hdr[58..60].copy_from_slice(&16u16.to_le_bytes());
    bad_hdr[60..62].copy_from_slice(&1u16.to_le_bytes());
    assert!(inspect_elf64(&bad_hdr).is_err());

    let mut trunc_sh = [0u8; 64];
    trunc_sh[..4].copy_from_slice(b"\x7fELF");
    trunc_sh[4] = 2;
    trunc_sh[5] = 1;
    trunc_sh[40..48].copy_from_slice(&64u64.to_le_bytes());
    trunc_sh[58..60].copy_from_slice(&64u16.to_le_bytes());
    trunc_sh[60..62].copy_from_slice(&1u16.to_le_bytes());
    assert!(inspect_elf64(&trunc_sh).is_err());

    // Toolchain blocker branch (`cc: false, lld: false`).
    let no_tc = ToolchainReadiness {
        host_arch: "x86_64",
        host_os: "linux",
        active_linker: "cc",
        lld: false,
        mold: false,
        cc: false,
        wasm_ld: false,
        mlir_opt: false,
        verilator: false,
    };
    let tc_err = validate_target_with_toolchain("cpu", Some("cranelift"), &no_tc);
    assert!(tc_err.is_err());

    // Non-UTF8 non-ELF file rejected cleanly by `size_path`.
    let tmp = TempDir::new("ws-fix")?;
    let non_utf8 = tmp.0.join("raw.bin");
    fs::write(&non_utf8, [0xff, 0xfe, 0xfd])?;
    assert!(size_path(&non_utf8).is_err());

    let single = tmp.0.join("single.zed");
    fs::write(&single, "main() -> int = 10 div 0;\n")?;
    let ws1 = compile_workspace_file(&single, PackageConfig::default())?;
    let fp1 = fix_plan_workspace(&ws1, RepairSafety::LocalControlOrFallback, false);
    assert_eq!(fp1.error_count, 1);
    assert!(fp1.rendered.contains("fix-plan"));

    let bad_pkg = tmp.0.join("pkg");
    fs::create_dir_all(&bad_pkg)?;
    fs::write(
        bad_pkg.join("zed.manifest"),
        "bad manifest line without equals\n",
    )?;
    let entry = bad_pkg.join("main.zed");
    fs::write(&entry, "main() -> int = 1;\n")?;
    let ws2 = compile_workspace_file(&entry, PackageConfig::default())?;
    let fp2 = fix_plan_workspace(&ws2, RepairSafety::ProofWaiver, true);
    assert!(fp2.error_count > 0);
    assert!(fp2.rendered.contains("\"max_safety\":\"proof-waiver\""));
    Ok(())
}

#[test]
fn ast_walk_size_query_and_edit_extra_coverage() -> TestRes {
    // 1. AST walk coverage: inline test table, record literal, match guard, lambda default param,
    //    local-only variable refs, overloaded decl, and unresolved callee (`expr_name`).
    let walk_src = "\
type Alias = int;

double(x: int) -> int = x * 2
test { 0 -> 0, 21 -> 42 }

ov(x: int) -> int = x;
ov(x: bool) -> bool = x;

guarded(n: int) -> int = {
    local rec = { a: 1, b: n };
    local f = (z: int = 1) -> z + rec.a;
    local picked = match n {
        k if k > 0 -> f(k),
        _ -> 0,
    };
    local local_only = picked + double(n);
    local_only
};

main() -> int = guarded(5);
";
    assert!(
        !query_source(
            "w3.zed",
            walk_src,
            &QueryMode::Refs("local_only".to_owned())
        )?
        .hits
        .is_empty()
    );
    assert!(
        query_source("w3.zed", walk_src, &QueryMode::Calls("double".to_owned()))?
            .hits
            .iter()
            .any(|h| h.kind == "incoming_call")
    );
    assert!(
        query_source(
            "w3.zed",
            walk_src,
            &QueryMode::UsesPort("stdout".to_owned())
        )?
        .hits
        .is_empty()
    );
    assert!(query_source("w3.zed", walk_src, &QueryMode::Handle("#zzzz".to_owned())).is_err());
    let unresolved = "main() -> int = missing_callee(1);\n";
    let unres_calls = query_source("u.zed", unresolved, &QueryMode::Calls("main".to_owned()))?;
    assert!(unres_calls.hits.iter().any(|h| h.name == "missing_callee"));

    // 2. ZIR size runtime helper attribution for Map, Set, Bytes, and library module without `main`.
    let coll_src = "\
main() -> int = {
    local m = Map((1, 100));
    local s = Set(1, 2);
    local b = Bytes(10, 20);
    len(m) + len(s) + len(b)
};
";
    let sz = size_source("coll.zed", coll_src)?;
    assert!(sz.text_bytes > 0);
    let lib_src = "add_one(x: int) -> int = x + 1;\nlocal _dead_helper(x: int) -> int = x;\n";
    let sz_lib = size_source("lib_only.zed", lib_src)?;
    assert!(sz_lib.text_bytes > 0);

    // 3. Edit edge paths: missing file, unparseable replacement, overloaded selector,
    //    `old == new` rename, missing decl on `add-param`, and zero-arg call-site update.
    let tmp = TempDir::new("edit-edges")?;
    let missing = tmp.0.join("missing.zed");
    assert!(
        edit_file(
            &missing,
            &EditOptions {
                expect_hash: "0".repeat(64),
                op: EditOp::Rename {
                    old: "a".to_owned(),
                    new: "b".to_owned(),
                },
                dry_run: true,
                force: false,
            }
        )
        .is_err()
    );

    let h = hash_source_hex(walk_src);
    for bad_op in [
        EditOp::ReplaceDecl {
            name: "ov".to_owned(),
            body: "ov(x: int) -> int = x + 1;".to_owned(),
        },
        EditOp::ReplaceDecl {
            name: "main".to_owned(),
            body: "main( -> ???".to_owned(),
        },
        EditOp::Rename {
            old: "guarded".to_owned(),
            new: "guarded".to_owned(),
        },
        EditOp::AddParam {
            func: "no_such_fn".to_owned(),
            param_name: "k".to_owned(),
            param_type: "int".to_owned(),
            default_expr: "0".to_owned(),
        },
    ] {
        assert!(
            edit_source(
                "w3.zed",
                walk_src,
                &EditOptions {
                    expect_hash: h.clone(),
                    op: bad_op,
                    dry_run: true,
                    force: false,
                }
            )
            .is_err()
        );
    }

    let zero_src = "ping() -> int = 7;\nmain() -> int = ping();\n";
    let zh = hash_source_hex(zero_src);
    let added = edit_source(
        "zero.zed",
        zero_src,
        &EditOptions {
            expect_hash: zh,
            op: EditOp::AddParam {
                func: "ping".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "3".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert_eq!(added.error_count, 0);
    assert!(added.formatted.contains("ping(3)"));

    // 4. Annotated zero-param function `--add-param` uses inner decl span (never hits `@annot(...)`).
    let annot_src = "\
@checked
@doc(\"probe()\")
probe() -> int = 1;

main() -> int = probe();
";
    let ah = hash_source_hex(annot_src);
    let annot_edit = edit_source(
        "annot.zed",
        annot_src,
        &EditOptions {
            expect_hash: ah,
            op: EditOp::AddParam {
                func: "probe".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "9".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert_eq!(annot_edit.error_count, 0);
    assert!(annot_edit.formatted.contains("probe(k: int) -> int"));
    assert!(annot_edit.formatted.contains("probe(9)"));

    // 5. Deep 32-hop call chain elides middle hops in `zedc size` (`O(V)` bounded output).
    use std::fmt::Write as _;
    let mut deep = String::new();
    let depth = 32usize;
    let _ = writeln!(deep, "local c{depth}(x: int) -> int = x + 1;");
    for i in (0..depth).rev() {
        let next = i + 1;
        let _ = writeln!(
            deep,
            "local c{i}(x: int) -> int = if x > 0 {{ c{next}(x - 1) + 1 }} else {{ c{next}(0) }};"
        );
    }
    let _ = writeln!(deep, "entry_chain(x: int) -> int = c0(x);");
    let sz_deep = size_source("deep.zed", &deep)?;
    assert!(
        sz_deep
            .items
            .iter()
            .any(|it| it.retention_reason.contains("... (+")
                && it.retention_reason.contains("hops)")),
        "expected elided deep retention chain in {:?}",
        sz_deep
            .items
            .iter()
            .map(|i| &i.retention_reason)
            .collect::<Vec<_>>()
    );
    for it in &sz_deep.items {
        assert!(
            it.retention_reason.len() < 256,
            "retention chain exceeded bounded length: {}",
            it.retention_reason
        );
    }
    Ok(())
}
