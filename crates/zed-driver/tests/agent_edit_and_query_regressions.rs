//! Checked atomic edit, concurrency lock, capture-safe rename, UFCS add-param,
//! multi-unit workspace edit/query/dev/mem/size, semantic port query, struct
//! interface fingerprint, and pin byte-hash ordering regression tests.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, EditOp, EditOptions, PackageConfig, QueryMode, RunConfig, atomic_write_file,
    compile_source, dev_snapshot_file, edit_file, edit_source, extract_decl_entries,
    hash_source_hex, mem_report_file, module_interface_fingerprint, pin_workspace, query_file,
    query_source, run_workspace_jit, size_path,
};

type TestRes = Result<(), Box<dyn Error>>;
static EDIT_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = EDIT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-edit-reg-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn write(&self, rel: &str, content: &str) -> Result<PathBuf, Box<dyn Error>> {
        let full = self.0.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&full, content)?;
        Ok(full)
    }
}

impl Drop for TempPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn concurrent_edit_file_serializes_under_lock_and_preserves_permissions() -> TestRes {
    let pkg = TempPkg::new("lock_race")?;
    let file = pkg.write(
        "app.zed",
        "f(x: int) -> int = x + 1;\nmain() -> int = f(41);\n",
    )?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&file, fs::Permissions::from_mode(0o640))?;
    }
    let init_hash = hash_source_hex(&fs::read_to_string(&file)?);

    let mut results = Vec::new();
    std::thread::scope(|s| {
        let mut handles = Vec::new();
        for idx in 0..4usize {
            let p = file.clone();
            let h = init_hash.clone();
            handles.push(s.spawn(move || {
                edit_file(
                    &p,
                    &EditOptions {
                        expect_hash: h,
                        op: EditOp::Rename {
                            old: "f".to_owned(),
                            new: format!("g{idx}"),
                        },
                        dry_run: false,
                        force: false,
                    },
                )
            }));
        }
        for handle in handles {
            if let Ok(r) = handle.join() {
                results.push(r);
            }
        }
    });

    let ok_count = results.iter().filter(|r| r.is_ok()).count();
    assert_eq!(
        ok_count, 1,
        "exactly one concurrent editor must win the hash lock"
    );
    assert_eq!(results.len(), 4);

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(&file)?.permissions().mode() & 0o777;
        assert_eq!(
            mode, 0o640,
            "atomic edit must preserve existing file permissions"
        );
    }

    // No stray temp files left beside `app.zed`.
    let leftovers: Vec<_> = fs::read_dir(&pkg.0)?
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().contains(".zedc-tmp-"))
        .collect();
    assert!(leftovers.is_empty(), "leftover temp files: {leftovers:?}");

    atomic_write_file(&file, b"main() -> int = 99;\n")?;
    assert_eq!(fs::read_to_string(&file)?, "main() -> int = 99;\n");
    Ok(())
}

#[test]
fn rename_rejects_shadowing_capture_and_preserves_record_fields_and_receivers() -> TestRes {
    // 1. Forward shadowing capture: `old` inside `f(fresh: int)` would be captured by `fresh`.
    let fwd = "old = 1;\nf(fresh: int) -> int = old;\nmain() -> int = f(9);\n";
    let fwd_err = edit_source(
        "fwd.zed",
        fwd,
        &EditOptions {
            expect_hash: hash_source_hex(fwd),
            op: EditOp::Rename {
                old: "old".to_owned(),
                new: "fresh".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    );
    assert!(
        fwd_err.is_err(),
        "forward parameter capture must be rejected"
    );

    // 2. Reverse shadowing capture: local `old -> fresh` would capture outer `fresh`.
    let rev = "fresh = 10;\nf() -> int = { local old = 2; fresh + old };\nmain() -> int = f();\n";
    let rev_err = edit_source(
        "rev.zed",
        rev,
        &EditOptions {
            expect_hash: hash_source_hex(rev),
            op: EditOp::Rename {
                old: "old".to_owned(),
                new: "fresh".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    );
    assert!(rev_err.is_err(), "reverse capture must be rejected");

    // 3. Top-level definition collision.
    let col = "old = 1;\nfresh = 2;\nmain() -> int = old + fresh;\n";
    let col_err = edit_source(
        "col.zed",
        col,
        &EditOptions {
            expect_hash: hash_source_hex(col),
            op: EditOp::Rename {
                old: "old".to_owned(),
                new: "fresh".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    );
    assert!(col_err.is_err(), "top-level collision must be rejected");

    // 4. Record field protection: `r.foo` stays `r.foo` while function `foo` renames to `bar`.
    let rec = "foo(x: int) -> int = x + 1;\nmain() -> int = { local r = { foo: 10 }; r.foo + foo(r.foo) };\n";
    let rec_out = edit_source(
        "rec.zed",
        rec,
        &EditOptions {
            expect_hash: hash_source_hex(rec),
            op: EditOp::Rename {
                old: "foo".to_owned(),
                new: "bar".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(rec_out.formatted.contains("r.foo"), "{}", rec_out.formatted);
    assert!(
        rec_out.formatted.contains("bar(r.foo)"),
        "{}",
        rec_out.formatted
    );

    // 5. Receiver-safe span: `({ x: 21 }.x).x()` renames ONLY the trailing `.x()`.
    let nested = "x(v: int) -> int = v + 1;\nmain() -> int = ({ x: 21 }.x).x();\n";
    let nested_out = edit_source(
        "nested.zed",
        nested,
        &EditOptions {
            expect_hash: hash_source_hex(nested),
            op: EditOp::Rename {
                old: "x".to_owned(),
                new: "inc".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(
        nested_out.formatted.contains("{ x: 21 }.x") && nested_out.formatted.contains(".inc()"),
        "{}",
        nested_out.formatted
    );

    // 6. Punned record & call arg expansion on rename.
    let pun =
        "take(x: int) -> int = x;\nx = 7;\nmain() -> int = { local r = { x: }; r.x + take(x:) };\n";
    let pun_out = edit_source(
        "pun.zed",
        pun,
        &EditOptions {
            expect_hash: hash_source_hex(pun),
            op: EditOp::Rename {
                old: "x".to_owned(),
                new: "val".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(
        pun_out.formatted.contains("x: val"),
        "{}",
        pun_out.formatted
    );
    Ok(())
}

#[test]
fn add_param_updates_direct_ufcs_zero_arg_and_methods_and_rejects_infix() -> TestRes {
    let ufcs = "\
scale(x: int) -> int = x * 2;
main() -> int = scale(10) + 20.scale() + 30.scale;
";
    let out = edit_source(
        "ufcs.zed",
        ufcs,
        &EditOptions {
            expect_hash: hash_source_hex(ufcs),
            op: EditOp::AddParam {
                func: "scale".to_owned(),
                param_name: "bias".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "1".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(out.formatted.contains("scale(10, 1)"), "{}", out.formatted);
    assert!(out.formatted.contains("20.scale(1)"), "{}", out.formatted);
    assert!(out.formatted.contains("30.scale(1)"), "{}", out.formatted);

    let meth = "\
struct Pt { x: int }
Pt.norm() -> int = this.x;
main() -> int = Pt(x: 5).norm() + Pt(x: 6).norm;
";
    let meth_out = edit_source(
        "meth.zed",
        meth,
        &EditOptions {
            expect_hash: hash_source_hex(meth),
            op: EditOp::AddParam {
                func: "Pt.norm".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "2".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(
        meth_out.formatted.contains("Pt.norm(k: int)"),
        "{}",
        meth_out.formatted
    );
    assert!(
        meth_out.formatted.contains(".norm(2)"),
        "{}",
        meth_out.formatted
    );

    let infix = "add_in(a: int, b: int) -> int = a + b;\nmain() -> int = 1 ~add_in~ 2;\n";
    let infix_err = edit_source(
        "infix.zed",
        infix,
        &EditOptions {
            expect_hash: hash_source_hex(infix),
            op: EditOp::AddParam {
                func: "add_in".to_owned(),
                param_name: "c".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "0".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    );
    assert!(
        infix_err.is_err(),
        "infix call site must fail closed on add-param"
    );
    Ok(())
}

#[test]
fn workspace_edit_updates_siblings_and_multi_unit_agent_queries_succeed() -> TestRes {
    let pkg = TempPkg::new("ws_edit")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let lib_p = pkg.write("lib.zed", "helper(x: int) -> int = x + 1;\n")?;
    let main_p = pkg.write(
        "main.zed",
        "import lib.{helper};\nmain() -> int = helper(20) + 10.helper() + 5.helper;\n",
    )?;

    // Multi-unit agent queries/dev/mem/size succeed cleanly on `main.zed`.
    let dev = dev_snapshot_file(&main_p)?;
    assert_eq!(dev.error_count, 0, "{}", dev.diagnostics_plain);
    let q_calls = query_file(&main_p, &QueryMode::Calls("helper".to_owned()))?;
    assert!(
        q_calls.hits.len() >= 3,
        "expected 3 incoming calls: {:?}",
        q_calls.hits
    );
    let mem = mem_report_file(&main_p)?;
    assert!(mem.func_count >= 2);
    let sz = size_path(&main_p)?;
    assert!(sz.within_1mb_budget);

    // Exported rename on `lib.zed` updates both `lib.zed` and `main.zed` atomically.
    let lib_hash = hash_source_hex(&fs::read_to_string(&lib_p)?);
    let ren = edit_file(
        &lib_p,
        &EditOptions {
            expect_hash: lib_hash,
            op: EditOp::Rename {
                old: "helper".to_owned(),
                new: "compute".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(ren.written);
    assert!(fs::read_to_string(&main_p)?.contains("import lib.{compute};"));

    // Exported add-param on `lib.zed` updates all direct & UFCS calls in `main.zed`.
    let lib_hash2 = hash_source_hex(&fs::read_to_string(&lib_p)?);
    let add = edit_file(
        &lib_p,
        &EditOptions {
            expect_hash: lib_hash2,
            op: EditOp::AddParam {
                func: "compute".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "2".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(add.written);
    let run = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run.canonical, "int:38");

    // Breaking replace-decl on `lib.zed` fails pre-write check without mutating disk.
    let before = fs::read_to_string(&lib_p)?;
    let bad = edit_file(
        &lib_p,
        &EditOptions {
            expect_hash: hash_source_hex(&before),
            op: EditOp::ReplaceDecl {
                name: "compute".to_owned(),
                body: "compute(x: int) -> Utf8String = \"oops\";".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    );
    assert!(bad.is_err());
    assert_eq!(fs::read_to_string(&lib_p)?, before);
    Ok(())
}

#[test]
fn semantic_uses_port_method_queries_struct_fingerprint_and_pin_bytes_order() -> TestRes {
    // 1. Pure record/struct `.stdout` field must NEVER trigger `--uses-port stdout`.
    let pure_rec = "\
struct Box { stdout: int }
read_box(b: Box) -> int = b.stdout;
read_lit() -> int = { local r = { stdout: 7 }; r.stdout };
main() -> int = read_box(Box(stdout: 3)) + read_lit();
";
    let port_hits = query_source(
        "pure.zed",
        pure_rec,
        &QueryMode::UsesPort("stdout".to_owned()),
    )?;
    assert!(
        port_hits.hits.is_empty(),
        "pure record field `.stdout` must not match --uses-port: {:?}",
        port_hits.hits
    );

    // 2. Both `Point.norm` and `norm` find incoming (including zero-arg UFCS) + outgoing calls.
    let meth_src = "\
struct Point { x: int }
helper(n: int) -> int = n + 1;
Point.norm() -> int = helper(this.x);
main() -> int = Point(x: 2).norm() + Point(x: 3).norm;
";
    for sel in ["Point.norm", "norm"] {
        let calls = query_source("m.zed", meth_src, &QueryMode::Calls(sel.to_owned()))?;
        let inc = calls
            .hits
            .iter()
            .filter(|h| h.kind == "incoming_call")
            .count();
        let out = calls
            .hits
            .iter()
            .filter(|h| h.kind == "outgoing_call")
            .count();
        assert_eq!(inc, 2, "selector `{sel}` missed incoming: {:?}", calls.hits);
        assert_eq!(out, 1, "selector `{sel}` missed outgoing: {:?}", calls.hits);
        let refs = query_source("m.zed", meth_src, &QueryMode::Refs(sel.to_owned()))?;
        assert!(
            refs.hits.len() >= 3,
            "selector `{sel}` missed refs: {:?}",
            refs.hits
        );
    }

    // 3. Struct fields & struct imports alter interface_fingerprint & module_interface_fingerprint.
    let fp = |src: &str| -> Result<String, Box<dyn Error>> {
        let u = compile_source("s.zed", src, CompileConfig::default())?;
        let sf = u.sources.get(u.file_id).ok_or("missing source file")?;
        let decls = extract_decl_entries(
            &u.staged.parsed.arena,
            &u.staged.parsed.top_decls,
            &u.interner,
            sf,
            src.len(),
        );
        Ok(module_interface_fingerprint(&decls))
    };
    let (fp_int, fp_bool, fp_def) = (
        fp("struct Rec { x: int }\n")?,
        fp("struct Rec { x: bool }\n")?,
        fp("struct Rec { x: int = 1 }\n")?,
    );
    assert_ne!(fp_int, fp_bool);
    assert_ne!(fp_int, fp_def);

    // 4. `pin_workspace` computes dep package `bytes` digest AFTER rewriting inline `@hash(...)`.
    let pkg = TempPkg::new("pin_order")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write("vendor/geo/zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write("vendor/geo/base.zed", "k() -> int = 7;\n")?;
    pkg.write(
        "vendor/geo/api.zed",
        "import vendor.geo.base.{k};\nget_k() -> int = k();\n",
    )?;
    let main_p = pkg.write(
        "main.zed",
        "import vendor.geo.api.{get_k};\nmain() -> int = get_k();\n",
    )?;
    let pinned = pin_workspace(&main_p, false, false)?;
    assert!(pinned.mismatches.is_empty() && !pinned.updated_files.is_empty());
    let checked = pin_workspace(&main_p, true, false)?;
    assert!(
        checked.mismatches.is_empty(),
        "immediate pin --check failed: {:?}",
        checked.mismatches
    );
    Ok(())
}
