//! Command-contract and embedded doc-fence verification tests for `R3-02h/diag-cli-agent`
//! covering `skills`, `view`, `query`, `edit`, `dev`, `mem`, `size`, `targets`,
//! `explain`, and `check --fix-plan`.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    BuildConfig, CompileConfig, EditOp, EditOptions, QueryMode, RepairSafety, RunConfig,
    SEVEN_TARGETS, TargetBlockerStage, ViewMode, ViewOptions, assign_shortest_unique_handles,
    build_aot, compile_source, dev_snapshot_source, edit_file, edit_source, explain_rule,
    fix_plan_source, hash_source_hex, inspect_elf64, mem_report_source, parse_max_safety,
    parse_param_spec, query_source, render_dev_snapshot, render_edit, render_mem_report,
    render_query, render_size_report, render_target_blocker, render_targets_report, render_view,
    resolve_handle, run_jit, size_elf_bytes, size_path, size_source, validate_target_request,
    view_source,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-agent-{tag}-{}-{seq}", std::process::id()));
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
fn view_handles_and_query_contracts() -> TestRes {
    let src = "\
/// Doubles an integer.
double(x: int) -> int = x * 2;

struct Boxed {
    val: int,
}

local helper(b: Boxed) -> int = double(b.val);

main() -> int = {
    b = Boxed(val: 21);
    helper(b)
};
";
    // Outline with handles (plain & JSON).
    let out = view_source(
        "demo.zed",
        src,
        &ViewOptions {
            mode: ViewMode::Outline,
            handles: true,
        },
    )?;
    assert_eq!(out.decls.len(), 4);
    assert_eq!(
        out.decls[0].doc_first_line.as_deref(),
        Some("Doubles an integer.")
    );
    let plain_outline = render_view(&out, false);
    let json_outline = render_view(&out, true);
    assert!(plain_outline.contains("/// Doubles an integer.") && plain_outline.contains('#'));
    assert!(json_outline.contains("\"schema\":\"zedc.view.v1\""));

    // Decl lookup by name AND by short `#handle`.
    let by_name = view_source(
        "demo.zed",
        src,
        &ViewOptions {
            mode: ViewMode::Decl("helper".to_owned()),
            handles: true,
        },
    )?;
    assert_eq!(by_name.decls.len(), 1);
    let helper_handle = by_name.decls[0].short_handle.clone();
    let by_handle = view_source(
        "demo.zed",
        src,
        &ViewOptions {
            mode: ViewMode::Decl(helper_handle.clone()),
            handles: false,
        },
    )?;
    assert_eq!(by_handle.decls[0].name, "helper");

    // Around by line number and by text snippet, plus error bounds.
    let around_line = view_source(
        "demo.zed",
        src,
        &ViewOptions {
            mode: ViewMode::Around {
                target: "8".to_owned(),
                radius: 1,
            },
            handles: true,
        },
    )?;
    assert!(render_view(&around_line, false).contains("local helper"));
    let around_text = view_source(
        "demo.zed",
        src,
        &ViewOptions {
            mode: ViewMode::Around {
                target: "Boxed(val: 21)".to_owned(),
                radius: 1,
            },
            handles: false,
        },
    )?;
    assert!(
        around_text
            .lines
            .iter()
            .any(|l| l.text.contains("helper(b)"))
    );
    assert!(
        view_source(
            "demo.zed",
            src,
            &ViewOptions {
                mode: ViewMode::Around {
                    target: "999".to_owned(),
                    radius: 1,
                },
                handles: false,
            }
        )
        .is_err()
    );
    assert!(
        view_source(
            "demo.zed",
            src,
            &ViewOptions {
                mode: ViewMode::Around {
                    target: "never_appears".to_owned(),
                    radius: 1,
                },
                handles: false,
            }
        )
        .is_err()
    );

    // Handle prefix collision disambiguation test (`O(n log n)` LCP expansion).
    let mut synthetic = out.decls.clone();
    synthetic[0].full_hash = format!("aaaa1111{}", "0".repeat(56));
    synthetic[1].full_hash = format!("aaaa2222{}", "0".repeat(56));
    assign_shortest_unique_handles(&mut synthetic);
    assert_eq!(synthetic[0].short_handle, "#aaaa1");
    assert_eq!(synthetic[1].short_handle, "#aaaa2");
    assert!(resolve_handle(&synthetic, "#aaaa").is_err());
    assert!(resolve_handle(&synthetic, "#zzzz").is_err());
    assert!(resolve_handle(&synthetic, "#not-hex!").is_err());

    // Query `--refs`, `--calls`, `--handle`, `--uses-port`.
    let q_refs = query_source("demo.zed", src, &QueryMode::Refs("double".to_owned()))?;
    assert!(q_refs.hits.iter().any(|h| h.kind == "def"));
    assert!(q_refs.hits.iter().any(|h| h.kind == "expr_ref"));
    assert!(render_query(&q_refs, true).contains("\"schema\":\"zedc.query.v1\""));

    let q_calls = query_source("demo.zed", src, &QueryMode::Calls("helper".to_owned()))?;
    assert!(
        q_calls
            .hits
            .iter()
            .any(|h| h.kind == "incoming_call" && h.enclosing_decl.as_deref() == Some("main"))
    );
    assert!(
        q_calls
            .hits
            .iter()
            .any(|h| h.kind == "outgoing_call" && h.name == "double")
    );
    assert!(render_query(&q_calls, false).contains("incoming_call"));

    let q_handle = query_source("demo.zed", src, &QueryMode::Handle(helper_handle))?;
    assert_eq!(
        q_handle.matched_decl.as_ref().map(|d| d.name.as_str()),
        Some("helper")
    );
    assert!(render_query(&q_handle, true).contains("\"mode\":\"handle\""));

    let port_src = "main(m: MainArgs) -> () = {\n    m.stdout <- \"hi\";\n    ()\n};\n";
    let q_port = query_source(
        "port.zed",
        port_src,
        &QueryMode::UsesPort("stdout".to_owned()),
    )?;
    assert!(!q_port.hits.is_empty());

    // Shadowed local parameter must NOT leak into top-level `--refs` or `--rename`!
    let shadow_src = "\
foo(x: int) -> int = x + 1;
bar(foo: int) -> int = foo * 2;
main() -> int = foo(10) + bar(5);
";
    let shadow_refs = query_source("shadow.zed", shadow_src, &QueryMode::Refs("foo".to_owned()))?;
    assert!(
        shadow_refs
            .hits
            .iter()
            .all(|h| h.enclosing_decl.as_deref() != Some("bar"))
    );
    let shadow_ren = edit_source(
        "shadow.zed",
        shadow_src,
        &EditOptions {
            expect_hash: hash_source_hex(shadow_src),
            op: EditOp::Rename {
                old: "foo".to_owned(),
                new: "inc1".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(shadow_ren.formatted.contains("inc1(x: int)"));
    assert!(
        shadow_ren
            .formatted
            .contains("bar(foo: int) -> int = foo * 2")
    );
    Ok(())
}

#[test]
fn atomic_semantic_edit_hash_guard_rename_add_param_and_rollback() -> TestRes {
    let tmp = TempDir::new("edit")?;
    let path = tmp.0.join("calc.zed");
    let src = "scale(x: int) -> int = x * 2;\nmain() -> int = scale(10) + scale(11);\n";
    fs::write(&path, src)?;
    let h0 = hash_source_hex(src);

    // 1. Wrong hash fails closed and leaves file untouched.
    assert!(
        edit_file(
            &path,
            &EditOptions {
                expect_hash: "0".repeat(64),
                op: EditOp::Rename {
                    old: "scale".to_owned(),
                    new: "mul2".to_owned(),
                },
                dry_run: false,
                force: false,
            }
        )
        .is_err()
    );
    assert_eq!(fs::read_to_string(&path)?, src);

    // 2. Ill-typed replacement fails closed and leaves file untouched.
    assert!(
        edit_file(
            &path,
            &EditOptions {
                expect_hash: h0.clone(),
                op: EditOp::ReplaceDecl {
                    name: "scale".to_owned(),
                    body: "scale(x: int) -> bool = x * 2;".to_owned(),
                },
                dry_run: false,
                force: false,
            }
        )
        .is_err()
    );
    assert_eq!(fs::read_to_string(&path)?, src);

    // 3. `--add-param` with `--default` rewrites signature AND both resolved call sites!
    let (pname, pty) = parse_param_spec("bias: int")?;
    assert_eq!((pname.as_str(), pty.as_str()), ("bias", "int"));
    assert!(parse_param_spec("missing_colon").is_err());
    assert!(parse_param_spec("123bad:int").is_err());
    assert!(parse_param_spec("ok:").is_err());

    let added = edit_file(
        &path,
        &EditOptions {
            expect_hash: h0,
            op: EditOp::AddParam {
                func: "scale".to_owned(),
                param_name: pname,
                param_type: pty,
                default_expr: "1".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(added.written && added.edits_applied == 3);
    assert!(render_edit(&added, false).contains("written"));
    assert!(render_edit(&added, true).contains("\"schema\":\"zedc.edit.v1\""));

    // 4. Replace body to use the new `bias` parameter, then `--rename` scale -> linear.
    let replaced = edit_file(
        &path,
        &EditOptions {
            expect_hash: added.new_hash.clone(),
            op: EditOp::ReplaceDecl {
                name: "scale".to_owned(),
                body: "scale(x: int, bias: int) -> int = x * 2 + bias;".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    let renamed = edit_file(
        &path,
        &EditOptions {
            expect_hash: replaced.new_hash,
            op: EditOp::Rename {
                old: "scale".to_owned(),
                new: "linear".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    let final_src = fs::read_to_string(&path)?;
    assert!(final_src.contains("linear(x: int, bias: int)"));
    assert!(!final_src.contains("scale"));
    assert_eq!(hash_source_hex(&final_src), renamed.new_hash);

    // Verify the edited file executes natively to (10*2+1) + (11*2+1) = 44!
    let unit = compile_source("calc.zed", &final_src, CompileConfig::default())?;
    let run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(run.surface, "44");

    // Dry-run does not modify source; invalid rename/add-param rejected cleanly.
    let dry = edit_source(
        "calc.zed",
        &final_src,
        &EditOptions {
            expect_hash: renamed.new_hash.clone(),
            op: EditOp::Rename {
                old: "linear".to_owned(),
                new: "affine".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(!dry.written && dry.dry_run && render_edit(&dry, false).contains("affine"));
    assert!(
        edit_source(
            "calc.zed",
            &final_src,
            &EditOptions {
                expect_hash: renamed.new_hash,
                op: EditOp::Rename {
                    old: "linear".to_owned(),
                    new: "linear".to_owned(),
                },
                dry_run: true,
                force: false,
            }
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn dev_mem_size_targets_explain_and_fix_plan_contracts() -> TestRes {
    let src = "\
local step(v: Vec(int)) -> Vec(int) = v.push(7);

main() -> int = {
    v0 = [1, 2, 3];
    v1 = step(v0);
    c = clamp(len(v1), 0, 10);
    c
};
";
    // 1. `dev` snapshot
    let snap = dev_snapshot_source("app.zed", src)?;
    assert!(snap.error_count == 0 && snap.prelude_used && snap.max_check_executions == 1);
    assert_eq!(snap.outline.len(), 2);
    assert!(render_dev_snapshot(&snap, false).contains("dev app.zed"));
    let dev_json = render_dev_snapshot(&snap, true);
    assert!(
        dev_json.contains("\"schema\":\"zedc.dev.v1\"")
            && dev_json.contains("\"interface_fingerprint\":")
    );

    // 2. `mem` projection
    let mem = mem_report_source("app.zed", src)?;
    assert!(mem.func_count >= 2 && mem.total_reprs.unboxed_scalar > 0);
    assert!(mem.total_reprs.heap_rc > 0 || mem.total_reprs.mixed > 0);
    assert!(render_mem_report(&mem, false).contains("mem app.zed"));
    let mem_json = render_mem_report(&mem, true);
    assert!(
        mem_json.contains("\"schema\":\"zedc.mem.v1\"")
            && mem_json.contains("\"restitute\":")
            && mem_json.contains("\"dismantle_take\":")
            && mem_json.contains("\"drop_residual\":")
    );

    // 3. `size` on BOTH `.zed` source AND real compiled ELF binary
    let sz_src = size_source("app.zed", src)?;
    assert!(sz_src.within_1mb_budget && sz_src.text_bytes > 0);
    assert!(sz_src.items.iter().any(|i| i.category == "runtime_helper"));
    assert!(render_size_report(&sz_src, false).contains("size app.zed"));
    assert!(render_size_report(&sz_src, true).contains("\"retentionReasons\":"));

    let tmp = TempDir::new("size-bin")?;
    let bin_path = tmp.0.join("app_bin");
    let stripped_path = tmp.0.join("app_bin_stripped");
    let unit = compile_source("app.zed", src, CompileConfig::default())?;
    let mut bcfg = BuildConfig::new(&bin_path);
    bcfg.strip = false;
    let _built = build_aot(&unit, &bcfg)?;
    let sz_bin = size_path(&bin_path)?;
    assert_eq!(sz_bin.input_kind, "elf_binary");
    assert!(sz_bin.total_bytes > 0 && sz_bin.text_bytes > 0 && !sz_bin.items.is_empty());
    assert!(render_size_report(&sz_bin, true).contains("\"schema\":\"zedc.size.v1\""));

    let mut scfg = BuildConfig::new(&stripped_path);
    scfg.strip = true;
    let _built_s = build_aot(&unit, &scfg)?;
    let sz_stripped = size_path(&stripped_path)?;
    assert_eq!(sz_stripped.input_kind, "elf_binary");
    assert!(sz_stripped.within_1mb_budget && sz_stripped.total_bytes > 0);
    assert!(render_size_report(&sz_stripped, false).contains("<1MB=true"));
    assert!(size_elf_bytes("bad.bin", b"not-elf").is_err());
    assert!(inspect_elf64(b"\x7fELF\x01\x01").is_err());

    // 4. `targets` 7-target matrix + no-silent-fallback `TargetBlocker`
    assert_eq!(SEVEN_TARGETS.len(), 7);
    let tgt_plain = render_targets_report(false);
    let tgt_json = render_targets_report(true);
    for id in ["cpu", "wasm", "gpu", "cluster", "hdl", "c-library", "mcu"] {
        assert!(tgt_plain.contains(id) && tgt_json.contains(id));
    }
    assert!(validate_target_request("cpu", Some("cranelift")).is_ok());
    assert!(validate_target_request("cpu", Some("pure-zed")).is_ok());
    assert!(validate_target_request("gpu", None).is_ok());
    assert!(validate_target_request("c-library", Some("cranelift")).is_ok());
    assert!(validate_target_request("c-library", Some("pure-zed")).is_ok());
    use TargetBlockerStage as S;
    for (tgt, be, expected) in [
        ("wasm", Some("pure-zed"), S::BackendSelection),
        ("gpu", Some("pure-zed"), S::BackendSelection),
        ("mcu", None, S::Buildability),
        ("hdl", None, S::Buildability),
        ("quantum", None, S::TargetSelection),
        ("cpu", Some("unknown-be"), S::BackendSelection),
    ] {
        let Err(blk) = validate_target_request(tgt, be) else {
            return Err(format!("expected blocker for {tgt}/{be:?}").into());
        };
        assert_eq!(blk.stage, expected);
        if tgt == "mcu" {
            assert!(render_target_blocker(&blk, true).contains("\"target_blocker\":"));
            assert!(render_target_blocker(&blk, false).contains("E_TARGET_BLOCKED"));
        }
    }

    // 5. `explain` & `check --fix-plan`
    assert!(explain_rule("E_TYPE_MISMATCH", false)?.contains("E_TYPE_MISMATCH"));
    assert!(explain_rule("e_unhandled_failure", true)?.contains("\"E_UNHANDLED_FAILURE\""));
    assert!(explain_rule("list", false)?.contains("zedc diagnostic rules"));
    assert!(explain_rule("all", true)?.starts_with('['));
    assert!(explain_rule("E_DOES_NOT_EXIST_999", false).is_err());
    assert_eq!(parse_max_safety("format-only")?, RepairSafety::FormatOnly);
    assert!(parse_max_safety("bogus-tier").is_err());

    let bad_div = "main() -> int = 10 div 0;\n";
    let strict = fix_plan_source("div.zed", bad_div, RepairSafety::FormatOnly, true)?;
    let local = fix_plan_source(
        "div.zed",
        bad_div,
        RepairSafety::LocalControlOrFallback,
        false,
    )?;
    assert_eq!(strict.error_count, 1);
    assert!(strict.plan.skipped_repairs >= local.plan.entries.len());
    assert!(local.rendered.contains("fix-plan"));
    assert!(strict.rendered.contains("\"max_safety\":\"format-only\""));
    Ok(())
}
