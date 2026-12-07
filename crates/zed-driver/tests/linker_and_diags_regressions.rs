//! Multi-unit linker, span origin mapping, reserved-identifier hygiene, and
//! capability-grant repair safety regression tests.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::inspect_dwarf5_lines;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, PackageConfig, RepairSafety, RunConfig, compile_source,
    compile_workspace_file, emit_aot_object, fix_plan_workspace, link_workspace_to_source,
    load_workspace_from_file, run_workspace_jit,
};

type TestRes = Result<(), Box<dyn Error>>;
static LINK_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = LINK_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-link-reg-{tag}-{}-{seq}", std::process::id()));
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
fn ungranted_capability_manifest_repair_requires_capability_safety_tier() -> TestRes {
    let pkg = TempPkg::new("cap_safety")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let main_p = pkg.write(
        "main.zed",
        "main(m: MainArgs) -> () = {\n    m.stdout <- \"hi\";\n    ()\n};\n",
    )?;
    let ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(ws.has_errors());
    let cap_diag = ws
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code == "E_CAP_UNGRANTED")
        .ok_or("expected E_CAP_UNGRANTED")?;
    assert!(!cap_diag.repairs.is_empty());
    for repair in &cap_diag.repairs {
        assert_eq!(repair.safety, RepairSafety::CapabilityOrTargetChanging);
    }

    let safe_plan = fix_plan_workspace(&ws, RepairSafety::BehaviorPreserving, false);
    assert!(
        safe_plan.plan.entries.is_empty(),
        "capability grant edit must not be admitted under behavior-preserving ceiling"
    );
    let local_plan = fix_plan_workspace(&ws, RepairSafety::LocalControlOrFallback, false);
    assert!(local_plan.plan.entries.is_empty());
    let cap_plan = fix_plan_workspace(&ws, RepairSafety::CapabilityOrTargetChanging, false);
    assert!(
        !cap_plan.plan.entries.is_empty(),
        "capability grant edit should be admitted under capability-or-target-changing ceiling"
    );
    Ok(())
}

#[test]
fn disjoint_visibility_mangling_multi_bind_methods_overloads_struct_import_and_puns() -> TestRes {
    let pkg = TempPkg::new("linker_full")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write(
        "base.zed",
        "\
struct Base { id: int = 3 }
Base.id_plus(k: int) -> int = this.id + k;
local Base.secret() -> int = this.id + 99;
pub_base_secret(b: Base) -> int = b.secret();
",
    )?;
    pkg.write(
        "helper.zed",
        "\
import base.{Base, pub_base_secret};
loc_val() -> int = 10;
local val() -> int = 20;
a, b = (7, 8);
_, kept = (1, 9);
struct Sub { import Base, extra: int }
Sub.total() -> int = this.id + this.extra;
over(x: int) -> int = x + 1;
take_x(x: int) -> int = x * 2;
x = 5;
use_puns() -> int = {
    local rec = { x: };
    rec.x + take_x(x:) + loc_val() + val() + a + b + kept + pub_base_secret(Base(id: 1))
};
",
    )?;
    let main_p = pkg.write(
        "main.zed",
        "\
import base.{Base};
import helper.{Sub, a, b, kept, loc_val, over, use_puns};
Base.doubled() -> int = this.id * 2;
over(s: Utf8String) -> int = len(s) + 100;
main() -> int = {
    local s = Sub(id: 4, extra: 6);
    local bs = Base(id: 3);
    s.total() + bs.id_plus(2) + bs.doubled() + over(10) + over(\"abcd\") + use_puns() + loc_val() + a + b + kept
};
",
    )?;

    let loaded = load_workspace_from_file(&main_p, &PackageConfig::default())?;
    assert!(
        !loaded.has_errors(),
        "load errors: {:?}",
        loaded.diagnostics
    );
    let linked = link_workspace_to_source(&loaded);
    assert!(
        linked.contains("_pub_loc_val"),
        "expected pub tag: {linked}"
    );
    assert!(linked.contains("_loc_val"), "expected loc tag: {linked}");
    assert!(
        linked.contains("_loc_secret"),
        "expected local method mangle: {linked}"
    );

    let out = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    // s.total()=10, bs.id_plus(2)=5, bs.doubled()=6, over(10)=11, over("abcd")=104,
    // use_puns()=5+10+10+20+7+8+9+100=169, loc_val()=10, a=7, b=8, kept=9 => 339
    assert_eq!(out.canonical, "int:339");
    Ok(())
}

#[test]
fn local_method_does_not_leak_across_units() -> TestRes {
    let pkg = TempPkg::new("local_method_iso")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write(
        "u.zed",
        "\
struct Pt { x: int }
local Pt.hidden() -> int = this.x + 1;
",
    )?;
    let main_p = pkg.write(
        "main.zed",
        "\
import u.{Pt};
main() -> int = Pt(x: 4).hidden();
",
    )?;
    let ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(
        ws.has_errors(),
        "local method from dependency unit must not resolve in entry unit"
    );
    Ok(())
}

fn build_nested_record_literal(depth: usize, leaf: i64) -> String {
    let mut out = String::with_capacity(depth * 9 + 16);
    for _ in 0..depth {
        out.push_str("{ p: ");
    }
    out.push_str(&leaf.to_string());
    for _ in 0..depth {
        out.push_str(" }");
    }
    out
}

#[test]
fn deep_chained_ufcs_disambiguation_exceeding_eight_rounds_converges() -> TestRes {
    let pkg = TempPkg::new("deep_ufcs")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let mut lib_src = String::new();
    for i in 0..10 {
        lib_src.push_str(&format!("step{i}(x: int) -> int = x + 1;\n"));
    }
    pkg.write("chain.zed", &lib_src)?;
    let main_p = pkg.write(
        "main.zed",
        "\
import chain.{step0, step1, step2, step3, step4, step5, step6, step7, step8, step9};
main() -> int = 1.step0.step1.step2.step3.step4.step5.step6.step7.step8.step9;
",
    )?;
    let out = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.canonical, "int:11");

    // Non-vacuous monotone UFCS-vs-field disambiguation across 10 and 34 nested record
    // layers shadowed by an imported unary function `p(x: int) -> int = x + 1000`.
    // Because `is_ufcs` starts at `[true; depth + 1]`, each round flips strictly ONE
    // inner `.p` site from UFCS (`true`) to record field projection (`false`), while
    // keeping the final `(depth + 1)`-th `.p` on `42: int` as UFCS (`true`), requiring
    // `depth + 1` rounds (`11 > 8` and `34 > 32`) to converge.
    for depth in [10usize, 34usize] {
        let rec_pkg = TempPkg::new(&format!("nested_field_ufcs_{depth}"))?;
        rec_pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
        rec_pkg.write("shadow.zed", "p(x: int) -> int = x + 1000;\n")?;
        let rec_lit = build_nested_record_literal(depth, 42);
        let chain = format!("r{}", ".p".repeat(depth + 1));
        let entry_p = rec_pkg.write(
            "main.zed",
            &format!(
                "import shadow.{{p}};\nmain() -> int = {{\n    local r = {rec_lit};\n    {chain}\n}};\n"
            ),
        )?;
        let loaded = load_workspace_from_file(&entry_p, &PackageConfig::default())?;
        assert!(
            !loaded.has_errors(),
            "depth={depth} load errors: {:?}",
            loaded.diagnostics
        );
        let linked = link_workspace_to_source(&loaded);
        let expected_expr = format!("r{}.__zed_u1_pub_p", ".p".repeat(depth));
        assert!(
            linked.contains(&expected_expr),
            "depth={depth}: expected {depth} unmangled field accesses followed by 1 mangled UFCS call `{expected_expr}`, got:\n{linked}"
        );
        let jit_out = run_workspace_jit(
            &entry_p,
            PackageConfig::default(),
            &RunConfig::default(),
            None,
        )?;
        assert_eq!(jit_out.canonical, "int:1042");
        assert_eq!(jit_out.live_objects, 0);
    }
    Ok(())
}

#[test]
fn reserved_compiler_prefix_rejected_and_prelude_scanner_skips_user_decls() -> TestRes {
    let pkg = TempPkg::new("reserved_ident")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let main_p = pkg.write(
        "main.zed",
        "__zed_custom() -> int = 1;\nmain() -> int = 1;\n",
    )?;
    let ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(ws.has_errors());
    assert!(
        ws.diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code == "E_RES_RESERVED"),
        "expected E_RES_RESERVED, got {:?}",
        ws.diagnostics
    );

    // Single-file user code declaring a `__zed_prel_*` helper should not trigger
    // duplicate prelude injection for that symbol.
    let single = "__zed_prel_abs(x: int) -> int = x + 100;\nmain() -> int = __zed_prel_abs(5);\n";
    let compiled = compile_source("user_prel.zed", single, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

#[test]
fn multi_unit_diagnostics_fix_plan_and_dwarf_remap_to_original_unit_files() -> TestRes {
    let pkg = TempPkg::new("span_remap")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let helper_p = pkg.write(
        "helper.zed",
        "\
ok_val() -> int = 1;
bad_helper() -> bool = 42;
",
    )?;
    let main_p = pkg.write(
        "main.zed",
        "\
import helper.{bad_helper};
main() -> bool = bad_helper();
",
    )?;
    let ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(ws.has_errors());
    let plain = ws.render_diagnostics(DiagFormat::Plain);
    assert!(
        plain.contains("helper.zed"),
        "expected original helper.zed filename in diagnostic, got:\n{plain}"
    );
    assert!(
        !plain.contains("__zed_u"),
        "diagnostic text should demangle internal linker prefixes:\n{plain}"
    );
    let plan = fix_plan_workspace(&ws, RepairSafety::ProofWaiver, true);
    assert!(
        !plan.rendered.contains("__zed_u"),
        "fix-plan should not leak internal mangled prefixes:\n{}",
        plan.rendered
    );

    // Valid multi-unit build emits DWARF5 line records pointing back to helper.zed!
    fs::write(
        &helper_p,
        "@export(\"c\")\ngood_helper(x: i64) -> i64 = x;\n",
    )?;
    fs::write(
        &main_p,
        "import helper.{good_helper};\nmain() -> i64 = good_helper(41);\n",
    )?;
    let ok_ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    let unit = ok_ws.require_compiled()?;
    let mut bcfg = BuildConfig::new(pkg.0.join("app_bin"));
    bcfg.emit_dwarf = true;
    bcfg.strip = false;
    let obj = emit_aot_object(unit, &bcfg)?;
    let rows = inspect_dwarf5_lines(&obj.bytes)?;
    assert!(
        rows.iter().any(|r| r.file.ends_with("helper.zed")),
        "expected DWARF5 line table to attribute helper function to helper.zed; got files: {:?}",
        rows.iter().map(|r| r.file.as_str()).collect::<Vec<_>>()
    );
    Ok(())
}
