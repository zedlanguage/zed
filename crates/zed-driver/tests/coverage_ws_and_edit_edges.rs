//! Multi-unit workspace query, sibling editing, overload shim, and test-runner edge tests.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, DiagFormat, EditOp, EditOptions, PackageConfig, QueryMode, RunConfig,
    ViewOptions, compile_source, compile_workspace_file, edit_file, edit_source,
    extract_decl_entries, module_interface_fingerprint, query_file, query_source, run_tests_file,
    run_workspace_jit, view_source,
};

type TestRes = Result<(), Box<dyn Error>>;
static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_cov_ws_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn write(&self, rel: &str, text: &str) -> Result<PathBuf, Box<dyn Error>> {
        let p = self.0.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&p, text)?;
        Ok(p)
    }
}

impl Drop for TempPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn view_disk(path: &Path) -> Result<zed_driver::ViewOutput, Box<dyn Error>> {
    let text = fs::read_to_string(path)?;
    Ok(view_source(
        &path.display().to_string(),
        &text,
        &ViewOptions::default(),
    )?)
}

fn ed(hash: &str, dry_run: bool, op: EditOp) -> EditOptions {
    EditOptions {
        expect_hash: hash.to_owned(),
        dry_run,
        force: false,
        op,
    }
}

fn ren(old: &str, new: &str) -> EditOp {
    EditOp::Rename {
        old: old.to_owned(),
        new: new.to_owned(),
    }
}

fn addp(func: &str, name: &str, ty: &str, def: &str) -> EditOp {
    EditOp::AddParam {
        func: func.to_owned(),
        param_name: name.to_owned(),
        param_type: ty.to_owned(),
        default_expr: def.to_owned(),
    }
}

#[test]
fn agent_query_ws_and_render_cover_all_modes_and_port_forms() -> TestRes {
    let pkg = TempPkg::new("query_ws")?;
    pkg.write(
        "zed.manifest",
        "version = \"0.1.0\";\ngrants = \"main: stdio;\";\n",
    )?;
    pkg.write(
        "lib.zed",
        "\
struct Pt { x: int }
Pt.norm() -> int = this.x;
add_op(a: int, b: int) -> int = priv_fn(a) + b;
local priv_fn(x: int) -> int = x;
",
    )?;
    let main_p = pkg.write(
        "main.zed",
        "\
import lib.{Pt, add_op};
local helper(n: int) -> int = n + 1;
use_pt(p: Pt) -> int = {
    local let v = match p { Pt(x:) -> x };
    p.norm() + (1 ~add_op~ 2) + helper(v)
};
main() -> int = {
    stdout <- \"hi\\n\";
    use_pt(Pt(x: 5))
};
",
    )?;
    let ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );

    let viewed = view_disk(&main_p)?;
    let main_h = viewed
        .decls
        .iter()
        .find(|d| d.name == "use_pt")
        .ok_or("missing use_pt decl")?
        .short_handle
        .clone();
    assert_eq!(
        query_file(&main_p, &QueryMode::Handle(main_h))?.hits.len(),
        1
    );

    let q_pt = query_file(&main_p, &QueryMode::Refs("Pt".to_owned()))?;
    assert!(q_pt.hits.iter().any(|h| h.kind == "type_ref"));
    assert!(q_pt.hits.iter().any(|h| h.kind == "pat_ref"));
    assert!(
        !query_file(&main_p, &QueryMode::Refs("Pt.norm".to_owned()))?
            .hits
            .is_empty()
    );
    assert!(
        !query_file(&main_p, &QueryMode::Refs("add_op".to_owned()))?
            .hits
            .is_empty()
    );

    let q_calls = query_file(&main_p, &QueryMode::Calls("use_pt".to_owned()))?;
    assert!(q_calls.hits.iter().any(|h| h.kind == "outgoing_call"));
    assert!(
        !query_file(&main_p, &QueryMode::UsesPort("stdout".to_owned()))?
            .hits
            .is_empty()
    );

    let sf_src = "\
f(x: int, a: Any) -> int = {
    local let y = match x { z -> z };
    let _ = a.stdout;
    y
};
g() -> int = {
    let _ = io.stdout;
    1
};
";
    let q_sf_port = query_source("sf.zed", sf_src, &QueryMode::UsesPort("stdout".to_owned()))?;
    assert!(
        q_sf_port
            .hits
            .iter()
            .any(|h| h.enclosing_decl.as_deref() == Some("g"))
    );
    assert!(
        !q_sf_port
            .hits
            .iter()
            .any(|h| h.enclosing_decl.as_deref() == Some("f"))
    );
    assert!(
        !query_source("sf.zed", sf_src, &QueryMode::Refs("z".to_owned()))?
            .hits
            .is_empty()
    );
    Ok(())
}

#[test]
fn workspace_edit_siblings_capture_and_single_file_edit_edges() -> TestRes {
    let pkg = TempPkg::new("edit_sib")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write("vendor/sub/zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write("vendor/sub/ign.zed", "z() -> int = 0;\n")?;
    pkg.write("nested/extra.zed", "e() -> int = 1;\n")?;
    let base_p = pkg.write(
        "base.zed",
        "\
struct Base { x: int }
Base.scale(k: int) -> int = this.x * k;
helper(a: int) -> int = a + 1;
op2(a: int, b: int) -> int = a + b;
val = 10;
",
    )?;
    let use_p = pkg.write(
        "use_all.zed",
        "\
import base.{Base, helper, op2, val};
import base as bmod;
struct Sub {
    import Base,
    y: int
}
take(val: int) -> int = val;
run(b: Base) -> int = {
    local let rec = { val: };
    local let c = take(val:);
    local let m = match b { Base(x:) -> x };
    rec.val + c + m + b.scale(2) + bmod.helper(1) + (1 ~op2~ 2) + 5.helper
};
",
    )?;

    // 1. Hash mismatch, dry-run, and compile-failed rollback in workspace.
    assert!(edit_file(&base_p, &ed("0000", true, ren("helper", "helper2"))).is_err());
    let v0 = view_disk(&base_p)?;
    let dry = edit_file(&base_p, &ed(&v0.unit_hash, true, ren("helper", "helper2")))?;
    assert!(!dry.written && dry.dry_run);
    let val_h = v0
        .decls
        .iter()
        .find(|d| d.name == "val")
        .ok_or("missing val")?
        .short_handle
        .clone();
    let bad_rep = EditOp::ReplaceDecl {
        name: val_h,
        body: "val = \"broken\";".to_owned(),
    };
    assert!(edit_file(&base_p, &ed(&v0.unit_hash, false, bad_rep)).is_err());

    // 2. Sibling `--add-param` rejects infix call in sibling.
    assert!(
        edit_file(
            &base_p,
            &ed(&v0.unit_hash, false, addp("op2", "c", "int", "0"))
        )
        .is_err()
    );

    // 3. Workspace `--rename Base -> BaseV2` updates type, pattern, StructField::Import, selective import.
    edit_file(
        &base_p,
        &ed(&view_disk(&base_p)?.unit_hash, false, ren("Base", "BaseV2")),
    )?;
    let use_txt = fs::read_to_string(&use_p)?;
    assert!(use_txt.contains("import BaseV2") && use_txt.contains("BaseV2(x:)"));

    // 4. Workspace `--rename val -> val2` expands record & call puns in sibling.
    edit_file(
        &base_p,
        &ed(&view_disk(&base_p)?.unit_hash, false, ren("val", "val2")),
    )?;
    assert!(fs::read_to_string(&use_p)?.contains("val: val2"));

    // 5. Workspace `--rename BaseV2.scale -> scale2`.
    edit_file(
        &base_p,
        &ed(
            &view_disk(&base_p)?.unit_hash,
            false,
            ren("BaseV2.scale", "scale2"),
        ),
    )?;
    assert!(fs::read_to_string(&use_p)?.contains(".scale2(2)"));

    // 6. Sibling rename capture rejection when sibling shadows the new name.
    pkg.write(
        "cap.zed",
        "import base.{helper};\nc() -> int = { let clash = 0; helper(clash) };\n",
    )?;
    assert!(
        edit_file(
            &base_p,
            &ed(
                &view_disk(&base_p)?.unit_hash,
                false,
                ren("helper", "clash")
            )
        )
        .is_err()
    );

    // 7. Single-file edit edges: method/struct-import/infix rename, collision, invalid name, zero-arg add-param.
    let sf = "\
struct B { x: int }
struct S { import B, y: int }
B.m(k: int) -> int = this.x + k;
op(a: int, b: int) -> int = a + b;
z() -> int = 1;
main(b: B) -> int = b.m(1) + (1 ~op~ 2) + z();
";
    let h = view_source("e.zed", sf, &ViewOptions::default())?.unit_hash;
    assert!(
        edit_source("e.zed", sf, &ed(&h, true, ren("B", "B2")))?
            .formatted
            .contains("import B2")
    );
    assert!(
        edit_source("e.zed", sf, &ed(&h, true, ren("B.m", "m2")))?
            .formatted
            .contains("B.m2")
    );
    assert!(
        edit_source("e.zed", sf, &ed(&h, true, ren("op", "op2")))?
            .formatted
            .contains("~op2~")
    );
    assert!(
        edit_source("e.zed", sf, &ed(&h, true, addp("z", "p", "int", "3")))?
            .formatted
            .contains("z(3)")
    );
    assert!(edit_source("e.zed", sf, &ed(&h, true, ren("z", "main"))).is_err());
    assert!(edit_source("e.zed", sf, &ed(&h, true, ren("missing_sym", "x2"))).is_err());
    assert!(edit_source("e.zed", sf, &ed(&h, true, ren("1bad.m", "m2"))).is_err());
    assert!(
        edit_source(
            "e.zed",
            sf,
            &ed(&h, true, addp("no_such_fn", "p", "int", "0"))
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn linker_shims_prelude_method_overloads_handles_and_test_runner_edges() -> TestRes {
    let pkg = TempPkg::new("shims_extra")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write(
        "m1.zed",
        "\
struct Box { v: int }
Box.fmt(k: int) -> int = this.v + k;
fmt(x: int) -> int = x + 10;
local _, kept = (1, 2);
typed_b: int = kept + 7;
run_abs() -> int = abs(-7);
",
    )?;
    let main_p = pkg.write(
        "main.zed",
        "\
import m1.{Box, fmt, run_abs, typed_b};
main() -> int = Box(v: 3).fmt(4) + fmt(5) + run_abs() + typed_b;
",
    )?;
    let out = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.canonical, "int:38");

    // Multi-unit test runner with ZERO tests returns empty report cleanly.
    let empty_rep = run_tests_file(&main_p, &RunConfig::default())?;
    assert_eq!((empty_rep.passed, empty_rep.failed), (0, 0));

    // Struct interface fingerprint with `local` field + `import Base(A: int, str)`.
    let gen_src = "\
struct Base(A, B) { x: A, y: B }
struct Sub {
    local secret: int,
    import Base(A: int, bool),
    z: bool = true
}
";
    let u = compile_source("gen_fp.zed", gen_src, CompileConfig::default())?;
    let sf = u.sources.get(u.file_id).ok_or("missing source file")?;
    let decls = extract_decl_entries(
        &u.staged.parsed.arena,
        &u.staged.parsed.top_decls,
        &u.interner,
        sf,
        gen_src.len(),
    );
    assert!(!module_interface_fingerprint(&decls).is_empty());

    // Multi-unit compile check for `StructField::Import` with type args.
    pkg.write("gbase.zed", "struct GBase(T) { x: int }\n")?;
    let gmain = pkg.write(
        "gmain.zed",
        "import gbase.{GBase};\nstruct GSub { import GBase(int), y: int }\nmain() -> int = GSub(x: 3, y: 4).x;\n",
    )?;
    let gws = compile_workspace_file(&gmain, PackageConfig::default())?;
    assert!(
        !gws.has_errors(),
        "{}",
        gws.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}
