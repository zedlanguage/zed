//! End-to-end regressions for overloaded prelude forwarding shims,
//! workspace-aware local semantic edits on importing units, callee/handle
//! precision in sibling edits, and reverse-capture protection on sibling
//! renames.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    EditOp, EditOptions, PackageConfig, RunConfig, ViewMode, ViewOptions, edit_file,
    hash_source_hex, run_workspace_jit, view_source,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-ws-edit-reg-{tag}-{}-{seq}",
            std::process::id()
        ));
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
fn overloaded_prelude_shims_preserve_all_overloads() -> TestRes {
    // 1. Entry unit shadows `square`, forcing prelude `square` in `helper.zed` to
    //    mangle to `__zed_prel_square`. Whole-unit `import box_ext;` adds `Box.square`
    //    as a UFCS candidate alongside prelude `square`, synthesizing `__zed_ov0_square`
    //    which must preserve BOTH `square(x: int)` and `square(x: f64)` plus `Box.square`.
    let pkg = TempPkg::new("prel_ov")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write(
        "box_ext.zed",
        "struct Box { v: int }\nBox.square() -> int = this.v * 10;\n",
    )?;
    pkg.write(
        "helper.zed",
        "\
import box_ext;
run_box(b: box_ext.Box) -> f64 = 2.5.square() + (if 3.square() == 9 && b.square() == 40 { 0.0 } else { 1.0 });
",
    )?;
    let main_p = pkg.write(
        "main.zed",
        "\
import box_ext.{Box};
import helper.{run_box};
square(s: Utf8String) -> Utf8String = s;
main() -> f64 = if square(\"hi\") == \"hi\" { run_box(Box(v: 4)) } else { 0.0 };
",
    )?;
    let out = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.canonical, format!("f64:{:#018x}", 6.25_f64.to_bits()));

    // 2. Same cross-unit UFCS shim path for 4-overload prelude `identity`
    //    (`int`, `bool`, `f64`, `Utf8String`) alongside `Tag.identity`.
    let id_pkg = TempPkg::new("prel_ov_id")?;
    id_pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    id_pkg.write(
        "tag_ext.zed",
        "struct Tag { v: int }\nTag.identity() -> int = this.v;\n",
    )?;
    id_pkg.write(
        "use_id.zed",
        "\
import tag_ext;
run_id(t: tag_ext.Tag) -> f64 = 2.5.identity() + (if 7.identity() == 7 && true.identity() && \"ok\".identity() == \"ok\" && t.identity() == 4 { 0.0 } else { 1.0 });
",
    )?;
    let id_main = id_pkg.write(
        "main.zed",
        "\
import tag_ext.{Tag};
import use_id.{run_id};
identity(a: int, b: int) -> int = a + b;
main() -> f64 = if identity(1, 2) == 3 { run_id(Tag(v: 4)) } else { 0.0 };
",
    )?;
    let out_id = run_workspace_jit(
        &id_main,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out_id.canonical, format!("f64:{:#018x}", 2.5_f64.to_bits()));
    Ok(())
}

#[test]
fn package_edit_on_unit_with_imports_updates_ufcs_and_methods() -> TestRes {
    // 1. Unary UFCS field (`Point(x: 3).norm`) with imported struct `Point`.
    let pkg = TempPkg::new("imp_ufcs")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write("geom.zed", "struct Point { x: int }\n")?;
    let main_src = "\
import geom.{Point};
norm(p: Point) -> int = p.x;
main() -> int = Point(x: 3).norm;
";
    let main_p = pkg.write("main.zed", main_src)?;

    let ren = edit_file(
        &main_p,
        &EditOptions {
            expect_hash: hash_source_hex(main_src),
            op: EditOp::Rename {
                old: "norm".to_owned(),
                new: "mag".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(ren.formatted.contains("mag(p: Point)"));
    assert!(ren.formatted.contains("Point(x: 3).mag"));
    let out = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.canonical, "int:3");

    let ap = edit_file(
        &main_p,
        &EditOptions {
            expect_hash: ren.new_hash,
            op: EditOp::AddParam {
                func: "mag".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "1".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(ap.formatted.contains("mag(p: Point, k: int)"));
    assert!(ap.formatted.contains("Point(x: 3).mag(1)"));
    let out2 = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out2.canonical, "int:3");

    // 2. Method (`Point.norm()`) on imported struct `Point`.
    let m_src = "\
import geom.{Point};
Point.norm() -> int = this.x;
main() -> int = Point(x: 3).norm();
";
    let m_p = pkg.write("meth.zed", m_src)?;
    let m_ren = edit_file(
        &m_p,
        &EditOptions {
            expect_hash: hash_source_hex(m_src),
            op: EditOp::Rename {
                old: "Point.norm".to_owned(),
                new: "mag".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(
        m_ren.formatted.contains("Point.mag -> int"),
        "{}",
        m_ren.formatted
    );
    assert!(
        m_ren.formatted.contains("Point(x: 3).mag()"),
        "{}",
        m_ren.formatted
    );
    let m_ap = edit_file(
        &m_p,
        &EditOptions {
            expect_hash: m_ren.new_hash,
            op: EditOp::AddParam {
                func: "Point.mag".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "1".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(m_ap.formatted.contains("Point.mag(k: int)"));
    assert!(m_ap.formatted.contains("Point(x: 3).mag(1)"));
    let out_m = run_workspace_jit(&m_p, PackageConfig::default(), &RunConfig::default(), None)?;
    assert_eq!(out_m.canonical, "int:3");

    // 3. Local overload alongside imported overload: renaming local `tag` does not touch `lib.tag`.
    pkg.write("lib.zed", "tag(x: int) -> int = x + 100;\n")?;
    let mix_src = "\
import lib.{tag};
tag(s: Utf8String) -> int = 1;
main() -> int = tag(5) + tag(\"a\");
";
    let mix_p = pkg.write("mix.zed", mix_src)?;
    let mix_ren = edit_file(
        &mix_p,
        &EditOptions {
            expect_hash: hash_source_hex(mix_src),
            op: EditOp::Rename {
                old: "tag".to_owned(),
                new: "tag_str".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(mix_ren.formatted.contains("tag(5)"));
    assert!(mix_ren.formatted.contains("tag_str(\"a\")"));
    let out_mix = run_workspace_jit(
        &mix_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out_mix.canonical, "int:106");
    Ok(())
}

#[test]
fn sibling_edit_disambiguates_callee_and_overload_handle() -> TestRes {
    // 1. Sibling has local `Pt.foo()` alongside imported `lib.foo(x: int)`.
    let pkg = TempPkg::new("sib_disamb")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let lib_src = "foo(x: int) -> int = x + 1;\n";
    let lib_p = pkg.write("lib.zed", lib_src)?;
    let main_p = pkg.write(
        "main.zed",
        "\
import lib.{foo};
struct Pt { v: int }
Pt.foo() -> int = this.v;
main() -> int = 10.foo() + Pt(v: 5).foo();
",
    )?;

    let ren = edit_file(
        &lib_p,
        &EditOptions {
            expect_hash: hash_source_hex(lib_src),
            op: EditOp::Rename {
                old: "foo".to_owned(),
                new: "bar".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    let main_after_ren = fs::read_to_string(&main_p)?;
    assert!(main_after_ren.contains("10.bar()"), "{main_after_ren}");
    assert!(
        main_after_ren.contains("Pt(v: 5).foo()"),
        "{main_after_ren}"
    );
    let out1 = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out1.canonical, "int:16");

    let _ap = edit_file(
        &lib_p,
        &EditOptions {
            expect_hash: ren.new_hash,
            op: EditOp::AddParam {
                func: "bar".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "1".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    let main_after_ap = fs::read_to_string(&main_p)?;
    assert!(main_after_ap.contains("10.bar(1)"), "{main_after_ap}");
    assert!(main_after_ap.contains("Pt(v: 5).foo()"), "{main_after_ap}");
    let out2 = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out2.canonical, "int:16");

    // 2. Sibling calls overloaded `scale(x: f64)` and `scale(x: int)`; `--add-param #h1`
    //    targeting only `scale(x: int)` must not corrupt `scale(2.5)`.
    let ov_pkg = TempPkg::new("sib_ov_handle")?;
    ov_pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let ov_lib_src = "\
scale(x: int) -> int = x * 2;
scale(x: f64) -> f64 = x * 2.0;
";
    let ov_lib_p = ov_pkg.write("lib.zed", ov_lib_src)?;
    let ov_main_p = ov_pkg.write(
        "main.zed",
        "\
import lib.{scale};
use_i() -> int = scale(4);
main() -> f64 = scale(2.5) + (if use_i() == 8 { 0.0 } else { 1.0 });
",
    )?;
    let view = view_source(
        "lib.zed",
        ov_lib_src,
        &ViewOptions {
            mode: ViewMode::Outline,
            handles: true,
        },
    )?;
    let int_handle = view
        .decls
        .iter()
        .find(|d| d.name == "scale" && d.signature.contains("x: int"))
        .ok_or("missing int scale handle")?
        .short_handle
        .clone();
    let _ov_ap = edit_file(
        &ov_lib_p,
        &EditOptions {
            expect_hash: hash_source_hex(ov_lib_src),
            op: EditOp::AddParam {
                func: int_handle,
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "1".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    let ov_main_after = fs::read_to_string(&ov_main_p)?;
    assert!(ov_main_after.contains("scale(4, 1)"), "{ov_main_after}");
    assert!(ov_main_after.contains("scale(2.5)"), "{ov_main_after}");
    let out_ov = run_workspace_jit(
        &ov_main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out_ov.canonical, format!("f64:{:#018x}", 5.0_f64.to_bits()));
    Ok(())
}

#[test]
fn sibling_rename_rejects_reverse_capture_of_existing_refs() -> TestRes {
    // 1. Reverse capture of existing prelude `square(3)` call in sibling.
    let pkg = TempPkg::new("sib_revcap")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let lib_src = "foo(x: int) -> int = x + 100;\n";
    let lib_p = pkg.write("lib.zed", lib_src)?;
    let main_p = pkg.write(
        "main.zed",
        "import lib.{foo};\nmain() -> int = foo(1) + square(3);\n",
    )?;
    let err = edit_file(
        &lib_p,
        &EditOptions {
            expect_hash: hash_source_hex(lib_src),
            op: EditOp::Rename {
                old: "foo".to_owned(),
                new: "square".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    );
    assert!(err.is_err(), "expected reverse-capture error, got {err:?}");
    let out = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.canonical, "int:110");

    // 2. Reverse capture of existing type-only and pattern-only `Pair` in sibling.
    let t_pkg = TempPkg::new("sib_revcap_ty")?;
    t_pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let t_lib_src = "struct Alpha { x: int }\n";
    let t_lib_p = t_pkg.write("lib.zed", t_lib_src)?;
    let t_opts = EditOptions {
        expect_hash: hash_source_hex(t_lib_src),
        op: EditOp::Rename {
            old: "Alpha".to_owned(),
            new: "Pair".to_owned(),
        },
        dry_run: false,
        force: false,
    };
    t_pkg.write(
        "main.zed",
        "import lib.{Alpha};\nuse_pair(p: Pair) -> Pair = p;\nmain() -> int = Alpha(x: 1).x;\n",
    )?;
    let t_err = edit_file(&t_lib_p, &t_opts)
        .err()
        .ok_or("expected type capture")?;
    assert!(t_err.to_string().contains("existing type"), "{t_err}");
    t_pkg.write(
        "main.zed",
        "import lib.{Alpha};\nmatch_p(x: Any) -> int = match x { Pair(first:, second:) -> first + second, _ -> 0 };\nmain() -> int = Alpha(x: 1).x;\n",
    )?;
    let p_err = edit_file(&t_lib_p, &t_opts)
        .err()
        .ok_or("expected pat capture")?;
    assert!(p_err.to_string().contains("existing pattern"), "{p_err}");

    // 3. Non-capturing struct field `o.inc2` in sibling must still allow `inc -> inc2`.
    let f_pkg = TempPkg::new("sib_field_ok")?;
    f_pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let f_lib_src = "inc(x: int) -> int = x + 1;\n";
    let f_lib_p = f_pkg.write("lib.zed", f_lib_src)?;
    let f_main_p = f_pkg.write(
        "main.zed",
        "\
import lib.{inc};
struct Obj { inc2: int }
main() -> int = inc(1) + Obj(inc2: 5).inc2;
",
    )?;
    let _ok = edit_file(
        &f_lib_p,
        &EditOptions {
            expect_hash: hash_source_hex(f_lib_src),
            op: EditOp::Rename {
                old: "inc".to_owned(),
                new: "inc2".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    let out_ok = run_workspace_jit(
        &f_main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out_ok.canonical, "int:7");
    Ok(())
}
