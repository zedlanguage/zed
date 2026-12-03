//! Additional edge-case coverage tests for workspace queries, sibling edits,
//! overload shims, method test tables, and size reports.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    EditOp, EditOptions, OracleConfig, PackageConfig, QueryMode, RunConfig, ViewOptions, edit_file,
    edit_source, query_file, run_tests_source, run_workspace_jit, size_elf_bytes, size_path,
    size_source, verify_differential, verify_native_parity, view_source,
};

type TestRes = Result<(), Box<dyn Error>>;
static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_cov2_{tag}_{}_{id}", std::process::id()));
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

fn hash_of(path: &Path) -> Result<String, Box<dyn Error>> {
    let text = fs::read_to_string(path)?;
    Ok(view_source(&path.display().to_string(), &text, &ViewOptions::default())?.unit_hash)
}

fn ed(hash: &str, dry_run: bool, force: bool, op: EditOp) -> EditOptions {
    EditOptions {
        expect_hash: hash.to_owned(),
        dry_run,
        force,
        op,
    }
}

#[test]
fn query_ws_fallback_ufcs_port_ref_and_size_file_edges() -> TestRes {
    let pkg = TempPkg::new("qws2")?;
    pkg.write(
        "zed.manifest",
        "version = \"0.1.0\";\ngrants = \"main: stdio;\";\n",
    )?;
    pkg.write("lib.zed", "inc(x: int) -> int = x + 1;\n")?;
    let main_p = pkg.write(
        "main.zed",
        "\
import lib.{inc};
stdout <- \"top\";
f(m: int) -> int = {
    _ = m::stdout;
    5.inc
};
bad() -> int = true;
",
    )?;
    let q_ufcs = query_file(&main_p, &QueryMode::Refs("inc".to_owned()))?;
    assert!(!q_ufcs.hits.is_empty());
    let q_port = query_file(&main_p, &QueryMode::UsesPort("stdout".to_owned()))?;
    assert!(q_port.hits.iter().any(|h| h.kind == "port_push"));
    assert!(q_port.hits.iter().any(|h| h.kind == "port_ref"));

    // Multi-unit file with unresolved import triggers `query_workspace_file` fallback to `query_source`.
    let bad_p = pkg.write(
        "bad.zed",
        "import nonexistent_mod.{x};\nlocal k() -> int = 1;\n",
    )?;
    let q_fb = query_file(&bad_p, &QueryMode::Refs("k".to_owned()))?;
    assert!(!q_fb.hits.is_empty());

    // Multi-unit `size_file` exercises workspace sizing path.
    let ok_p = pkg.write("ok.zed", "import lib.{inc};\nmain() -> int = inc(41);\n")?;
    let sz = size_path(&ok_p)?;
    assert!(sz.total_bytes > 0);
    Ok(())
}

#[test]
fn sibling_method_receiver_zero_arg_ufcs_overloads_and_verify_edges() -> TestRes {
    let pkg = TempPkg::new("sib2")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let base_p = pkg.write(
        "base.zed",
        "\
struct Base { x: int }
local priv_fn(x: int) -> int = x;
zero() -> int = priv_fn(1);
add2(a: int, b: int) -> int = a + b;
ov(x: int) -> int = x;
ov(x: bool) -> int = 1;
",
    )?;
    let sib_p = pkg.write(
        "sib.zed",
        "\
import base.{Base, zero, add2, ov};
Base.ext() -> int = this.x + 1;
use_all(b: Base) -> int = b.ext() + zero() + 1.add2(2) + ov(3) + ov(true);
",
    )?;
    let other_p = pkg.write("other.zed", "import base.{zero};\nk() -> int = zero();\n")?;
    let _ = other_p;

    // 1. Local symbol rename in workspace skips sibling scan (`!is_exported_symbol`).
    edit_file(
        &base_p,
        &ed(
            &hash_of(&base_p)?,
            false,
            false,
            EditOp::Rename {
                old: "priv_fn".to_owned(),
                new: "priv_fn2".to_owned(),
            },
        ),
    )?;
    assert!(fs::read_to_string(&base_p)?.contains("priv_fn2"));

    // 2. Rename `Base -> BaseV2` updates sibling `Decl::Method` receiver `Base.ext`.
    edit_file(
        &base_p,
        &ed(
            &hash_of(&base_p)?,
            false,
            false,
            EditOp::Rename {
                old: "Base".to_owned(),
                new: "BaseV2".to_owned(),
            },
        ),
    )?;
    assert!(fs::read_to_string(&sib_p)?.contains("BaseV2.ext"));

    // 3. AddParam on 0-arg `zero` and 2-arg UFCS `add2` updates sibling call sites.
    edit_file(
        &base_p,
        &ed(
            &hash_of(&base_p)?,
            false,
            false,
            EditOp::AddParam {
                func: "zero".to_owned(),
                param_name: "p".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "7".to_owned(),
            },
        ),
    )?;
    assert!(fs::read_to_string(&sib_p)?.contains("zero(7)"));
    edit_file(
        &base_p,
        &ed(
            &hash_of(&base_p)?,
            false,
            false,
            EditOp::AddParam {
                func: "add2".to_owned(),
                param_name: "c".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "9".to_owned(),
            },
        ),
    )?;
    assert!(fs::read_to_string(&sib_p)?.contains("1.add2(2, 9)"));

    // 4. Rename overloaded `ov -> ov2` across workspace hits `Resolution::Overload`.
    edit_file(
        &base_p,
        &ed(
            &hash_of(&base_p)?,
            false,
            false,
            EditOp::Rename {
                old: "ov".to_owned(),
                new: "ov2".to_owned(),
            },
        ),
    )?;
    assert!(fs::read_to_string(&sib_p)?.contains("ov2(3)"));

    // 5. Workspace ReplaceDecl introducing a type error in `base.zed` triggers `checked_ws` rollback.
    let v_base = view_source(
        &base_p.display().to_string(),
        &fs::read_to_string(&base_p)?,
        &ViewOptions::default(),
    )?;
    let zero_h = v_base
        .decls
        .iter()
        .find(|d| d.name == "zero")
        .ok_or("missing zero")?
        .short_handle
        .clone();
    assert!(
        edit_file(
            &base_p,
            &ed(
                &v_base.unit_hash,
                false,
                false,
                EditOp::ReplaceDecl {
                    name: zero_h,
                    body: "zero(p: int) -> int = true;".to_owned(),
                },
            ),
        )
        .is_err()
    );

    // 6. Single-file verify/ops/param edges: struct collision, method collision, overload rename,
    // zero-arg UFCS rename, paren-less zero-arg method AddParam, Pat::Name match.
    let sf = "\
struct A { x: int }
struct B { y: int }
A.m() -> int = this.x;
A.m2() -> int = this.x + 1;
A.val -> int = this.x;
inc(x: int) -> int = x + 1;
ov(x: int) -> int = x;
ov(x: bool) -> int = 1;
main(a: A) -> int = a.m() + a.m2() + a.val + 5.inc + ov(1) + ov(true);
";
    let h = view_source("sf.zed", sf, &ViewOptions::default())?.unit_hash;
    assert!(
        edit_source(
            "sf.zed",
            sf,
            &ed(
                &h,
                true,
                false,
                EditOp::Rename {
                    old: "A".to_owned(),
                    new: "B".to_owned()
                }
            )
        )
        .is_err()
    );
    assert!(
        edit_source(
            "sf.zed",
            sf,
            &ed(
                &h,
                true,
                false,
                EditOp::Rename {
                    old: "A.m".to_owned(),
                    new: "m2".to_owned()
                }
            )
        )
        .is_err()
    );
    assert!(
        edit_source(
            "sf.zed",
            sf,
            &ed(
                &h,
                true,
                false,
                EditOp::Rename {
                    old: "ov".to_owned(),
                    new: "ov2".to_owned()
                }
            )
        )?
        .formatted
        .contains("ov2(1)")
    );
    assert!(
        edit_source(
            "sf.zed",
            sf,
            &ed(
                &h,
                true,
                false,
                EditOp::Rename {
                    old: "inc".to_owned(),
                    new: "inc2".to_owned()
                }
            )
        )?
        .formatted
        .contains("5.inc2")
    );
    assert!(
        edit_source(
            "sf.zed",
            sf,
            &ed(
                &h,
                true,
                false,
                EditOp::AddParam {
                    func: "A.val".to_owned(),
                    param_name: "k".to_owned(),
                    param_type: "int".to_owned(),
                    default_expr: "1".to_owned(),
                },
            )
        )?
        .formatted
        .contains("A.val(k: int)")
    );
    Ok(())
}

#[test]
fn shims_zero_arg_method_annotated_fn_and_method_test_edges() -> TestRes {
    let pkg = TempPkg::new("shims2")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write(
        "m1.zed",
        "\
struct Box { v: int }
Box.zero() -> int = this.v;
@pure
zero(x: int) -> int = x + 10;
",
    )?;
    let main_p = pkg.write(
        "main.zed",
        "\
import m1.{Box, zero};
main() -> int = Box(v: 3).zero() + zero(5);
",
    )?;
    let out = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.canonical, "int:18");

    // Single-file method test table with extra param & fallback non-tuple input.
    let mtest = "\
struct P { x: int }
P.bump(d: int = 1) -> int = this.x + d
test { P(x: 4) -> 5, (P(x: 4), 3) -> 7 }
";
    let rep = run_tests_source("mtest.zed", mtest, &RunConfig::default())?;
    assert_eq!((rep.passed, rep.failed), (2, 0));

    // Collision with `__zed_test_actual_0` + prelude call hits retry & prelude-skip in `test_runner`.
    let coll = "\
__zed_test_actual_0() -> int = 0;
inc(x: int) -> int = clamp(x + 1, 0, 10)
test { 1 -> 2, 20 -> 10 }
";
    let rep2 = run_tests_source("coll.zed", coll, &RunConfig::default())?;
    assert_eq!((rep2.passed, rep2.failed), (2, 0));

    // Multi-unit method on shadowed prelude type hits prelude-type receiver fallback in `unit_link_shims`.
    pkg.write("shad.zed", "struct Pair { z: int }\n")?;
    let prel_p = pkg.write(
        "prel_m.zed",
        "import shad;\nPair.tag_num() -> int = 1;\nmain() -> int = 1;\n",
    )?;
    let _ = zed_driver::compile_workspace_file(&prel_p, PackageConfig::default())?;

    // Oracle & size error branches + multi-unit query closure/unresolved edges.
    assert!(
        verify_differential(
            "bad_or",
            "main() -> int = true;\n",
            &OracleConfig::default()
        )
        .is_err()
    );
    assert!(
        verify_native_parity(
            "bad_nat",
            "main() -> int = true;\n",
            &OracleConfig::default()
        )
        .is_err()
    );
    assert!(
        verify_differential("no_m", "f(x: int) -> int = x;\n", &OracleConfig::default()).is_err()
    );
    assert!(size_path(Path::new("/nonexistent_zed_size_file.zed")).is_err());
    assert!(size_source("bad.zed", "main() -> int = true;\n").is_err());
    assert!(size_elf_bytes("bad.elf", b"not-elf").is_err());

    // Workspace `AddParam` on local fn & no-importer exported fn, plus `force: true` edit.
    let ws2 = TempPkg::new("ws_edit_extra")?;
    ws2.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let a_p = ws2.write(
        "a.zed",
        "local lf(x: int) -> int = x;\nloner(x: int) -> int = lf(x) + 1;\nval = 7;\n",
    )?;
    let b_p = ws2.write(
        "b.zed",
        "import a as amod;\nuse_v() -> int = amod.val;\nmain() -> int = ((x: int) -> x)(use_v());\n",
    )?;
    let _ = query_file(&b_p, &QueryMode::Calls("main".to_owned()))?;
    let _ = query_file(&b_p, &QueryMode::Refs("no_such".to_owned()))?;
    let txt_p = ws2.write("extra_note.txt", "loner(x: int) -> int = x + 1;\n")?;
    let _ = edit_file(
        &txt_p,
        &ed(
            &hash_of(&txt_p)?,
            true,
            true,
            EditOp::Rename {
                old: "loner".to_owned(),
                new: "loner2".to_owned(),
            },
        ),
    )?;
    for func in ["lf", "loner"] {
        let op = EditOp::AddParam {
            func: func.to_owned(),
            param_name: "y".to_owned(),
            param_type: "int".to_owned(),
            default_expr: "0".to_owned(),
        };
        edit_file(&a_p, &ed(&hash_of(&a_p)?, false, false, op))?;
    }
    let ren_v = EditOp::Rename {
        old: "val".to_owned(),
        new: "val2".to_owned(),
    };
    edit_file(&a_p, &ed(&hash_of(&a_p)?, false, false, ren_v))?;
    assert!(fs::read_to_string(&b_p)?.contains("amod.val2"));

    // Single-file `edit_source` ReplaceDecl invalid selector & Rename with unresolved method.
    let sf_u = "f(x: int) -> int = x;\ng(a: int) -> int = a.no_such();\n";
    let hu = view_source("u.zed", sf_u, &ViewOptions::default())?.unit_hash;
    assert!(
        edit_source(
            "u.zed",
            sf_u,
            &ed(
                &hu,
                true,
                false,
                EditOp::ReplaceDecl {
                    name: "#ffff".to_owned(),
                    body: "f() -> int = 1;".to_owned(),
                },
            )
        )
        .is_err()
    );
    let _ = edit_source(
        "u.zed",
        sf_u,
        &ed(
            &hu,
            true,
            true,
            EditOp::Rename {
                old: "f".to_owned(),
                new: "f2".to_owned(),
            },
        ),
    )?;
    Ok(())
}
