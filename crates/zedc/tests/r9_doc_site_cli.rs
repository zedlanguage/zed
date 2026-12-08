//! End-to-end CLI binary tests for `zedc doc <path> [--out <dir>] [--test]
//! [--json] [--document-private] [--strict-links] [--dot-assign]` (`R9-04c`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

type TestRes = Result<(), Box<dyn Error>>;

static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zedc-doc-cli-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    let _ = fs::create_dir_all(&d);
    d
}

fn run_zedc(args: &[&str]) -> Result<std::process::Output, Box<dyn Error>> {
    Ok(Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args(args)
        .output()?)
}

#[test]
fn cli_doc_workspace_site_test_json_and_private_flags() -> TestRes {
    let root = tmp_dir("ws");
    let src_dir = root.join("src");
    fs::create_dir_all(&src_dir)?;
    fs::write(
        root.join("zed.manifest"),
        "package = \"demo\"\nversion = \"0.1.0\"\n",
    )?;
    fs::write(
        src_dir.join("alpha.zed"),
        "//! Alpha module with $x^2 + y^2$.\n\n\
         /// Doubles [x].\n\
         /// ## Params\n\
         /// - [x]: input integer.\n\
         /// ## Examples\n\
         /// ```\n\
         /// main() -> int = 2 + 2;\n\
         /// ```\n\
         double_it(x: int) -> int = x + x;\n\
         local secret_double(x: int) -> int = x + x;\n",
    )?;
    fs::write(
        src_dir.join("beta.zed"),
        "import alpha.{double_it};\n\
         /// Calls [double_it].\n\
         call_it(n: int) -> int = n;\n",
    )?;

    let out_site = tmp_dir("site");
    let root_s = root.to_string_lossy().into_owned();
    let out_s = out_site.to_string_lossy().into_owned();

    let out1 = run_zedc(&["doc", &root_s, "--test", "--out", &out_s, "--strict-links"])?;
    let plain = String::from_utf8_lossy(&out1.stdout);
    let stderr = String::from_utf8_lossy(&out1.stderr);
    assert!(out1.status.success(), "stdout={plain}\nstderr={stderr}");
    assert!(plain.contains("2 public item(s) across 2 module(s)"));
    assert!(plain.contains("fences_ok=1") && plain.contains("-> site "));
    assert!(!plain.contains("secret_double"));
    assert!(out_site.join("index.html").is_file());
    assert!(out_site.join("modules/demo/alpha.html").is_file());
    assert!(out_site.join("modules/demo/beta.html").is_file());
    assert!(out_site.join("assets/style.css").is_file());
    assert!(out_site.join("assets/search.js").is_file());
    assert!(out_site.join("assets/search_index.json").is_file());

    let out2 = run_zedc(&[
        "doc",
        &root_s,
        "--json",
        "--document-private",
        "--out",
        &out_s,
    ])?;
    let json = String::from_utf8_lossy(&out2.stdout);
    assert!(
        out2.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out2.stderr)
    );
    assert!(json.contains("\"schema\":\"zedc.doc.v1\""));
    assert!(json.contains("\"modules\":2") && json.contains("\"secret_double\""));
    assert!(json.contains("\"files_written\":"));

    // `--strict-links` rejects unresolved cross-link cleanly.
    let bad_file = root.join("src/bad.zed");
    fs::write(&bad_file, "/// Broken [missing_sym].\nf() -> int = 0;\n")?;
    let bad_s = bad_file.to_string_lossy().into_owned();
    let out3 = run_zedc(&["doc", &bad_s, "--out", &out_s, "--strict-links"])?;
    assert!(!out3.status.success());

    let _ = fs::remove_dir_all(&root);
    let _ = fs::remove_dir_all(&out_site);
    Ok(())
}

#[test]
fn cli_doc_private_json_test_dot_assign_and_hidden_helper() -> TestRes {
    let root = tmp_dir("cli_edges");
    let good_file = root.join("alpha.zed");
    fs::write(
        &good_file,
        "/// Doubles [x].\n\
         /// ## Examples\n\
         /// ```\n\
         /// main() -> int = 2 + 2;\n\
         /// ```\n\
         double_it(x: int) -> int = x + x;\n\
         local secret_double(x: int) -> int = x + x;\n",
    )?;
    let bad_file = root.join("bad.zed");
    fs::write(&bad_file, "/// Broken [missing_sym].\nf() -> int = 0;\n")?;
    let good_s = good_file.to_string_lossy().into_owned();
    let bad_s = bad_file.to_string_lossy().into_owned();

    let out4 = run_zedc(&["doc", &good_s, "--document-private"])?;
    assert!(out4.status.success());
    assert!(String::from_utf8_lossy(&out4.stdout).contains("item(s)"));

    let out5 = run_zedc(&["doc", &good_s, "--test", "--json", "--dot-assign"])?;
    assert!(out5.status.success());
    let j5 = String::from_utf8_lossy(&out5.stdout);
    assert!(j5.contains("\"fences_ok\":1") && j5.contains("\"links_checked\":"));

    let out6 = run_zedc(&["doc", &bad_s, "--test"])?;
    assert!(!out6.status.success());

    // Direct check of `bench_a9_has_doc_hidden` on annotated (`@docHidden` and `@inline`) decls.
    let mut interner = zed_intern::Interner::new();
    let ann_src = "@docHidden\nhidden() -> int = 1;\n@inline\nshown() -> int = 2;\n";
    let parsed = zed_syntax::parse_module(zed_span::FileId(0), ann_src, &mut interner);
    assert!(zedc::bench_a9_has_doc_hidden(
        &parsed.arena,
        parsed.top_decls[0],
        &interner
    ));
    assert!(!zedc::bench_a9_has_doc_hidden(
        &parsed.arena,
        parsed.top_decls[1],
        &interner
    ));

    let _ = fs::remove_dir_all(&root);
    Ok(())
}
