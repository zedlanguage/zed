//! Real `zedc` CLI binary end-to-end integration tests for `R9-04c` `A9` + `C1` + `C2`:
//! all 9 newly wired subcommands (`doc`, `diff`, `mcp`, `merge-driver`, `proof`,
//! `abi`, `cover`, `ports`, `kernel`), real `zedc info`, `--c-library`, and all
//! 10 additional CLI flags (`--interp`, `--diff-interp`, `--debug-nan-origin`,
//! `--debug`, `--debug-info`, `--strict`, `--replay-only`, `--only`, `--skip`, `--mutate`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);
impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let s = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zedc-a9-e2e-{tag}-{}-{s}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn zedc_cli_exposes_all_a9_subcommands_info_and_flags_end_to_end() -> TestRes {
    let zedc = env!("CARGO_BIN_EXE_zedc");
    let tmp = TmpDir::new("all")?;

    // 1. `--help` advertises all 9 newly wired subcommands + `info`.
    let help = Command::new(zedc).arg("--help").output()?;
    assert!(help.status.success());
    let help_txt = String::from_utf8(help.stdout)?;
    for sub in [
        "doc",
        "diff",
        "mcp",
        "merge-driver",
        "proof",
        "abi",
        "cover",
        "ports",
        "kernel",
        "info",
    ] {
        assert!(help_txt.contains(sub), "missing `{sub}` in zedc --help");
    }

    // 2. C1: `zedc info` & `zedc info --json` print real version, target, prelude digest, workspace.
    let info = Command::new(zedc).args(["info", "--json"]).output()?;
    assert!(info.status.success());
    let info_s = String::from_utf8(info.stdout)?;
    assert!(
        info_s.contains("\"schema\":\"zedc.info.v1\"")
            && info_s.contains("\"prelude_blake3\":\"")
            && info_s.contains("\"target_triple\":\"")
    );

    // 3. `run --interp`, `run --diff-interp`, `run --debug-nan-origin`, `build --debug`, `--debug-info`, `--strict`, `--c-library`.
    let app = tmp.0.join("app.zed");
    fs::write(
        &app,
        "/// Doubles `x`. See {@link dbl} and {@eval 3 * 7}.\n\
/// ```zed\n\
/// main() -> int = 10 + 5;\n\
/// ```\n\
dbl(x: int) -> int = x + x test { 3 -> 6, 5 -> 10 }\n\
@docHidden\n\
internal_only(x: int) -> int = x;\n\
main() -> int = dbl(21);\n",
    )?;

    let r_interp = Command::new(zedc)
        .args(["run", "--interp"])
        .arg(&app)
        .output()?;
    assert!(r_interp.status.success());
    assert_eq!(String::from_utf8(r_interp.stdout)?.trim(), "42");

    let r_diff = Command::new(zedc)
        .args(["run", "--diff-interp", "--debug-nan-origin"])
        .arg(&app)
        .output()?;
    assert!(r_diff.status.success());
    assert!(String::from_utf8(r_diff.stdout)?.contains("diff-interp OK: int:42"));
    assert!(String::from_utf8(r_diff.stderr)?.contains("nan-origin[debug]: clean finite"));

    let dbg_bin = tmp.0.join("app_dbg");
    let b_dbg = Command::new(zedc)
        .args(["build", "--debug", "--debug-info", "--strict", "-o"])
        .arg(&dbg_bin)
        .arg(&app)
        .output()?;
    assert!(b_dbg.status.success());
    assert!(String::from_utf8(b_dbg.stdout)?.contains("stripped=false"));
    let dbg_run = Command::new(&dbg_bin).output()?;
    assert_eq!(String::from_utf8(dbg_run.stdout)?.trim(), "int:42");

    // C2: `--c-library` fails closed when module has no `@export("c")`, and builds real `.so` + `.h` + `.abi.json` when present.
    let b_clib = Command::new(zedc)
        .args(["build", "--c-library", "--json", "-o"])
        .arg(tmp.0.join("clib_out.so"))
        .arg(&app)
        .output()?;
    assert!(!b_clib.status.success());
    assert!(String::from_utf8(b_clib.stderr)?.contains("c-library"));

    let capi = tmp.0.join("capi.zed");
    fs::write(
        &capi,
        "@export(\"c\")\nadd_i64(a: i32, b: i32) -> i64 = a + b;\nmain() -> int = 0;\n",
    )?;
    let capi_so = tmp.0.join("libcapi.so");
    let b_clib_ok = Command::new(zedc)
        .args(["build", "--c-library", "--json", "-o"])
        .arg(&capi_so)
        .arg(&capi)
        .output()?;
    assert!(
        b_clib_ok.status.success(),
        "c-library build failed: {}",
        String::from_utf8_lossy(&b_clib_ok.stderr)
    );
    let b_clib_json = String::from_utf8(b_clib_ok.stdout)?;
    assert!(
        b_clib_json.contains("\"schema\":\"zedc.c_library.v1\"")
            && b_clib_json.contains("capi_add_i64")
            && capi_so.is_file()
            && tmp.0.join("capi.h").is_file()
            && tmp.0.join("capi.abi.json").is_file()
    );

    // 4. `test --only`, `--skip`, `--mutate`, `proof update|check|inspect`, `test --replay-only`.
    let t_filt = Command::new(zedc)
        .args(["test", "--only", "dbl", "--skip", "[1]"])
        .arg(&app)
        .output()?;
    assert!(t_filt.status.success());
    assert!(String::from_utf8(t_filt.stdout)?.contains("1 passed, 0 failed"));

    let t_mut = Command::new(zedc)
        .args(["test", "--mutate", "--json"])
        .arg(&app)
        .output()?;
    assert!(t_mut.status.success());
    assert!(String::from_utf8(t_mut.stdout)?.contains("\"schema\":\"zedc.mutate.v1\""));

    let p_upd = Command::new(zedc)
        .args(["proof", "update"])
        .arg(&app)
        .output()?;
    assert!(p_upd.status.success());
    let p_chk = Command::new(zedc)
        .args(["proof", "check"])
        .arg(&app)
        .output()?;
    assert!(p_chk.status.success());
    let p_insp = Command::new(zedc)
        .args(["proof", "inspect", "--json"])
        .arg(&app)
        .output()?;
    assert!(p_insp.status.success());
    let t_rep = Command::new(zedc)
        .args(["test", "--replay-only"])
        .arg(&app)
        .output()?;
    assert!(t_rep.status.success());

    // 5. `doc --test`, `abi dump`, `cover`, `ports`, `diff`, `merge-driver`.
    let doc_out = Command::new(zedc)
        .args(["doc", "--test"])
        .arg(&app)
        .output()?;
    assert!(doc_out.status.success());
    let doc_s = String::from_utf8(doc_out.stdout)?;
    assert!(
        doc_s.contains("dbl") && !doc_s.contains("internal_only") && doc_s.contains("fences_ok=1")
    );

    let abi_out = Command::new(zedc)
        .args([
            "abi",
            "dump",
            "--json",
            "--target-abi",
            "sysv-amd64",
            "--std",
            "c11",
        ])
        .arg(&capi)
        .output()?;
    assert!(abi_out.status.success());
    assert!(String::from_utf8(abi_out.stdout)?.contains("\"abi_hash\""));

    let abi_bad = Command::new(zedc)
        .args(["abi", "dump", "--json"])
        .arg(&app)
        .output()?;
    assert!(!abi_bad.status.success());

    let cov_out = Command::new(zedc)
        .args(["cover", "--json"])
        .arg(&app)
        .output()?;
    assert!(cov_out.status.success());
    assert!(String::from_utf8(cov_out.stdout)?.contains("\"schema\":\"zedc.cover.v1\""));

    let ports_out = Command::new(zedc)
        .args(["ports", "--json"])
        .arg(&app)
        .output()?;
    assert!(ports_out.status.success());
    assert!(String::from_utf8(ports_out.stdout)?.contains("\"host_path_leaks\":0"));

    let app_v2 = tmp.0.join("app_v2.zed");
    fs::write(
        &app_v2,
        "dbl(x: int) -> int = x * 2;\nmain() -> int = dbl(21);\n",
    )?;
    let diff_out = Command::new(zedc)
        .args(["diff", "--impact", "--json"])
        .arg(&app)
        .arg(&app_v2)
        .output()?;
    assert!(diff_out.status.success());
    assert!(String::from_utf8(diff_out.stdout)?.contains("\"schema\":\"zedc.diff.v1\""));

    let mb = tmp.0.join("mb.zed");
    let mo = tmp.0.join("mo.zed");
    let mt = tmp.0.join("mt.zed");
    let mout = tmp.0.join("mout.zed");
    fs::write(&mb, "a() -> int = 1;\nb() -> int = 2;\n")?;
    fs::write(&mo, "a() -> int = 10;\nb() -> int = 2;\n")?;
    fs::write(&mt, "a() -> int = 1;\nb() -> int = 20;\n")?;
    let m_res = Command::new(zedc)
        .args(["merge-driver"])
        .arg(&mb)
        .arg(&mo)
        .arg(&mt)
        .args(["-o"])
        .arg(&mout)
        .output()?;
    assert!(m_res.status.success());
    let merged_txt = fs::read_to_string(&mout)?;
    assert!(merged_txt.contains("10") && merged_txt.contains("20"));

    // 6. `mcp --once` and `kernel --once` stdio framing via real subprocess pipes.
    let mut mcp = Command::new(zedc)
        .args(["mcp", "--once"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    if let Some(mut sin) = mcp.stdin.take() {
        writeln!(
            sin,
            "{{\"jsonrpc\":\"2.0\",\"id\":\"1\",\"method\":\"initialize\"}}"
        )?;
    }
    let mcp_out = mcp.wait_with_output()?;
    assert!(mcp_out.status.success());
    assert!(String::from_utf8(mcp_out.stdout)?.contains("\"server\":\"zedc-mcp\""));

    let mut kern = Command::new(zedc)
        .args(["kernel", "--once", "--dot-assign"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    if let Some(mut sin) = kern.stdin.take() {
        writeln!(
            sin,
            "{{\"msg_type\":\"execute_request\",\"code\":\"6 * 7\"}}"
        )?;
    }
    let kern_out = kern.wait_with_output()?;
    assert!(kern_out.status.success());
    assert!(String::from_utf8(kern_out.stdout)?.contains("\"value\":\"42\""));

    Ok(())
}
