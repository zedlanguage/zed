//! End-to-end subprocess CLI contract tests for `A2` (`--remarks`, `--deny-warnings`)
//! and `A3` (`zedc inspect --emit clif|vcode <file> [--fn <name>] [--json]`).

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::MAX_STANDALONE_AOT_BYTES;

type TestRes = Result<(), Box<dyn Error>>;
static CLI_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = CLI_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zedc-rem-insp-e2e-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const TAIL_AND_SCALAR_SRC: &str = r#"
add_fast(a: int, b: int) -> int = a + b;

add_f64(a: f64, b: f64) -> f64 = a + b;

sum_tail(n: int, acc: int) -> int =
    if n <= 0 { acc } else { sum_tail(n - 1, acc + n) };

contify_demo(n: int) -> int = {
    local finish = (x: int) -> x + 1;
    if n < 0 { finish(-n) } else { finish(n) }
};

main() -> int = add_fast(sum_tail(100, 0), contify_demo(10));
"#;

#[test]
fn zedc_cli_remarks_and_deny_warnings_and_bit_identical_aot_elf() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("remarks")?;
    let src_file = tmp.0.join("app.zed");
    fs::write(&src_file, TAIL_AND_SCALAR_SRC)?;

    // 1. Default (`--remarks=none`): zero remarks emitted.
    let def_chk = Command::new(bin).arg("check").arg(&src_file).output()?;
    assert!(def_chk.status.success());
    let def_stdout = String::from_utf8_lossy(&def_chk.stdout);
    assert!(!def_stdout.contains("remark["));

    // 2. `--remarks=all --deny-warnings`: emits remarks, passes because Remark != Warning.
    let all_chk = Command::new(bin)
        .args(["check", "--remarks=all", "--deny-warnings"])
        .arg(&src_file)
        .output()?;
    assert!(
        all_chk.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&all_chk.stderr)
    );
    let all_stdout = String::from_utf8_lossy(&all_chk.stdout);
    assert!(all_stdout.contains("remark[R_OPT_TAILCALL]:"));
    assert!(all_stdout.contains("remark[R_OPT_CONTIFY]:"));

    // 3. ANSI cyan + JSON `"severity":"remark"` rendering.
    let ansi_chk = Command::new(bin)
        .args(["check", "--format", "ansi", "--remarks=tailcall"])
        .arg(&src_file)
        .output()?;
    assert!(ansi_chk.status.success());
    assert!(String::from_utf8_lossy(&ansi_chk.stdout).contains("\x1b[36mremark[R_OPT_TAILCALL]"));

    let json_chk = Command::new(bin)
        .args(["check", "--json", "--remarks=all", "--opt", "speed"])
        .arg(&src_file)
        .output()?;
    assert!(json_chk.status.success());
    let json_stdout = String::from_utf8_lossy(&json_chk.stdout);
    assert!(json_stdout.contains("\"severity\":\"remark\""));
    assert!(json_stdout.contains("opt_level: speed"));

    // 4. Negative controls: unknown --remarks rejected; --deny-warnings fails on real warning.
    let bad_rem = Command::new(bin)
        .args(["check", "--remarks=bogus"])
        .arg(&src_file)
        .output()?;
    assert!(!bad_rem.status.success());
    assert!(String::from_utf8_lossy(&bad_rem.stderr).contains("invalid --remarks value"));

    let warn_file = tmp.0.join("warn.zed");
    fs::write(
        &warn_file,
        "main() -> int = (1 + 2) else #divByZero -> 0;\n",
    )?;
    let warn_deny = Command::new(bin)
        .args(["check", "--deny-warnings"])
        .arg(&warn_file)
        .output()?;
    assert!(!warn_deny.status.success());

    // 5. `zedc run --remarks=tailcall`: stdout stays pure program value, stderr carries remarks.
    let run_out = Command::new(bin)
        .args(["run", "--remarks=tailcall", "--deny-warnings"])
        .arg(&src_file)
        .output()?;
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "5061");
    assert!(String::from_utf8_lossy(&run_out.stderr).contains("remark[R_OPT_TAILCALL]:"));

    // 6. `zedc build --strip --remarks=none` vs `--remarks=all`: bit-identical stripped ELF < 1 MB!
    let bin_none = tmp.0.join("app_none");
    let bin_all = tmp.0.join("app_all");
    let b_none = Command::new(bin)
        .args(["build", "--strip", "--no-dwarf", "--remarks=none", "-o"])
        .arg(&bin_none)
        .arg(&src_file)
        .output()?;
    assert!(b_none.status.success());
    let b_all = Command::new(bin)
        .args([
            "build",
            "--strip",
            "--no-dwarf",
            "--remarks=all",
            "--deny-warnings",
            "-o",
        ])
        .arg(&bin_all)
        .arg(&src_file)
        .output()?;
    assert!(b_all.status.success());
    assert!(String::from_utf8_lossy(&b_all.stdout).contains("remark[R_OPT_TAILCALL]:"));

    let bytes_none = fs::read(&bin_none)?;
    let bytes_all = fs::read(&bin_all)?;
    assert!((bytes_none.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(bytes_none, bytes_all, "AOT ELF bytes must be bit-identical");

    let exec_out = Command::new(&bin_all).output()?;
    assert!(exec_out.status.success());
    assert_eq!(String::from_utf8_lossy(&exec_out.stdout).trim(), "int:5061");
    Ok(())
}

#[test]
fn zedc_cli_inspect_clif_vcode_json_and_negative_controls() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("inspect")?;
    let src_file = tmp.0.join("app.zed");
    fs::write(&src_file, TAIL_AND_SCALAR_SRC)?;

    // 1. `--emit clif --fn sum_tail`
    let clif = Command::new(bin)
        .args(["inspect", "--emit", "clif"])
        .arg(&src_file)
        .args(["--fn", "sum_tail"])
        .output()?;
    assert!(
        clif.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&clif.stderr)
    );
    let clif_txt = String::from_utf8_lossy(&clif.stdout);
    assert!(clif_txt.contains("; fn sum_tail (emit=clif"));
    assert!(clif_txt.contains("tail_calls=1"));
    assert!(clif_txt.contains("jump block"));
    assert!(!clif_txt.contains("return_call"));

    // 2. `--emit vcode --fn sum_tail`: deterministic across two subprocess invocations!
    let v1 = Command::new(bin)
        .args(["inspect", "--emit", "vcode"])
        .arg(&src_file)
        .args(["--fn", "sum_tail"])
        .output()?;
    let v2 = Command::new(bin)
        .args(["inspect", "--emit", "vcode"])
        .arg(&src_file)
        .args(["--fn", "sum_tail"])
        .output()?;
    assert!(v1.status.success() && v2.status.success());
    assert_eq!(
        v1.stdout, v2.stdout,
        "vcode CLI output must be deterministic"
    );
    let v_txt = String::from_utf8_lossy(&v1.stdout);
    assert!(v_txt.contains("; fn sum_tail (emit=vcode"));

    // 3. `--emit vcode --fn add_f64`: unboxed scalar with zero zed_jit_ calls and zero call instructions.
    let add_vc = Command::new(bin)
        .args(["inspect", "--emit", "vcode"])
        .arg(&src_file)
        .args(["--fn", "add_f64"])
        .output()?;
    assert!(add_vc.status.success());
    let add_vc_txt = String::from_utf8_lossy(&add_vc.stdout);
    assert!(!add_vc_txt.contains("zed_jit_"));
    assert!(
        !add_vc_txt
            .lines()
            .any(|l| l.trim_start().starts_with("call"))
    );

    // 4. `--json` emits valid `zedc.inspect.v1` payload.
    let js = Command::new(bin)
        .args(["inspect", "--emit", "vcode"])
        .arg(&src_file)
        .arg("--json")
        .output()?;
    assert!(js.status.success());
    let js_txt = String::from_utf8_lossy(&js.stdout);
    assert!(js_txt.contains("\"schema\":\"zedc.inspect.v1\""));
    assert!(js_txt.contains("\"name\":\"sum_tail\""));
    assert!(js_txt.contains("\"name\":\"add_fast\""));

    // 5. Negative controls: invalid --emit and unknown --fn fail cleanly (including JSON error).
    let bad_emit = Command::new(bin)
        .args(["inspect", "--emit", "bogus"])
        .arg(&src_file)
        .arg("--json")
        .output()?;
    assert!(!bad_emit.status.success());
    let bad_emit_err = String::from_utf8_lossy(&bad_emit.stderr);
    assert!(bad_emit_err.contains("\"schema\":\"zedc.error.v1\""));
    assert!(bad_emit_err.contains("invalid --emit value"));

    let bad_fn = Command::new(bin)
        .args(["inspect", "--emit", "vcode"])
        .arg(&src_file)
        .args(["--fn", "nonexistent_fn"])
        .output()?;
    assert!(!bad_fn.status.success());
    Ok(())
}
