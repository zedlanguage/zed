//! End-to-end subprocess command-contract tests for all agent-facing `zedc`
//! CLI subcommands (`skills`, `view`, `query`, `edit`, `dev`, `mem`, `size`,
//! `targets`, `explain`, `check --fix-plan`, and `build --target` refusals).

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::hash_source_hex;

type TestRes = Result<(), Box<dyn Error>>;
static E2E_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = E2E_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zedc-agent-e2e-{tag}-{}-{seq}", std::process::id()));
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
fn zedc_agent_cli_end_to_end_command_contracts() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("contracts")?;
    let file = tmp.0.join("app.zed");
    let src = "\
/// Computes doubled value.
double(x: int) -> int = x * 2;
main() -> int = double(21);
";
    fs::write(&file, src)?;

    // 1. `zedc skills` list & get (plain & JSON)
    let sk_list = Command::new(bin).args(["skills", "list"]).output()?;
    assert!(sk_list.status.success());
    assert!(String::from_utf8_lossy(&sk_list.stdout).contains("collections"));

    let sk_get = Command::new(bin)
        .args(["skills", "get", "core", "--section", "Functions", "--json"])
        .output()?;
    assert!(sk_get.status.success());
    let sk_json = String::from_utf8_lossy(&sk_get.stdout);
    assert!(sk_json.contains("\"schema\":\"zedc.skills.get.v1\""));

    // 2. `zedc view` (--outline --handles, --decl, --around --radius)
    let vw_outline = Command::new(bin)
        .args(["view"])
        .arg(&file)
        .args(["--outline", "--handles"])
        .output()?;
    assert!(vw_outline.status.success());
    let outline_txt = String::from_utf8_lossy(&vw_outline.stdout);
    assert!(outline_txt.contains("double(x: int) -> int") && outline_txt.contains('#'));

    let vw_around = Command::new(bin)
        .args(["view"])
        .arg(&file)
        .args(["--around", "2", "--radius", "1", "--json"])
        .output()?;
    assert!(vw_around.status.success());
    assert!(String::from_utf8_lossy(&vw_around.stdout).contains("\"mode\":\"around\""));

    // 3. `zedc query` (--refs, --calls)
    let q_refs = Command::new(bin)
        .args(["query"])
        .arg(&file)
        .args(["--refs", "double", "--json"])
        .output()?;
    assert!(q_refs.status.success());
    assert!(String::from_utf8_lossy(&q_refs.stdout).contains("\"mode\":\"refs\""));

    let q_calls = Command::new(bin)
        .args(["query"])
        .arg(&file)
        .args(["--calls", "double"])
        .output()?;
    assert!(q_calls.status.success());
    assert!(String::from_utf8_lossy(&q_calls.stdout).contains("incoming_call"));

    // 4. `zedc dev`, `zedc mem`, `zedc size` (.zed and compiled ELF)
    let dev_out = Command::new(bin)
        .args(["dev"])
        .arg(&file)
        .arg("--json")
        .output()?;
    assert!(dev_out.status.success());
    assert!(String::from_utf8_lossy(&dev_out.stdout).contains("\"schema\":\"zedc.dev.v1\""));

    let mem_out = Command::new(bin)
        .args(["mem"])
        .arg(&file)
        .arg("--json")
        .output()?;
    assert!(mem_out.status.success());
    assert!(String::from_utf8_lossy(&mem_out.stdout).contains("\"schema\":\"zedc.mem.v1\""));

    let size_src = Command::new(bin)
        .args(["size"])
        .arg(&file)
        .arg("--json")
        .output()?;
    assert!(size_src.status.success());
    assert!(String::from_utf8_lossy(&size_src.stdout).contains("\"retentionReasons\":"));

    let aot_bin = tmp.0.join("app_bin");
    let built = Command::new(bin)
        .args(["build"])
        .arg(&file)
        .args(["-o"])
        .arg(&aot_bin)
        .output()?;
    assert!(built.status.success());
    let size_bin = Command::new(bin).args(["size"]).arg(&aot_bin).output()?;
    assert!(size_bin.status.success());
    assert!(String::from_utf8_lossy(&size_bin.stdout).contains("elf_binary"));

    // 5. `zedc targets` + no-silent-fallback `TargetBlocker` on `--target mcu`
    let targets = Command::new(bin).args(["targets", "--json"]).output()?;
    assert!(targets.status.success());
    assert!(String::from_utf8_lossy(&targets.stdout).contains("\"schema\":\"zedc.targets.v1\""));

    let mcu_refuse = Command::new(bin)
        .args(["build"])
        .arg(&file)
        .args(["-o"])
        .arg(tmp.0.join("mcu_out"))
        .args(["--target", "mcu", "--json"])
        .output()?;
    assert!(!mcu_refuse.status.success());
    assert!(String::from_utf8_lossy(&mcu_refuse.stderr).contains("E_TARGET_BLOCKED"));

    // 6. `zedc explain` & `zedc check --fix-plan`
    let exp = Command::new(bin)
        .args(["explain", "E_UNHANDLED_FAILURE", "--json"])
        .output()?;
    assert!(exp.status.success());
    assert!(String::from_utf8_lossy(&exp.stdout).contains("\"code\":\"E_UNHANDLED_FAILURE\""));

    let bad_file = tmp.0.join("div0.zed");
    fs::write(&bad_file, "main() -> int = 10 div 0;\n")?;
    let fix_plan = Command::new(bin)
        .args(["check"])
        .arg(&bad_file)
        .args([
            "--fix-plan",
            "--max-safety",
            "local-control-or-fallback",
            "--json",
        ])
        .output()?;
    assert!(fix_plan.status.success());
    assert!(
        String::from_utf8_lossy(&fix_plan.stdout)
            .contains("\"max_safety\":\"local-control-or-fallback\"")
    );

    // 7. `zedc edit` fail-closed hash check, `--add-param`, and `--rename`
    let h0 = hash_source_hex(src);
    let drift = Command::new(bin)
        .args(["edit"])
        .arg(&file)
        .args([
            "--expect-hash",
            &"0".repeat(64),
            "--rename",
            "double",
            "twice",
        ])
        .output()?;
    assert!(!drift.status.success());

    let add_p = Command::new(bin)
        .args(["edit"])
        .arg(&file)
        .args([
            "--expect-hash",
            &h0,
            "--add-param",
            "double",
            "offset:int",
            "--default",
            "0",
            "--json",
        ])
        .output()?;
    assert!(
        add_p.status.success(),
        "zedc edit --add-param failed: {}",
        String::from_utf8_lossy(&add_p.stderr)
    );
    assert!(String::from_utf8_lossy(&add_p.stdout).contains("\"written\":true"));

    let run_after = Command::new(bin).args(["run"]).arg(&file).output()?;
    assert!(run_after.status.success());
    assert_eq!(String::from_utf8_lossy(&run_after.stdout).trim(), "42");
    Ok(())
}
