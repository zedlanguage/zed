//! End-to-end `zedc` CLI verification for `R2-03/cap-grants` (`zed.manifest`
//! grant + `MainLimits` enforcement in `zedc run` AND `zedc build` AOT ELFs)
//! and `R5-01a/test-doubles` (`--mock-ports`, `--mock-spec`, `--record-log`,
//! `--replay-log`, `zedc replay --dot-assign`, and tamper negative controls).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::MAX_STANDALONE_AOT_BYTES;

type TestRes = Result<(), Box<dyn Error>>;
static CLI_SEQ: AtomicU64 = AtomicU64::new(1);

struct TmpDir(PathBuf);
impl TmpDir {
    fn new(tag: &str) -> Result<Self, std::io::Error> {
        let id = CLI_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r5_cli_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn zedc_bin() -> Result<PathBuf, Box<dyn Error>> {
    if let Ok(p) = std::env::var("CARGO_BIN_EXE_zedc") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    let exe = std::env::current_exe()?;
    for anc in exe.ancestors().skip(1) {
        let cand = anc.join("zedc");
        if cand.is_file() {
            return Ok(cand);
        }
    }
    let dir = exe
        .parent()
        .and_then(Path::parent)
        .ok_or("cannot locate cargo target dir")?;
    let cand = dir.join("zedc");
    Err(format!(
        "CARGO_BIN_EXE_zedc not set and `{}` missing",
        cand.display()
    )
    .into())
}

fn zed_escape(p: &Path) -> Result<String, Box<dyn Error>> {
    Ok(p.to_str()
        .ok_or("non-UTF8 path")?
        .replace('\\', "\\\\")
        .replace('"', "\\\""))
}

#[test]
fn r5_cli_manifest_cap_grants_and_main_limits_run_and_build() -> TestRes {
    let zedc = zedc_bin()?;
    let tmp = TmpDir::new("manifest_grants")?;
    let pkg = tmp.0.join("pkg");
    let outside = tmp.0.join("outside");
    fs::create_dir_all(&pkg)?;
    fs::create_dir_all(&outside)?;
    fs::write(pkg.join("allowed.txt"), b"inside-sandbox")?;
    fs::write(outside.join("secret.txt"), b"outside-secret")?;

    let allowed_s = zed_escape(&pkg.join("allowed.txt"))?;
    let secret_s = zed_escape(&outside.join("secret.txt"))?;
    let main_zed = pkg.join("main.zed");
    fs::write(
        &main_zed,
        format!(
            r#"
main() -> (Utf8String, Utf8String, bool, int, Utf8String) = {{
  local ok_f = readFile("{allowed_s}") else _ -> "denied";
  local bad_f = readFile("{secret_s}") else #permissionDenied -> "sandbox-blocked" else _ -> "other";
  local clk = now() else _ -> -1;
  local (pr_code, pr_out, _pr_err) = runProc("/bin/echo", ["manifest-ok"]) else _ -> (-1, "denied", "");
  local _lg = logWrite("manifest-log") else _ -> #ok;
  (ok_f, bad_f, clk >= 0, pr_code, pr_out)
}};
"#
        ),
    )?;

    // 1. Manifest omitting `fs`/`clock`/`proc`/`log` MUST fail closed in BOTH `zedc run` & `zedc build`!
    fs::write(pkg.join("zed.manifest"), "grants = \"main: stdio\";\n")?;
    let run_denied = Command::new(&zedc).arg("run").arg(&main_zed).output()?;
    assert!(
        !run_denied.status.success(),
        "zedc run must fail closed when zed.manifest omits grants; stdout={} stderr={}",
        String::from_utf8_lossy(&run_denied.stdout),
        String::from_utf8_lossy(&run_denied.stderr)
    );
    let build_denied = Command::new(&zedc)
        .args(["build", "-o"])
        .arg(tmp.0.join("denied_bin"))
        .arg(&main_zed)
        .output()?;
    assert!(
        !build_denied.status.success(),
        "zedc build must fail closed when zed.manifest omits grants"
    );

    // 2. Manifest granting `stdio, fs, clock, proc, log` succeeds in BOTH `zedc run` AND `zedc build`
    //    while STILL denying outside-package reads (`#permissionDenied`)!
    fs::write(
        pkg.join("zed.manifest"),
        "grants = \"main: stdio, fs, clock, proc, log\";\noptions = \"max_steps_500\";\n",
    )?;
    let run_ok = Command::new(&zedc).arg("run").arg(&main_zed).output()?;
    assert!(
        run_ok.status.success(),
        "zedc run failed with full grants: {}",
        String::from_utf8_lossy(&run_ok.stderr)
    );
    let expected_surface = "(\"inside-sandbox\", \"sandbox-blocked\", true, 0, \"manifest-ok\\n\")";
    assert_eq!(
        String::from_utf8_lossy(&run_ok.stdout).trim(),
        expected_surface
    );

    let bin_ok = tmp.0.join("manifest_ok_bin");
    let build_ok = Command::new(&zedc)
        .args(["build", "--strip", "-o"])
        .arg(&bin_ok)
        .arg(&main_zed)
        .output()?;
    assert!(
        build_ok.status.success(),
        "zedc build failed: {}",
        String::from_utf8_lossy(&build_ok.stderr)
    );
    let elf_size = fs::metadata(&bin_ok)?.len();
    assert!(
        elf_size < MAX_STANDALONE_AOT_BYTES,
        "manifest AOT ELF {elf_size} >= 1 MB"
    );
    let aot_out = Command::new(&bin_ok).output()?;
    assert!(
        aot_out.status.success(),
        "AOT binary failed: {}",
        String::from_utf8_lossy(&aot_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&aot_out.stdout).trim(),
        "tuple:(str:\"inside-sandbox\",str:\"sandbox-blocked\",bool:true,int:0,str:\"manifest-ok\\n\")"
    );

    // 3. Manifest `options = "max_steps_2"` enforces MainLimits `#timeout` in BOTH `zedc run` & AOT ELF!
    let lim_zed = pkg.join("main.zed");
    fs::write(
        &lim_zed,
        r#"
main() -> int = {
  local _a = now() else _ -> 0;
  local _b = now() else _ -> 0;
  now() else #timeout -> -77 else _ -> 0
};
"#,
    )?;
    fs::write(
        pkg.join("zed.manifest"),
        "grants = \"main: clock\";\noptions = \"max_steps_2\";\n",
    )?;
    let run_lim = Command::new(&zedc).arg("run").arg(&lim_zed).output()?;
    assert!(
        run_lim.status.success(),
        "zedc run limits failed: {}",
        String::from_utf8_lossy(&run_lim.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_lim.stdout).trim(), "-77");

    let bin_lim = tmp.0.join("manifest_lim_bin");
    let build_lim = Command::new(&zedc)
        .args(["build", "--strip", "-o"])
        .arg(&bin_lim)
        .arg(&lim_zed)
        .output()?;
    assert!(build_lim.status.success());
    let aot_lim = Command::new(&bin_lim).output()?;
    assert!(aot_lim.status.success());
    assert_eq!(String::from_utf8_lossy(&aot_lim.stdout).trim(), "int:-77");
    Ok(())
}

#[test]
fn r5_cli_mock_ports_record_log_and_replay_log_all_domains() -> TestRes {
    let zedc = zedc_bin()?;
    let tmp = TmpDir::new("mock_replay")?;
    let pkg = tmp.0.join("app");
    fs::create_dir_all(&pkg)?;
    fs::write(
        pkg.join("zed.manifest"),
        "grants = \"main: stdio, fs, clock, net, proc, log\";\n",
    )?;

    let spec_path = tmp.0.join("mock.spec");
    let seed_file = pkg.join("data.txt");
    let out_file = pkg.join("saved.txt");
    let seed_s = zed_escape(&seed_file)?;
    let out_s = zed_escape(&out_file)?;
    let dir_s = zed_escape(&pkg)?;
    fs::write(
        &spec_path,
        format!(
            "stdin=line-from-mock\nclock=10000,50000,250\nfile:{}=seeded-mock-data\nproc:/bin/echo|hi=0|mock-echo-out\n",
            seed_file.display()
        ),
    )?;

    let main_zed = pkg.join("main.zed");
    fs::write(
        &main_zed,
        format!(
            r#"
main() -> (Utf8String, Utf8String, int, int, Utf8String, Utf8String, int) {{
  ln = readLine() else _ -> "eof";
  ln_s = match ln {{ () -> "eof", s -> s }};
  _w = writeFile("{out_s}", "mock-written") else _ -> ();
  rd = readFile("{seed_s}") else _ -> "bad";
  (clk_w, clk_m) = clockNow() else _ -> (0, 0);
  lis = netTcpListen("127.0.0.1:0") else _ -> -1;
  addr = netLocalAddr(lis) else _ -> "";
  cli = netTcpConnect(addr) else _ -> -1;
  srv = netTcpAccept(lis) else _ -> -1;
  _sn = netTcpSend(cli, "mock-tcp") else _ -> -1;
  got = netTcpRecv(srv, 64) else _ -> "bad";
  _c1 = netClose(cli) else _ -> #ok;
  _c2 = netClose(srv) else _ -> #ok;
  _c3 = netClose(lis) else _ -> #ok;
  (_pr_code, pr_out, _pr_err) = runProc("/bin/echo", ["hi"]) else _ -> (-1, "bad", "");
  _lg = logWrite("mock-log-entry") else _ -> #ok;
  _ex = fileExists("{out_s}") else _ -> false;
  _ls = readDir("{dir_s}") else _ -> [];
  st = storeNew() else _ -> 0;
  tx = storeBegin(st);
  _sp = storePut(st, tx, "k", "v");
  gen = storeCommit(st, tx) else _ -> -1;
  (ln_s, rd, clk_w, clk_m, got, pr_out, gen)
}}
"#
        ),
    )?;

    let log_path = tmp.0.join("session.zedrlog3");
    let rec = Command::new(&zedc)
        .args(["run", "--dot-assign", "--mock-ports", "--mock-spec"])
        .arg(&spec_path)
        .arg("--record-log")
        .arg(&log_path)
        .arg(&main_zed)
        .output()?;
    assert!(
        rec.status.success(),
        "zedc run --mock-ports --record-log failed: {}",
        String::from_utf8_lossy(&rec.stderr)
    );
    let expected = "(\"line-from-mock\", \"seeded-mock-data\", 10000, 50000, \"mock-tcp\", \"mock-echo-out\", 1)";
    assert_eq!(String::from_utf8_lossy(&rec.stdout).trim(), expected);
    assert!(log_path.is_file());

    // Offline replay via BOTH `zedc run --replay-log` AND `zedc replay --dot-assign`!
    let rep1 = Command::new(&zedc)
        .args(["run", "--dot-assign", "--replay-log"])
        .arg(&log_path)
        .arg(&main_zed)
        .output()?;
    assert!(
        rep1.status.success(),
        "zedc run --replay-log failed: {}",
        String::from_utf8_lossy(&rep1.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&rep1.stdout).trim(), expected);

    let rep2 = Command::new(&zedc)
        .args(["replay", "--dot-assign"])
        .arg(&main_zed)
        .arg(&log_path)
        .output()?;
    assert!(
        rep2.status.success(),
        "zedc replay --dot-assign failed: {}",
        String::from_utf8_lossy(&rep2.stderr)
    );
    let rep2_out = String::from_utf8_lossy(&rep2.stdout);
    assert_eq!(rep2_out.lines().next().map(str::trim), Some(expected));
    assert!(
        rep2_out.contains("events verified"),
        "unexpected replay stdout: {rep2_out}"
    );

    // Negative control A: flipping 1 byte in `session.zedrlog3` fails closed (`CorruptReplayLog`)!
    let mut corrupted = fs::read(&log_path)?;
    let mid = corrupted.len() / 2;
    corrupted[mid] ^= 0x01;
    let bad_log = tmp.0.join("corrupt.zedrlog3");
    fs::write(&bad_log, &corrupted)?;
    let rep_corrupt = Command::new(&zedc)
        .args(["run", "--dot-assign", "--replay-log"])
        .arg(&bad_log)
        .arg(&main_zed)
        .output()?;
    assert!(
        !rep_corrupt.status.success(),
        "corrupted replay log MUST fail closed"
    );

    // Negative control B: diverging program against recorded log fails closed (`ReplayMismatch`)!
    let diverged = fs::read_to_string(&main_zed)?.replace("mock-tcp", "TAMPERED");
    fs::write(&main_zed, diverged)?;
    let rep_div = Command::new(&zedc)
        .args(["replay", "--dot-assign"])
        .arg(&main_zed)
        .arg(&log_path)
        .output()?;
    assert!(
        !rep_div.status.success(),
        "diverged program against recorded log MUST fail closed"
    );

    // Negative control C: missing replay log path fails closed cleanly!
    let missing_log = tmp.0.join("does_not_exist.zedrlog3");
    let rep_missing = Command::new(&zedc)
        .args(["run", "--dot-assign", "--replay-log"])
        .arg(&missing_log)
        .arg(&main_zed)
        .output()?;
    assert!(!rep_missing.status.success());

    // Live StdPortHost piped stdin + stdout + stderr + CLI args + non-zero exit + unit main!
    let stdio_pkg = tmp.0.join("stdio_app");
    fs::create_dir_all(&stdio_pkg)?;
    fs::write(
        stdio_pkg.join("zed.manifest"),
        "grants = \"main: stdio; stdio_live: stdio\";\n",
    )?;
    let stdio_zed = stdio_pkg.join("stdio_live.zed");
    fs::write(
        &stdio_zed,
        r#"
main(m: MainArgs) -> int {
  ln = readLine() else _ -> "eof";
  ln_s = match ln { () -> "eof", s -> s };
  raw = readStdinBytes(2) else _ -> Bytes();
  m.stdout <- ln_s;
  m.stderr <- "err";
  if len(raw) == 2 && len(m.args) >= 2 { 7 } else { 1 }
}
"#,
    )?;
    let mut child = Command::new(&zedc)
        .args(["run", "--dot-assign"])
        .arg(&stdio_zed)
        .args(["--", "arg1"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        use std::io::Write;
        stdin.write_all(b"piped-line\nab")?;
    }
    let live_out = child.wait_with_output()?;
    assert_eq!(
        live_out.status.code(),
        Some(7),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&live_out.stdout),
        String::from_utf8_lossy(&live_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&live_out.stdout), "piped-line");
    assert_eq!(String::from_utf8_lossy(&live_out.stderr), "err");

    // Unit-returning main via `--mock-ports` suppresses return printing (`Ok(String::new())`):
    let unit_pkg = tmp.0.join("unit_app");
    fs::create_dir_all(&unit_pkg)?;
    let unit_zed = unit_pkg.join("unit_main.zed");
    fs::write(&unit_zed, "main(m: MainArgs) -> () { () }\n")?;
    let unit_out = Command::new(&zedc)
        .args(["run", "--dot-assign", "--mock-ports"])
        .arg(&unit_zed)
        .output()?;
    assert!(unit_out.status.success());
    assert!(unit_out.stdout.is_empty());
    Ok(())
}
