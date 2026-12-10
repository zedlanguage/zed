//! Phase-2 end-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug
//! bytes, `0` RPATHs, `live_objects() == 0`) and `ZEDRLOG3` replay tests for
//! REAL compiled `.zed` programs across BOTH `SyntaxMode::Legacy` and
//! `SyntaxMode::DotAssign` (`R5-01a/{port-types,net-proc,resilience,wire-ports-cabi,test-doubles,port-audit}`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MainLimits, OracleConfig, RunConfig,
    SyntaxMode, compile_source_with_mode, replay_jit, run_jit_recorded,
    verify_cli_differential_with_mode, verify_differential_with_mode,
};
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::port_proc::{ProcGrant, ProcStatus, RunOutput as ProcRunOutput};
use zed_rt::{MockPortHost, PortCaps, ReplayLog};

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(1);

struct TmpDir(PathBuf);
impl TmpDir {
    fn new(tag: &str) -> Result<Self, std::io::Error> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_r5_p2_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_4way(
    tag: &str,
    src: &str,
    cfg: &OracleConfig,
    mode: SyntaxMode,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, cfg, mode)?;
    assert_eq!(rep.kernel_canonical, expected, "{tag} kernel");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag} pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, expected, "{tag} post-PE JIT");
    assert_eq!(rep.aot_canonical, expected, "{tag} AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF {} >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(rep.aot_size_bytes)
}

fn zed_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

#[test]
fn r5_phase2_fs_clock_log_four_way_parity_and_denial() -> TestRes {
    let tmp = TmpDir::new("fs_clock_log")?;
    let safe = tmp.0.join("safe");
    let outside = tmp.0.join("outside");
    fs::create_dir_all(&safe)?;
    fs::create_dir_all(&outside)?;
    fs::write(safe.join("seed.txt"), b"hello-r5-fs")?;
    fs::write(outside.join("secret.txt"), b"classified")?;

    let safe_str = safe.to_str().ok_or("non-UTF8 safe")?.to_owned();
    let seed_str = zed_escape(&format!("{safe_str}/seed.txt"));
    let out_str = zed_escape(&format!("{safe_str}/written.txt"));
    let dir_str = zed_escape(&safe_str);
    let secret_str = zed_escape(&format!(
        "{}/secret.txt",
        outside.to_str().ok_or("non-UTF8 outside")?
    ));

    let legacy_ok = format!(
        r#"
main() -> (bool, Utf8String, Utf8String, int, bool, bool) = {{
  local _w = writeFile("{out_str}", "written-by-zed") else _ -> ();
  local ex = fileExists("{out_str}") else _ -> false;
  local rd1 = readFile("{seed_str}") else _ -> "bad";
  local rd2 = readFile("{out_str}") else _ -> "bad";
  local entries = readDir("{dir_str}") else _ -> [];
  local _lg = logWrite("phase2-structured-log") else _ -> #ok;
  local (cw, cm) = clockNow() else _ -> (0, 0);
  local mono = now() else _ -> -1;
  local wall = wallTime() else _ -> -1;
  (ex, rd1, rd2, len(entries), cw >= 0 && wall >= 0, cm >= 0 && mono >= 0)
}};
"#
    );
    let dot_ok = format!(
        r#"
main() -> (bool, Utf8String, Utf8String, int, bool, bool) {{
  _w = writeFile("{out_str}", "written-by-zed") else _ -> ();
  ex = fileExists("{out_str}") else _ -> false;
  rd1 = readFile("{seed_str}") else _ -> "bad";
  rd2 = readFile("{out_str}") else _ -> "bad";
  entries = readDir("{dir_str}") else _ -> [];
  _lg = logWrite("phase2-structured-log") else _ -> #ok;
  (cw, cm) = clockNow() else _ -> (0, 0);
  mono = now() else _ -> -1;
  wall = wallTime() else _ -> -1;
  (ex, rd1, rd2, len(entries), cw >= 0 && wall >= 0, cm >= 0 && mono >= 0)
}}
"#
    );

    let grant_cfg = OracleConfig {
        port_caps: PortCaps::stdio()
            .with_clock(true)
            .with_log(true)
            .allow_read(&safe_str)?
            .allow_write(&safe_str)?,
        ..OracleConfig::default()
    };
    let expected =
        "tuple:(bool:true,str:\"hello-r5-fs\",str:\"written-by-zed\",int:2,bool:true,bool:true)";
    let sz_l = assert_4way(
        "p2_fs_leg",
        &legacy_ok,
        &grant_cfg,
        SyntaxMode::Legacy,
        expected,
    )?;
    let sz_d = assert_4way(
        "p2_fs_dot",
        &dot_ok,
        &grant_cfg,
        SyntaxMode::DotAssign,
        expected,
    )?;
    eprintln!("fs/clock/log ELFs: legacy={sz_l}B dot={sz_d}B");

    // Sandboxed escape + denied clock/log MUST fail closed across ALL 4 tiers!
    let deny_legacy = format!(
        r#"
main() -> (bool, bool, bool, bool, bool) = {{
  local r1 = readFile("{secret_str}") else #permissionDenied -> "denied" else _ -> "other";
  local r2 = writeFile("{secret_str}", "no") else #permissionDenied -> () else _ -> ();
  local r3 = fileExists("{secret_str}") else #permissionDenied -> false else _ -> true;
  local r4 = now() else #permissionDenied -> -99 else _ -> 0;
  local r5 = logWrite("nope") else #permissionDenied -> #permissionDenied else _ -> #ok;
  (r1 == "denied", r2 == (), !r3, r4 == -99, r5 == #permissionDenied)
}};
"#
    );
    let deny_cfg = OracleConfig {
        port_caps: PortCaps::deny_all()
            .allow_read(&safe_str)?
            .allow_write(&safe_str)?,
        ..OracleConfig::default()
    };
    let sz_deny = assert_4way(
        "p2_fs_deny",
        &deny_legacy,
        &deny_cfg,
        SyntaxMode::Legacy,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true)",
    )?;
    eprintln!("fs/clock/log deny ELF: {sz_deny}B");
    assert_eq!(fs::read(outside.join("secret.txt"))?, b"classified");

    // `m.log <-` alongside `m.stdout <-` and `m.stderr <-` in both modes!
    let log_push_legacy = r#"
main(m: MainArgs) -> () = {
  m.stdout <- "out-msg";
  m.stderr <- "err-msg";
  m.log <- "log-msg";
  ()
};
"#;
    let log_push_dot = r#"
main(m: MainArgs) -> () {
  m.stdout <- "out-msg";
  m.stderr <- "err-msg";
  m.log <- "log-msg";
  ()
}
"#;
    let cli_cfg = OracleConfig {
        port_caps: PortCaps::stdio().with_log(true),
        ..OracleConfig::default()
    };
    for (mode, tag, src) in [
        (SyntaxMode::Legacy, "p2_logpush_leg", log_push_legacy),
        (SyntaxMode::DotAssign, "p2_logpush_dot", log_push_dot),
    ] {
        let rep = verify_cli_differential_with_mode(tag, src, &["prog"], &cli_cfg, mode)?;
        assert_eq!(rep.aot_stdout, b"out-msg");
        assert_eq!(rep.aot_stderr, b"err-msg");
        assert_eq!(rep.exit_code, 0);
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }
    Ok(())
}

#[test]
fn r5_phase2_stdin_mock_replay_and_denial_four_way() -> TestRes {
    let legacy_src = r#"
main() -> (Utf8String, int) = {
  local line = readLine() else _ -> "eof";
  local raw = readStdinBytes(4) else _ -> Bytes();
  (match line { () -> "eof", s -> s }, len(raw))
};
"#;
    let dot_src = r#"
main() -> (Utf8String, int) {
  line = readLine() else _ -> "eof";
  raw = readStdinBytes(4) else _ -> Bytes();
  (match line { () -> "eof", s -> s }, len(raw))
}
"#;
    for (mode, tag, src) in [
        (SyntaxMode::Legacy, "p2_stdin_leg", legacy_src),
        (SyntaxMode::DotAssign, "p2_stdin_dot", dot_src),
    ] {
        let unit =
            compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
        assert!(
            !unit.has_errors(),
            "{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let run_cfg = RunConfig {
            port_caps: PortCaps::stdio(),
            ..RunConfig::default()
        };
        let mock = MockPortHost::new(PortCaps::stdio()).with_stdin("alpha\nbeta1234");
        let (rec, log) = run_jit_recorded(&unit, &run_cfg, mock)?;
        assert_eq!(rec.canonical, "tuple:(str:\"alpha\",int:4)");
        assert_eq!(rec.live_objects, 0);
        let v3 = log.encode_v3();
        let decoded = ReplayLog::decode(&v3)?;
        let rep = replay_jit(&unit, decoded, &run_cfg)?;
        assert_eq!(rep.run.canonical, rec.canonical);
        assert_eq!(rep.events_verified, 2);
        assert_eq!(rep.run.live_objects, 0);

        // Empty stdin exercises EOF (`()`) matching arm 1 (`() -> "eof"`):
        let eof_mock = MockPortHost::new(PortCaps::stdio());
        let (eof_rec, _) = run_jit_recorded(&unit, &run_cfg, eof_mock)?;
        assert_eq!(eof_rec.canonical, "tuple:(str:\"eof\",int:0)");
        assert_eq!(eof_rec.live_objects, 0);
    }

    // Denied stdin returns #permissionDenied across all 4 tiers!
    let deny_src = r#"
main() -> (bool, bool, bool) = {
  local a = readLine() else #permissionDenied -> "denied" else _ -> "other";
  local b = readStdinBytes(4) else #permissionDenied -> Bytes(1) else _ -> Bytes();
  local r = { v: a };
  (
    match a { () -> false, s -> s == "denied" },
    match r { { v: () } -> false, { v: s } -> s == "denied" },
    len(b) == 1
  )
};
"#;
    let deny_cfg = OracleConfig {
        port_caps: PortCaps::deny_all(),
        ..OracleConfig::default()
    };
    let sz = assert_4way(
        "p2_stdin_deny",
        deny_src,
        &deny_cfg,
        SyntaxMode::Legacy,
        "tuple:(bool:true,bool:true,bool:true)",
    )?;
    eprintln!("stdin deny ELF: {sz}B");
    Ok(())
}

#[test]
fn r5_phase2_net_tcp_udp_and_proc_four_way_parity_and_denial() -> TestRes {
    let legacy_src = r#"
main() -> (int, Utf8String, int, Utf8String, int, Utf8String) = {
  local lis = netTcpListen("127.0.0.1:0") else _ -> -1;
  local addr = netLocalAddr(lis) else _ -> "";
  local cli = netTcpConnect(addr) else _ -> -1;
  local srv = netTcpAccept(lis) else _ -> -1;
  local sent = netTcpSend(cli, "ping-tcp") else _ -> -1;
  local got = netTcpRecv(srv, 64) else _ -> "bad";
  local _c1 = netClose(cli) else _ -> #ok;
  local _c2 = netClose(srv) else _ -> #ok;
  local _c3 = netClose(lis) else _ -> #ok;

  local u1 = netUdpBind("127.0.0.1:0") else _ -> -1;
  local u2 = netUdpBind("127.0.0.1:0") else _ -> -1;
  local u2_addr = netLocalAddr(u2) else _ -> "";
  local usent = netUdpSendTo(u1, u2_addr, "ping-udp") else _ -> -1;
  local (_usrc, ugot_body) = netUdpRecvFrom(u2, 64) else _ -> ("", "bad");
  local _uc1 = netClose(u1) else _ -> #ok;
  local _uc2 = netClose(u2) else _ -> #ok;

  local (pr_code, pr_out, _pr_err) = runProc("/bin/echo", ["zed-proc-ok"]) else _ -> (-1, "bad", "");
  (sent, got, usent, ugot_body, pr_code, pr_out)
};
"#;
    let dot_src = r#"
main() -> (int, Utf8String, int, Utf8String, int, Utf8String) {
  lis = netTcpListen("127.0.0.1:0") else _ -> -1;
  addr = netLocalAddr(lis) else _ -> "";
  cli = netTcpConnect(addr) else _ -> -1;
  srv = netTcpAccept(lis) else _ -> -1;
  sent = netTcpSend(cli, "ping-tcp") else _ -> -1;
  got = netTcpRecv(srv, 64) else _ -> "bad";
  _c1 = netClose(cli) else _ -> #ok;
  _c2 = netClose(srv) else _ -> #ok;
  _c3 = netClose(lis) else _ -> #ok;

  u1 = netUdpBind("127.0.0.1:0") else _ -> -1;
  u2 = netUdpBind("127.0.0.1:0") else _ -> -1;
  u2_addr = netLocalAddr(u2) else _ -> "";
  usent = netUdpSendTo(u1, u2_addr, "ping-udp") else _ -> -1;
  (_usrc, ugot_body) = netUdpRecvFrom(u2, 64) else _ -> ("", "bad");
  _uc1 = netClose(u1) else _ -> #ok;
  _uc2 = netClose(u2) else _ -> #ok;

  (pr_code, pr_out, _pr_err) = runProc("/bin/echo", ["zed-proc-ok"]) else _ -> (-1, "bad", "");
  (sent, got, usent, ugot_body, pr_code, pr_out)
}
"#;

    let net_proc_caps = PortCaps::deny_all()
        .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
        .allow_net_connect(NetGrant::loopback_v4(PortRange::any()))
        .allow_proc_spawn(ProcGrant::new("/bin/echo")?);
    let cfg = OracleConfig {
        port_caps: net_proc_caps.clone(),
        ..OracleConfig::default()
    };
    let expected =
        "tuple:(int:8,str:\"ping-tcp\",int:8,str:\"ping-udp\",int:0,str:\"zed-proc-ok\\n\")";
    let sz_l = assert_4way(
        "p2_netproc_leg",
        legacy_src,
        &cfg,
        SyntaxMode::Legacy,
        expected,
    )?;
    let sz_d = assert_4way(
        "p2_netproc_dot",
        dot_src,
        &cfg,
        SyntaxMode::DotAssign,
        expected,
    )?;
    eprintln!("net+proc ELFs: legacy={sz_l}B dot={sz_d}B");

    // Same compiled `.zed` program recorded on MockPortHost -> ZEDRLOG3 -> strict offline replay!
    let unit = compile_source_with_mode(
        "p2_netproc_mock.zed",
        dot_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let mut mock = MockPortHost::new(net_proc_caps.clone());
    mock.proc_mut().script_run(
        "/bin/echo",
        vec!["zed-proc-ok".to_owned()],
        ProcRunOutput {
            stdout: b"zed-proc-ok\n".to_vec(),
            stderr: Vec::new(),
            status: ProcStatus::Ok,
        },
    );
    let run_cfg = RunConfig {
        port_caps: net_proc_caps,
        ..RunConfig::default()
    };
    let (rec, log) = run_jit_recorded(&unit, &run_cfg, mock)?;
    assert_eq!(rec.canonical, expected);
    assert_eq!(rec.live_objects, 0);
    let rep = replay_jit(&unit, ReplayLog::decode(&log.encode_v3())?, &run_cfg)?;
    assert_eq!(rep.run.canonical, expected);
    assert!(rep.events_verified >= 15);
    assert_eq!(rep.run.live_objects, 0);

    // Denied net & proc MUST fail closed with #permissionDenied across all 4 tiers!
    let deny_src = r#"
main() -> (bool, bool, bool, bool) = {
  local a = netTcpListen("127.0.0.1:0") else #permissionDenied -> -9 else _ -> 0;
  local b = netTcpConnect("127.0.0.1:80") else #permissionDenied -> -9 else _ -> 0;
  local c = netUdpBind("127.0.0.1:0") else #permissionDenied -> -9 else _ -> 0;
  local (d_code, _d_out, _d_err) = runProc("/bin/echo", ["no"]) else #permissionDenied -> (-9, "", "") else _ -> (0, "", "");
  (a == -9, b == -9, c == -9, d_code == -9)
};
"#;
    let deny_cfg = OracleConfig {
        port_caps: PortCaps::deny_all(),
        ..OracleConfig::default()
    };
    let sz_deny = assert_4way(
        "p2_netproc_deny",
        deny_src,
        &deny_cfg,
        SyntaxMode::Legacy,
        "tuple:(bool:true,bool:true,bool:true,bool:true)",
    )?;
    eprintln!("net+proc deny ELF: {sz_deny}B");
    Ok(())
}

#[test]
fn r5_phase2_store_txn_isolation_overflow_and_static_must_consume() -> TestRes {
    let legacy_src = r#"
main() -> (int, Utf8String, bool, bool, int, bool, bool) = {
  local s = storeNew() else _ -> 0;
  local t0 = storeBegin(s);
  local _p0 = storePut(s, t0, "k1", "old");
  local g1 = storeCommit(s, t0) else _ -> -1;

  local tx1 = storeBegin(s);
  local tx2 = storeBegin(s);
  local _p2 = storePut(s, tx2, "k2", "new");
  local g2 = storeCommit(s, tx2) else _ -> -1;

  local v1 = storeGet(s, tx1, "k1") else _ -> "missing";
  local v2_missing = storeGet(s, tx1, "k2") else #notFound -> "isolated" else _ -> "bad";
  local _p1 = storePut(s, tx1, "k2", "conflict");
  local coll = storeCommit(s, tx1) else #collision -> -7 else _ -> 0;

  local tx3 = storeBegin(s);
  local _p3 = storePut(s, tx3, "k1", "rolled-back");
  local _d3 = storeDelete(s, tx3, "k2");
  local _rb = storeRollback(s, tx3);
  local g_after = storeGen(s) else _ -> -1;

  local smax = storeNewGen(-1) else _ -> 0;
  local tmax = storeBegin(smax);
  local _pm = storePut(smax, tmax, "a", "b");
  local ovf = storeCommit(smax, tmax) else #intOverflow -> -8 else _ -> 0;

  (g1 + g2, v1, v2_missing == "isolated", coll == -7, g_after, ovf == -8, g2 == 2)
};
"#;
    let dot_src = r#"
main() -> (int, Utf8String, bool, bool, int, bool, bool) {
  s = storeNew() else _ -> 0;
  t0 = storeBegin(s);
  _p0 = storePut(s, t0, "k1", "old");
  g1 = storeCommit(s, t0) else _ -> -1;

  tx1 = storeBegin(s);
  tx2 = storeBegin(s);
  _p2 = storePut(s, tx2, "k2", "new");
  g2 = storeCommit(s, tx2) else _ -> -1;

  v1 = storeGet(s, tx1, "k1") else _ -> "missing";
  v2_missing = storeGet(s, tx1, "k2") else #notFound -> "isolated" else _ -> "bad";
  _p1 = storePut(s, tx1, "k2", "conflict");
  coll = storeCommit(s, tx1) else #collision -> -7 else _ -> 0;

  tx3 = storeBegin(s);
  _p3 = storePut(s, tx3, "k1", "rolled-back");
  _d3 = storeDelete(s, tx3, "k2");
  _rb = storeRollback(s, tx3);
  g_after = storeGen(s) else _ -> -1;

  smax = storeNewGen(-1) else _ -> 0;
  tmax = storeBegin(smax);
  _pm = storePut(smax, tmax, "a", "b");
  ovf = storeCommit(smax, tmax) else #intOverflow -> -8 else _ -> 0;

  (g1 + g2, v1, v2_missing == "isolated", coll == -7, g_after, ovf == -8, g2 == 2)
}
"#;
    let cfg = OracleConfig::default();
    let expected = "tuple:(int:3,str:\"old\",bool:true,bool:true,int:2,bool:true,bool:true)";
    let sz_l = assert_4way(
        "p2_store_leg",
        legacy_src,
        &cfg,
        SyntaxMode::Legacy,
        expected,
    )?;
    let sz_d = assert_4way(
        "p2_store_dot",
        dot_src,
        &cfg,
        SyntaxMode::DotAssign,
        expected,
    )?;
    eprintln!("StoreTxn ELFs: legacy={sz_l}B dot={sz_d}B");

    // Static compile-time `mustConsume(by: [storeCommit, storeRollback])` negative controls!
    let bad_programs = [
        (
            "unconsumed_txn",
            r#"
main() -> int = {
  local s = storeNew() else _ -> 0;
  local tx = storeBegin(s);
  local _ = storePut(s, tx, "k", "v");
  0
};
"#,
        ),
        (
            "double_consumed_txn",
            r#"
main() -> int = {
  local s = storeNew() else _ -> 0;
  local tx = storeBegin(s);
  local _c = storeCommit(s, tx) else _ -> 0;
  local _r = storeRollback(s, tx);
  0
};
"#,
        ),
        (
            "branch_mismatch_txn",
            r#"
f(flag: bool) -> int = {
  local s = storeNew() else _ -> 0;
  local tx = storeBegin(s);
  if flag { storeCommit(s, tx) else _ -> 0 } else { 0 }
};
main() -> int = f(true);
"#,
        ),
        (
            "unauthorized_consumer_txn",
            r#"
leak(x: int) -> int = x;
main() -> int = {
  local s = storeNew() else _ -> 0;
  local tx = storeBegin(s);
  leak(tx) else _ -> 0
};
"#,
        ),
    ];
    for (name, src) in bad_programs {
        let res = compile_source_with_mode(
            &format!("{name}.zed"),
            src,
            CompileConfig::default(),
            SyntaxMode::Legacy,
        );
        let rejected = match res {
            Err(_) => true,
            Ok(u) => u.has_errors(),
        };
        assert!(
            rejected,
            "StoreTxn violation `{name}` MUST be statically rejected"
        );
    }
    Ok(())
}

#[test]
fn r5_phase2_resilience_policies_and_main_limits_four_way_parity() -> TestRes {
    let legacy_src = r#"
main() -> (bool, bool, int, int, bool, int, bool, bool, bool, int, bool) = {
  local t_ok = match policyTimeout(100, 50) { #ok -> #ok, _ -> #timeout };
  local t_exp = policyTimeout(100, 200) else #timeout -> #timeout else _ -> #ok;
  local (r_ok0, r_ok1) = policyRetry(3, 10, 1, true) else _ -> (-1, -1);
  local (r_raw0, _r_raw1) = policyRetry(3, 10, 1, false) else #contractMismatch -> (-7, -7) else _ -> (0, 0);
  local (h_ok0, h_ok1) = policyHedge(10, 50, 15, true) else _ -> (-1, -1);

  local br = policyBreakerNew(2, 100) else _ -> 0;
  local _b1 = policyBreakerCall(br, false, 10) else _ -> #ok;
  local _b2 = policyBreakerCall(br, false, 20) else _ -> #ok;
  local b_open = policyBreakerCall(br, true, 50) else #breakerOpen -> #breakerOpen else _ -> #ok;
  local b_rec = match policyBreakerCall(br, true, 130) { #ok -> #ok, _ -> #breakerOpen };

  local rl = policyRateNew(2, 10, 1000) else _ -> 0;
  local _rl1 = policyRateAllow(rl, 1000) else _ -> #rateLimited;
  local _rl2 = policyRateAllow(rl, 1000) else _ -> #rateLimited;
  local rl_den = policyRateAllow(rl, 1000) else #rateLimited -> #rateLimited else _ -> #ok;

  local q = policyBoundNew(2, 0) else _ -> 0;
  local _q1 = policyBoundPush(q, 11) else _ -> #full;
  local _q2 = policyBoundPush(q, 22) else _ -> #full;
  local q_full = policyBoundPush(q, 33) else #full -> #full else _ -> #ok;
  local p1 = policyBoundPop(q) else _ -> -1;
  local p2 = policyBoundPop(q) else _ -> -1;
  local q_emp = policyBoundPop(q) else #empty -> -9 else _ -> 0;

  (
    t_ok == #ok,
    t_exp == #timeout,
    r_ok0,
    r_ok1,
    r_raw0 == -7 && h_ok0 == 2,
    h_ok1,
    b_open == #breakerOpen && b_rec == #ok,
    rl_den == #rateLimited,
    q_full == #full,
    p1 + p2,
    q_emp == -9
  )
};
"#;
    let dot_src = r#"
main() -> (bool, bool, int, int, bool, int, bool, bool, bool, int, bool) {
  t_ok = match policyTimeout(100, 50) { #ok -> #ok, _ -> #timeout };
  t_exp = policyTimeout(100, 200) else #timeout -> #timeout else _ -> #ok;
  (r_ok0, r_ok1) = policyRetry(3, 10, 1, true) else _ -> (-1, -1);
  (r_raw0, _r_raw1) = policyRetry(3, 10, 1, false) else #contractMismatch -> (-7, -7) else _ -> (0, 0);
  (h_ok0, h_ok1) = policyHedge(10, 50, 15, true) else _ -> (-1, -1);

  br = policyBreakerNew(2, 100) else _ -> 0;
  _b1 = policyBreakerCall(br, false, 10) else _ -> #ok;
  _b2 = policyBreakerCall(br, false, 20) else _ -> #ok;
  b_open = policyBreakerCall(br, true, 50) else #breakerOpen -> #breakerOpen else _ -> #ok;
  b_rec = match policyBreakerCall(br, true, 130) { #ok -> #ok, _ -> #breakerOpen };

  rl = policyRateNew(2, 10, 1000) else _ -> 0;
  _rl1 = policyRateAllow(rl, 1000) else _ -> #rateLimited;
  _rl2 = policyRateAllow(rl, 1000) else _ -> #rateLimited;
  rl_den = policyRateAllow(rl, 1000) else #rateLimited -> #rateLimited else _ -> #ok;

  q = policyBoundNew(2, 0) else _ -> 0;
  _q1 = policyBoundPush(q, 11) else _ -> #full;
  _q2 = policyBoundPush(q, 22) else _ -> #full;
  q_full = policyBoundPush(q, 33) else #full -> #full else _ -> #ok;
  p1 = policyBoundPop(q) else _ -> -1;
  p2 = policyBoundPop(q) else _ -> -1;
  q_emp = policyBoundPop(q) else #empty -> -9 else _ -> 0;

  (
    t_ok == #ok,
    t_exp == #timeout,
    r_ok0,
    r_ok1,
    r_raw0 == -7 && h_ok0 == 2,
    h_ok1,
    b_open == #breakerOpen && b_rec == #ok,
    rl_den == #rateLimited,
    q_full == #full,
    p1 + p2,
    q_emp == -9
  )
}
"#;
    let cfg = OracleConfig::default();
    let expected = "tuple:(bool:true,bool:true,int:2,int:10,bool:true,int:25,bool:true,bool:true,bool:true,int:33,bool:true)";
    let sz_l = assert_4way(
        "p2_policy_leg",
        legacy_src,
        &cfg,
        SyntaxMode::Legacy,
        expected,
    )?;
    let sz_d = assert_4way(
        "p2_policy_dot",
        dot_src,
        &cfg,
        SyntaxMode::DotAssign,
        expected,
    )?;
    eprintln!("resilience policy ELFs: legacy={sz_l}B dot={sz_d}B");

    // MainLimits max_steps enforcement across ALL 4 tiers (incl. AOT grant table tag `M`)!
    let limit_src = r#"
main() -> int = {
  local _a = now() else _ -> 0;
  local _b = now() else _ -> 0;
  now() else #timeout -> -42 else _ -> 0
};
"#;
    let limit_cfg = OracleConfig {
        port_caps: PortCaps::deny_all().with_clock(true),
        main_limits: MainLimits::unbounded().with_steps(2),
        ..OracleConfig::default()
    };
    let sz_lim = assert_4way(
        "p2_main_limits",
        limit_src,
        &limit_cfg,
        SyntaxMode::Legacy,
        "int:-42",
    )?;
    eprintln!("MainLimits AOT ELF: {sz_lim}B");
    Ok(())
}
