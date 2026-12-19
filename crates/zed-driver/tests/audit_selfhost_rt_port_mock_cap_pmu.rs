//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`), Rust `zed-rt` oracle lockstep parity, and Core-0
//! Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed
//! negative controls for `zed/selfhost/rt/port_mock_cap/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::port_log::{
    LogClock, LogKeypath, LogMode, SeededRandom, StructuredLogger, escaped, threefish256_decrypt,
    threefish256_encrypt,
};
use zed_rt::port_mock::{FaultScript, FaultTarget, MockFault, MockFs, MockPortHost};
use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::port_policy::{CoalesceJoin, InFlightCoalescer, PeerAssignMode, PeerRouter};
use zed_rt::port_proc::ProcGrant;
use zed_rt::{ClockReading, DEFAULT_STACK_LIMIT, OwnedWord, PortCaps, RtContext, RtPortHost};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEMP_MANIFEST: &str = concat!(
    "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    "cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n",
);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_pmc_{tag}_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let d = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed_tree(&p, &d)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn link_selfhost_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    const BASE: &[&str] = &[
        "hash/util.zed",
        "num/consts.zed",
        "num/error.zed",
        "rt/word_atoms.zed",
        "rt/word.zed",
        "rt/port_cap.zed",
        "rt/port_io_reason_errno.zed",
        "rt/port_io_reason.zed",
        "rt/port_policy.zed",
        "rt/port_signal.zed",
    ];
    for rel in BASE {
        let dst = tmp.0.join(rel);
        if let Some(par) = dst.parent() {
            fs::create_dir_all(par)?;
        }
        fs::copy(selfhost.join(rel), dst)?;
    }
    copy_zed_tree(
        &selfhost.join("rt/port_mock_cap"),
        &tmp.0.join("rt/port_mock_cap"),
    )?;
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        (
            report.kernel_canonical.as_str(),
            report.jit_pre_pe_canonical.as_str(),
            report.jit_post_pe_canonical.as_str(),
            report.aot_canonical.as_str()
        ),
        (want, want, want, want)
    );

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }

    let elf_path = std::env::temp_dir().join(format!(
        "zed_pmc_{name}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.debug_bytes == 0
            && extract_elf_rpaths(&bytes) == Ok(Vec::new())
            && inspect_elf64(&bytes)?.text_bytes > 0
    );
    eprintln!(
        "[port_mock_cap_4way] {name}: 4-way={want}, elf={} B",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[port_mock_cap_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes {bytes:?} failed: {rep:?}"
    );
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "bytes {:.2}x > {max_bytes:.2}x", br);
    }
}

#[test]
fn selfhost_port_mock_cap_grants_threefish_route_4way_and_oracle() -> TestRes {
    let rs_ct = threefish256_encrypt([1, 2, 3, 4], [5, 6], [11, 22, 33, 44]);
    assert_eq!(
        threefish256_decrypt([1, 2, 3, 4], [5, 6], rs_ct),
        [11, 22, 33, 44]
    );
    let mut rs_rng = SeededRandom::from_u64(42, &[7, 9]);
    let rs_low_tf = (rs_ct[0] & 0xFFFF) as i64;
    let rs_low_rng = (rs_rng.next_u64() & 0xFFFF) as i64;

    let router = PeerRouter::new(
        vec!["p0".into(), "p1".into(), "p2".into(), "p3".into()],
        PeerAssignMode::ConsistentHash,
    )?;
    let rs_peer = router.select_by_bytes(b"hello");
    let rs_peer_idx = ["p0", "p1", "p2", "p3"]
        .iter()
        .position(|&p| p == rs_peer)
        .unwrap_or(0);

    let mut coal = InFlightCoalescer::new();
    assert_eq!(coal.join("k1"), CoalesceJoin::Leader { waiter_id: 1 });
    assert_eq!(coal.join("k1"), CoalesceJoin::Follower { waiter_id: 2 });
    assert!(coal.cancel_waiter(&"k1", 2) && coal.complete(&"k1") == Some(vec![1]));
    assert_eq!(escaped("a\nb\\c"), "a\\nb\\\\c");
    let rd0 = ClockReading {
        wall_ns: 100,
        monotonic_ns: 0,
    };
    let mut lg = StructuredLogger::new(
        PortCaps::deny_all().with_log(true),
        LogMode::Precise,
        LogClock::injected(rd0, 10),
    );
    lg.log(LogKeypath::new(vec![2, 1]), "second")?;
    lg.log(LogKeypath::new(vec![1, 0]), "first")?;
    lg.discard_region(LogKeypath::new(vec![2]))?;
    assert_eq!(lg.drain_entries().len(), 1);
    assert_eq!(HostPattern::loopback_v4().encode_str(), "v4:127.0.0.1/32");

    let linked_grants = link_selfhost_entry(
        "grants_narrow",
        "import rt.port_mock_cap.tests_grants_narrow.{test_grants_and_narrow};
main() -> int = test_grants_and_narrow();
",
    )?;
    audit_4way_and_stripped_elf("port_mock_cap_grants_narrow", &linked_grants, "int:11")?;

    let entry = format!(
        r#"
import rt.port_policy.{{PolicyError}};
import rt.port_mock_cap.policy_route.{{peer_router_new, peer_router_select_by_bytes}};
import rt.port_mock_cap.threefish.{{TfBlock, TfTweak, seeded_random_from_u64,
  seeded_random_next_u64, threefish256_encrypt}};
import rt.port_mock_cap.tests_grants_log_route.{{test_policy_route, test_threefish_and_log}};

main() -> int {{
  t = test_threefish_and_log();
  r = test_policy_route();
  k = TfBlock(w0: 1, w1: 2, w2: 3, w3: 4);
  pt = TfBlock(w0: 11, w1: 22, w2: 33, w3: 44);
  ct = threefish256_encrypt(k, TfTweak(t0: 5, t1: 6), pt);
  (_, u0) = seeded_random_next_u64(seeded_random_from_u64(42, [7, 9]));
  peer_ok = match peer_router_new(["p0", "p1", "p2", "p3"], #consistentHash) {{
    (_e is PolicyError) -> 0,
    rt -> if peer_router_select_by_bytes(rt, [104, 101, 108, 108, 111]) == "{rs_peer}" {{ 1 }} else {{ 0 }},
  }};
  tf_match = if bitAnd(ct.w0, 65535) == {rs_low_tf} then 1 else 0;
  rng_match = if bitAnd(u0, 65535) == {rs_low_rng} then 1 else 0;
  t + r + peer_ok + tf_match + rng_match + {rs_peer_idx}
}}
"#
    );
    let linked = link_selfhost_entry("tf_log_route", &entry)?;
    let want = format!("int:{}", 14 + rs_peer_idx);
    audit_4way_and_stripped_elf("port_mock_cap_tf_log_route", &linked, &want)
}

#[test]
fn selfhost_port_mock_cap_fault_codec_doubles_replay_4way_and_oracle() -> TestRes {
    let mut fs_script = FaultScript::new();
    fs_script.push_fault(FaultTarget::NetSend, MockFault::Timeout);
    fs_script.push_ok(FaultTarget::NetSend);
    assert_eq!(fs_script.pending_len(FaultTarget::NetSend), 2);
    assert_eq!(
        fs_script.next_fault(FaultTarget::NetSend),
        Some(MockFault::Timeout)
    );
    assert_eq!(fs_script.next_fault(FaultTarget::NetSend), None);

    let mut caps = PortCaps::stdio()
        .with_clock(true)
        .with_log(true)
        .allow_read("work")?
        .allow_write("work")?
        .allow_net_connect(NetGrant::loopback_v4(PortRange::any()))
        .allow_proc_spawn(ProcGrant::new("/bin/echo")?);
    caps.signal = true;
    let mut mfs = MockFs::new();
    mfs.seed_file("work/a.txt", b"AB")?;
    mfs.seed_symlink("work/link", "a.txt")?;
    assert_eq!(mfs.read_file(&caps, "work/link", Some(16))?, b"AB");
    let mut mh = MockPortHost::new(caps).with_stdin("hello\r\n");
    assert_eq!(mh.stdin_read_line()?, Some("hello".to_owned()));

    let linked_fc = link_selfhost_entry(
        "fault_codec",
        "import rt.port_mock_cap.tests_fault_codec.{test_fault_and_codec_v3};
main() -> int = test_fault_and_codec_v3();
",
    )?;
    audit_4way_and_stripped_elf("port_mock_cap_fault_codec", &linked_fc, "int:7")?;
    let linked_dr = link_selfhost_entry(
        "doubles_replay",
        "import rt.port_mock_cap.tests_mock_replay.{test_doubles_and_replay_v3};
main() -> int = test_doubles_and_replay_v3();
",
    )?;
    audit_4way_and_stripped_elf("port_mock_cap_doubles_replay", &linked_dr, "int:7")
}

#[test]
fn pmu_selfhost_port_mock_cap_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let bench_entry = r#"
import num.error.{int_dec_str};
import rt.port_mock_cap.fault.{fault_script_new, fault_script_next_fault, fault_script_push_fault};
import rt.port_mock_cap.policy_route.{coalescer_active_requests, coalescer_complete,
  coalescer_join, coalescer_new};

bench_port_mock_cap(n: int) -> int {
  c_end = loop i {
    initial .c = coalescer_new();
    while i < n;
    k = "k" ++ int_dec_str(i);
    (c1, _) = coalescer_join(c, k);
    (c2, _) = coalescer_complete(c1, k);
    c' = c2;
  }.c;
  f_end = loop i {
    initial .f = fault_script_new();
    while i < n;
    f' = fault_script_push_fault(f, #netSend, #timeout);
  }.f;
  popped = loop i {
    initial .f = f_end;
    initial .cnt = 0;
    while i < n;
    (f2, res) = fault_script_next_fault(f, #netSend);
    f' = f2;
    cnt' = cnt + (match res { #timeout -> 1, _ -> 0 });
  }.cnt;
  coalescer_active_requests(c_end) + popped
}

main() -> int = bench_port_mock_cap(16);
"#;
    let linked = link_selfhost_entry("pmu_bench", bench_entry)?;
    let unit = compile_source_with_mode(
        "port_mock_cap_pmu",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_port_mock_cap")
        .ok_or("missing bench_port_mock_cap")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep_alloc = check_scaling_fresh(
        "port_mock_cap_jit_128_to_1024",
        128,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    assert_scaling(
        &rep_alloc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    let rep_zero = check_scaling(
        "port_mock_cap_threefish_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            let pr = PortRange::ephemeral();
            for i in 0..32usize {
                let ct = threefish256_encrypt([1, 2, 3, 4], [5, 6], [(n + i) as u64, 0, 0, 0]);
                acc = acc.wrapping_add(ct[0]);
                if pr.contains(((n + i) & 0xFFFF) as u16) {
                    acc = acc.wrapping_add(1);
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);

    let quad = check_scaling(
        "port_mock_cap_neg_quad",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));

    let av = check_scaling_allocating(
        "port_mock_cap_neg_zero",
        16,
        3,
        |n| n,
        |&n| {
            keep(&vec![1u64; n].len());
        },
    )?;
    assert!(matches!(
        av.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "port_mock_cap_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "sublinear negative control must fail closed"
    );
    Ok(())
}
