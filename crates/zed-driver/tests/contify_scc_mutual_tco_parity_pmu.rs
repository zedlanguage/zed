//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//! == stripped AOT ELF < 1 MB`, `live_objects() == 0`) and Core-0 Hardware-PMU
//! `1x -> 8x` scaling + fail-closed negative controls for the 3-way mutual-TCO
//! `contify_scc` + `ssa_slp` omitted-tail-Gamma lane-extraction fix.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, WorkExpectation, WorkMetric,
    black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    OracleReport, SyntaxMode, build_aot, compile_source, verify_cli_differential_with_mode,
    verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, PortCaps, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_contify_scc_tco_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn json_escape_scan_fixture() -> &'static str {
    include_str!("fixtures/json_escape_scan_mutual_tco.zed")
}

fn assert_4way(tag: &str, source: &str, expected: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = verify_differential(tag, source, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag}: pre-PE mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF size {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    eprintln!(
        "[4way] {tag}: canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(rep)
}

#[test]
fn full_json_escape_scan_3way_mutual_tco_parity_and_aot_elf() -> TestRes {
    let src = json_escape_scan_fixture();
    let expected_n2 = "records=2 esc_needed=8 esc_seqs=8 tokens=14 out_bytes=76 val_sum=140244 chk=90089262514eef\n";

    // Full 4-way CLI/stdio differential parity at N=2 (kernel == Pre-PE == Post-PE == stripped AOT ELF).
    let cli_rep = verify_cli_differential_with_mode(
        "json_escape_scan_n2",
        src,
        &["json_escape_scan", "2"],
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(cli_rep.exit_code, 0);
    assert_eq!(String::from_utf8(cli_rep.kernel_stdout)?, expected_n2);
    assert_eq!(String::from_utf8(cli_rep.jit_pre_pe_stdout)?, expected_n2);
    assert_eq!(String::from_utf8(cli_rep.jit_post_pe_stdout)?, expected_n2);
    assert_eq!(String::from_utf8(cli_rep.aot_stdout)?, expected_n2);
    assert!(
        cli_rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "N=2 stripped AOT ELF size {} >= {}",
        cli_rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );

    // Compile at --opt release, verify 2 fused mutual-TCO SCCs, and check N=1000 stripped AOT ELF.
    let unit = compile_source("repro.zed", src, CompileConfig::at(MiddleEndLevel::Release))?;
    let me = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle-end report")?;
    assert_eq!(me.contify_sccs_fused, 2, "expected 2 fused mutual-TCO SCCs");

    let tmp = TempDirGuard::new("json_escape_scan")?;
    let exe_path = tmp.0.join("json_escape_scan_aot");
    let mut bcfg = BuildConfig::new(&exe_path);
    bcfg.port_caps = PortCaps::stdio();
    let built = build_aot(&unit, &bcfg)?;
    assert!(
        built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF size {} >= {}",
        built.binary.size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    let out = Command::new(&built.binary.path).arg("1000").output()?;
    assert!(out.status.success(), "AOT ELF failed: {:?}", out.status);
    let aot_stdout = String::from_utf8(out.stdout)?;
    assert!(
        aot_stdout.contains("out_bytes=31545") && aot_stdout.contains("chk=80dd01547b14c8"),
        "unexpected N=1000 output: {aot_stdout}"
    );
    eprintln!(
        "[json_escape_scan N=1000] sccs={} aot_bytes={} out={}",
        me.contify_sccs_fused,
        built.binary.size_bytes,
        aot_stdout.trim()
    );
    Ok(())
}

#[test]
fn minimized_2way_3way_4way_slp_tail_gamma_4way_parity() -> TestRes {
    let two_way = r#"
step_a(rem: int, c: int, acc: int) -> int =
    if (rem <= 0) { acc } else { step_b(rem - 1, c - 1, acc + rem + c) };

step_b(rem: int, c: int, acc: int) -> int =
    if (c <= 0) { step_a(rem, 3, acc + 7) } else {
        nr = rem - 1;
        nc = c - 1;
        if ((((nr + nc) / 2) * 2) == (nr + nc)) { step_b(nr, nc, acc + 11) } else { step_a(nr, nc, acc + 13) }
    };

main() -> int = step_a(20, 4, 0);
"#;
    let three_way = r#"
rec_next(n: int, acc: int) -> int =
    if (n <= 0) { acc } else { scan_b(n - 1, 5, 5, acc + 1) };

scan_b(n: int, rr: int, rc: int, acc: int) -> int =
    if (rc <= 0) {
        rec_commit(n, acc + rr)
    } else {
        nrr = rr - 1;
        nrc = rc - 1;
        if (nrc == 2) { scan_b(n, nrr, nrc, acc + 100) }
        else if (nrc == 1) { scan_b(n, nrr, nrc, acc + 200) }
        else { scan_b(n, nrr, nrc, acc + nrr + nrc + 3) }
    };

rec_commit(n: int, acc: int) -> int = rec_next(n, acc * 3 + 1);

main() -> int = rec_next(8, 0);
"#;
    let four_way = r#"
s0(n: int, rr: int, rc: int, acc: int) -> int =
    if (n <= 0) { acc } else { s1(n - 1, rr + 2, rc + 2, acc + 1) };

s1(n: int, rr: int, rc: int, acc: int) -> int =
    if (rc <= 0) { s3(n, rr, acc + 5) } else {
        nrr = rr - 1;
        nrc = rc - 1;
        if (((nrc / 2) * 2) == nrc) { s2(n, nrr, nrc, acc + 9) } else { s1(n, nrr, nrc, acc + 4) }
    };

s2(n: int, rr: int, rc: int, acc: int) -> int =
    if (rr <= 0) { s3(n, rc, acc + 17) } else { s1(n, rr - 1, rc, acc + 2) };

s3(n: int, k: int, acc: int) -> int = s0(n, (k - (k / 3) * 3), 2, acc + k);

main() -> int = s0(10, 2, 2, 0);
"#;

    for (tag, src) in [
        ("mutual_tco_2way_slp", two_way),
        ("mutual_tco_3way_slp", three_way),
        ("mutual_tco_4way_slp", four_way),
    ] {
        let rep = verify_differential(tag, src, &OracleConfig::default())?;
        assert_4way(tag, src, &rep.kernel_canonical)?;
    }
    Ok(())
}

#[test]
fn mutual_tco_3way_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let bench_src = r#"
rec_next(n: int, acc: int) -> int =
    if (n <= 0) { acc } else { scan_b(n - 1, 8, 8, acc + 1) };

scan_b(n: int, rr: int, rc: int, acc: int) -> int =
    if (rc <= 0) {
        rec_commit(n, acc + rr)
    } else {
        nrr = rr - 1;
        nrc = rc - 1;
        if (nrc == 4) { scan_b(n, nrr, nrc, acc + 13) }
        else if (nrc == 2) { scan_b(n, nrr, nrc, acc + 29) }
        else { scan_b(n, nrr, nrc, acc + nrr + nrc + 3) }
    };

rec_commit(n: int, acc: int) -> int = rec_next(n, if (acc > 10000) { acc - 10000 } else { acc + 7 });

bench_run(n: int) -> int = rec_next(n, 0);

main() -> int = bench_run(10);
"#;
    let unit = compile_source(
        "pmu_tco.zed",
        bench_src,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    let me = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle-end report")?;
    assert_eq!(me.contify_sccs_fused, 1);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let bench_sym = unit
        .interner
        .get("bench_run")
        .ok_or("missing bench_run symbol")?;
    let bench_fid = jit
        .func_by_name(bench_sym)
        .ok_or("compiled module missing bench_run")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let report = check_scaling(
        "contify_scc_3way_slp_tail_gamma",
        2_000,
        5,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(black_box(n));
            let out = jit.call_func_owned(bench_fid, &mut ctx, &[&arg]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        },
    )?;
    assert_eq!(
        report.metric,
        WorkMetric::RetiredInstructions,
        "must measure hardware PMU RetiredInstructions"
    );
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        report.work_ratio <= HARD_LIMIT_RATIO,
        "work ratio {:.3}x exceeded HARD_LIMIT_RATIO {:.2}x",
        report.work_ratio,
        HARD_LIMIT_RATIO
    );
    eprintln!(
        "[PMU 1x->8x] {} metric={:?} small={} large={} ratio={:.3}x bytes=({},{})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large
    );

    // Negative control 1: O(n^2) workload MUST fail closed with WorkLimitExceeded.
    let quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i * j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // Negative control 2: hidden heap allocation MUST fail closed with UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "neg_ctrl_hidden_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    let alloc_check = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_check, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_check:?}"
    );
    Ok(())
}
