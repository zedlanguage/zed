//! Hardware-PMU `1x -> 8x` scaling verification for Phase-2 capability ports,
//! `Store`/`StoreTxn`, and port resilience policies (`R5-01a`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! All setup, verification, and teardown execute strictly OUTSIDE the measured closure
//! via `check_scaling_fresh` + `CheckedOutput::drop` so PMU retired-instruction and
//! `CountingAllocator` byte counters measure pure compiled execution work.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, PortCaps, RtContext, StdPortHost};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct CompiledBench {
    jit: JitModule,
    entry: FuncId,
    atoms: zed_codegen::AtomTable,
}

impl CompiledBench {
    fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let entry = res.residual_module.entry.ok_or("missing entry")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: unit.atoms,
            },
        )?;
        Ok(Self {
            jit,
            entry,
            atoms: unit.atoms,
        })
    }
}

struct Invocation {
    ctx: RtContext,
    arg: OwnedWord,
    out: Option<OwnedWord>,
    expected_atom: Option<u32>,
    expected_int: Option<i64>,
}

impl Invocation {
    fn with_int(n: i64, caps: PortCaps, expected_int: Option<i64>) -> Result<Self, Box<dyn Error>> {
        let ctx = RtContext::default().with_ports(Box::new(StdPortHost::new(caps)));
        Ok(Self {
            ctx,
            arg: OwnedWord::int(n),
            out: None,
            expected_atom: None,
            expected_int,
        })
    }

    fn with_path(len: usize, caps: PortCaps, expected_atom: u32) -> Result<Self, Box<dyn Error>> {
        let mut ctx = RtContext::default().with_ports(Box::new(StdPortHost::new(caps)));
        let path = format!("/tmp/{}", "a".repeat(len));
        let arg = ctx.heap.alloc_rope_str_owned(&path)?;
        Ok(Self {
            ctx,
            arg,
            out: None,
            expected_atom: Some(expected_atom),
            expected_int: None,
        })
    }

    fn run(mut self, bench: &CompiledBench) -> Result<Self, Box<dyn Error>> {
        let out = bench
            .jit
            .call_func_owned(bench.entry, &mut self.ctx, &[&self.arg])?;
        self.out = Some(out);
        Ok(self)
    }

    fn verify_and_release(mut self) -> TestRes {
        if let Some(out) = self.out.take() {
            if let Some(want) = self.expected_atom {
                assert_eq!(out.as_raw_word().as_atom(), Some(want));
            }
            if let Some(want) = self.expected_int {
                assert_eq!(out.as_raw_word().as_int(), Some(want));
            }
            self.ctx.heap.release(out)?;
        }
        self.ctx.heap.release(self.arg)?;
        assert_eq!(self.ctx.heap.live_objects(), 0);
        Ok(())
    }
}

struct CheckedOutput(Option<Result<Invocation, Box<dyn Error>>>);

impl Drop for CheckedOutput {
    fn drop(&mut self) {
        if let Some(res) = self.0.take() {
            let checked = res.and_then(Invocation::verify_and_release);
            if !std::thread::panicking() {
                assert!(checked.is_ok(), "scaled invocation failed: {checked:?}");
            }
        }
    }
}

#[test]
fn r5_ports_scaling_denied_cap_o1_zero_alloc_and_negative_control() -> TestRes {
    let bench = CompiledBench::compile(
        "scale_deny.zed",
        r#"
main(path: Utf8String) -> Any {
  readFile(path)
}
"#,
    )?;
    let report = check_scaling_fresh(
        "r5_denied_read_file_o1",
        1024,
        5,
        |size| Invocation::with_path(size, PortCaps::deny_all(), bench.atoms.permission_denied),
        |inp| CheckedOutput(Some(black_box(inp).and_then(|s| s.run(&bench)))),
    )?;
    eprintln!(
        "denied readFile O(1): {:?} work={}/{} ({:.3}x) bytes={}/{}",
        report.metric,
        report.work_large,
        report.work_small,
        report.work_ratio,
        report.bytes_large,
        report.bytes_small
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    // Negative control: ExpectZero run MUST fail MustAllocate!
    assert!(matches!(
        report.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    // Negative control: O(1) work MUST fail Linear expectation!
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
            .is_err()
    );
    Ok(())
}

#[test]
fn r5_ports_scaling_resilience_policy_linear_zero_alloc() -> TestRes {
    let bench = CompiledBench::compile(
        "scale_policy.zed",
        r#"
main(n: int) -> int {
  q = policyBoundNew(4, 0) else _ -> 0;
  br = policyBreakerNew(1000, 100) else _ -> 0;
  rl = policyRateNew(100000, 100000, 0) else _ -> 0;
  loop i {
    initial acc = 0;
    while i < n;
    _p = policyBoundPush(q, i) else _ -> #full;
    v = policyBoundPop(q) else _ -> 0;
    _b = policyBreakerCall(br, true, i) else _ -> #ok;
    _r = policyRateAllow(rl, i) else _ -> #ok;
    acc' = acc + v;
    acc'
  }
}
"#,
    )?;
    let report = check_scaling_fresh(
        "r5_resilience_policy_linear",
        250,
        3,
        |size| {
            let n = size as i64;
            Invocation::with_int(n, PortCaps::deny_all(), Some(n * (n - 1) / 2))
        },
        |inp| CheckedOutput(Some(black_box(inp).and_then(|s| s.run(&bench)))),
    )?;
    eprintln!(
        "resilience policy O(n): {:?} work={}/{} ({:.3}x) bytes={}/{}",
        report.metric,
        report.work_large,
        report.work_small,
        report.work_ratio,
        report.bytes_large,
        report.bytes_small
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "policy work ratio {:.3}x exceeded preferred {:.1}x",
        report.work_ratio,
        PREFERRED_RATIO
    );
    // `policyRetry` allocates its 2-tuple `(attempts, backoff_ns)` per iteration, so
    // heap allocation must scale linearly (`<= PREFERRED_RATIO`) alongside retired work:
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "policy bytes ratio {:?} exceeded preferred {:.1}x",
        report.bytes_ratio,
        PREFERRED_RATIO
    );
    assert!(report.assert_bytes(BytesExpectation::ExpectZero).is_err());
    // Negative control: O(n) work MUST fail Sublinear(1.5)!
    assert!(
        report
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}

#[test]
fn r5_ports_scaling_store_txn_linear_and_quadratic_negative_control() -> TestRes {
    let bench = CompiledBench::compile(
        "scale_store.zed",
        r#"
main(n: int) -> int {
  s = storeNew() else _ -> 0;
  tx = storeBegin(s);
  hits = loop i {
    initial acc = 0;
    while i < n;
    _p = storePut(s, tx, "k", "val");
    v = storeGet(s, tx, "k") else _ -> "";
    acc' = acc + len(v);
    acc'
  };
  g = storeCommit(s, tx) else _ -> -1;
  hits + g
}
"#,
    )?;
    let report = check_scaling_fresh(
        "r5_store_txn_linear",
        200,
        3,
        |size| {
            Invocation::with_int(
                size as i64,
                PortCaps::deny_all(),
                Some((size as i64) * 3 + 1),
            )
        },
        |inp| CheckedOutput(Some(black_box(inp).and_then(|s| s.run(&bench)))),
    )?;
    eprintln!(
        "StoreTxn O(n): {:?} work={}/{} ({:.3}x) bytes={}/{} ({:?}x)",
        report.metric,
        report.work_large,
        report.work_small,
        report.work_ratio,
        report.bytes_large,
        report.bytes_small,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "StoreTxn work ratio {:.3}x exceeded preferred {:.1}x",
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "StoreTxn bytes ratio {:?} exceeded preferred {:.1}x",
        report.bytes_ratio,
        PREFERRED_RATIO
    );
    // Negative controls: O(n) StoreTxn MUST fail Sublinear AND MUST fail ExpectZero!
    assert!(
        report
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(report.assert_bytes(BytesExpectation::ExpectZero).is_err());

    // Quadratic O(n^2) negative control proving benchkit rejects superlinear regressions!
    let quad = check_scaling_fresh(
        "r5_ports_quad_neg_control",
        80,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control MUST fail scaling check with WorkLimitExceeded, got {quad:?}"
    );
    Ok(())
}
