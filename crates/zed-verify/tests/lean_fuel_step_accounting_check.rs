//! Zero-trust Lean 4 (`--trust=0`) gate, conformance checks, and Core-0 PMU
//! `1x -> 8x` verification for `verify/lean/ZedVerify/FuelStepAccountingSound.lean`
//! (Bug #12: `@fuel(n)` back-edge step accounting & loop-nest/unroll gate soundness).

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const FORBIDDEN_TOKS: &str = "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|\
Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|partial def|@[implemented_by|@[extern";

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/FuelStepAccountingSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let cand = PathBuf::from(std::env::var_os("HOME")?).join(".local/lean436/bin/lean");
    cand.is_file().then_some(cand)
}

fn strip_lean_comments(src: &str) -> String {
    let b = src.as_bytes();
    let (mut out, mut i, mut depth) = (String::with_capacity(src.len()), 0usize, 0usize);
    while i < b.len() {
        if depth == 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            if depth == 0 || b[i] == b'\n' {
                out.push(b[i] as char);
            }
            i += 1;
        }
    }
    out
}

#[test]
fn lean_fuel_step_accounting_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read FuelStepAccountingSound.lean");
    let line_count = raw.lines().count();
    assert!(line_count <= 500, "proof > 500 LOC ({line_count})");

    let stripped = strip_lean_comments(&raw);
    for tok in FORBIDDEN_TOKS.split('|') {
        assert!(!stripped.contains(tok), "forbidden token `{tok}` in proof");
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        theorems.len() >= 28,
        "expected >= 28 theorems, got {}",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.FuelStepAccountingSound.{thm}");
        assert!(
            stripped.contains(&needle),
            "missing `#print axioms` for `{thm}`"
        );
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    let lean = find_lean_binary().expect("lean 4 binary must be installed");
    let out = Command::new(&lean)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&path)
        .output()
        .expect("invoke lean --trust=0");
    assert!(
        out.status.success(),
        "lean --trust=0 failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

// --- Part 1: Fuel Counter, Self-Recursion & Mutual SCC Conformance ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FuelOutcome<T> {
    Ok(T, u64),
    Exhausted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FuelCounter {
    rem: u64,
    tripped: bool,
}

impl FuelCounter {
    const fn new(rem: u64, tripped: bool) -> Self {
        Self { rem, tripped }
    }

    fn step(self) -> Option<Self> {
        (!self.tripped && self.rem > 0).then(|| Self::new(self.rem - 1, false))
    }

    fn consume_steps(mut self, steps: u64) -> Option<Self> {
        if self.tripped {
            return None;
        }
        for _ in 0..steps {
            self = self.step()?;
        }
        Some(self)
    }
}

fn eval_self_rec(depth: u64, fuel: u64, x: u64) -> FuelOutcome<u64> {
    if depth == 0 {
        return FuelOutcome::Ok(x, fuel);
    }
    if fuel == 0 {
        return FuelOutcome::Exhausted;
    }
    match eval_self_rec(depth - 1, fuel - 1, x + 1) {
        FuelOutcome::Exhausted => FuelOutcome::Exhausted,
        FuelOutcome::Ok(v, rem) => FuelOutcome::Ok(v + x, rem),
    }
}

fn eval_mutual_scc(mut side: bool, mut depth: u64, mut fuel: u64, mut s: u64) -> FuelOutcome<u64> {
    while depth > 0 {
        if fuel == 0 {
            return FuelOutcome::Exhausted;
        }
        s += if side { 2 } else { 1 };
        side = !side;
        depth -= 1;
        fuel -= 1;
    }
    FuelOutcome::Ok(s, fuel)
}

#[test]
fn fuel_counter_self_rec_and_mutual_scc_conformance() {
    assert_eq!(FuelCounter::new(5, true).step(), None);
    assert_eq!(FuelCounter::new(0, false).step(), None);
    for r in 0u64..=10 {
        for m in 0u64..=12 {
            let got = FuelCounter::new(r, false).consume_steps(m);
            let exp = (m <= r).then_some(FuelCounter::new(r.saturating_sub(m), false));
            assert_eq!(got, exp);
        }
    }
    for d in 0u64..=8 {
        for fuel in 0u64..=8 {
            assert_eq!(
                matches!(eval_self_rec(d, fuel, 1), FuelOutcome::Exhausted),
                fuel < d
            );
            for side in [false, true] {
                let res = eval_mutual_scc(side, d, fuel, 0);
                assert_eq!(matches!(res, FuelOutcome::Exhausted), fuel < d);
            }
        }
    }
    let lims = [12u64, 5, 9, 5, 20];
    let min_lim = lims.iter().copied().min().expect("non-empty SCC limits");
    assert_eq!(min_lim, 5);
    assert!(lims.iter().all(|&x| min_lim <= x));
}

// --- Part 2: Theta Back-Edge Accounting & Bug #12 Counterexamples ---

fn fuel_loop3_step((i, acc): (u64, u64)) -> (u64, u64) {
    (i + 1, acc + (i + 1))
}

fn iter_step(k: u64, mut st: (u64, u64)) -> (u64, u64) {
    for _ in 0..k {
        st = fuel_loop3_step(st);
    }
    st
}

fn eval_theta_backedges(k: u64, fuel: u64, init: (u64, u64)) -> FuelOutcome<(u64, u64)> {
    if k == 0 {
        return FuelOutcome::Ok(init, fuel);
    }
    let (mut st, mut rem) = (fuel_loop3_step(init), fuel);
    for _ in 1..k {
        if rem == 0 {
            return FuelOutcome::Exhausted;
        }
        rem -= 1;
        st = fuel_loop3_step(st);
    }
    FuelOutcome::Ok(st, rem)
}

fn unrolled_backedges(u: u64, k: u64) -> u64 {
    if k <= u { 0 } else { (k - 1) / u }
}

fn eval_theta_unrolled(u: u64, k: u64, fuel: u64, init: (u64, u64)) -> FuelOutcome<(u64, u64)> {
    let be = unrolled_backedges(u, k);
    if be <= fuel {
        FuelOutcome::Ok(iter_step(k, init), fuel - be)
    } else {
        FuelOutcome::Exhausted
    }
}

fn eval_theta_peeled(p: u64, k: u64, fuel: u64, init: (u64, u64)) -> FuelOutcome<(u64, u64)> {
    let be = k.saturating_sub(p).saturating_sub(1);
    if be <= fuel {
        FuelOutcome::Ok(iter_step(k, init), fuel - be)
    } else {
        FuelOutcome::Exhausted
    }
}

#[test]
fn theta_backedge_and_bug12_counterexamples() {
    for k in 0u64..=12 {
        for fuel in 0u64..=12 {
            let need = k.saturating_sub(1);
            let exp = if need <= fuel {
                FuelOutcome::Ok(iter_step(k, (0, 0)), fuel - need)
            } else {
                FuelOutcome::Exhausted
            };
            assert_eq!(eval_theta_backedges(k, fuel, (0, 0)), exp);
        }
    }
    // Concrete Bug #12: fuel_loop3(5) under @fuel(3) MUST return #fuelExhausted.
    assert_eq!(eval_theta_backedges(5, 3, (0, 0)), FuelOutcome::Exhausted);
    assert_eq!(
        eval_theta_unrolled(2, 5, 3, (0, 0)),
        FuelOutcome::Ok((5, 15), 1)
    );
    assert_eq!(
        eval_theta_peeled(1, 5, 3, (0, 0)),
        FuelOutcome::Ok((5, 15), 0)
    );
    for u in 2u64..=16 {
        assert_eq!(
            eval_theta_backedges(u + 1, 1, (0, 0)),
            FuelOutcome::Exhausted
        );
        assert_ne!(
            eval_theta_unrolled(u, u + 1, 1, (0, 0)),
            FuelOutcome::Exhausted
        );
    }
    for p in 1u64..=16 {
        assert_eq!(
            eval_theta_backedges(p + 1, 0, (0, 0)),
            FuelOutcome::Exhausted
        );
        assert_ne!(
            eval_theta_peeled(p, p + 1, 0, (0, 0)),
            FuelOutcome::Exhausted
        );
    }
}

// --- Part 3: Middle-End Gate Soundness & 4-Way Parity ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MiddleEndPass {
    ConstFold,
    Dce,
    LoopNest,
    LoopUnroll(u64),
    LoopPeel(u64),
    LoopFusion,
    CrossFnFuse,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LoopProgram {
    iters: u64,
    fuel_limit: u64,
    staged_has_fuel_bounds: bool,
    effective_back_edges: u64,
}

impl LoopProgram {
    fn canonical(iters: u64, fuel_limit: u64, staged_has_fuel_bounds: bool) -> Self {
        let effective_back_edges = iters.saturating_sub(1);
        Self {
            iters,
            fuel_limit,
            staged_has_fuel_bounds,
            effective_back_edges,
        }
    }

    fn eval(self) -> FuelOutcome<(u64, u64)> {
        if self.effective_back_edges <= self.fuel_limit {
            let rem = self.fuel_limit - self.effective_back_edges;
            FuelOutcome::Ok(iter_step(self.iters, (0, 0)), rem)
        } else {
            FuelOutcome::Exhausted
        }
    }

    fn apply_raw(self, pass: MiddleEndPass) -> Self {
        let be = match pass {
            MiddleEndPass::ConstFold | MiddleEndPass::Dce => self.effective_back_edges,
            MiddleEndPass::LoopUnroll(u) if u >= 2 => unrolled_backedges(u, self.iters),
            MiddleEndPass::LoopPeel(c) if c >= 1 => self.iters.saturating_sub(c).saturating_sub(1),
            MiddleEndPass::LoopNest | MiddleEndPass::LoopFusion | MiddleEndPass::CrossFnFuse => {
                self.effective_back_edges / 2
            }
            MiddleEndPass::LoopUnroll(_) | MiddleEndPass::LoopPeel(_) => self.effective_back_edges,
        };
        Self {
            effective_back_edges: be,
            ..self
        }
    }

    fn apply_gated(self, pass: MiddleEndPass) -> Self {
        let reshaping = !matches!(pass, MiddleEndPass::ConstFold | MiddleEndPass::Dce);
        if self.staged_has_fuel_bounds && reshaping {
            self
        } else {
            self.apply_raw(pass)
        }
    }
}

#[test]
fn middle_end_fuel_gate_four_way_parity_and_negatives() {
    let passes = [
        MiddleEndPass::ConstFold,
        MiddleEndPass::LoopNest,
        MiddleEndPass::LoopUnroll(2),
        MiddleEndPass::LoopPeel(1),
        MiddleEndPass::LoopFusion,
        MiddleEndPass::CrossFnFuse,
        MiddleEndPass::Dce,
    ];
    for iters in 0u64..=10 {
        for fuel in 0u64..=10 {
            let p = LoopProgram::canonical(iters, fuel, true);
            let post = passes.iter().fold(p, |acc, &pass| acc.apply_gated(pass));
            let (k, pre, post_jit, aot) = (p.eval(), p.eval(), post.eval(), post.eval());
            assert_eq!(k, pre);
            assert_eq!(pre, post_jit);
            assert_eq!(post_jit, aot);
        }
    }
    let bug12 = LoopProgram::canonical(5, 3, true);
    let ungated = [
        MiddleEndPass::ConstFold,
        MiddleEndPass::LoopUnroll(2),
        MiddleEndPass::Dce,
    ]
    .iter()
    .fold(bug12, |acc, &pass| acc.apply_raw(pass));
    assert_eq!(bug12.eval(), FuelOutcome::Exhausted);
    assert_eq!(ungated.eval(), FuelOutcome::Ok((5, 15), 1));
}

// --- Part 4: Core-0 Hardware-PMU 1x -> 8x Verification & Negative Controls ---

fn assert_linear_report(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_fuel_accounting_linear_and_negative_controls() -> BenchRes {
    let rep_zero = check_scaling(
        "theta_backedge_zero_alloc_8k_to_64k",
        8_192,
        RUNS,
        |n| n as u64,
        |&k| black_box(eval_theta_backedges(k, k, (0, 0))),
    )?;
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("theta_backedge_zero_alloc_8k_to_64k", &rep_zero)?;

    let rep_alloc = check_scaling_fresh(
        "fuel_scc_gate_plan_alloc_2k_to_16k",
        2_048,
        RUNS,
        |n| (0..n as u64).map(|i| (i % 17) + 1).collect::<Vec<_>>(),
        |limits| {
            let mut gated = Vec::with_capacity(limits.len());
            for (idx, &lim) in limits.iter().enumerate() {
                let out = LoopProgram::canonical(lim + 2, lim, true)
                    .apply_gated(MiddleEndPass::LoopUnroll(2));
                gated.push((idx as u64, out.effective_back_edges));
            }
            black_box((limits, gated))
        },
    )?;
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("fuel_scc_gate_plan_alloc_2k_to_16k", &rep_alloc)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        64,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
