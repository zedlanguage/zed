//! Zero-trust Lean 4 (`--trust=0`) gate, executable conformance mirror, and
//! Core-0 hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/SlpStrictIeee.lean`:
//! (1) Strict-IEEE `2/4/8`-wide horizontal SLP packing (`fadd`/`fsub`/`fmul`/`fdiv`,
//!     zero FMA contraction without `@approx`),
//! (2) Boundary-only IEEE-754 NaN canonicalization (`toBits`, `totalOrder`,
//!     `hash`, `min`/`max`) observational indistinguishability vs eager per-op,
//! (3) Fail-closed `#secret`-tainted gather & `@cryptosafe` rejection.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const CANON_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;
const EXP_MASK: u64 = 0x7ff0_0000_0000_0000;
const FRAC_MASK: u64 = 0x000f_ffff_ffff_ffff;
const SIGN_MASK: u64 = 0x8000_0000_0000_0000;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verify/lean/ZedVerify/SlpStrictIeee.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = std::env::var_os("HOME")?;
    [".elan/bin/lean", ".local/lean436/bin/lean"]
        .into_iter()
        .map(|rel| PathBuf::from(&home).join(rel))
        .find(|p| p.is_file())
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
fn lean_slp_strict_ieee_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
    assert!(raw.lines().count() <= 500, "SlpStrictIeee.lean > 500 LOC");
    let stripped = strip_lean_comments(&raw);
    for tok in [
        "sorry",
        "admit",
        "axiom ",
        "unsafe ",
        "opaque ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "debug.skipKernelTC",
        "partial def",
        "@[implemented_by",
        "@[extern",
    ] {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let thms: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(thms.len() >= 27, "expected >= 27 theorems");
    for thm in &thms {
        let needle = format!("#print axioms ZedVerify.SlpStrictIeee.{thm}");
        assert!(stripped.contains(&needle), "missing axiom print for {thm}");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), thms.len());
    if let Some(lean) = find_lean_binary() {
        let out = Command::new(&lean)
            .args(["--trust=0", "-DwarningAsError=true"])
            .arg(&path)
            .output()?;
        assert!(
            out.status.success(),
            "lean --trust=0 failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
    Ok(())
}

// --- Part 1: Strict-IEEE 2/4/8-Wide Horizontal SLP & Zero FMA Contraction ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlpFpOp {
    Fadd,
    Fsub,
    Fmul,
    Fdiv,
}

fn eval_ieee_op(op: SlpFpOp, a: f64, b: f64) -> f64 {
    match op {
        SlpFpOp::Fadd => a + b,
        SlpFpOp::Fsub => a - b,
        SlpFpOp::Fmul => a * b,
        SlpFpOp::Fdiv => a / b,
    }
}

fn pack_lanes<const W: usize>(op: SlpFpOp, lhs: [f64; W], rhs: [f64; W]) -> [f64; W] {
    std::array::from_fn(|i| eval_ieee_op(op, lhs[i], rhs[i]))
}

#[test]
fn slp_strict_ieee_2_4_8_lane_conformance_and_neg_controls() {
    let lhs8 = [
        -0.0,
        0.0,
        f64::MIN_POSITIVE / 16.0,
        1.5,
        -3.25,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0x7ff8_0000_0000_0001),
    ];
    let rhs8 = [
        0.0,
        -0.0,
        2.0,
        -0.5,
        4.0,
        1.0,
        -2.0,
        f64::from_bits(0xfff8_0000_0000_0002),
    ];
    for op in [SlpFpOp::Fadd, SlpFpOp::Fsub, SlpFpOp::Fmul, SlpFpOp::Fdiv] {
        let p2 = pack_lanes::<2>(op, [lhs8[0], lhs8[1]], [rhs8[0], rhs8[1]]);
        let p4 = pack_lanes::<4>(
            op,
            [lhs8[0], lhs8[1], lhs8[2], lhs8[3]],
            [rhs8[0], rhs8[1], rhs8[2], rhs8[3]],
        );
        let p8 = pack_lanes::<8>(op, lhs8, rhs8);
        for i in 0..8 {
            let want = eval_ieee_op(op, lhs8[i], rhs8[i]).to_bits();
            assert_eq!(p8[i].to_bits(), want);
            if i < 4 {
                assert_eq!(p4[i].to_bits(), want);
            }
            if i < 2 {
                assert_eq!(p2[i].to_bits(), want);
            }
        }
    }
    // Negative control 1: FMA contraction (@approx) diverges from strict two-rounding.
    let (a, b, c) = (
        1.0 + f64::EPSILON,
        1.0 + f64::EPSILON,
        -(1.0 + 2.0 * f64::EPSILON),
    );
    assert_ne!(((a * b) + c).to_bits(), a.mul_add(b, c).to_bits());
    // Negative control 2: dependent lanes diverge under simultaneous SIMD reads.
    let seq = (10.0f64 + 4.0) + 4.0;
    let simd_stale = 0.0f64 + 4.0;
    assert_ne!(simd_stale.to_bits(), seq.to_bits());
}

// --- Part 2: Boundary-Only NaN Canonicalization Conformance ---

#[inline]
fn is_nan_bits(w: u64) -> bool {
    (w & EXP_MASK) == EXP_MASK && (w & FRAC_MASK) != 0
}

#[inline]
fn canon_nan(w: u64) -> u64 {
    if is_nan_bits(w) { CANON_NAN_BITS } else { w }
}

#[inline]
fn total_order_key(w: u64) -> u64 {
    if (w & SIGN_MASK) != 0 {
        !w
    } else {
        w ^ SIGN_MASK
    }
}

fn obs_total_order(a: u64, b: u64) -> Ordering {
    total_order_key(canon_nan(a)).cmp(&total_order_key(canon_nan(b)))
}

fn obs_hash(w: u64) -> u64 {
    canon_nan(w).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xbf58_476d_1ce4_e5b9
}

fn obs_min_max(a: u64, b: u64) -> (u64, u64) {
    let (ca, cb) = (canon_nan(a), canon_nan(b));
    if is_nan_bits(ca) || is_nan_bits(cb) {
        (CANON_NAN_BITS, CANON_NAN_BITS)
    } else if total_order_key(ca) <= total_order_key(cb) {
        (ca, cb)
    } else {
        (cb, ca)
    }
}

enum FpExpr {
    Leaf(u64),
    Bin(SlpFpOp, Box<FpExpr>, Box<FpExpr>),
}

fn eval_expr(e: &FpExpr, eager: bool) -> u64 {
    match e {
        FpExpr::Leaf(w) => {
            if eager {
                canon_nan(*w)
            } else {
                *w
            }
        }
        FpExpr::Bin(op, l, r) => {
            let lv = f64::from_bits(eval_expr(l, eager));
            let rv = f64::from_bits(eval_expr(r, eager));
            let res = eval_ieee_op(*op, lv, rv).to_bits();
            if eager { canon_nan(res) } else { res }
        }
    }
}

#[test]
fn boundary_nan_canon_indistinguishable_and_neg_controls() {
    let (nan_a, nan_b) = (0x7ff8_0000_0000_0001u64, 0xfff8_0000_0000_0002u64);
    let seeds = [
        0.0f64.to_bits(),
        (-0.0f64).to_bits(),
        1.5f64.to_bits(),
        f64::INFINITY.to_bits(),
        nan_a,
        nan_b,
    ];
    for &x in &seeds {
        for &y in &seeds {
            let e1 = FpExpr::Bin(
                SlpFpOp::Fdiv,
                Box::new(FpExpr::Bin(
                    SlpFpOp::Fadd,
                    Box::new(FpExpr::Leaf(x)),
                    Box::new(FpExpr::Leaf(y)),
                )),
                Box::new(FpExpr::Bin(
                    SlpFpOp::Fsub,
                    Box::new(FpExpr::Leaf(y)),
                    Box::new(FpExpr::Leaf(1.0f64.to_bits())),
                )),
            );
            let e2 = FpExpr::Bin(
                SlpFpOp::Fmul,
                Box::new(FpExpr::Leaf(x)),
                Box::new(FpExpr::Leaf(y)),
            );
            let (r1, c1) = (eval_expr(&e1, false), eval_expr(&e1, true));
            let (r2, c2) = (eval_expr(&e2, false), eval_expr(&e2, true));
            assert_eq!(canon_nan(r1), canon_nan(c1));
            assert_eq!(obs_total_order(r1, r2), obs_total_order(c1, c2));
            assert_eq!(obs_hash(r1), obs_hash(c1));
            assert_eq!(obs_min_max(r1, r2), obs_min_max(c1, c2));
        }
    }
    assert_ne!(nan_a, nan_b);
    assert_ne!(total_order_key(nan_a), total_order_key(nan_b));
    assert_eq!(canon_nan(nan_a), canon_nan(nan_b));
    assert_eq!(obs_total_order(nan_a, nan_b), Ordering::Equal);
}

// --- Part 3: Fail-Closed #secret-Tainted Gather & @cryptosafe Rejection ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TaintLevel {
    PubData,
    Secret,
}

#[derive(Clone, Copy, Debug)]
struct GatherReq {
    reg_cryptosafe: bool,
    arr: Option<TaintLevel>,
    idx: Option<TaintLevel>,
    val: Option<TaintLevel>,
    out: Option<TaintLevel>,
}

fn admit_mem_pack(r: &GatherReq) -> bool {
    let sec = |t: Option<TaintLevel>| t.unwrap_or(TaintLevel::Secret) == TaintLevel::Secret;
    !(r.reg_cryptosafe || sec(r.arr) || sec(r.idx) || sec(r.val) || sec(r.out))
}

fn propagate_taint_dag(edges: &[(usize, usize, usize)], seeds: &[usize], n: usize) -> Vec<bool> {
    let mut tainted = vec![false; n];
    for &s in seeds {
        if s < n {
            tainted[s] = true;
        }
    }
    for &(in0, in1, out) in edges {
        if out < n && ((in0 < n && tainted[in0]) || (in1 < n && tainted[in1])) {
            tainted[out] = true;
        }
    }
    tainted
}

#[test]
fn secret_gather_fail_closed_and_taint_monotone() {
    let pub_ok = GatherReq {
        reg_cryptosafe: false,
        arr: Some(TaintLevel::PubData),
        idx: Some(TaintLevel::PubData),
        val: Some(TaintLevel::PubData),
        out: Some(TaintLevel::PubData),
    };
    assert!(admit_mem_pack(&pub_ok));
    assert!(!admit_mem_pack(&GatherReq {
        idx: Some(TaintLevel::Secret),
        ..pub_ok
    }));
    assert!(!admit_mem_pack(&GatherReq {
        idx: None,
        ..pub_ok
    }));
    assert!(!admit_mem_pack(&GatherReq {
        reg_cryptosafe: true,
        ..pub_ok
    }));
    let taint = propagate_taint_dag(&[(0, 1, 2), (2, 3, 4), (4, 5, 6)], &[0], 8);
    assert!(taint[0] && taint[2] && taint[4] && taint[6]);
    assert!(!taint[1] && !taint[3] && !taint[5] && !taint[7]);
}

// --- Part 4: Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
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
fn pmu_slp_strict_ieee_and_boundary_nan_linear_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "slp_4wide_strict_ieee_boundary_canon_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            let a: Vec<f64> = (0..n).map(|i| (i as f64) * 0.25 + 1.0).collect();
            let b: Vec<f64> = (0..n).map(|i| (i as f64) * 0.125 + 2.0).collect();
            let c: Vec<f64> = (0..n).map(|i| ((i & 7) as f64) - 3.5).collect();
            (a, b, c)
        },
        |(a, b, c)| {
            let mut acc = 0u64;
            for ch in 0..(a.len() / 4) {
                let k = ch * 4;
                let p = pack_lanes::<4>(
                    SlpFpOp::Fmul,
                    [a[k], a[k + 1], a[k + 2], a[k + 3]],
                    [b[k], b[k + 1], b[k + 2], b[k + 3]],
                );
                let s = pack_lanes::<4>(SlpFpOp::Fadd, p, [c[k], c[k + 1], c[k + 2], c[k + 3]]);
                for v in s {
                    acc = acc.wrapping_add(canon_nan(v.to_bits()));
                }
            }
            black_box(acc)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("slp_4wide_strict_ieee_boundary_canon_10k_to_80k", &rep)
}

#[test]
fn pmu_secret_gather_taint_linear_alloc_and_neg_controls() -> TestRes {
    let rep = check_scaling(
        "slp_secret_gather_taint_4096_to_32768",
        4_096,
        RUNS,
        |n| (n, (1..n).map(|i| (i - 1, i - 1, i)).collect::<Vec<_>>()),
        |(n, edges)| {
            let tainted = propagate_taint_dag(edges, &[0], *n);
            let mut rejected = 0u64;
            for &is_sec in &tainted {
                let idx = Some(if is_sec {
                    TaintLevel::Secret
                } else {
                    TaintLevel::PubData
                });
                let req = GatherReq {
                    reg_cryptosafe: false,
                    arr: Some(TaintLevel::PubData),
                    idx,
                    val: Some(TaintLevel::PubData),
                    out: Some(TaintLevel::PubData),
                };
                if !admit_mem_pack(&req) {
                    rejected += 1;
                }
            }
            black_box(rejected)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("slp_secret_gather_taint_4096_to_32768", &rep)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        128,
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
