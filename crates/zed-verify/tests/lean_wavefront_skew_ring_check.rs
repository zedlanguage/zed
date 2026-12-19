//! Zero-trust Lean 4 (`--trust=0`) gate, conformance mirrors, and hardware-PMU
//! `1x -> 8x` scaling checks for `verify/lean/ZedVerify/WavefrontSkewRing.lean`:
//! (1) Unimodular skew matrices (`det = +-1`) as lattice bijections (2D & 3D),
//! (2) Positive hyperplane normal (`n . d > 0`) causality & SIMD independence,
//! (3) Rolling-ring modulo indexing (`t mod k`, `k > max_d (n . d)`) reuse.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verify/lean/ZedVerify/WavefrontSkewRing.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = std::env::var_os("HOME")?;
    for rel in [".local/lean436/bin/lean", ".elan/bin/lean"] {
        let cand = PathBuf::from(&home).join(rel);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut d) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        let pair = (b[i], b.get(i + 1).copied().unwrap_or(0));
        match (d, pair) {
            (_, (b'/', b'-')) => (d, i) = (d + 1, i + 2),
            (n, (b'-', b'/')) if n > 0 => (d, i) = (n - 1, i + 2),
            (n, (b'\n', _)) if n > 0 => {
                out.push('\n');
                i += 1;
            }
            (n, _) if n > 0 => i += 1,
            (0, (b'-', b'-')) => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            _ => {
                out.push(b[i] as char);
                i += 1;
            }
        }
    }
    out
}

#[test]
fn lean_wavefront_skew_ring_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read WavefrontSkewRing.lean");
    assert!(
        raw.lines().count() <= 500,
        "WavefrontSkewRing.lean > 500 LOC"
    );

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

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 26, "expected >= 26 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.WavefrontSkewRing.{thm}");
        assert!(
            stripped.contains(&needle),
            "missing `#print axioms` for `{thm}`"
        );
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    if let Some(lean) = find_lean_binary() {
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
}

// --- Part 1: Unimodular Skew Matrices (2D & 3D) Conformance ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Mat2(i64, i64, i64, i64);

impl Mat2 {
    const fn det(self) -> i64 {
        self.0 * self.3 - self.1 * self.2
    }
    const fn is_unimodular(self) -> bool {
        matches!(self.det(), 1 | -1)
    }
    const fn apply(self, p: (i64, i64)) -> (i64, i64) {
        (self.0 * p.0 + self.1 * p.1, self.2 * p.0 + self.3 * p.1)
    }
    const fn mul(self, r: Self) -> Self {
        Self(
            self.0 * r.0 + self.1 * r.2,
            self.0 * r.1 + self.1 * r.3,
            self.2 * r.0 + self.3 * r.2,
            self.2 * r.1 + self.3 * r.3,
        )
    }
    const fn inv(self) -> Self {
        if self.det() == 1 {
            Self(self.3, -self.1, -self.2, self.0)
        } else {
            Self(-self.3, self.1, self.2, -self.0)
        }
    }
}

const fn skew3_apply(f10: i64, f20: i64, f21: i64, p: (i64, i64, i64)) -> (i64, i64, i64) {
    (p.0, f10 * p.0 + p.1, f20 * p.0 + f21 * p.1 + p.2)
}

const fn skew3_inv(f10: i64, f20: i64, f21: i64, q: (i64, i64, i64)) -> (i64, i64, i64) {
    (
        q.0,
        q.1 - f10 * q.0,
        q.2 - f21 * q.1 + (f10 * f21 - f20) * q.0,
    )
}

#[test]
fn unimodular_skew_bijection_conformance_and_negatives() {
    let u1 = Mat2(1, 0, 2, 1).mul(Mat2(1, -3, 0, 1));
    let u2 = u1.mul(Mat2(0, 1, 1, 0));
    assert!(u1.is_unimodular() && u1.det() == 1);
    assert!(u2.is_unimodular() && u2.det() == -1);
    assert_eq!(u2.det(), u1.det() * Mat2(0, 1, 1, 0).det());

    for m in [u1, u2] {
        let inv = m.inv();
        assert!(inv.is_unimodular());
        for x in -4..=4 {
            for y in -4..=4 {
                assert_eq!(inv.apply(m.apply((x, y))), (x, y));
                assert_eq!(m.apply(inv.apply((x, y))), (x, y));
            }
        }
    }
    for x in -3..=3 {
        for y in -3..=3 {
            for z in -3..=3 {
                let p = (x, y, z);
                assert_eq!(skew3_inv(2, -1, 3, skew3_apply(2, -1, 3, p)), p);
                assert_eq!(skew3_apply(2, -1, 3, skew3_inv(2, -1, 3, p)), p);
            }
        }
    }
    // Negative controls: det = 0 collides; det = 2 fails surjectivity onto (1, 0).
    let (singular, det2) = (Mat2(1, 1, 2, 2), Mat2(2, 0, 0, 1));
    assert!(!singular.is_unimodular() && singular.apply((0, 0)) == singular.apply((1, -1)));
    assert!(!det2.is_unimodular());
    for x in -8..=8 {
        for y in -8..=8 {
            assert_ne!(det2.apply((x, y)), (1, 0));
        }
    }
}

// --- Part 2: Hyperplane Positivity & Intra-Wavefront Independence ---

const fn dot2(n: (i64, i64), p: (i64, i64)) -> i64 {
    n.0 * p.0 + n.1 * p.1
}

const fn dot3(n: (i64, i64, i64), p: (i64, i64, i64)) -> i64 {
    n.0 * p.0 + n.1 * p.1 + n.2 * p.2
}

#[test]
fn hyperplane_positivity_simd_conformance_and_negatives() {
    let (n2, v2) = ((2, 1), (1, -2));
    let deps2 = [(1, 0), (0, 1), (1, 1), (1, -1)];
    assert!(deps2.iter().all(|&d| dot2(n2, d) > 0) && dot2(n2, v2) == 0);

    let base = (4, 5);
    for j1 in 0..4 {
        let p = (base.0 + j1 * v2.0, base.1 + j1 * v2.1);
        assert_eq!(dot2(n2, p), dot2(n2, base));
        for &d in &deps2 {
            let dep_cell = (p.0 - d.0, p.1 - d.1);
            assert!(dot2(n2, dep_cell) < dot2(n2, p));
            for j2 in 0..4 {
                assert_ne!(dep_cell, (base.0 + j2 * v2.0, base.1 + j2 * v2.1));
            }
        }
    }
    let u = Mat2(1, 0, 2, 1).mul(Mat2(1, 1, 0, 1));
    let ui = u.inv();
    let n_prime = (ui.0 * n2.0 + ui.2 * n2.1, ui.1 * n2.0 + ui.3 * n2.1);
    for &d in &deps2 {
        assert_eq!(dot2(n_prime, u.apply(d)), dot2(n2, d));
    }

    let (n3, v3) = ((1, 1, 1), (1, -1, 0));
    let deps3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0)];
    assert!(deps3.iter().all(|&d| dot3(n3, d) > 0) && dot3(n3, v3) == 0);
    for j1 in 0..4 {
        let p = (3 + j1 * v3.0, 4 + j1 * v3.1, 2 + j1 * v3.2);
        for &d in &deps3 {
            assert!(dot3(n3, (p.0 - d.0, p.1 - d.1, p.2 - d.2)) < dot3(n3, p));
        }
    }
    // Negative control: n = (1, 0) has n . (0, 1) = 0 -> intra-wave RAW hazard.
    assert_eq!(dot2((1, 0), (0, 1)), 0);
    assert_eq!(dot2((1, 0), (5, 1)), dot2((1, 0), (5, 0)));
}

// --- Part 3: Rolling-Ring Modulo Indexing & Full-Grid vs. Ring DP Parity ---

const fn ring_slot(t: i64, w_min: i64, k: i64) -> usize {
    (t - w_min).rem_euclid(k) as usize
}

/// 2D DP `dp[i][j] = 1 + dp[i-1][j] + dp[i][j-1] + dp[i-1][j-1]` (`n=(1,1)`, `max_lag=2`).
fn run_dp_full_vs_ring(rows: usize, cols: usize, k: i64) -> (i64, i64) {
    let mut full = vec![0i64; rows * cols];
    let mut ring = vec![0i64; (k as usize) * cols];
    for w in 0..(rows + cols - 1) {
        let wi = w as i64;
        let (sc, s1, s2) = (
            ring_slot(wi, 0, k),
            ring_slot(wi - 1, 0, k),
            ring_slot(wi - 2, 0, k),
        );
        for i in (w.saturating_sub(cols - 1)..=w.min(rows - 1)).rev() {
            let j = w - i;
            let fa = if i > 0 { full[(i - 1) * cols + j] } else { 0 };
            let fb = if j > 0 { full[i * cols + j - 1] } else { 0 };
            let fc = if i > 0 && j > 0 {
                full[(i - 1) * cols + j - 1]
            } else {
                0
            };
            full[i * cols + j] = (1 + fa + fb + fc) % 1_000_000_007;

            let ra = if i > 0 { ring[s1 * cols + j] } else { 0 };
            let rb = if j > 0 { ring[s1 * cols + j - 1] } else { 0 };
            let rc = if i > 0 && j > 0 {
                ring[s2 * cols + j - 1]
            } else {
                0
            };
            ring[sc * cols + j] = (1 + ra + rb + rc) % 1_000_000_007;
        }
    }
    let last_s = ring_slot((rows + cols - 2) as i64, 0, k);
    (full[rows * cols - 1], ring[last_s * cols + cols - 1])
}

#[test]
fn rolling_ring_reuse_conformance_and_negatives() {
    for &(r, c) in &[(4, 4), (7, 5), (12, 9)] {
        let (full_ans, ring_ans) = run_dp_full_vs_ring(r, c, 3);
        assert_eq!(ring_ans, full_ans);
    }
    // Negative control: undersized ring k = max_lag = 2 aliases wave t and t - 2.
    assert_eq!(ring_slot(10, 0, 2), ring_slot(8, 0, 2));
    let (full_ans, bad_ring_ans) = run_dp_full_vs_ring(8, 8, 2);
    assert_ne!(bad_ring_ans, full_ans);
}

// --- Part 4: Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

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
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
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
fn pmu_wavefront_skew_and_ring_linear_zero_alloc() -> BenchRes {
    let u = Mat2(1, 0, 2, 1).mul(Mat2(1, -3, 0, 1));
    let ui = u.inv();
    let rep_skew = check_scaling(
        "unimodular_skew_2d_lattice_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            (0..n as i64)
                .map(|i| (i * 3, i * 5 - 7))
                .collect::<Vec<_>>()
        },
        |pts| {
            let mut acc = 0i64;
            for &p in pts {
                let r = ui.apply(u.apply(p));
                acc = acc.wrapping_add(r.0 ^ r.1);
            }
            black_box(acc)
        },
    )?;
    rep_skew.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("unimodular_skew_2d_lattice_10k_to_80k", &rep_skew)?;

    let (cols, k) = (16usize, 3i64);
    let rep_ring = check_scaling(
        "rolling_ring_wavefront_4096_to_32768",
        4_096,
        RUNS,
        |n| (n, vec![1i64; (k as usize) * cols]),
        |(n, buf)| {
            let ring = buf.as_slice();
            let mut acc = 0i64;
            for w in 0..(*n as i64) {
                let s0 = ring_slot(w, 0, k) * cols;
                let s1 = ring_slot(w - 1, 0, k) * cols;
                let s2 = ring_slot(w - 2, 0, k) * cols;
                let lane = (w as usize) & (cols - 1);
                acc = acc.wrapping_add(ring[s0 + lane] ^ ring[s1 + lane] ^ ring[s2 + lane]);
            }
            black_box((acc, ring.len()))
        },
    )?;
    rep_ring.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("rolling_ring_wavefront_4096_to_32768", &rep_ring)
}

#[test]
fn pmu_rolling_ring_alloc_and_negative_controls() -> BenchRes {
    let rep_alloc = check_scaling(
        "wavefront_ring_plan_alloc_256_to_2048",
        256,
        RUNS,
        |n| n,
        |&n| {
            let mut ring = vec![0i64; 3 * n];
            for j in 0..n {
                ring[j] = (j as i64).wrapping_mul(7).wrapping_add(1);
                ring[n + j] = ring[j].wrapping_add(3);
                ring[2 * n + j] = ring[j].wrapping_add(ring[n + j]);
            }
            black_box(ring[2 * n + (n - 1)])
        },
    )?;
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("wavefront_ring_plan_alloc_256_to_2048", &rep_alloc)?;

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
