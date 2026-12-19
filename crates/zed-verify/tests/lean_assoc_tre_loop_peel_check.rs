//! Zero-trust Lean 4 (`--trust=0`) gate, conformance vectors, and hardware-PMU
//! `1x -> 8x` scaling checks for `verify/lean/ZedVerify/AssocTreLoopPeel.lean`:
//! (1) `AssocTre` monoid tail-accumulator equivalence,
//! (2) `LoopPeel` iteration-0 peeling & first-iteration specialization, and
//! (3) PLDI 2025 `LabeledUnionFind` (`x - y = c`) path-compression offset
//! soundness and contradiction detection.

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
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verify/lean/ZedVerify/AssocTreLoopPeel.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = std::env::var_os("HOME")?;
    let cand = PathBuf::from(home).join(".local/lean436/bin/lean");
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
fn lean_assoc_tre_loop_peel_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read AssocTreLoopPeel.lean");
    let line_count = raw.lines().count();
    assert!(
        line_count <= 500,
        "AssocTreLoopPeel.lean > 500 LOC ({line_count})"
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
        assert!(
            !stripped.contains(tok),
            "forbidden token `{tok}` in AssocTreLoopPeel.lean"
        );
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        theorems.len() >= 24,
        "expected >= 24 theorems, found {}",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.AssocTreLoopPeel.{thm}");
        assert!(
            stripped.contains(&needle),
            "missing `#print axioms` for `{thm}`"
        );
    }
    assert_eq!(
        stripped.matches("#guard_msgs in").count(),
        theorems.len(),
        "every theorem must have a matching `#guard_msgs in` axiom check"
    );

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

// --- Part 1: AssocTre Monoid Tail-Accumulator Conformance ---

fn eval_rec_int<F: Copy + Fn(i64, i64) -> i64>(op: F, n: u32, base: i64) -> i64 {
    if n == 0 {
        base
    } else {
        op(i64::from(n), eval_rec_int(op, n - 1, base))
    }
}

fn eval_tail_int<F: Copy + Fn(i64, i64) -> i64>(op: F, mut n: u32, base: i64, mut acc: i64) -> i64 {
    while n > 0 {
        acc = op(acc, i64::from(n));
        n -= 1;
    }
    op(acc, base)
}

fn eval_rec_list(n: u32, base: &[i64]) -> Vec<i64> {
    if n == 0 {
        base.to_vec()
    } else {
        let mut out = vec![i64::from(n)];
        out.extend(eval_rec_list(n - 1, base));
        out
    }
}

fn eval_tail_list(mut n: u32, base: &[i64]) -> Vec<i64> {
    let mut acc = Vec::with_capacity(n as usize + base.len());
    while n > 0 {
        acc.push(i64::from(n));
        n -= 1;
    }
    acc.extend_from_slice(base);
    acc
}

#[test]
fn assoc_tre_conformance_and_negative_controls() {
    for n in [0u32, 1, 2, 7, 32] {
        for base in [0i64, 5, -3] {
            assert_eq!(
                eval_tail_int(i64::wrapping_add, n, base, 0),
                eval_rec_int(i64::wrapping_add, n, base)
            );
            assert_eq!(
                eval_tail_int(i64::wrapping_mul, n, base, 1),
                eval_rec_int(i64::wrapping_mul, n, base)
            );
        }
        assert_eq!(eval_tail_list(n, &[99, -1]), eval_rec_list(n, &[99, -1]));
    }
    // Negative controls (non-associative op and non-identity initial accumulator):
    assert_ne!(
        eval_tail_int(i64::wrapping_sub, 2, 3, 0),
        eval_rec_int(i64::wrapping_sub, 2, 3)
    );
    assert_ne!(
        eval_tail_int(i64::wrapping_add, 3, 0, 1),
        eval_rec_int(i64::wrapping_add, 3, 0)
    );
}

// --- Part 2: LoopPeel Iteration-0 Peeling Conformance ---

fn run_loop(mut n: u32, mut s: i64, cond: fn(i64) -> bool, body: fn(i64) -> i64) -> i64 {
    while n > 0 && cond(s) {
        s = body(s);
        n -= 1;
    }
    s
}

fn run_flag_loop(
    mut n: u32,
    mut s: i64,
    cond: fn(i64) -> bool,
    first_body: fn(i64) -> i64,
    steady_body: fn(i64) -> i64,
) -> i64 {
    let mut is_first = true;
    while n > 0 && cond(s) {
        s = if is_first {
            first_body(s)
        } else {
            steady_body(s)
        };
        is_first = false;
        n -= 1;
    }
    s
}

fn run_flag_peeled(
    n: u32,
    s: i64,
    cond: fn(i64) -> bool,
    first_body: fn(i64) -> i64,
    steady_body: fn(i64) -> i64,
) -> i64 {
    if n == 0 || !cond(s) {
        return s;
    }
    run_loop(n - 1, first_body(s), cond, steady_body)
}

#[test]
fn loop_peel_conformance_and_negative_controls() {
    let cond: fn(i64) -> bool = |x| x > 0;
    let first_body: fn(i64) -> i64 = |x| x * 2 - 1;
    let steady_body: fn(i64) -> i64 = |x| x - 1;

    for n in [0u32, 1, 2, 5, 25] {
        for s in [-2i64, 0, 1, 4, 10] {
            assert_eq!(
                run_flag_peeled(n, s, cond, first_body, steady_body),
                run_flag_loop(n, s, cond, first_body, steady_body)
            );
            for k in 0..=n {
                let lhs = run_loop(n, s, cond, steady_body);
                let rhs = run_loop(n - k, run_loop(k, s, cond, steady_body), cond, steady_body);
                assert_eq!(lhs, rhs);
            }
        }
    }
    // Negative control (unguarded zero-trip peel diverges):
    assert_ne!(
        run_loop(0, 1, |x| x > 0, |x| x + 1),
        run_loop(1, 0, |x| x > 0, |x| x + 1)
    );
}

// --- Part 3: PLDI 2025 LabeledUnionFind (`x - y = c`) Conformance ---

#[derive(Clone, Debug, PartialEq, Eq)]
enum UnionOutcome {
    Consistent,
    Merged,
    Contradiction,
}

struct LabeledUnionFind {
    parent: Vec<usize>,
    offset: Vec<i64>,
}

impl LabeledUnionFind {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            offset: vec![0; n],
        }
    }

    fn find_pure(&self, mut x: usize) -> (usize, i64) {
        let mut d = 0i64;
        while self.parent[x] != x {
            d += self.offset[x];
            x = self.parent[x];
        }
        (x, d)
    }

    fn find_compress(&mut self, x: usize) -> (usize, i64) {
        let (mut root, mut total) = (x, 0i64);
        while self.parent[root] != root {
            total += self.offset[root];
            root = self.parent[root];
        }
        let (mut cur, mut rem) = (x, total);
        while self.parent[cur] != root {
            let (next, edge) = (self.parent[cur], self.offset[cur]);
            self.parent[cur] = root;
            self.offset[cur] = rem;
            rem -= edge;
            cur = next;
        }
        (root, total)
    }

    fn union_diff(&mut self, x: usize, y: usize, c: i64) -> UnionOutcome {
        let (rx, dx) = self.find_compress(x);
        let (ry, dy) = self.find_compress(y);
        if rx == ry {
            if dx - dy == c {
                UnionOutcome::Consistent
            } else {
                UnionOutcome::Contradiction
            }
        } else {
            self.parent[rx] = ry;
            self.offset[rx] = c - dx + dy;
            UnionOutcome::Merged
        }
    }

    fn query_diff(&self, x: usize, y: usize) -> Option<i64> {
        let (rx, dx) = self.find_pure(x);
        let (ry, dy) = self.find_pure(y);
        (rx == ry).then_some(dx - dy)
    }
}

#[test]
fn labeled_union_find_soundness_and_contradiction_detection() {
    let mut luf = LabeledUnionFind::new(8);
    assert_eq!(luf.union_diff(0, 1, 3), UnionOutcome::Merged);
    assert_eq!(luf.union_diff(1, 2, 4), UnionOutcome::Merged);
    assert_eq!(luf.query_diff(0, 2), Some(7));
    assert_eq!(luf.union_diff(0, 2, 7), UnionOutcome::Consistent);
    assert_eq!(luf.union_diff(0, 2, 8), UnionOutcome::Contradiction);

    let mut chain = LabeledUnionFind::new(16);
    for i in 0..15 {
        assert_eq!(
            chain.union_diff(i, i + 1, (i as i64) + 1),
            UnionOutcome::Merged
        );
    }
    let pure = chain.find_pure(0);
    let compressed = chain.find_compress(0);
    assert_eq!(compressed, pure);
    assert_eq!(chain.parent[0], compressed.0);
    assert_eq!(chain.offset[0], compressed.1);
    assert_eq!(chain.query_diff(0, 15), Some(120));
    assert_eq!(chain.union_diff(0, 15, 121), UnionOutcome::Contradiction);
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
fn pmu_assoc_tre_and_loop_peel_linear_zero_alloc() -> BenchRes {
    let rep_tre = check_scaling(
        "assoc_tre_tail_add_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            (0..n as i64)
                .map(|i| i.wrapping_mul(31).wrapping_add(7))
                .collect::<Vec<_>>()
        },
        |xs| {
            let mut acc = 0i64;
            for &v in xs {
                acc = acc.wrapping_add(v);
            }
            black_box(acc)
        },
    )?;
    rep_tre.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("assoc_tre_tail_add_10k_to_80k", &rep_tre)?;

    let rep_peel = check_scaling(
        "loop_peel_first_iter_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            (0..n as i64)
                .map(|i| i.wrapping_mul(17).wrapping_add(3))
                .collect::<Vec<_>>()
        },
        |xs| {
            let Some((&first, rest)) = xs.split_first() else {
                return black_box(0i64);
            };
            let mut acc = first.wrapping_mul(2).wrapping_sub(1);
            for &v in rest {
                acc = acc.wrapping_add(v ^ 0x55);
            }
            black_box(acc)
        },
    )?;
    rep_peel.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("loop_peel_first_iter_10k_to_80k", &rep_peel)
}

#[test]
fn pmu_luf_path_compression_linear_and_negative_controls() -> BenchRes {
    let rep_luf = check_scaling(
        "luf_union_compress_4096_to_32768",
        4_096,
        RUNS,
        |n| n,
        |&n| {
            let mut work = LabeledUnionFind::new(n);
            let mut ok = 0u64;
            for i in 0..n.saturating_sub(1) {
                if work.union_diff(i, i + 1, 1) == UnionOutcome::Merged {
                    ok += 1;
                }
            }
            let (r, d) = work.find_compress(0);
            black_box((ok, r, d))
        },
    )?;
    rep_luf.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("luf_union_compress_4096_to_32768", &rep_luf)?;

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
