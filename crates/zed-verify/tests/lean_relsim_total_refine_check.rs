//! Zero-trust Lean 4 (`--trust=0`) gate, executable parity checks, negative
//! controls, and hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/RelSimTotalRefine.lean` (§6.2).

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
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verify/lean/ZedVerify/RelSimTotalRefine.lean")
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
fn lean_relsim_total_refine_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read RelSimTotalRefine.lean");
    assert!(
        raw.lines().count() <= 500,
        "RelSimTotalRefine.lean > 500 LOC"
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
    assert_eq!(theorems.len(), 35, "expected 35 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.RelSimTotalRefine.{thm}");
        assert!(stripped.contains(&needle), "missing axiom guard `{thm}`");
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
            "lean --trust=0 failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

// --- Part 1: Meets + PartialEquiv => TotalRefine & RelSim ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    Running,
    Halted(i64),
    Trapped,
}

#[derive(Clone, Copy)]
struct Prog(fn(i64) -> i64, fn(i64) -> Outcome);

impl Prog {
    fn run_n(self, n: usize, mut s: i64) -> i64 {
        for _ in 0..n {
            s = (self.0)(s);
        }
        s
    }

    fn safe_up_to(self, s: i64, fuel: usize) -> bool {
        (0..=fuel).all(|k| (self.1)(self.run_n(k, s)) != Outcome::Trapped)
    }

    fn halted_val(self, s: i64, fuel: usize) -> Option<i64> {
        (0..=fuel).find_map(|k| match (self.1)(self.run_n(k, s)) {
            Outcome::Halted(v) => Some(v),
            _ => None,
        })
    }
}

fn check_relsim(p1: Prog, p2: Prog, rel: fn(i64, i64) -> bool, pairs: &[(i64, i64)]) -> bool {
    pairs
        .iter()
        .all(|&(s1, s2)| !rel(s1, s2) || (rel((p1.0)(s1), (p2.0)(s2)) && (p1.1)(s1) == (p2.1)(s2)))
}

fn check_total_refine(p1: Prog, p2: Prog, pairs: &[(i64, i64)], fuel: usize) -> (bool, bool, bool) {
    let (mut meets, mut partial) = (true, true);
    for &(s1, s2) in pairs {
        if p1.safe_up_to(s1, fuel) {
            meets &= p2.safe_up_to(s2, fuel);
            partial &= p1.halted_val(s1, fuel) == p2.halted_val(s2, fuel);
        }
    }
    (meets, partial, meets && partial)
}

fn halt_at(target: i64, x: i64) -> Outcome {
    if x == target {
        Outcome::Halted(42)
    } else {
        Outcome::Running
    }
}

#[test]
fn relsim_meets_partial_equiv_total_refine_parity_and_negatives() {
    let p1 = Prog(|x| (x - 1).max(0), |x| halt_at(0, x));
    let p2 = Prog(|y| (y - 2).max(0), |y| halt_at(0, y));
    let p3 = Prog(|z| (z - 1).max(10), |z| halt_at(10, z));

    let p12: Vec<_> = (0..16).map(|x| (x, 2 * x)).collect();
    let p23: Vec<_> = (0..16).map(|x| (2 * x, x + 10)).collect();
    let p13: Vec<_> = (0..16).map(|x| (x, x + 10)).collect();

    assert!(check_relsim(p1, p2, |a, b| b == 2 * a, &p12));
    assert!(check_relsim(p2, p3, |b, c| b == 2 * (c - 10), &p23));
    assert!(check_relsim(p1, p3, |a, c| c == a + 10, &p13));
    assert_eq!(check_total_refine(p1, p3, &p13, 20), (true, true, true));

    // Negative controls: missing Meets or missing PartialEquiv fails TotalRefine.
    let p_run = Prog(|x| x, |_| Outcome::Running);
    let p_trap = Prog(|x| x, |_| Outcome::Trapped);
    assert_eq!(
        check_total_refine(p_run, p_trap, &[(0, 0)], 4),
        (false, true, false)
    );

    let p_h1 = Prog(|x| x, |_| Outcome::Halted(1));
    let p_h2 = Prog(|x| x, |_| Outcome::Halted(2));
    assert_eq!(
        check_total_refine(p_h1, p_h2, &[(0, 0)], 4),
        (true, false, false)
    );
}

// --- Part 2: Segment-by-Segment Replacement & Dead-Register Masking ---

type RegFile = [i64; 4];

fn exec_segments(segs: &[fn(RegFile) -> RegFile], mut st: RegFile) -> RegFile {
    for &seg in segs {
        st = seg(st);
    }
    st
}

fn live_mask_eq(live: [bool; 4], a: RegFile, b: RegFile) -> bool {
    (0..4).all(|i| !live[i] || a[i] == b[i])
}

#[test]
fn segment_replacement_and_dead_reg_mask_parity_and_negatives() {
    let live = [true, true, false, false];
    let s0: fn(RegFile) -> RegFile = |r| [r[0].wrapping_add(1), r[1], r[2], r[3]];
    let s1: fn(RegFile) -> RegFile = |r| [r[0], r[0].wrapping_mul(2), r[2], r[3]];
    let s1_opt: fn(RegFile) -> RegFile = |r| [r[0], r[0].wrapping_add(r[0]), 999, r[3]];
    let s1_bug: fn(RegFile) -> RegFile = |r| [r[0], r[0].wrapping_mul(3), r[2], r[3]];

    let (orig, patched, broken) = ([s0, s1], [s0, s1_opt], [s0, s1_bug]);
    for x in -8..=8 {
        let init = [x, 0, 7, -3];
        assert!(live_mask_eq(
            live,
            exec_segments(&orig, init),
            exec_segments(&patched, init)
        ));
    }
    assert!(!live_mask_eq(
        live,
        exec_segments(&orig, [5, 0, 0, 0]),
        exec_segments(&broken, [5, 0, 0, 0])
    ));
    assert_ne!(
        exec_segments(&orig, [5, 0, 0, 0])[2],
        exec_segments(&patched, [5, 0, 0, 0])[2]
    );
}

// --- Part 3: Cut-Point Affine / Degree-2 Loop Invariants (rowMajor / mulLe) ---

#[derive(Clone, Copy)]
struct CutLoopState {
    i: usize,
    j: usize,
    rows: usize,
    cols: usize,
    lin: usize,
}

fn cut_inv(s: CutLoopState) -> bool {
    s.i <= s.rows && s.j <= s.cols && s.lin == s.i * s.cols + s.j
}

fn cut_loop_step(mut s: CutLoopState) -> CutLoopState {
    if s.i < s.rows {
        if s.j + 1 < s.cols {
            s.j += 1;
            s.lin += 1;
        } else if s.j < s.cols {
            s.i += 1;
            s.j = 0;
            s.lin += 1;
        }
    }
    s
}

#[test]
fn cut_point_row_major_mul_le_invariant_and_negatives() {
    for rows in 1usize..=6 {
        for cols in 1usize..=6 {
            let mut st = CutLoopState {
                i: 0,
                j: 0,
                rows,
                cols,
                lin: 0,
            };
            let mut seen = vec![false; rows * cols];
            for _ in 0..(rows * cols) {
                assert!(cut_inv(st) && st.lin < rows * cols && st.i * st.cols <= rows * cols);
                assert!(!seen[st.lin], "rowMajor injectivity violated");
                seen[st.lin] = true;
                st = cut_loop_step(st);
            }
            assert!(cut_inv(st) && st.lin == rows * cols && seen.iter().all(|&b| b));
        }
    }
    // Negative controls: OOB column fails rowMajor_lt; corrupted lin fails CutInv.
    let (oob_r, oob_c, oob_rows, oob_cols) = (2usize, 4usize, 3usize, 4usize);
    assert!(oob_r * oob_cols + oob_c >= oob_rows * oob_cols);
    assert!(!cut_inv(CutLoopState {
        i: 1,
        j: 2,
        rows: 3,
        cols: 4,
        lin: 7
    }));
}

// --- Part 4: --cpu-tiers Multi-Versioning & LivePatchEngine Hot-Swaps ---

#[derive(Clone, Copy)]
enum CpuTier {
    Baseline,
    X86V3Plus,
    X86V4Plus,
    Arm64Sve2,
}

struct LivePatchTable(Vec<Prog>);

impl LivePatchTable {
    fn new(init: Prog) -> Self {
        Self(vec![init])
    }
    fn active(&self) -> Prog {
        self.0[self.0.len() - 1]
    }
    fn hot_swap(&mut self, next: Prog) {
        self.0.push(next);
    }
}

#[test]
fn cpu_tiers_multiversion_and_live_patch_hotswap_parity_and_negatives() {
    let base = Prog(|x| x, |x| Outcome::Halted(x.wrapping_mul(4)));
    let v3 = Prog(|x| x, |x| Outcome::Halted(x.wrapping_shl(2)));
    let v4 = Prog(
        |x| x,
        |x| Outcome::Halted(x.wrapping_add(x).wrapping_mul(2)),
    );
    let sve2 = Prog(
        |x| x,
        |x| Outcome::Halted(x.wrapping_mul(2).wrapping_shl(1)),
    );
    let bundle = [base, v3, v4, sve2];

    let pairs: Vec<_> = (-16..=16).map(|x| (x, x)).collect();
    for tier in [
        CpuTier::Baseline,
        CpuTier::X86V3Plus,
        CpuTier::X86V4Plus,
        CpuTier::Arm64Sve2,
    ] {
        assert_eq!(
            check_total_refine(base, bundle[tier as usize], &pairs, 1),
            (true, true, true)
        );
    }

    let mut tbl = LivePatchTable::new(base);
    tbl.hot_swap(v3);
    tbl.hot_swap(v4);
    assert_eq!(tbl.0.len() - 1, 2);
    assert_eq!((tbl.0[0].1)(11), Outcome::Halted(44));
    assert_eq!(
        check_total_refine(base, tbl.active(), &pairs, 1),
        (true, true, true)
    );

    // Negative controls: divergent tier & unverified trapping hot-swap fail TotalRefine.
    let buggy = Prog(
        |x| x,
        |x| Outcome::Halted(x.wrapping_mul(4).wrapping_add(1)),
    );
    assert!(!check_total_refine(base, buggy, &pairs, 1).2);
    tbl.hot_swap(Prog(|x| x, |_| Outcome::Trapped));
    assert!(!check_total_refine(base, tbl.active(), &pairs, 1).2);
}

// --- Part 5: Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

fn assert_linear_report(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio,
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
fn pmu_relsim_segment_and_cut_loop_linear_zero_alloc() -> BenchRes {
    let seg_a: fn(RegFile) -> RegFile = |r| [r[0].wrapping_add(3), r[1], r[2], r[3]];
    let seg_b: fn(RegFile) -> RegFile = |r| [r[0], r[1].wrapping_add(r[0] ^ 0x55), r[2], r[3]];

    let rep_seg = check_scaling(
        "whole_prog_segment_exec_4096_to_32768",
        4_096,
        RUNS,
        |n| {
            (0..n)
                .map(|i| if i % 2 == 0 { seg_a } else { seg_b })
                .collect::<Vec<_>>()
        },
        |segs| black_box(exec_segments(segs, [1, 2, 3, 4])),
    )?;
    rep_seg.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("whole_prog_segment_exec_4096_to_32768", &rep_seg)?;

    let rep_cut = check_scaling(
        "cut_loop_row_major_sr_4096_to_32768",
        4_096,
        RUNS,
        |n| (n / 64, 64usize),
        |&(rows, cols)| {
            let mut st = CutLoopState {
                i: 0,
                j: 0,
                rows,
                cols,
                lin: 0,
            };
            for _ in 0..(rows * cols) {
                st = cut_loop_step(st);
            }
            black_box(st.lin)
        },
    )?;
    rep_cut.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("cut_loop_row_major_sr_4096_to_32768", &rep_cut)
}

#[test]
fn pmu_live_patch_hotswap_linear_and_negative_controls() -> BenchRes {
    let base = Prog(|x| x, |x| Outcome::Halted(x.wrapping_add(1)));
    let rep_lp = check_scaling(
        "live_patch_hotswap_chain_1024_to_8192",
        1_024,
        RUNS,
        |n| n,
        |&n| {
            let mut tbl = LivePatchTable::new(base);
            for _ in 0..n {
                tbl.hot_swap(base);
            }
            black_box((tbl.0.len(), (tbl.active().1)(7)))
        },
    )?;
    rep_lp.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("live_patch_hotswap_chain_1024_to_8192", &rep_lp)?;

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
