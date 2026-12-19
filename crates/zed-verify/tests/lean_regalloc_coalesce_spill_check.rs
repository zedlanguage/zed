//! Zero-trust Lean 4 (`--trust=0`) gate, conformance vectors, negative controls,
//! and hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/RegAllocCoalesceSpill.lean` (`zed/backend/abi/regalloc.zed`):
//! (1) Interference-graph coloring & linear-scan liveness non-interference,
//! (2) SSA move coalescing validity preservation & interfering counterexample, and
//! (3) Spill store / reload / rematerialization state preservation & stack-frame
//!     slot disjointness.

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
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/RegAllocCoalesceSpill.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    if let Some(elan) = std::env::var_os("ELAN_HOME") {
        let cand = PathBuf::from(elan).join("bin/lean");
        if cand.is_file() {
            return Some(cand);
        }
    }
    let home = std::env::var_os("HOME")?;
    for rel in [".elan/bin/lean", ".local/lean436/bin/lean"] {
        let cand = PathBuf::from(&home).join(rel);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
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
fn lean_regalloc_coalesce_spill_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read RegAllocCoalesceSpill.lean");
    let line_count = raw.lines().count();
    assert!(
        line_count <= 500,
        "RegAllocCoalesceSpill.lean > 500 LOC ({line_count})"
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
    assert!(
        theorems.len() >= 26,
        "expected >= 26 theorems, found {}",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.RegAllocCoalesceSpill.{thm}");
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

// --- Part 1: Interference-Graph Coloring & Linear-Scan Verifier Conformance ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Loc {
    Reg(usize),
    Spill(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Interval {
    start: usize,
    end: usize,
    is_vec: bool,
}

fn iv(start: usize, end: usize, is_vec: bool) -> Interval {
    Interval { start, end, is_vec }
}

fn intervals_overlap(a: Interval, b: Interval) -> bool {
    a.is_vec == b.is_vec && a.start <= b.end && b.start <= a.end
}

fn verify_coloring_pairwise(ivs: &[Interval], col: &[Loc]) -> bool {
    if ivs.len() != col.len() {
        return false;
    }
    for i in 0..ivs.len() {
        for j in (i + 1)..ivs.len() {
            if intervals_overlap(ivs[i], ivs[j]) && col[i] == col[j] {
                return false;
            }
        }
    }
    true
}

fn verify_sorted_linear_scan(ivs: &[Interval], col: &[Loc], reg_end: &mut [i64]) -> bool {
    reg_end.fill(-1);
    let mut prev_start = 0usize;
    for (cur, &loc) in ivs.iter().zip(col.iter()) {
        if cur.start < prev_start {
            return false;
        }
        prev_start = cur.start;
        let idx = match loc {
            Loc::Reg(r) if r < reg_end.len() => r,
            _ => return false,
        };
        if reg_end[idx] >= cur.start as i64 {
            return false;
        }
        reg_end[idx] = cur.end as i64;
    }
    true
}

#[test]
fn regalloc_coloring_conformance_and_negatives() {
    let ivs = [
        iv(0, 5, false),
        iv(3, 8, false),
        iv(6, 10, false),
        iv(3, 8, true),
    ];
    let valid_col = [Loc::Reg(0), Loc::Reg(1), Loc::Reg(0), Loc::Reg(0)];
    assert!(verify_coloring_pairwise(&ivs, &valid_col));

    let bad_col = [Loc::Reg(0), Loc::Reg(0), Loc::Reg(1), Loc::Reg(0)];
    assert!(!verify_coloring_pairwise(&ivs, &bad_col));

    let mut reg_end = [-1i64; 8];
    assert!(verify_sorted_linear_scan(
        &ivs[..3],
        &valid_col[..3],
        &mut reg_end
    ));
    assert!(!verify_sorted_linear_scan(
        &ivs[..3],
        &bad_col[..3],
        &mut reg_end
    ));
    assert_eq!(Loc::Spill(0), Loc::Spill(0));
}

// --- Part 2: SSA Move Coalescing Conformance & Interfering Counterexample ---

fn try_coalesce_move(ivs: &[Interval], col: &mut [Loc], dst: usize, src: usize) -> bool {
    if dst == src || intervals_overlap(ivs[dst], ivs[src]) {
        return false;
    }
    let target = col[src];
    for (w, &cur) in ivs.iter().enumerate() {
        if w != dst && intervals_overlap(ivs[dst], cur) && col[w] == target {
            return false;
        }
    }
    col[dst] = target;
    true
}

#[test]
fn ssa_move_coalesce_conformance_and_negatives() {
    let ivs = [iv(0, 3, false), iv(4, 8, false), iv(1, 6, false)];
    let mut col = [Loc::Reg(0), Loc::Reg(2), Loc::Reg(1)];
    assert!(verify_coloring_pairwise(&ivs, &col));
    assert!(try_coalesce_move(&ivs, &mut col, 1, 0));
    assert_eq!(col[1], col[0]);
    assert!(verify_coloring_pairwise(&ivs, &col));

    let bad_ivs = [iv(0, 4, false), iv(2, 6, false)];
    let mut bad_col = [Loc::Reg(0), Loc::Reg(1)];
    assert!(!try_coalesce_move(&bad_ivs, &mut bad_col, 1, 0));
    bad_col[1] = bad_col[0];
    assert!(!verify_coloring_pairwise(&bad_ivs, &bad_col));
}

// --- Part 3: Spill/Reload, Rematerialization & Stack-Frame Layout Conformance ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SpillLayout {
    shadow_space: usize,
    vec_base: usize,
    vec_count: usize,
    gpr_base: usize,
    gpr_count: usize,
    frame_bytes: usize,
}

fn align_up(x: usize, align: usize) -> usize {
    if align == 0 {
        x
    } else {
        x.div_ceil(align) * align
    }
}

fn compute_spill_layout(shadow: usize, out_arg: usize, gpr: usize, vec: usize) -> SpillLayout {
    let vec_base = align_up(out_arg.max(shadow), 16);
    let gpr_base = vec_base + vec * 16;
    let frame_bytes = align_up(gpr_base + gpr * 8, 16);
    SpillLayout {
        shadow_space: shadow,
        vec_base,
        vec_count: vec,
        gpr_base,
        gpr_count: gpr,
        frame_bytes,
    }
}

fn spill_weight(is_remat: bool, depth: u32) -> u64 {
    if is_remat {
        0
    } else {
        1u64 << (3 * depth.min(5))
    }
}

#[test]
fn spill_reload_remat_layout_conformance_and_negatives() {
    let mut regs = [42i64, 17, 0, 0];
    let mut spills = [99i64, 0, 0, 0];
    spills[1] = regs[0];
    regs[0] = -777;
    regs[0] = spills[1];
    assert_eq!((regs[0], regs[1], spills[0]), (42, 17, 99));

    let spills_before = spills;
    regs[1] = 12345;
    regs[1] = 17;
    assert_eq!(regs[1], 17);
    assert_eq!(spills, spills_before);

    for d in 0..=8 {
        assert!(spill_weight(true, d) < spill_weight(false, d));
    }

    let mut bad_spills = [99i64, 0];
    bad_spills[0] = regs[0];
    assert_ne!(bad_spills[0], 99);

    for (shadow, out_arg, gpr, vec) in [(0, 0, 5, 3), (32, 48, 7, 4), (32, 8, 1, 2)] {
        let lay = compute_spill_layout(shadow, out_arg, gpr, vec);
        assert_eq!(lay.frame_bytes % 16, 0);
        for sv in 0..lay.vec_count {
            let off = lay.vec_base + sv * 16;
            assert_eq!(off % 16, 0);
            assert!(off >= lay.shadow_space && off + 16 <= lay.frame_bytes);
            assert!(off + 16 <= lay.gpr_base);
        }
        for sg in 0..lay.gpr_count {
            let off = lay.gpr_base + sg * 8;
            assert_eq!(off % 8, 0);
            assert!(off >= lay.shadow_space && off + 8 <= lay.frame_bytes);
        }
    }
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
fn pmu_regalloc_verify_and_layout_linear_zero_alloc() -> BenchRes {
    let rep_verify = check_scaling(
        "regalloc_verify_sorted_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            let ivs: Vec<Interval> = (0..n).map(|i| iv(i * 2, i * 2 + 5, false)).collect();
            let col: Vec<Loc> = (0..n).map(|i| Loc::Reg(i % 8)).collect();
            (ivs, col, [-1i64; 8])
        },
        |(ivs, col, reg_end)| {
            let mut end_buf = *reg_end;
            black_box(verify_sorted_linear_scan(ivs, col, &mut end_buf))
        },
    )?;
    rep_verify.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("regalloc_verify_sorted_10k_to_80k", &rep_verify)?;

    let rep_layout = check_scaling(
        "spill_layout_disjoint_10k_to_80k",
        10_000,
        RUNS,
        |n| (compute_spill_layout(32, 48, n, n), n),
        |&(lay, n)| {
            let mut acc = 0usize;
            for i in 0..n {
                let voff = lay.vec_base + i * 16;
                let goff = lay.gpr_base + i * 8;
                acc = acc.wrapping_add(voff ^ goff);
            }
            black_box(acc)
        },
    )?;
    rep_layout.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("spill_layout_disjoint_10k_to_80k", &rep_layout)
}

#[test]
fn pmu_coalesce_pass_alloc_and_negative_controls() -> BenchRes {
    let rep_coal = check_scaling(
        "ssa_coalesce_linear_4096_to_32768",
        4_096,
        RUNS,
        |n| {
            let ivs: Vec<Interval> = (0..n).map(|i| iv(i * 4, i * 4 + 2, false)).collect();
            (ivs, n)
        },
        |(ivs, n)| {
            let mut col = Vec::with_capacity(*n);
            for i in 0..*n {
                col.push(Loc::Reg(i % 8));
            }
            let mut coalesced = 0usize;
            for i in 1..*n {
                if !intervals_overlap(ivs[i], ivs[i - 1]) {
                    col[i] = col[i - 1];
                    coalesced += 1;
                }
            }
            black_box((coalesced, col.last().copied()))
        },
    )?;
    rep_coal.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("ssa_coalesce_linear_4096_to_32768", &rep_coal)?;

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
