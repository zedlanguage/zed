//! Zero-trust Lean 4 (`--trust=0`) check, 1-to-1 executable conformance mirror,
//! and Core-0 hardware-PMU `1x -> 8x` scaling verification for
//! `verify/lean/ZedVerify/ContifySccTail.lean` (`crates/zed-opt/src/contify_scc*`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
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
const MAX_SCC_SLOTS: usize = 32;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verify/lean/ZedVerify/ContifySccTail.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if let Some(bin) = std::env::var_os("LEAN_BIN").map(PathBuf::from)
        && bin.is_file()
    {
        return Some(bin);
    }
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [
        "lean4/bin/lean",
        ".local/lean436/bin/lean",
        ".elan/bin/lean",
    ]
    .into_iter()
    .map(|rel| home.join(rel))
    .find(|cand| cand.is_file())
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

fn forbidden_hits(src: &str) -> Vec<&'static str> {
    let s = strip_lean_comments(src);
    let mut hits = Vec::new();
    const BAD: &[&str] = &[
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "opaque",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "debug.skipKernelTC",
    ];
    for tok in s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')) {
        for &b in BAD {
            if tok == b || tok.strip_suffix(b).is_some_and(|p| p.ends_with('.')) {
                hits.push(b);
            }
        }
    }
    for pat in ["@[implemented_by", "@[extern", "partial def"] {
        if s.contains(pat) {
            hits.push(pat);
        }
    }
    hits
}

#[test]
fn lean_contify_scc_tail_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
    assert!(raw.lines().count() <= 500, "ContifySccTail.lean > 500 LOC");
    assert!(forbidden_hits(&raw).is_empty(), "forbidden Lean constructs");
    for bad in [
        "theorem bad : False := by sorry",
        "axiom fake : False",
        "partial def spin : Nat := spin",
        "@[implemented_by foo] def f := 1",
    ] {
        assert!(!forbidden_hits(bad).is_empty());
    }

    let stripped = strip_lean_comments(&raw);
    let (mut theorems, mut guards) = (BTreeSet::new(), BTreeSet::new());
    for line in stripped.lines() {
        let t = line.trim();
        if let Some(name) = t
            .strip_prefix("theorem ")
            .and_then(|r| r.split_whitespace().next())
        {
            theorems.insert(format!("ZedVerify.ContifySccTail.{name}"));
        }
        if let Some(pos) = t.find("#print axioms ")
            && let Some(name) = t[pos + "#print axioms ".len()..].split_whitespace().next()
        {
            guards.insert(name.to_owned());
        }
    }
    assert!(theorems.len() >= 22, "expected >= 22 theorems");
    assert_eq!(theorems, guards, "missing #print axioms guard");
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    let lean = find_lean_binary().ok_or("lean 4 binary not found")?;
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
    Ok(())
}

// --- Part 1: Mutual Tail-Call SCC vs. Tagged State-Machine Theta Loop ---

#[derive(Clone, Debug, PartialEq, Eq)]
enum TailOutcome {
    Ret(i64),
    TailCall(usize, Vec<i64>),
}

fn eval_mutual(
    sys: &dyn Fn(usize, &[i64]) -> TailOutcome,
    mut fuel: usize,
    mut fid: usize,
    mut args: Vec<i64>,
) -> Option<(i64, usize)> {
    while fuel > 0 {
        fuel -= 1;
        match sys(fid, &args) {
            TailOutcome::Ret(v) => return Some((v, fuel)),
            TailOutcome::TailCall(c, next) => (fid, args) = (c, next),
        }
    }
    None
}

fn read_params(slots: &[i64], ps: &[usize]) -> Vec<i64> {
    ps.iter()
        .map(|&idx| slots.get(idx).copied().unwrap_or(0))
        .collect()
}

fn write_params(slots: &mut [i64], ps: &[usize], vs: &[i64]) {
    for (&idx, &v) in ps.iter().zip(vs.iter()) {
        if let Some(cell) = slots.get_mut(idx) {
            *cell = v;
        }
    }
}

fn eval_theta_wrapper(
    sys: &dyn Fn(usize, &[i64]) -> TailOutcome,
    param_slots: &[Vec<usize>],
    num_slots: usize,
    mut fuel: usize,
    entry_fid: usize,
    entry_args: &[i64],
) -> Option<(i64, usize)> {
    let mut slots = vec![0i64; num_slots];
    write_params(&mut slots, &param_slots[entry_fid], entry_args);
    let mut tag = entry_fid;
    while fuel > 0 {
        fuel -= 1;
        let args = read_params(&slots, &param_slots[tag]);
        match sys(tag, &args) {
            TailOutcome::Ret(v) => return Some((v, fuel)),
            TailOutcome::TailCall(c, next) => {
                write_params(&mut slots, &param_slots[c], &next);
                tag = c;
            }
        }
    }
    None
}

fn eval_chain_fused(mut fuel: usize, mut x: i64) -> Option<i64> {
    while fuel > 0 {
        fuel -= 1;
        if x <= 0 {
            return Some(x + 100);
        }
        x -= 2;
    }
    None
}

fn eval_chain_mutual(mut fuel: usize, mut in_link: bool, mut x: i64) -> Option<i64> {
    while fuel > 0 {
        fuel -= 1;
        if !in_link && x <= 0 {
            return Some(x + 100);
        }
        x -= 1;
        in_link = !in_link;
    }
    None
}

// --- Part 2: Bounded Frame-Slot Allocation (<= 32, Fail-Closed at 33) ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(dead_code, reason = "full 1-to-1 mirror of Lean SlotRepr")]
enum SlotRepr {
    UnboxedScalar,
    HeapRc,
    Mixed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SlotFact(u32, SlotRepr);

fn build_shared_slots(members: &[Vec<SlotFact>]) -> Option<(Vec<SlotFact>, Vec<Vec<usize>>)> {
    let mut slots: Vec<SlotFact> = Vec::new();
    let mut param_slots: Vec<Vec<usize>> = Vec::with_capacity(members.len());
    for params in members {
        let mut used = vec![false; slots.len()];
        let mut mapping = Vec::with_capacity(params.len());
        for &f in params {
            if let Some(i) = slots
                .iter()
                .enumerate()
                .position(|(idx, &sf)| !used[idx] && sf == f)
            {
                used[i] = true;
                mapping.push(i);
            } else if slots.len() < MAX_SCC_SLOTS {
                mapping.push(slots.len());
                slots.push(f);
                used.push(true);
            } else {
                return None;
            }
        }
        param_slots.push(mapping);
    }
    Some((slots, param_slots))
}

// --- Part 3: @cryptosafe Protection Mirror ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FuncDef(usize, u64, bool, bool);

impl FuncDef {
    const fn is_protected(self) -> bool {
        self.2 || self.3
    }
}

fn scc_eligible(members: &[FuncDef]) -> bool {
    members.len() >= 2 && members.iter().all(|f| !f.is_protected())
}

fn contify_module_pass(
    scc_ids: &[usize],
    scc_members: &[FuncDef],
    funcs: &[FuncDef],
) -> Vec<FuncDef> {
    if !scc_eligible(scc_members) {
        return funcs.to_vec();
    }
    funcs
        .iter()
        .map(|&f| {
            if scc_ids.contains(&f.0) && !f.is_protected() {
                FuncDef(f.0, f.1 ^ 0xA5A5, f.2, f.3)
            } else {
                f
            }
        })
        .collect()
}

#[test]
fn contify_scc_semantics_slots_and_cryptosafe_conformance() {
    let (int_f, rc_f) = (
        SlotFact(1, SlotRepr::UnboxedScalar),
        SlotFact(2, SlotRepr::HeapRc),
    );
    let member_facts = vec![vec![int_f, int_f], vec![int_f, int_f, int_f], vec![int_f]];
    let (slots, param_slots) = build_shared_slots(&member_facts).expect("3-slot SCC fits <= 32");
    assert_eq!(slots.len(), 3);
    for m in &param_slots {
        assert_eq!(m.iter().copied().collect::<BTreeSet<_>>().len(), m.len());
    }

    let sys = |fid: usize, a: &[i64]| match fid {
        0 if a[0] <= 0 => TailOutcome::Ret(a[1]),
        0 => TailOutcome::TailCall(1, vec![a[0] - 1, a[1] + a[0], 3]),
        1 if a[0] <= 0 => TailOutcome::Ret(a[1] + a[2]),
        1 => TailOutcome::TailCall(2, vec![a[0] - 1]),
        _ => TailOutcome::TailCall(0, vec![a[0], a[0] * 2]),
    };

    for fuel in [0usize, 1, 2, 5, 20, 64] {
        for n in [0i64, 1, 3, 7, 15] {
            assert_eq!(
                eval_theta_wrapper(&sys, &param_slots, slots.len(), fuel, 0, &[n, 0]),
                eval_mutual(&sys, fuel, 0, vec![n, 0])
            );
        }
    }
    for k in 0usize..12 {
        for x in [-1i64, 0, 1, 4, 9, 14] {
            assert_eq!(
                eval_chain_fused(k + 1, x),
                eval_chain_mutual(2 * k + 1, false, x)
            );
        }
    }

    assert!(build_shared_slots(&[vec![int_f; 32]]).is_some());
    assert!(build_shared_slots(&[vec![int_f; 33]]).is_none());
    assert_eq!(
        build_shared_slots(&[vec![int_f], vec![rc_f]])
            .expect("2 reprs")
            .0
            .len(),
        2
    );

    // Negative control: aliased slot mapping corrupts live values.
    let mut bad_frame = [0i64; 2];
    write_params(&mut bad_frame, &[0, 0], &[10, 20]);
    assert_ne!(read_params(&bad_frame, &[0, 0]), vec![10, 20]);

    // @cryptosafe protection: mixed SCC rejected; @cryptosafe funcs untouched.
    let (f0, f1_cs, f2) = (
        FuncDef(0, 11, false, false),
        FuncDef(1, 22, true, false),
        FuncDef(2, 33, false, false),
    );
    assert!(!scc_eligible(&[f0, f1_cs]));
    assert_eq!(
        contify_module_pass(&[0, 1], &[f0, f1_cs], &[f0, f1_cs]),
        vec![f0, f1_cs]
    );
    let out = contify_module_pass(&[0, 2], &[f0, f2], &[f0, f1_cs, f2]);
    assert_eq!(out[1], f1_cs);
    assert_ne!(out[0].1, f0.1);
}

// --- Part 4: Core-0 Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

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
        return Err(format!("{label}: work_ratio {:.2}x out of range", rep.work_ratio).into());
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
fn pmu_contify_scc_theta_loop_linear_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "contify_scc_theta_sm_10k_to_80k",
        10_000,
        RUNS,
        |n| n as i64,
        |&n| {
            let (mut tag, mut slots) = (0u8, [n, 0i64, 3i64]);
            while slots[0] > 0 {
                if tag == 0 {
                    slots[1] = slots[1].wrapping_add(slots[0]);
                    tag = 1;
                } else {
                    slots[1] = slots[1].wrapping_add(slots[2]);
                    tag = 0;
                }
                slots[0] -= 1;
            }
            black_box((tag, slots[1]))
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("contify_scc_theta_sm_10k_to_80k", &rep)
}

#[test]
fn pmu_contify_scc_slot_alloc_linear_and_negative_controls() -> TestRes {
    let (int_f, rc_f) = (
        SlotFact(1, SlotRepr::UnboxedScalar),
        SlotFact(2, SlotRepr::HeapRc),
    );
    let rep = check_scaling(
        "contify_scc_slot_alloc_256_to_2048",
        256,
        RUNS,
        |n| {
            (0..n)
                .map(|_| vec![vec![int_f, rc_f, int_f], vec![rc_f, int_f]])
                .collect::<Vec<_>>()
        },
        |sccs| {
            let mut total = 0usize;
            for members in sccs {
                if let Some((slots, _)) = build_shared_slots(members) {
                    total += slots.len();
                }
            }
            black_box(total)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("contify_scc_slot_alloc_256_to_2048", &rep)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        256,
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
        256,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
