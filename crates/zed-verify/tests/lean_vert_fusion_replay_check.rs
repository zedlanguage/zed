//! Zero-trust Lean 4 (`--trust=0`) gate, executable conformance vectors,
//! fail-closed negative controls, and hardware-PMU `1x -> 8x` scaling checks
//! for `verify/lean/ZedVerify/VerticalFusionReplayOrder.lean`:
//! (1) Wave 4 Bug #4 high-consumer `1 + keypath_source_uses` accounting,
//! (2) Consumer-before-producer vertical chain ordering & orphan/alias rejection,
//! (3) Keypath lineage bijection preservation under Law M1/M5, and
//! (4) Wave 4 Bug #7 `Range.take`/`Range.drop` carrier preservation.

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_verify::FuseCheckContext;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/VerticalFusionReplayOrder.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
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
fn lean_vert_fusion_replay_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read VerticalFusionReplayOrder.lean");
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
            "forbidden token `{tok}` in VerticalFusionReplayOrder.lean"
        );
    }
    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 27, "found {} theorems", theorems.len());
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.VerticalFusionReplayOrder.{thm}");
        assert!(
            stripped.contains(&needle),
            "missing `#print axioms` for `{thm}`"
        );
    }
    assert_eq!(
        stripped.matches("#guard_msgs in").count(),
        theorems.len(),
        "every theorem must have a 1:1 `#guard_msgs in` axiom guard"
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

// --- Executable Mirror of Lean Specification (`replay_vert` + Law M1/M5) ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct KeyPathEntry {
    out_val: u32,
    src_val: Option<u32>,
    tag: u32,
}

fn kp_ent(out_val: u32, src_val: Option<u32>, tag: u32) -> KeyPathEntry {
    KeyPathEntry {
        out_val,
        src_val,
        tag,
    }
}

fn keypath_source_uses(kps: &[KeyPathEntry], out_val: u32, src: u32) -> u32 {
    kps.iter()
        .filter(|kp| kp.out_val == out_val && kp.src_val == Some(src))
        .count() as u32
}

fn total_keypath_src_uses(kps: &[KeyPathEntry], src: u32) -> u32 {
    kps.iter().filter(|kp| kp.src_val == Some(src)).count() as u32
}

fn remap_keypath(f: impl Fn(u32) -> u32, kp: KeyPathEntry) -> KeyPathEntry {
    kp_ent(f(kp.out_val), kp.src_val.map(f), kp.tag)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StageNode {
    nid: u32,
    reg: u32,
    pos: u32,
    src_val: u32,
    out_val: u32,
    expected_uses: u32,
}

fn stage(nid: u32, reg: u32, pos: u32, src: u32, out: u32, uses: u32) -> StageNode {
    StageNode {
        nid,
        reg,
        pos,
        src_val: src,
        out_val: out,
        expected_uses: uses,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReplayErr {
    EscapingIntermediate(u32),
    AliasedProducer(u32),
    DependencyOrderViolation(u32),
    CrossRegionProducer(u32),
    EmptyChain,
    OrphanedProducer,
}

fn walk_chain(
    prod_by_out: &HashMap<u32, StageNode>,
    use_counts: &[u32],
    cons_reg: u32,
    start: (u32, u32, u32),
    claimed: &mut HashSet<u32>,
) -> Result<(u32, Vec<u32>), ReplayErr> {
    let (mut cur_val, mut cur_uses, mut prev_pos) = start;
    let mut seen_vals = HashSet::new();
    let mut chain = Vec::new();
    while seen_vals.insert(cur_val) {
        let Some(&p) = prod_by_out.get(&cur_val) else {
            break;
        };
        if !claimed.insert(p.nid) {
            return Err(ReplayErr::AliasedProducer(p.nid));
        }
        if use_counts.get(cur_val as usize).copied().unwrap_or(0) != cur_uses {
            return Err(ReplayErr::EscapingIntermediate(cur_val));
        }
        if p.reg != cons_reg {
            return Err(ReplayErr::CrossRegionProducer(p.nid));
        }
        if p.pos >= prev_pos {
            return Err(ReplayErr::DependencyOrderViolation(p.nid));
        }
        chain.push(p.nid);
        cur_val = p.src_val;
        cur_uses = p.expected_uses;
        prev_pos = p.pos;
    }
    if chain.is_empty() {
        return Err(ReplayErr::EmptyChain);
    }
    chain.reverse();
    Ok((cur_val, chain))
}

fn replay_vertical_model(
    prods: &[StageNode],
    consumers: &[(u32, u32, u32, u32)],
    use_counts: &[u32],
) -> Result<Vec<(u32, Vec<u32>)>, ReplayErr> {
    let mut prod_by_out = HashMap::with_capacity(prods.len());
    for &p in prods {
        prod_by_out.insert(p.out_val, p);
    }
    let mut sorted = consumers.to_vec();
    sorted.sort_by_key(|&(reg, pos, _, _)| std::cmp::Reverse((reg, pos)));
    let mut claimed = HashSet::with_capacity(prods.len());
    let mut chains = Vec::with_capacity(sorted.len());
    for (reg, pos, src, uses) in sorted {
        chains.push(walk_chain(
            &prod_by_out,
            use_counts,
            reg,
            (src, uses, pos),
            &mut claimed,
        )?);
    }
    if claimed.len() != prods.len() {
        return Err(ReplayErr::OrphanedProducer);
    }
    Ok(chains)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RangeSlice {
    start: usize,
    len: usize,
}

impl RangeSlice {
    fn eval(self) -> Vec<usize> {
        (self.start..self.start + self.len).collect()
    }
    fn take(self, k: usize) -> Self {
        Self {
            start: self.start,
            len: self.len.min(k),
        }
    }
    fn drop_n(self, k: usize) -> Self {
        let adv = self.len.min(k);
        Self {
            start: self.start + adv,
            len: self.len - adv,
        }
    }
}

#[test]
fn bug4_keypath_source_uses_and_bijection_conformance() {
    assert!(!FuseCheckContext::strict().determinism_relaxed);
    let kps = vec![kp_ent(20, Some(10), 1), kp_ent(20, Some(10), 2)];
    let expected = 1 + keypath_source_uses(&kps, 20, 10);
    let actual = 1 + total_keypath_src_uses(&kps, 10);
    assert_eq!(expected, actual);
    assert_ne!(1, actual, "pre-fix hardcoded budget 1 falsely rejects");

    let mut ext_kps = kps.clone();
    ext_kps.push(kp_ent(99, Some(10), 3));
    assert!(1 + keypath_source_uses(&ext_kps, 20, 10) < 1 + total_keypath_src_uses(&ext_kps, 10));

    let fwd = |v: u32| v.wrapping_add(100);
    let inv = |v: u32| v.wrapping_sub(100);
    let remapped: Vec<_> = kps.iter().map(|&kp| remap_keypath(fwd, kp)).collect();
    assert_eq!(
        keypath_source_uses(&remapped, fwd(20), fwd(10)),
        keypath_source_uses(&kps, 20, 10)
    );
    for (&orig, &rm) in kps.iter().zip(remapped.iter()) {
        assert_eq!(remap_keypath(inv, rm), orig);
    }

    let distinct = vec![kp_ent(5, Some(1), 0), kp_ent(5, Some(2), 0)];
    let collapsed: Vec<_> = distinct
        .iter()
        .map(|&kp| remap_keypath(|_| 0, kp))
        .collect();
    assert_ne!(
        keypath_source_uses(&collapsed, 0, 0),
        keypath_source_uses(&distinct, 5, 1)
    );
}

#[test]
fn vert_replay_ordering_orphan_alias_and_law_m1_m5_conformance() {
    let prods = vec![stage(1, 0, 1, 0, 1, 1), stage(2, 0, 2, 1, 2, 2)];
    let uses = vec![1, 2, 2];
    assert_eq!(
        replay_vertical_model(&prods, &[(0, 5, 2, 2)], &uses).expect("valid chain"),
        vec![(0, vec![1, 2])]
    );
    assert_eq!(
        replay_vertical_model(&prods, &[(0, 5, 2, 1)], &uses),
        Err(ReplayErr::EscapingIntermediate(2))
    );
    assert_eq!(
        replay_vertical_model(&prods, &[(0, 5, 2, 2), (0, 6, 2, 2)], &uses),
        Err(ReplayErr::AliasedProducer(2))
    );
    assert_eq!(
        replay_vertical_model(&prods, &[(0, 2, 2, 2)], &uses),
        Err(ReplayErr::DependencyOrderViolation(2))
    );
    assert_eq!(
        replay_vertical_model(&prods, &[(1, 5, 2, 2)], &uses),
        Err(ReplayErr::CrossRegionProducer(2))
    );
    let mut with_orphan = prods.clone();
    with_orphan.push(stage(99, 0, 0, 0, 9, 1));
    assert_eq!(
        replay_vertical_model(&with_orphan, &[(0, 5, 2, 2)], &uses),
        Err(ReplayErr::OrphanedProducer)
    );
    assert_eq!(
        replay_vertical_model(&prods, &[(0, 5, 0, 1)], &uses),
        Err(ReplayErr::EmptyChain)
    );

    let xs: Vec<i64> = (0..64).collect();
    let staged: i64 = xs
        .iter()
        .copied()
        .filter(|x| x % 3 != 0)
        .map(|x| x * 4 + 5)
        .fold(0, i64::wrapping_add);
    let fused: i64 = xs.iter().copied().fold(0, |a, x| {
        if x % 3 != 0 {
            a.wrapping_add(x * 4 + 5)
        } else {
            a
        }
    });
    assert_eq!(staged, fused);

    let r = RangeSlice { start: 3, len: 17 };
    for k in [0usize, 1, 5, 17, 25] {
        let want_take: Vec<_> = r.eval().into_iter().take(k).collect();
        let want_drop: Vec<_> = r.eval().into_iter().skip(k).collect();
        assert_eq!(r.take(k).eval(), want_take);
        assert_eq!(r.drop_n(k).eval(), want_drop);
    }
    assert_ne!(
        RangeSlice { start: 0, len: 10 }.take(4).drop_n(2).eval(),
        RangeSlice { start: 0, len: 10 }.drop_n(2).take(4).eval()
    );
}

// --- Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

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
fn pmu_vert_fusion_replay_linear_scaling_and_negatives() -> BenchRes {
    let rep_chain = check_scaling(
        "vert_chain_replay_2048_to_16384",
        2_048,
        RUNS,
        |n| {
            let prods: Vec<_> = (0..n as u32)
                .map(|i| stage(i + 1, 0, i, i, i + 1, 1))
                .collect();
            (prods, vec![1u32; n + 1], n as u32)
        },
        |(prods, uses, n)| {
            let res = replay_vertical_model(prods, &[(0, *n + 1, *n, 1)], uses)
                .expect("linear vertical chain");
            black_box(res[0].1.len())
        },
    )?;
    rep_chain.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("vert_chain_replay_2048_to_16384", &rep_chain)?;

    let rep_kp = check_scaling(
        "keypath_uses_and_law_m5_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            (0..n as u32)
                .map(|i| kp_ent(i & 7, Some(i & 3), i))
                .collect::<Vec<_>>()
        },
        |kps| {
            let uses = keypath_source_uses(kps, 2, 2);
            let fused = kps.iter().fold(0u64, |acc, kp| {
                if kp.tag & 1 == 0 {
                    acc.wrapping_add(u64::from(kp.out_val).wrapping_mul(3).wrapping_add(1))
                } else {
                    acc
                }
            });
            black_box((uses, fused))
        },
    )?;
    rep_kp.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("keypath_uses_and_law_m5_10k_to_80k", &rep_kp)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let (mut acc, mut s) = (0u64, 0x9e37_79b9_7f4a_7c15u64);
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                    acc = acc.wrapping_add((i ^ j) as u64 ^ s);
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
