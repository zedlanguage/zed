//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust mirror conformance,
//! and Core-0 hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/ClosureDefuncSwitch.lean`:
//! (1) Direct unboxed `FuncDef` specialization with explicit capture parameters,
//! (2) Closed-set `Gamma` tag switches (`<= 4` tags) with asymmetric capture
//!     arities and bounds-guarded capture lookups (zero OOB panics), and
//! (3) Dead closure & pure factory pruning preserving `@fuel` and failure-atom
//!     behavior with `@cryptosafe` isolation and negative controls.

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
const MAX_SWITCH_TAGS: usize = 4;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/ClosureDefuncSwitch.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [
        "lean4/bin/lean",
        ".elan/bin/lean",
        ".local/lean436/bin/lean",
    ]
    .into_iter()
    .map(|rel| home.join(rel))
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
fn lean_closure_defunc_switch_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read ClosureDefuncSwitch.lean");
    let line_count = raw.lines().count();
    assert!(
        line_count <= 500,
        "ClosureDefuncSwitch.lean > 500 LOC ({line_count})"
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
        theorems.len() >= 24,
        "expected >= 24 theorems, found {}",
        theorems.len()
    );
    for thm in &theorems {
        assert!(
            stripped.contains(&format!(
                "#print axioms ZedVerify.ClosureDefuncSwitch.{thm}"
            )),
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
            "lean --trust=0 failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

// --- Executable Rust Mirror of ClosureDefuncSwitch.lean ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    Ok(i64, u32),
    Fail(u32, u32),
    OutOfFuel,
}

type ClosureBody = fn(&[i64], &[i64], u32) -> Outcome;

struct BoxedClosure {
    param_arity: usize,
    captures: Vec<i64>,
    body: ClosureBody,
}

struct SpecFuncDef {
    param_arity: usize,
    cap_arity: usize,
    exported: bool,
    body: ClosureBody,
}

impl BoxedClosure {
    fn eval_indirect(&self, args: &[i64], fuel: u32) -> Outcome {
        (self.body)(args, &self.captures, fuel)
    }

    fn specialize(&self) -> SpecFuncDef {
        SpecFuncDef {
            param_arity: self.param_arity,
            cap_arity: self.captures.len(),
            exported: false,
            body: self.body,
        }
    }
}

impl SpecFuncDef {
    fn eval_direct(&self, args: &[i64], caps: &[i64], fuel: u32) -> Outcome {
        let mut flat = Vec::with_capacity(args.len() + caps.len());
        flat.extend_from_slice(args);
        flat.extend_from_slice(caps);
        let split = self.param_arity.min(flat.len());
        (self.body)(&flat[..split], &flat[split..], fuel)
    }
}

fn gather_caps_safe(flat: &[i64], off: usize, len: usize) -> Option<&[i64]> {
    flat.get(off..off.checked_add(len)?)
}

fn pack_asym_gamma_caps(arities: &[usize], tag: usize, caps: &[i64], defaults: &[i64]) -> Vec<i64> {
    let total: usize = arities.iter().sum();
    let off: usize = arities.iter().take(tag).sum();
    let arity = arities.get(tag).copied().unwrap_or(0);
    (0..total)
        .map(|slot| {
            if slot >= off && slot < off + arity {
                caps.get(slot - off).copied().unwrap_or(0)
            } else {
                defaults.get(slot).copied().unwrap_or(0)
            }
        })
        .collect()
}

struct SwitchArm {
    param_arity: usize,
    cap_arity: usize,
    body: ClosureBody,
}

fn eval_asym_switch(
    arms: &[SwitchArm],
    tag: usize,
    flat_caps: &[i64],
    args: &[i64],
    fuel: u32,
) -> Option<Outcome> {
    if !(2..=MAX_SWITCH_TAGS).contains(&arms.len()) {
        return None;
    }
    let arm = arms.get(tag)?;
    let off: usize = arms.iter().take(tag).map(|a| a.cap_arity).sum();
    let caps = gather_caps_safe(flat_caps, off, arm.cap_arity)?;
    (args.len() == arm.param_arity).then(|| (arm.body)(args, caps, fuel))
}

fn arm0_body(args: &[i64], _: &[i64], fuel: u32) -> Outcome {
    if fuel == 0 {
        Outcome::OutOfFuel
    } else {
        Outcome::Ok(args.first().copied().unwrap_or(0).wrapping_add(1), fuel - 1)
    }
}

fn arm1_body(args: &[i64], caps: &[i64], fuel: u32) -> Outcome {
    if fuel < 2 {
        Outcome::OutOfFuel
    } else if caps.get(2).copied().unwrap_or(0) == 0 {
        Outcome::Fail(42, fuel - 2)
    } else {
        let (x, a, b) = (
            args.first().copied().unwrap_or(0),
            caps.first().copied().unwrap_or(0),
            caps.get(1).copied().unwrap_or(0),
        );
        Outcome::Ok(x.wrapping_mul(a).wrapping_add(b), fuel - 2)
    }
}

fn arm2_body(args: &[i64], caps: &[i64], fuel: u32) -> Outcome {
    if fuel == 0 {
        Outcome::OutOfFuel
    } else {
        let (x, k) = (
            args.first().copied().unwrap_or(0),
            caps.first().copied().unwrap_or(0),
        );
        Outcome::Ok(x.wrapping_sub(k), fuel - 1)
    }
}

fn arm3_body(args: &[i64], caps: &[i64], fuel: u32) -> Outcome {
    if fuel == 0 {
        Outcome::OutOfFuel
    } else {
        let (x, c0, c1) = (
            args.first().copied().unwrap_or(0),
            caps.first().copied().unwrap_or(0),
            caps.get(1).copied().unwrap_or(0),
        );
        Outcome::Ok(x.wrapping_add(c0).wrapping_add(c1), fuel - 1)
    }
}

fn arm(param_arity: usize, cap_arity: usize, body: ClosureBody) -> SwitchArm {
    SwitchArm {
        param_arity,
        cap_arity,
        body,
    }
}

fn sample_arms_4() -> [SwitchArm; 4] {
    [
        arm(1, 0, arm0_body),
        arm(1, 3, arm1_body),
        arm(1, 1, arm2_body),
        arm(1, 2, arm3_body),
    ]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RegionNode {
    LambdaAlloc(u32),
    FactoryCall(bool, u32, u32, Option<u32>),
    LiveOp(u32, Option<u32>, i64),
}

fn is_prunable(n: RegionNode) -> bool {
    match n {
        RegionNode::LambdaAlloc(u) => u == 0,
        RegionNode::FactoryCall(pure, u, cost, fa) => pure && u == 0 && cost == 0 && fa.is_none(),
        RegionNode::LiveOp(..) => false,
    }
}

fn eval_region(nodes: &[RegionNode], mut acc: i64, mut fuel: u32) -> Outcome {
    for &n in nodes {
        let (cost, fa, delta) = match n {
            RegionNode::LambdaAlloc(_) => continue,
            RegionNode::FactoryCall(_, _, c, f) => (c, f, 0),
            RegionNode::LiveOp(c, f, d) => (c, f, d),
        };
        if fuel < cost {
            return Outcome::OutOfFuel;
        }
        fuel -= cost;
        if let Some(atom) = fa {
            return Outcome::Fail(atom, fuel);
        }
        acc = acc.wrapping_add(delta);
    }
    Outcome::Ok(acc, fuel)
}

fn prune_region(in_cryptosafe: bool, nodes: &[RegionNode]) -> Vec<RegionNode> {
    if in_cryptosafe {
        nodes.to_vec()
    } else {
        nodes.iter().copied().filter(|&n| !is_prunable(n)).collect()
    }
}

#[test]
fn direct_spec_and_asymmetric_switch_conformance_with_negative_controls() {
    let arms = sample_arms_4();
    let (arities, defaults) = ([0usize, 3, 1, 2], [9i64; 6]);
    assert_eq!(arities.iter().sum::<usize>(), 6);
    let cases: &[(usize, &[i64], u32, Outcome)] = &[
        (0, &[], 5, Outcome::Ok(11, 4)),
        (1, &[3, 5, 1], 5, Outcome::Ok(35, 3)),
        (1, &[3, 5, 0], 5, Outcome::Fail(42, 3)),
        (1, &[3, 5, 1], 1, Outcome::OutOfFuel),
        (2, &[7], 5, Outcome::Ok(3, 4)),
        (3, &[11, 13], 5, Outcome::Ok(34, 4)),
    ];
    for &(tag, caps, fuel, expected) in cases {
        let cl = BoxedClosure {
            param_arity: arms[tag].param_arity,
            captures: caps.to_vec(),
            body: arms[tag].body,
        };
        let sf = cl.specialize();
        assert!(!sf.exported && sf.param_arity + sf.cap_arity == 1 + caps.len());
        assert_eq!(cl.eval_indirect(&[10], fuel), expected);
        assert_eq!(sf.eval_direct(&[10], caps, fuel), expected);
        let flat = pack_asym_gamma_caps(&arities, tag, caps, &defaults);
        assert_eq!(
            eval_asym_switch(&arms, tag, &flat, &[10], fuel),
            Some(expected)
        );
    }
    let flat0 = pack_asym_gamma_caps(&arities, 0, &[], &defaults);
    assert_eq!(eval_asym_switch(&arms, 4, &flat0, &[10], 5), None);
    let five: Vec<_> = (0..5).map(|_| arm(1, 0, arm0_body)).collect();
    assert_eq!(eval_asym_switch(&five, 0, &flat0, &[10], 5), None);
    assert_eq!(gather_caps_safe(&[1, 2], 0, 3), None);
    assert_eq!(eval_asym_switch(&arms, 1, &[1, 2], &[10], 5), None);
}

#[test]
fn dead_closure_prune_fuel_fail_and_cryptosafe_negative_controls() {
    let trace = [
        RegionNode::LambdaAlloc(0),
        RegionNode::FactoryCall(true, 0, 0, None),
        RegionNode::LiveOp(2, None, 17),
        RegionNode::LambdaAlloc(1),
        RegionNode::LiveOp(1, Some(99), 0),
    ];
    let pruned = prune_region(false, &trace);
    assert_eq!(pruned.len(), 3);
    for fuel in 0..=6 {
        assert_eq!(eval_region(&pruned, 0, fuel), eval_region(&trace, 0, fuel));
    }
    assert_eq!(prune_region(true, &trace), trace);
    assert!(!is_prunable(RegionNode::FactoryCall(false, 0, 0, None)));
    assert!(!is_prunable(RegionNode::FactoryCall(true, 0, 2, None)));
    assert!(!is_prunable(RegionNode::FactoryCall(true, 0, 0, Some(7))));
    assert!(!is_prunable(RegionNode::LambdaAlloc(1)));
}

// --- Core-0 Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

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
        return Err(format!("{label}: work_ratio {:.2}x >= limit", rep.work_ratio).into());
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
        return Err(format!("{label}: bytes_ratio {br:.2}x >= limit").into());
    }
    Ok(())
}

#[test]
fn pmu_direct_spec_and_asym_switch_linear_zero_alloc() -> BenchRes {
    let arms = sample_arms_4();
    let rep_switch = check_scaling(
        "asym_4tag_switch_dispatch_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            let (arities, defaults) = ([0usize, 3, 1, 2], [9i64; 6]);
            let bufs = [
                pack_asym_gamma_caps(&arities, 0, &[], &defaults),
                pack_asym_gamma_caps(&arities, 1, &[3, 5, 1], &defaults),
                pack_asym_gamma_caps(&arities, 2, &[7], &defaults),
                pack_asym_gamma_caps(&arities, 3, &[11, 13], &defaults),
            ];
            let tags: Vec<usize> = (0..n).map(|i| i & 3).collect();
            (bufs, tags)
        },
        |(bufs, tags)| {
            let mut acc = 0i64;
            for &t in tags {
                if let Some(Outcome::Ok(v, _)) = eval_asym_switch(&arms, t, &bufs[t], &[acc], 10) {
                    acc = v;
                }
            }
            black_box(acc)
        },
    )?;
    rep_switch.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("asym_4tag_switch_dispatch_10k_to_80k", &rep_switch)
}

#[test]
fn pmu_dead_closure_prune_linear_alloc_and_negative_controls() -> BenchRes {
    let rep_prune = check_scaling(
        "dead_closure_prune_4096_to_32768",
        4_096,
        RUNS,
        |n| {
            (0..n)
                .map(|i| match i & 3 {
                    0 => RegionNode::LambdaAlloc(0),
                    1 => RegionNode::FactoryCall(true, 0, 0, None),
                    _ => RegionNode::LiveOp(1, None, (i as i64) & 7),
                })
                .collect::<Vec<_>>()
        },
        |nodes| black_box(prune_region(false, nodes).len()),
    )?;
    rep_prune.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("dead_closure_prune_4096_to_32768", &rep_prune)?;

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
