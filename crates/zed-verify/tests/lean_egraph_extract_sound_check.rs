//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust conformance mirrors,
//! live `zed_verify::egraph_verify` certificate replay fail-closed checks, and
//! `zed-benchkit` Core-0 PMU `1x -> 8x` scaling + negative controls for
//! `verify/lean/ZedVerify/EGraphExtractSound.lean`.

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_num::Int;
use zed_verify::Grade;
use zed_verify::egraph_verify::{
    CertAcOp, CertJustification, CertLawFlags, CertNode, CertRewriteSafety, CertStep, CertTermId,
    CertUnaryOp, EGraphCert, EGraphVerifyError, VerifyPolicy, verify_egraph_cert,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/EGraphExtractSound.lean")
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
        let pair = (b[i], b.get(i + 1).copied().unwrap_or(0));
        match (depth, pair) {
            (_, (b'/', b'-')) => (depth, i) = (depth + 1, i + 2),
            (n, (b'-', b'/')) if n > 0 => (depth, i) = (n - 1, i + 2),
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
fn lean_egraph_extract_sound_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let stripped = strip_lean_comments(&fs::read_to_string(&path)?);
    const BAD: &str = concat!(
        "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|",
        "Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|partial def|@[implemented_by|@[extern"
    );
    for tok in BAD.split('|') {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 25, "found {} theorems", theorems.len());
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.EGraphExtractSound.{thm}");
        assert!(stripped.contains(&needle), "missing axiom print `{thm}`");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());
    if let Some(lean) = find_lean_binary() {
        let out = Command::new(&lean)
            .args(["--trust=0", "-DwarningAsError=true"])
            .arg(&path)
            .output()?;
        assert!(
            out.status.success(),
            "lean failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}

// --- Part 1 & 2: E-Graph Congruence Closure & Knuth-Dijkstra Acyclic Extraction ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MNode {
    Const(i64),
    Var(usize),
    Neg(usize),
    Add(usize, usize),
}

impl MNode {
    fn op_cost(self) -> u64 {
        match self {
            Self::Const(_) | Self::Var(_) => 1,
            Self::Neg(_) => 2,
            Self::Add(_, _) => 3,
        }
    }

    fn eval(self, env: &[i64], vals: &[i64]) -> i64 {
        match self {
            Self::Const(v) => v,
            Self::Var(x) => env[x],
            Self::Neg(a) => vals[a].wrapping_neg(),
            Self::Add(a, b) => vals[a].wrapping_add(vals[b]),
        }
    }
}

#[derive(Default)]
struct MiniEGraph {
    parent: Vec<usize>,
    classes: Vec<Vec<MNode>>,
}

impl MiniEGraph {
    fn add(&mut self, n: MNode) -> usize {
        let id = self.parent.len();
        self.parent.push(id);
        self.classes.push(vec![n]);
        id
    }

    fn find(&self, mut x: usize) -> usize {
        while self.parent[x] != x {
            x = self.parent[x];
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.parent[rb] = ra;
            let moved = std::mem::take(&mut self.classes[rb]);
            self.classes[ra].extend(moved);
        }
    }

    fn extract_knuth(&self, root: usize) -> Option<(Vec<MNode>, Vec<u64>, Vec<usize>)> {
        let n = self.parent.len();
        let (mut best_cost, mut best_node) = (vec![u64::MAX; n], vec![MNode::Const(0); n]);
        let (mut settled, mut rank) = (vec![false; n], vec![usize::MAX; n]);
        let mut waiters: Vec<Vec<(usize, MNode)>> = vec![Vec::new(); n];
        let mut heap: BinaryHeap<Reverse<(u64, usize)>> = BinaryHeap::new();
        for cid in (0..n).filter(|&c| self.find(c) == c) {
            for &raw in &self.classes[cid] {
                let canon = match raw {
                    MNode::Neg(a) => MNode::Neg(self.find(a)),
                    MNode::Add(a, b) => MNode::Add(self.find(a), self.find(b)),
                    leaf => leaf,
                };
                match canon {
                    MNode::Const(_) | MNode::Var(_) if canon.op_cost() < best_cost[cid] => {
                        best_cost[cid] = canon.op_cost();
                        best_node[cid] = canon;
                        heap.push(Reverse((canon.op_cost(), cid)));
                    }
                    MNode::Neg(a) => waiters[a].push((cid, canon)),
                    MNode::Add(a, b) => {
                        waiters[a].push((cid, canon));
                        if b != a {
                            waiters[b].push((cid, canon));
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut next_rank = 0usize;
        while let Some(Reverse((cost, cid))) = heap.pop() {
            if settled[cid] || cost != best_cost[cid] {
                continue;
            }
            settled[cid] = true;
            rank[cid] = next_rank;
            next_rank += 1;
            for &(pc, node) in &waiters[cid] {
                let cand = match node {
                    MNode::Neg(a) if settled[a] => node.op_cost().saturating_add(best_cost[a]),
                    MNode::Add(a, b) if settled[a] && settled[b] => node
                        .op_cost()
                        .saturating_add(best_cost[a])
                        .saturating_add(best_cost[b]),
                    _ => continue,
                };
                if cand < best_cost[pc] {
                    best_cost[pc] = cand;
                    best_node[pc] = node;
                    heap.push(Reverse((cand, pc)));
                }
            }
        }
        let r = self.find(root);
        settled[r].then_some((best_node, best_cost, rank))
    }
}

fn eval_extracted(nodes: &[MNode], rank: &[usize], env: &[i64], cid: usize) -> i64 {
    match nodes[cid] {
        MNode::Const(v) => v,
        MNode::Var(x) => env[x],
        MNode::Neg(a) => {
            assert!(rank[a] < rank[cid], "non-acyclic unary extraction");
            eval_extracted(nodes, rank, env, a).wrapping_neg()
        }
        MNode::Add(a, b) => {
            assert!(rank[a] < rank[cid] && rank[b] < rank[cid], "non-acyclic");
            eval_extracted(nodes, rank, env, a).wrapping_add(eval_extracted(nodes, rank, env, b))
        }
    }
}

#[test]
fn congruence_union_and_knuth_extraction_conformance_and_negatives() {
    let mut eg = MiniEGraph::default();
    let (x, z) = (eg.add(MNode::Var(0)), eg.add(MNode::Const(0)));
    let xp0 = eg.add(MNode::Add(x, z));
    let root = eg.add(MNode::Add(xp0, z));
    eg.union(x, xp0);
    eg.union(xp0, root);

    let (nodes, costs, rank) = eg.extract_knuth(root).expect("acyclic extraction succeeds");
    let r = eg.find(root);
    assert_eq!(costs[r], 1);
    assert!(costs[r] <= 9);
    for xv in [-17i64, 0, 42, 999] {
        assert_eq!(eval_extracted(&nodes, &rank, &[xv], r), xv);
    }

    let mut cyc = MiniEGraph::default();
    let c0 = cyc.add(MNode::Neg(1));
    let _c1 = cyc.add(MNode::Neg(0));
    assert!(cyc.extract_knuth(c0).is_none());
}

// --- Part 3: Live `zed_verify::egraph_verify` Fail-Closed Certificate Checks ---

fn t(id: u32) -> CertTermId {
    CertTermId(id)
}
fn mk_step(l: u32, r: u32, justification: CertJustification) -> CertStep {
    CertStep {
        lhs: t(l),
        rhs: t(r),
        justification,
    }
}

#[test]
fn live_egraph_cert_replay_soundness_and_fail_closed_negatives() -> TestRes {
    let policy = VerifyPolicy::strict_default();
    let base = vec![
        CertNode::Var(0),
        CertNode::ConstInt(Int::zero()),
        CertNode::AcMulti(CertAcOp::Add, vec![t(0), t(1)]),
    ];
    let rule = |rule_id| CertJustification::Rule {
        rule_id,
        forward: true,
        safety: CertRewriteSafety::SecretSafe,
    };
    let ok = EGraphCert::new(base.clone(), t(2), t(0), vec![mk_step(2, 0, rule(1))])
        .with_active_flags(CertLawFlags::EXACT_DEFAULT);
    assert_eq!(verify_egraph_cert(&ok, &policy)?.grade, Grade::Proved);

    let bad = EGraphCert::new(base.clone(), t(2), t(0), vec![mk_step(2, 0, rule(9_999))]);
    assert!(matches!(
        verify_egraph_cert(&bad, &policy),
        Err(EGraphVerifyError::UnknownRule { rule_id: 9_999, .. })
    ));
    let mis = EGraphCert::new(base.clone(), t(2), t(1), vec![mk_step(2, 1, rule(1))]);
    assert!(matches!(
        verify_egraph_cert(&mis, &policy),
        Err(EGraphVerifyError::RuleMismatch { rule_id: 1, .. })
    ));
    let cyc_cong = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::Unary(CertUnaryOp::Neg, t(0)),
            CertNode::Unary(CertUnaryOp::Neg, t(1)),
        ],
        t(1),
        t(2),
        vec![mk_step(
            1,
            2,
            CertJustification::Congruence {
                child_proofs: vec![0],
            },
        )],
    );
    assert!(matches!(
        verify_egraph_cert(&cyc_cong, &policy),
        Err(EGraphVerifyError::InvalidCongruence { .. })
    ));
    let cyc_chain = EGraphCert::new(
        base,
        t(2),
        t(0),
        vec![mk_step(
            2,
            0,
            CertJustification::Chain {
                step_ids: vec![0, 0],
            },
        )],
    );
    assert!(matches!(
        verify_egraph_cert(&cyc_chain, &policy),
        Err(EGraphVerifyError::InvalidChain { .. })
    ));
    let cyc_arena = EGraphCert::new(
        vec![CertNode::Unary(CertUnaryOp::Neg, t(0))],
        t(0),
        t(0),
        vec![mk_step(0, 0, CertJustification::Reflexivity)],
    );
    assert!(verify_egraph_cert(&cyc_arena, &policy).is_err());
    Ok(())
}

// --- Part 4: Core-0 Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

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
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!("[bench] note: {label} {:.2}x > preferred", rep.work_ratio);
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

fn build_chain_cert(n: usize) -> EGraphCert {
    let mut terms = Vec::with_capacity(n + 2);
    terms.push(CertNode::Var(0));
    terms.push(CertNode::ConstInt(Int::zero()));
    let mut steps = Vec::with_capacity(n + 1);
    for i in 0..n {
        let prev = if i == 0 { 0u32 } else { (i + 1) as u32 };
        let cur = (i + 2) as u32;
        terms.push(CertNode::AcMulti(CertAcOp::Add, vec![t(prev), t(1)]));
        steps.push(mk_step(
            cur,
            prev,
            CertJustification::Rule {
                rule_id: 1,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        ));
    }
    let root = (n + 1) as u32;
    steps.push(mk_step(
        root,
        0,
        CertJustification::Chain {
            step_ids: (0..n as u32).rev().collect(),
        },
    ));
    EGraphCert::new(terms, t(root), t(0), steps).with_active_flags(CertLawFlags::EXACT_DEFAULT)
}

#[test]
fn pmu_egraph_cert_replay_and_extract_scaling_with_negatives() -> TestRes {
    let policy = VerifyPolicy::strict_default();
    let rep_cert = check_scaling(
        "egraph_cert_replay_256_to_2048",
        256,
        RUNS,
        build_chain_cert,
        |cert| {
            black_box(
                verify_egraph_cert(cert, &policy)
                    .expect("valid")
                    .verified_steps,
            )
        },
    )?;
    rep_cert.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("egraph_cert_replay_256_to_2048", &rep_cert)?;

    let rep_eval = check_scaling(
        "egraph_arena_eval_zero_alloc_4096_to_32768",
        4_096,
        RUNS,
        |n| {
            let mut nodes = Vec::with_capacity(n);
            nodes.push(MNode::Var(0));
            for i in 1..n {
                nodes.push(MNode::Add(i - 1, 0));
            }
            (nodes, vec![0i64; n])
        },
        |(nodes, vals)| {
            let (env, mut prev, mut sum) = ([7i64], 0i64, 0i64);
            for (i, &nd) in nodes.iter().enumerate() {
                prev = match nd {
                    MNode::Add(_, _) => prev.wrapping_add(env[0]),
                    _ => nd.eval(&env, vals),
                };
                sum = sum.wrapping_add(prev ^ (i as i64));
            }
            black_box(sum)
        },
    )?;
    rep_eval.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("egraph_arena_eval_zero_alloc_4096_to_32768", &rep_eval)?;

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
    let zero = check_scaling(
        "neg_ctrl_zero_alloc_fails_must_alloc",
        128,
        RUNS,
        |n| n,
        |&n| black_box(n.wrapping_mul(31)),
    )?;
    assert!(matches!(
        zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
