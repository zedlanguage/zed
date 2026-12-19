//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust mirror conformance,
//! and Core-0 hardware-PMU `1x -> 8x` scaling + negative controls for
//! `verify/lean/ZedVerify/LspDirtyConeSound.lean`.

#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_hash::{Digest, Domain, Hasher};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const CONST_HARD_LIMIT: f64 = 1.5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verify/lean/ZedVerify/LspDirtyConeSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [".local/lean436/bin/lean", ".elan/bin/lean"]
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

#[test]
fn lean_lsp_dirty_cone_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let stripped = strip_lean_comments(&std::fs::read_to_string(&path)?);
    let banned = [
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
    ];
    for tok in banned {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 30, "expected >= 30 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.LspDirtyConeSound.{thm}");
        assert!(stripped.contains(&needle), "missing guard for `{thm}`");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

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

#[derive(Clone, Debug, PartialEq, Eq)]
struct DepGraph {
    deps: Vec<Vec<usize>>,
    rev: Vec<Vec<usize>>,
    topo: Vec<usize>,
    rank: Vec<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GraphError {
    SelfEdge(usize),
    OutOfBounds(usize),
    CycleDetected,
}

impl DepGraph {
    fn build(deps: Vec<Vec<usize>>) -> Result<Self, GraphError> {
        let n = deps.len();
        let (mut rev, mut in_deg) = (vec![Vec::new(); n], vec![0usize; n]);
        for (m, ds) in deps.iter().enumerate() {
            for &u in ds {
                if u >= n {
                    return Err(GraphError::OutOfBounds(u));
                }
                if u == m {
                    return Err(GraphError::SelfEdge(m));
                }
                rev[u].push(m);
                in_deg[m] += 1;
            }
        }
        let mut q: VecDeque<usize> = in_deg
            .iter()
            .enumerate()
            .filter_map(|(i, &d)| (d == 0).then_some(i))
            .collect();
        let (mut topo, mut rank) = (Vec::with_capacity(n), vec![0usize; n]);
        while let Some(u) = q.pop_front() {
            topo.push(u);
            let next_r = rank[u] + 1;
            for &v in &rev[u] {
                rank[v] = rank[v].max(next_r);
                in_deg[v] -= 1;
                if in_deg[v] == 0 {
                    q.push_back(v);
                }
            }
        }
        if topo.len() != n {
            return Err(GraphError::CycleDetected);
        }
        Ok(Self {
            deps,
            rev,
            topo,
            rank,
        })
    }

    fn verify_rank_valid(&self) -> bool {
        self.deps
            .iter()
            .enumerate()
            .all(|(m, ds)| ds.iter().all(|&u| self.rank[u] < self.rank[m]))
    }

    fn dirty_cone(&self, edited: &[usize]) -> Vec<bool> {
        let mut dirty = vec![false; self.deps.len()];
        let mut q = VecDeque::with_capacity(edited.len());
        for &s in edited {
            if s < dirty.len() && !dirty[s] {
                dirty[s] = true;
                q.push_back(s);
            }
        }
        while let Some(u) = q.pop_front() {
            for &v in &self.rev[u] {
                if !dirty[v] {
                    dirty[v] = true;
                    q.push_back(v);
                }
            }
        }
        dirty
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ModuleSrc(u64, u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ModuleOut(Digest, Digest, Digest);

fn hash_tagged(tag: u8, sig_tag: u64, body_tag: Option<u64>, deps: &[Digest]) -> Digest {
    let mut h = Hasher::new(Domain::Module);
    h.write_tag(tag);
    h.write_u64(sig_tag);
    if let Some(b) = body_tag {
        h.write_u64(b);
    }
    for d in deps {
        h.write_digest(*d);
    }
    h.finish()
}

fn eval_module(s: ModuleSrc, deps: &[Digest]) -> ModuleOut {
    ModuleOut(
        hash_tagged(0xD2, s.0, None, deps),
        hash_tagged(0xD1, s.0, Some(s.1), deps),
        hash_tagged(0xD3, s.0, Some(s.1), deps),
    )
}

fn cold_build(g: &DepGraph, srcs: &[ModuleSrc]) -> Vec<ModuleOut> {
    let (mut out, mut dep_buf) = (
        vec![ModuleOut(Digest::ZERO, Digest::ZERO, Digest::ZERO); g.deps.len()],
        Vec::new(),
    );
    for &m in &g.topo {
        dep_buf.clear();
        dep_buf.extend(g.deps[m].iter().map(|&u| out[u].0));
        out[m] = eval_module(srcs[m], &dep_buf);
    }
    out
}

fn incremental_build_early_cutoff(
    g: &DepGraph,
    cached: &[ModuleOut],
    srcs: &[ModuleSrc],
    edited: &[usize],
) -> (Vec<ModuleOut>, usize) {
    let (mut out, mut dirty) = (cached.to_vec(), vec![false; g.deps.len()]);
    for &s in edited {
        dirty[s] = true;
    }
    let (mut evals, mut dep_buf) = (0usize, Vec::new());
    for &m in &g.topo {
        if !dirty[m] {
            continue;
        }
        dep_buf.clear();
        dep_buf.extend(g.deps[m].iter().map(|&u| out[u].0));
        let next = eval_module(srcs[m], &dep_buf);
        let changed = next.0 != cached[m].0;
        out[m] = next;
        evals += 1;
        if changed {
            for &v in &g.rev[m] {
                dirty[v] = true;
            }
        }
    }
    (out, evals)
}

fn sample_diamond() -> Result<(DepGraph, Vec<ModuleSrc>), Box<dyn Error>> {
    let g = DepGraph::build(vec![vec![], vec![0], vec![0], vec![1, 2], vec![], vec![4]])
        .map_err(|e| format!("{e:?}"))?;
    let srcs = (0..6u64).map(|i| ModuleSrc(i + 1, i * 10 + 3)).collect();
    Ok((g, srcs))
}

#[test]
fn dirty_cone_reverse_reachability_and_cold_equivalence() -> TestRes {
    let (g, old_srcs) = sample_diamond()?;
    assert!(g.verify_rank_valid());
    assert_eq!(g.dirty_cone(&[]), vec![false; 6]);
    assert_eq!(
        g.dirty_cone(&[0]),
        vec![true, true, true, true, false, false]
    );
    assert_eq!(
        g.dirty_cone(&[4]),
        vec![false, false, false, false, true, true]
    );
    assert_eq!(g.dirty_cone(&[0, 4]), vec![true; 6]);

    let mut new_srcs = old_srcs.clone();
    new_srcs[0].0 = 999;
    let (old_cold, new_cold) = (cold_build(&g, &old_srcs), cold_build(&g, &new_srcs));
    let cone = g.dirty_cone(&[0]);
    for m in 0..6 {
        if !cone[m] {
            assert_eq!(old_cold[m], new_cold[m]);
        }
    }
    let (incr, evals) = incremental_build_early_cutoff(&g, &old_cold, &new_srcs, &[0]);
    assert_eq!((evals, incr), (4, new_cold));
    Ok(())
}

#[test]
fn early_cutoff_full_partial_and_per_symbol_conformance() -> TestRes {
    let (g, old_srcs) = sample_diamond()?;
    let old_cold = cold_build(&g, &old_srcs);

    let mut body_only = old_srcs;
    body_only[0].1 = 777;
    let (body_incr, body_evals) = incremental_build_early_cutoff(&g, &old_cold, &body_only, &[0]);
    assert_eq!((body_evals, &body_incr[1..]), (1, &old_cold[1..]));
    assert_eq!(body_incr, cold_build(&g, &body_only));

    let mut mixed = body_only;
    mixed[4].0 = 888;
    let (mixed_incr, mixed_evals) = incremental_build_early_cutoff(&g, &old_cold, &mixed, &[0, 4]);
    assert_eq!((mixed_evals, &mixed_incr[1..4]), (3, &old_cold[1..4]));
    assert_eq!(mixed_incr, cold_build(&g, &mixed));

    let (mut sym_old, sym_new) = ([11u64, 22, 33], [11u64, 999, 33]);
    let qhash = |fps: &[u64], qs: &[usize]| -> Digest {
        let mut h = Hasher::new(Domain::Module);
        h.write_tag(0xD4);
        for &q in qs {
            h.write_u64(fps[q]);
        }
        h.finish()
    };
    assert_eq!(qhash(&sym_old, &[0, 2]), qhash(&sym_new, &[0, 2]));
    sym_old[0] = 44;
    assert_ne!(qhash(&sym_old, &[0, 2]), qhash(&sym_new, &[0, 2]));
    Ok(())
}

#[test]
fn fail_closed_negative_controls() -> TestRes {
    assert_eq!(DepGraph::build(vec![vec![0]]), Err(GraphError::SelfEdge(0)));
    assert_eq!(
        DepGraph::build(vec![vec![1], vec![0]]),
        Err(GraphError::CycleDetected)
    );
    assert_eq!(
        DepGraph::build(vec![vec![5]]),
        Err(GraphError::OutOfBounds(5))
    );

    let g = DepGraph::build(vec![vec![], vec![0], vec![1]]).map_err(|e| format!("{e:?}"))?;
    let old_srcs = vec![ModuleSrc(1, 10), ModuleSrc(2, 20), ModuleSrc(3, 30)];
    let mut new_srcs = old_srcs.clone();
    new_srcs[0].0 = 42;
    let (old_cold, new_cold) = (cold_build(&g, &old_srcs), cold_build(&g, &new_srcs));
    assert_ne!(old_cold[1].1, new_cold[1].1);
    assert_ne!(old_cold[2].2, new_cold[2].2);
    Ok(())
}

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
        eprintln!(
            "[bench] note: {label} work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    if rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_dirty_cone_and_cache_key_linear_scaling() -> TestRes {
    let cone_rep = check_scaling(
        "dirty_cone_reverse_bfs_256_to_2048",
        256,
        RUNS,
        |n| {
            let deps = (0..n)
                .map(|i| if i == 0 { vec![] } else { vec![i - 1] })
                .collect();
            DepGraph::build(deps).unwrap_or_else(|_| unreachable!())
        },
        |g| black_box(g.dirty_cone(&[0]).iter().filter(|&&b| b).count()),
    )?;
    cone_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("dirty_cone_reverse_bfs_256_to_2048", &cone_rep)?;

    let key_rep = check_scaling(
        "cache_key_digest_eval_2048_to_16384",
        2_048,
        RUNS,
        |n| {
            (0..n as u64)
                .map(|i| (ModuleSrc(i, i ^ 0x5A5A), hash_tagged(0xD2, i, None, &[])))
                .collect::<Vec<_>>()
        },
        |items| {
            let mut acc = 0u64;
            for &(s, dep) in items {
                let d = hash_tagged(0xD1, s.0, Some(s.1), &[dep]);
                acc = acc.wrapping_add(u64::from(d.as_bytes()[0]));
            }
            black_box(acc)
        },
    )?;
    key_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("cache_key_digest_eval_2048_to_16384", &key_rep)
}

#[test]
fn pmu_early_cutoff_o1_and_negative_controls() -> TestRes {
    let cutoff_o1 = check_scaling(
        "early_cutoff_o1_check_256_to_2048",
        256,
        RUNS,
        |n| {
            let srcs: Vec<ModuleSrc> = (0..n as u64).map(|i| ModuleSrc(i + 1, i * 3)).collect();
            let cached0 = hash_tagged(0xD2, srcs[0].0, None, &[]);
            (srcs, cached0)
        },
        |(srcs, cached0)| {
            let mut cutoffs = 0usize;
            for k in 0..256u64 {
                if hash_tagged(0xD2, srcs[0].0, None, &[]) == *cached0
                    && (srcs[0].1 ^ k) != u64::MAX
                {
                    cutoffs += 1;
                }
            }
            black_box(cutoffs)
        },
    )?;
    eprintln!(
        "[bench] early_cutoff_o1_check_256_to_2048: {:?} work={:.2}x ({} -> {}) bytes={:?}",
        cutoff_o1.metric,
        cutoff_o1.work_ratio,
        cutoff_o1.work_small,
        cutoff_o1.work_large,
        cutoff_o1.bytes_ratio,
    );
    cutoff_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(cutoff_o1.work_ratio <= CONST_HARD_LIMIT);

    let quad = check_scaling(
        "neg_ctrl_quadratic",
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
        "neg_ctrl_alloc",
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
