//! Zero-trust Lean 4 (`--trust=0`) verification, executable `zed-rt` DBSP
//! conformance checks, Core-0 PMU `1x -> 8x` scaling, and fail-closed negative
//! controls for `verify/lean/ZedVerify/DbspBilinearFixSound.lean` (Issue #8).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
type ZMap = BTreeMap<(i64, i64), i64>;
type Triple = (i64, i64, i64);
type WaveSpec<'a> = (&'a [Triple], &'a [Triple], &'a [Triple]);
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    let rel = Path::new("verify/lean/ZedVerify/DbspBilinearFixSound.lean");
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../")
        .join(rel);
    if p.is_file() { p } else { rel.to_path_buf() }
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    for p in [
        std::env::var_os("ELAN_HOME").map(|h| PathBuf::from(h).join("bin/lean")),
        Some(PathBuf::from("/working_dir/.elan/bin/lean")),
    ]
    .into_iter()
    .flatten()
    {
        if p.is_file() {
            return Some(p);
        }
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
fn lean_dbsp_bilinear_fix_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read DbspBilinearFixSound.lean");
    let stripped = strip_lean_comments(&raw);
    const FORBIDDEN: &str = "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|        Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|partial def|@[implemented_by|@[extern";
    for tok in FORBIDDEN.split('|') {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 36, "found {} theorems", theorems.len());
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.DbspBilinearFixSound.{thm}");
        assert!(
            stripped.contains(&needle),
            "missing `#print axioms` for `{thm}`"
        );
    }
    assert_eq!(
        stripped.matches("#guard_msgs in").count(),
        theorems.len(),
        "1:1 `#guard_msgs in` axiom guard required"
    );

    if let Some(lean) = find_lean_binary() {
        let mut cmd = Command::new(&lean);
        if std::env::var_os("ELAN_HOME").is_none() && Path::new("/working_dir/.elan").is_dir() {
            cmd.env("ELAN_HOME", "/working_dir/.elan");
        }
        let out = cmd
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

// --- Part 1: Canonical ZSet Abelian Group & Bilinear Join Mirror ---

fn zadd_entry(m: &mut ZMap, kv: (i64, i64), w: i64) {
    let slot = m.entry(kv).or_insert(0);
    *slot += w;
    if *slot == 0 {
        m.remove(&kv);
    }
}

fn zfrom(entries: &[Triple]) -> ZMap {
    let mut m = ZMap::new();
    for &(k, v, w) in entries {
        zadd_entry(&mut m, (k, v), w);
    }
    m
}

fn zadd(a: &ZMap, b: &ZMap) -> ZMap {
    let mut out = a.clone();
    for (&kv, &w) in b {
        zadd_entry(&mut out, kv, w);
    }
    out
}

fn zneg(a: &ZMap) -> ZMap {
    a.iter().map(|(&kv, &w)| (kv, -w)).collect()
}
fn zsub(a: &ZMap, b: &ZMap) -> ZMap {
    zadd(a, &zneg(b))
}
fn zdistinct(a: &ZMap) -> ZMap {
    a.iter()
        .filter(|(_, w)| **w > 0)
        .map(|(&kv, _)| (kv, 1))
        .collect()
}

fn reach_join(x: &ZMap, edges: &ZMap) -> ZMap {
    let mut out = ZMap::new();
    for (&(u, p), &wx) in x {
        for (&(_, dst), &we) in edges.range((u, i64::MIN)..=(u, i64::MAX)) {
            zadd_entry(&mut out, (dst, p), wx * we);
        }
    }
    out
}

fn batch_fix(seeds: &ZMap, edges: &ZMap, fuel: usize) -> Option<(ZMap, ZMap)> {
    let mut p = seeds.clone();
    for _ in 0..fuel {
        let next = zadd(seeds, &reach_join(&zdistinct(&p), edges));
        if next == p {
            let x = zdistinct(&p);
            return Some((p, x));
        }
        p = next;
    }
    None
}

/// 2D bilinear mutable-edge `nested_fix` runner mirroring `zed-rt`'s `MutableReach` +
/// `NestedFixRunner::prepare_wave` (`zed_rt_dbsp_fix_step_reach_edges`).
struct BilinearFixRunner {
    edges: ZMap,
    traces: Vec<ZMap>,
    fuel: usize,
}

impl BilinearFixRunner {
    fn new(fuel: usize) -> Self {
        Self {
            edges: ZMap::new(),
            traces: Vec::new(),
            fuel,
        }
    }

    fn trace_at(&self, c: usize) -> ZMap {
        self.traces
            .get(c.min(self.traces.len().saturating_sub(1)))
            .cloned()
            .unwrap_or_default()
    }

    fn distinct_snapshot(&self) -> ZMap {
        self.traces.last().map(zdistinct).unwrap_or_default()
    }

    fn step(&mut self, ds: &ZMap, de: &ZMap) -> Result<ZMap, &'static str> {
        if ds.is_empty() && de.is_empty() {
            return Ok(ZMap::new());
        }
        let prev_x_final = self.distinct_snapshot();
        let prev_depth = self.traces.len();
        let (mut staged, mut acc_a, mut cur_d, mut prev_dx) =
            (Vec::new(), ds.clone(), ds.clone(), ZMap::new());

        for c in 0..self.fuel {
            let p_old = self.trace_at(c);
            let p_new = zadd(&p_old, &cur_d);
            let (x_old, x_new) = (zdistinct(&p_old), zdistinct(&p_new));
            let cur_dx = zsub(&x_new, &x_old);
            staged.push(p_new);

            let next_a = zadd(&acc_a, &reach_join(&zsub(&cur_dx, &prev_dx), &self.edges));
            let next_d = zadd(&next_a, &reach_join(&x_new, de));
            if c + 1 >= prev_depth && next_d == cur_d {
                let delta_out = zsub(&x_new, &prev_x_final);
                self.edges = zadd(&self.edges, de);
                if staged.iter().all(BTreeMap::is_empty) {
                    staged.clear();
                }
                self.traces = staged;
                return Ok(delta_out);
            }
            (acc_a, cur_d, prev_dx) = (next_a, next_d, cur_dx);
        }
        Err("FixFuelExhausted")
    }
}

#[test]
fn zset_abelian_group_and_bilinear_delta_conformance() {
    let a = zfrom(&[(1, 0, 2), (2, 0, -1), (3, 0, 0)]);
    let b = zfrom(&[(2, 0, 1), (3, 0, 4), (4, 0, -2)]);
    let c = zfrom(&[(1, 0, -2), (4, 0, 5)]);
    assert!(a.values().all(|&w| w != 0));
    assert_eq!(zadd(&zadd(&a, &b), &c), zadd(&a, &zadd(&b, &c)));
    assert_eq!(zadd(&a, &b), zadd(&b, &a));
    assert_eq!(zadd(&a, &ZMap::new()), a);
    assert_eq!(zadd(&a, &zneg(&a)), ZMap::new());
    assert_eq!(zadd(&a, &zsub(&b, &a)), b);
    assert_eq!(zsub(&zadd(&a, &b), &b), a);

    let x = zfrom(&[(1, 10, 1), (2, 10, 2), (3, 20, 1)]);
    let dx = zfrom(&[(1, 10, -1), (2, 10, 1), (4, 30, 1)]);
    let e = zfrom(&[(1, 2, 1), (2, 3, 2), (3, 1, 1)]);
    let de = zfrom(&[(1, 2, -1), (2, 4, 1), (4, 3, 2)]);
    let lhs = zsub(
        &reach_join(&zadd(&x, &dx), &zadd(&e, &de)),
        &reach_join(&x, &e),
    );
    let rhs3 = zadd(
        &zadd(&reach_join(&dx, &e), &reach_join(&x, &de)),
        &reach_join(&dx, &de),
    );
    let rhs2 = zadd(&reach_join(&dx, &e), &reach_join(&zadd(&x, &dx), &de));
    assert_eq!(lhs, rhs3);
    assert_eq!(lhs, rhs2);
}

#[test]
fn issue8_acceptance_and_randomized_incremental_batch_parity() {
    let steps: &[WaveSpec<'_>] = &[
        (
            &[(1, 0, 1)],
            &[(1, 2, 1), (2, 3, 1), (3, 2, 1)],
            &[(1, 0, 1), (2, 0, 1), (3, 0, 1)],
        ),
        (&[], &[(1, 2, -1)], &[(2, 0, -1), (3, 0, -1)]),
        (&[], &[(1, 2, 1)], &[(2, 0, 1), (3, 0, 1)]),
        (
            &[(1, 0, -1), (4, 0, 1)],
            &[(1, 2, -1), (4, 3, 1)],
            &[(1, 0, -1), (4, 0, 1)],
        ),
    ];
    let mut runner = BilinearFixRunner::new(32);
    let (mut s_acc, mut e_acc, mut x_acc) = (ZMap::new(), ZMap::new(), ZMap::new());
    for &(ds_r, de_r, w_r) in steps {
        let (ds, de, want) = (zfrom(ds_r), zfrom(de_r), zfrom(w_r));
        let got = runner.step(&ds, &de).expect("acceptance wave converges");
        assert_eq!(got, want);
        (s_acc, e_acc, x_acc) = (zadd(&s_acc, &ds), zadd(&e_acc, &de), zadd(&x_acc, &got));
        let (_, batch_x) = batch_fix(&s_acc, &e_acc, 64).expect("batch converges");
        assert_eq!(x_acc, batch_x);
        assert_eq!(runner.distinct_snapshot(), batch_x);
    }

    let mut rng = 0x5EED_8888_u64;
    let mut next_u64 = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let mut runner = BilinearFixRunner::new(128);
    let (mut s_acc, mut e_acc, mut x_acc) = (ZMap::new(), ZMap::new(), ZMap::new());
    for _ in 0..80 {
        let (mut ds, mut de) = (ZMap::new(), ZMap::new());
        let toggle = |acc: &mut ZMap, kv: (i64, i64)| -> Triple {
            let w = if acc.remove(&kv).is_some() {
                -1
            } else {
                acc.insert(kv, 1);
                1
            };
            (kv.0, kv.1, w)
        };
        for _ in 0..3 {
            let t = toggle(
                &mut s_acc,
                ((next_u64() % 7) as i64, (next_u64() % 2) as i64),
            );
            ds = zadd(&ds, &zfrom(&[t]));
        }
        for _ in 0..4 {
            let t = toggle(
                &mut e_acc,
                ((next_u64() % 7) as i64, (next_u64() % 7) as i64),
            );
            de = zadd(&de, &zfrom(&[t]));
        }
        let got = runner
            .step(&ds, &de)
            .expect("positive-weight wave converges");
        x_acc = zadd(&x_acc, &got);
        let (_, batch_x) = batch_fix(&s_acc, &e_acc, 128).expect("batch converges");
        assert_eq!(x_acc, batch_x);
        assert_eq!(runner.distinct_snapshot(), batch_x);
    }
}

#[test]
fn dbsp_bilinear_negative_controls_fail_closed() {
    let (dx, de) = (zfrom(&[(0, 0, 1)]), zfrom(&[(0, 1, 1)]));
    assert_ne!(
        reach_join(&dx, &de),
        zadd(
            &reach_join(&dx, &ZMap::new()),
            &reach_join(&ZMap::new(), &de)
        )
    );
    let a = zfrom(&[(1, 0, 1)]);
    assert_ne!(
        zdistinct(&zadd(&a, &a)),
        zadd(&zdistinct(&a), &zdistinct(&a))
    );

    let mut runner = BilinearFixRunner::new(16);
    runner
        .step(&zfrom(&[(1, 0, 1)]), &zfrom(&[(1, 2, 1)]))
        .expect("init ok");
    let before = (runner.edges.clone(), runner.distinct_snapshot());
    assert_eq!(
        runner.step(&ZMap::new(), &zfrom(&[(1, 1, -1)])),
        Err("FixFuelExhausted")
    );
    assert_eq!((runner.edges.clone(), runner.distinct_snapshot()), before);
}

// --- Part 2: Core-0 PMU 1x -> 8x Scaling & Negative Controls ---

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
        eprintln!("[bench] note: {label} {:.2}x > preferred", rep.work_ratio);
    }
    if rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!(
            "{label}: bytes {:?} >= {HARD_LIMIT_RATIO:.2}x",
            rep.bytes_ratio
        )
        .into());
    }
    Ok(())
}

#[test]
fn pmu_bilinear_delta_and_canonicalize_1x_to_8x_scaling() -> BenchRes {
    let rep_zero = check_scaling(
        "dbsp_bilinear_weight_eval_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            (0..n as i64)
                .map(|i| (i & 7, (i & 3) - 1, (i & 5) + 1, 1 - (i & 2)))
                .collect::<Vec<_>>()
        },
        |rows| {
            let mut acc = 0i64;
            for &(a, da, b, db) in rows {
                let d3 = da * b + a * db + da * db;
                let d2 = da * b + (a + da) * db;
                acc = acc.wrapping_add(d3 - d2 + d3);
            }
            black_box(acc)
        },
    )?;
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("dbsp_bilinear_weight_eval_10k_to_80k", &rep_zero)?;

    let rep_alloc = check_scaling_fresh(
        "dbsp_bilinear_canonicalize_4k_to_32k",
        4_096,
        RUNS,
        |n| {
            (0..n as i64)
                .map(|i| (i, if i % 4 == 0 { 0 } else { (i % 5) - 2 }))
                .collect::<Vec<_>>()
        },
        |entries| {
            let mut out = Vec::with_capacity(entries.len());
            for (k, w) in entries {
                if w != 0 {
                    out.push((k, w));
                }
            }
            black_box(out)
        },
    )?;
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("dbsp_bilinear_canonicalize_4k_to_32k", &rep_alloc)?;

    let quad = check_scaling(
        "neg_quadratic_bilinear_64_to_512",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                let bi = black_box(i);
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(bi.wrapping_mul(black_box(j)));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let unexp_alloc = check_scaling(
        "neg_unexpected_alloc_1k_to_8k",
        1_024,
        RUNS,
        |n| n,
        |&n| black_box(vec![1i64; n]),
    )?;
    assert!(matches!(
        unexp_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
