//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust mirror conformance,
//! and `zed-benchkit` hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/ThetaRecordWithUnpack.lean` (Wave 4 Bug #8/#9
//! `RecordWith` chain exclusivity & multi-state `Theta` unpacking).

#![forbid(unsafe_code)]

use std::collections::HashSet;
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
const MAX_UNPACK_ARITY: usize = 32;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/ThetaRecordWithUnpack.lean")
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
fn lean_theta_recordwith_unpack_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read ThetaRecordWithUnpack.lean");
    let line_count = raw.lines().count();
    assert!(line_count <= 500, "Lean file > 500 LOC ({line_count})");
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
    assert!(theorems.len() >= 24, "expected >= 24 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.ThetaRecordWithUnpack.{thm}");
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

// --- Part 1: Executable Mirror of RecordWith Chain & Exclusivity ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WithUpdate(u32, i64);

#[derive(Clone, Debug, PartialEq, Eq)]
enum UseSite {
    ResultSlot(u32, usize, u32),
    NodeInput(u32, bool, Vec<u32>),
}

#[derive(Clone, Copy)]
struct ChainCtx<'a> {
    body_rid: u32,
    slot: usize,
    top_val: u32,
    nodes: &'a [u32],
    vals: &'a [u32],
}

fn lookup_field(k: u32, rec: &[(u32, i64)]) -> Option<i64> {
    rec.iter().find(|&&(k0, _)| k0 == k).map(|&(_, v)| v)
}

fn apply_with_chain(chain: &[WithUpdate], base: &[(u32, i64)]) -> Vec<(u32, i64)> {
    let mut rec = base.to_vec();
    for &WithUpdate(uk, uv) in chain.iter().rev() {
        for (k, v) in &mut rec {
            if *k == uk {
                *v = uv;
            }
        }
    }
    rec
}

fn resolve_next_field(chain: &[WithUpdate], base: &[(u32, i64)], k: u32) -> Option<i64> {
    chain
        .iter()
        .find(|u| u.0 == k)
        .map(|u| u.1)
        .or_else(|| lookup_field(k, base))
}

fn schema_valid(schema: &[u32], chain: &[WithUpdate]) -> bool {
    if schema.is_empty() || schema.len() > MAX_UNPACK_ARITY {
        return false;
    }
    let mut seen = HashSet::with_capacity(schema.len());
    schema.iter().all(|&k| seen.insert(k)) && chain.iter().all(|u| seen.contains(&u.0))
}

fn site_allowed(ctx: ChainCtx<'_>, site: &UseSite) -> bool {
    match site {
        UseSite::ResultSlot(rid, ri, val) => {
            !ctx.vals.contains(val)
                || (*rid == ctx.body_rid && *ri == ctx.slot + 1 && *val == ctx.top_val)
        }
        UseSite::NodeInput(nid, is_ret, ins) => {
            *is_ret || ctx.nodes.contains(nid) || !ins.iter().any(|v| ctx.vals.contains(v))
        }
    }
}

fn site_has_remaining_use(ctx: ChainCtx<'_>, site: &UseSite) -> bool {
    match site {
        UseSite::ResultSlot(rid, ri, val) => {
            ctx.vals.contains(val)
                && !(*rid == ctx.body_rid && *ri == ctx.slot + 1 && *val == ctx.top_val)
        }
        UseSite::NodeInput(nid, is_ret, ins) => {
            !*is_ret && !ctx.nodes.contains(nid) && ins.iter().any(|v| ctx.vals.contains(v))
        }
    }
}

fn chain_is_exclusive(ctx: ChainCtx<'_>, sites: &[UseSite]) -> bool {
    !ctx.vals.is_empty()
        && ctx.vals.contains(&ctx.top_val)
        && sites.iter().all(|s| site_allowed(ctx, s))
}

fn can_unpack_record_with(
    schema: &[u32],
    updates: &[WithUpdate],
    ctx: ChainCtx<'_>,
    sites: &[UseSite],
) -> bool {
    !updates.is_empty() && schema_valid(schema, updates) && chain_is_exclusive(ctx, sites)
}

#[test]
fn record_with_chain_exclusivity_and_schema_conformance() {
    let base = [(1u32, 10i64), (2, 20), (3, 30)];
    let chain = [WithUpdate(1, 42), WithUpdate(2, 99), WithUpdate(1, 7)];
    let packed = apply_with_chain(&chain, &base);
    for &(k, _) in &base {
        assert_eq!(
            lookup_field(k, &packed),
            resolve_next_field(&chain, &base, k)
        );
    }
    assert_eq!(lookup_field(1, &packed), Some(42));
    assert_eq!(lookup_field(3, &packed), Some(30));

    let rev: Vec<WithUpdate> = chain.iter().copied().rev().collect();
    assert_ne!(
        lookup_field(1, &apply_with_chain(&chain, &base)),
        lookup_field(1, &apply_with_chain(&rev, &base))
    );

    let ctx = ChainCtx {
        body_rid: 10,
        slot: 1,
        top_val: 101,
        nodes: &[51, 50],
        vals: &[101, 100],
    };
    let ok_sites = [
        UseSite::ResultSlot(10, 2, 101),
        UseSite::NodeInput(51, false, vec![100, 9]),
        UseSite::NodeInput(60, true, vec![101]),
        UseSite::NodeInput(70, false, vec![1, 2]),
    ];
    for s in &ok_sites {
        assert_eq!(site_allowed(ctx, s), !site_has_remaining_use(ctx, s));
    }
    assert!(can_unpack_record_with(&[1, 2, 3], &chain, ctx, &ok_sites));

    let escape_cases = [
        vec![
            UseSite::ResultSlot(10, 2, 101),
            UseSite::ResultSlot(10, 3, 101),
        ],
        vec![UseSite::ResultSlot(10, 2, 100)],
        vec![
            UseSite::ResultSlot(10, 2, 101),
            UseSite::ResultSlot(20, 2, 101),
        ],
        vec![
            UseSite::ResultSlot(10, 2, 101),
            UseSite::NodeInput(99, false, vec![101]),
        ],
        vec![
            UseSite::ResultSlot(10, 2, 101),
            UseSite::NodeInput(99, false, vec![100]),
        ],
    ];
    for bad in &escape_cases {
        assert!(!can_unpack_record_with(&[1, 2, 3], &chain, ctx, bad));
    }
    assert!(!schema_valid(&[], &chain));
    assert!(!schema_valid(&[1, 1, 2], &[WithUpdate(1, 5)]));
    assert!(!schema_valid(&[1, 2], &[WithUpdate(9, 5)]));
    assert!(!schema_valid(
        &(0..33).collect::<Vec<_>>(),
        &[WithUpdate(0, 1)]
    ));
    assert!(schema_valid(
        &(0..32).collect::<Vec<_>>(),
        &[WithUpdate(31, 1)]
    ));
    assert!(!can_unpack_record_with(&[1, 2], &[], ctx, &ok_sites));
}

// --- Part 2: Multi-State Theta Bisimulation & RC == 1 Reuse ---

#[derive(Clone, Debug, PartialEq, Eq)]
struct PackedLoopState {
    tag: i64,
    buf: Vec<i64>,
    sum: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RcAccount {
    rc: usize,
    cow_clones: usize,
    record_allocs: usize,
}

fn run_packed(
    n: usize,
    mut tag: i64,
    mut buf: Vec<i64>,
    mut sum: i64,
) -> (PackedLoopState, RcAccount) {
    let mut rc = RcAccount {
        rc: 2,
        cow_clones: 0,
        record_allocs: 0,
    };
    for i in 0..n as i64 {
        let mut b1 = buf.clone();
        b1.push(tag + i);
        rc.cow_clones += 1;
        rc.record_allocs += 1;
        tag += 2;
        sum += tag + (b1.len() as i64);
        buf = b1;
    }
    (PackedLoopState { tag, buf, sum }, rc)
}

fn run_unpacked(
    n: usize,
    mut tag: i64,
    mut buf: Vec<i64>,
    mut sum: i64,
) -> (PackedLoopState, RcAccount) {
    let mut rc = RcAccount {
        rc: 1,
        cow_clones: 0,
        record_allocs: 0,
    };
    for i in 0..n as i64 {
        if rc.rc != 1 {
            buf = buf.clone();
            rc.cow_clones += 1;
            rc.rc = 1;
        }
        buf.push(tag + i);
        tag += 2;
        sum += tag + (buf.len() as i64);
    }
    (PackedLoopState { tag, buf, sum }, rc)
}

#[test]
fn multistate_theta_bisim_and_rc1_reuse_conformance() {
    for n in [0usize, 1, 2, 6, 32, 128] {
        let (p_st, p_rc) = run_packed(n, 1, vec![2, 3, 4, 5], 0);
        let (u_st, u_rc) = run_unpacked(n, 1, vec![2, 3, 4, 5], 0);
        assert_eq!(u_st, p_st, "packed vs unpacked diverged at n={n}");
        assert_eq!(
            u_rc,
            RcAccount {
                rc: 1,
                cow_clones: 0,
                record_allocs: 0
            }
        );
        assert_eq!(p_rc.cow_clones, n);
        assert_eq!(p_rc.record_allocs, n);
    }
}

// --- Part 3: Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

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
fn pmu_theta_recordwith_unpack_scaling_and_negative_controls() -> BenchRes {
    let ctx = ChainCtx {
        body_rid: 10,
        slot: 1,
        top_val: 101,
        nodes: &[51, 50],
        vals: &[101, 100],
    };
    let rep_excl = check_scaling(
        "recordwith_exclusivity_scan_4096_to_32768",
        4_096,
        RUNS,
        |n| {
            let mut sites = Vec::with_capacity(n);
            sites.push(UseSite::ResultSlot(10, 2, 101));
            for i in 1..n {
                sites.push(UseSite::NodeInput(
                    (1000 + i) as u32,
                    false,
                    vec![(i & 63) as u32, ((i + 1) & 63) as u32],
                ));
            }
            sites
        },
        |sites| black_box(chain_is_exclusive(ctx, sites)),
    )?;
    rep_excl.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("recordwith_exclusivity_scan_4096_to_32768", &rep_excl)?;

    let rep_unpacked = check_scaling(
        "unpacked_theta_rc1_loop_4096_to_32768",
        4_096,
        RUNS,
        |n| n,
        |&n| {
            let (st, rc) = run_unpacked(n, 1, Vec::with_capacity(n), 0);
            black_box((st.tag, st.sum, st.buf.len(), rc.cow_clones))
        },
    )?;
    rep_unpacked.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("unpacked_theta_rc1_loop_4096_to_32768", &rep_unpacked)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_lcg_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_mul(6364136223846793005).wrapping_add(i ^ j);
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
