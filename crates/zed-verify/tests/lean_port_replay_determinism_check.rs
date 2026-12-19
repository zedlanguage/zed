//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust mirror conformance,
//! and Core-0 hardware-PMU `1x -> 8x` scaling + negative controls for
//! `verify/lean/ZedVerify/PortReplayDeterminism.lean`:
//! (1) `EventLoop` multi-stream `(at, seq)` chronological merge invariance,
//! (2) `port_mock_cap` capability-grant narrowing monotonicity, and
//! (3) `ZEDRLOG3` recorded port-log replay determinism and idempotence.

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

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const CONST_HARD_LIMIT: f64 = 1.5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/PortReplayDeterminism.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    for rel in [".local/lean436/bin/lean", ".elan/bin/lean"] {
        let cand = home.join(rel);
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
fn lean_port_replay_determinism_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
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
        theorems.len() >= 30,
        "expected >= 30 public theorems, found {}",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.PortReplayDeterminism.{thm}");
        assert!(stripped.contains(&needle), "missing guard for `{thm}`");
    }
    assert_eq!(
        stripped.matches("#guard_msgs in").count(),
        theorems.len(),
        "every public theorem must have a matching `#guard_msgs in` axiom check"
    );

    if let Some(lean) = find_lean_binary() {
        let out = Command::new(&lean)
            .args(["--trust=0", "-DwarningAsError=true"])
            .arg(&path)
            .output()?;
        assert!(
            out.status.success(),
            "lean --trust=0 failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
    Ok(())
}

// --- Part 1: EventLoop Multi-Stream (at, seq) Chronological Merge ---

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct EventKey(u64, u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LoopEvent(EventKey, u32, u64);

fn merge_two(xs: &[LoopEvent], ys: &[LoopEvent]) -> Vec<LoopEvent> {
    let mut out = Vec::with_capacity(xs.len() + ys.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < xs.len() && j < ys.len() {
        if xs[i].0 <= ys[j].0 {
            out.push(xs[i]);
            i += 1;
        } else {
            out.push(ys[j]);
            j += 1;
        }
    }
    out.extend_from_slice(&xs[i..]);
    out.extend_from_slice(&ys[j..]);
    out
}

fn merge_streams(streams: &[Vec<LoopEvent>]) -> Vec<LoopEvent> {
    streams.iter().fold(Vec::new(), |acc, s| merge_two(&acc, s))
}

fn is_strictly_sorted(xs: &[LoopEvent]) -> bool {
    xs.windows(2).all(|w| w[0].0 < w[1].0)
}

#[test]
fn event_loop_multistream_merge_schedule_invariance() {
    let s0 = vec![
        LoopEvent(EventKey(10, 1), 1, 101),
        LoopEvent(EventKey(20, 3), 2, 203),
    ];
    let s1 = vec![
        LoopEvent(EventKey(10, 2), 3, 102),
        LoopEvent(EventKey(30, 0), 4, 300),
    ];
    let s2 = vec![
        LoopEvent(EventKey(15, 0), 5, 150),
        LoopEvent(EventKey(20, 1), 6, 201),
    ];
    let ref_merged = merge_streams(&[s0.clone(), s1.clone(), s2.clone()]);
    assert!(is_strictly_sorted(&ref_merged));
    assert_eq!(ref_merged.len(), 6);

    for perm in [
        [&s0, &s2, &s1],
        [&s1, &s0, &s2],
        [&s1, &s2, &s0],
        [&s2, &s0, &s1],
        [&s2, &s1, &s0],
    ] {
        let owned: Vec<Vec<LoopEvent>> = perm.into_iter().cloned().collect();
        assert_eq!(merge_streams(&owned), ref_merged);
    }
    assert!(!is_strictly_sorted(&merge_streams(&[s0.clone(), s0])));
}

// --- Part 2: port_mock_cap Capability-Grant Narrowing Monotonicity ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PortRange(u16, u16);

impl PortRange {
    const fn contains(self, port: u16) -> bool {
        self.0 <= port && port <= self.1
    }
    const fn narrow(self, other: Self) -> Option<Self> {
        let lo = if self.0 > other.0 { self.0 } else { other.0 };
        let hi = if self.1 < other.1 { self.1 } else { other.1 };
        if lo <= hi { Some(Self(lo, hi)) } else { None }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Cidr4(u32, u8);

impl Cidr4 {
    const fn mask(prefix_len: u8) -> u32 {
        if prefix_len == 0 {
            0
        } else if prefix_len >= 32 {
            u32::MAX
        } else {
            u32::MAX << (32 - prefix_len)
        }
    }
    const fn matches(self, ip: u32) -> bool {
        self.1 <= 32 && (ip & Self::mask(self.1)) == (self.0 & Self::mask(self.1))
    }
    const fn narrow(self, other: Self) -> Option<Self> {
        if self.1 > 32 || other.1 > 32 {
            return None;
        }
        if self.1 <= other.1 {
            if self.matches(other.0) {
                Some(other)
            } else {
                None
            }
        } else if other.matches(self.0) {
            Some(self)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct NetGrant(Cidr4, PortRange);

impl NetGrant {
    const fn allows(self, ip: u32, port: u16) -> bool {
        self.0.matches(ip) && self.1.contains(port)
    }
    const fn narrow(self, other: Self) -> Option<Self> {
        match (self.0.narrow(other.0), self.1.narrow(other.1)) {
            (Some(c), Some(p)) => Some(Self(c, p)),
            _ => None,
        }
    }
}

fn fs_allows(grants: &[&[u32]], target: &[u32]) -> bool {
    grants.iter().any(|g| target.starts_with(g))
}

fn narrow_fs<'a>(a: &[&'a [u32]], b: &[&'a [u32]]) -> Vec<&'a [u32]> {
    let mut out: Vec<&'a [u32]> = a.iter().copied().filter(|p| fs_allows(b, p)).collect();
    out.extend(b.iter().copied().filter(|q| fs_allows(a, q)));
    out
}

#[test]
fn capability_narrowing_monotonicity_and_negative_controls() {
    let child_fs = narrow_fs(&[&[1, 2]], &[&[]]);
    assert!(fs_allows(&child_fs, &[1, 2, 3]));
    assert!(!fs_allows(&child_fs, &[9]));

    let parent_net = NetGrant(Cidr4(0x0A00_0000, 8), PortRange(8000, 8090));
    let child_req = NetGrant(Cidr4(0x0A01_0203, 24), PortRange(8080, 9000));
    let Some(narrowed) = parent_net.narrow(child_req) else {
        assert!(parent_net.narrow(child_req).is_some());
        return;
    };
    for ip in [0x0A01_0201u32, 0x0A01_02FF, 0x0A02_0001, 0x7F00_0001] {
        for port in [22u16, 8000, 8080, 8090, 9000] {
            if narrowed.allows(ip, port) {
                assert!(parent_net.allows(ip, port));
                assert!(child_req.allows(ip, port));
            }
        }
    }
    assert!(!narrowed.allows(0x0A01_0201, 22));
    assert!(!narrowed.allows(0x0A01_0201, 8091));
    assert_eq!(PortRange(80, 80).narrow(PortRange(443, 443)), None);
    assert_eq!(Cidr4(0x0A00_0000, 8).narrow(Cidr4(0x7F00_0001, 32)), None);
}

// --- Part 3: ZEDRLOG3 Recorded Port-Log Replay Determinism & Idempotence ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LogEntry(EventKey, u32, u64, u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ReplaySummary(Option<EventKey>, u64, usize, bool);

fn replay_verify_slice(log: &[LogEntry], queries: &[(u32, u64)]) -> ReplaySummary {
    let (mut last, mut acc) = (None::<EventKey>, 0x9E37_79B9_7F4A_7C15u64);
    if log.len() != queries.len() {
        return ReplaySummary(None, acc, 0, true);
    }
    for (entry, &(q_tag, q_digest)) in log.iter().zip(queries.iter()) {
        if last.is_some_and(|p| entry.0 <= p) || entry.1 != q_tag || entry.2 != q_digest {
            return ReplaySummary(last, acc, 0, true);
        }
        last = Some(entry.0);
        acc = acc
            .wrapping_mul(0x1000_0000_01B3)
            .wrapping_add(entry.3 ^ entry.2);
    }
    ReplaySummary(last, acc, log.len(), false)
}

fn re_record_log(log: &[LogEntry]) -> Option<Vec<LogEntry>> {
    let queries: Vec<(u32, u64)> = log.iter().map(|e| (e.1, e.2)).collect();
    (!replay_verify_slice(log, &queries).3).then(|| log.to_vec())
}

#[test]
fn zedrlog3_replay_determinism_idempotence_and_negative_controls() {
    let log = vec![
        LogEntry(EventKey(1, 0), 12, 0xABCD, 42),
        LogEntry(EventKey(1, 1), 13, 0x1234, 99),
        LogEntry(EventKey(2, 0), 15, 0x5678, 7),
    ];
    let queries: Vec<(u32, u64)> = log.iter().map(|e| (e.1, e.2)).collect();
    let run1 = replay_verify_slice(&log, &queries);
    let run2 = replay_verify_slice(&log, &queries);
    assert!(!run1.3);
    assert_eq!(run1, run2);

    let r1 = re_record_log(&log);
    assert_eq!(r1.as_deref(), Some(log.as_slice()));
    if let Some(ref r1_log) = r1 {
        assert_eq!(re_record_log(r1_log).as_deref(), Some(r1_log.as_slice()));
    }

    let mut regressed = log.clone();
    regressed[2].0 = EventKey(1, 1);
    assert_eq!(re_record_log(&regressed), None);

    let mut bad_queries = queries.clone();
    bad_queries[1].1 ^= 1;
    assert!(replay_verify_slice(&log, &bad_queries).3);
    assert!(replay_verify_slice(&log, &queries[..2]).3);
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
fn pmu_merge_and_replay_linear_scaling() -> TestRes {
    let merge_rep = check_scaling(
        "event_loop_4stream_merge_256_to_2048",
        256,
        RUNS,
        |n| {
            let per = (n / 4) as u64;
            (0..4u64)
                .map(|s| {
                    (0..per)
                        .map(|i| LoopEvent(EventKey(i * 4 + s, s), s as u32, i ^ s))
                        .collect()
                })
                .collect::<Vec<Vec<LoopEvent>>>()
        },
        |streams| {
            let merged = merge_streams(streams);
            black_box((merged.len(), merged.last().map_or(0, |e| (e.0).0)))
        },
    )?;
    merge_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("event_loop_4stream_merge_256_to_2048", &merge_rep)?;

    let replay_rep = check_scaling(
        "zedrlog3_replay_verify_2048_to_16384",
        2_048,
        RUNS,
        |n| {
            let log: Vec<LogEntry> = (0..n as u64)
                .map(|i| {
                    LogEntry(
                        EventKey(i / 8, i % 8),
                        (i % 7) as u32,
                        i.wrapping_mul(0x9E37_79B9),
                        i ^ 0x55AA,
                    )
                })
                .collect();
            let queries: Vec<(u32, u64)> = log.iter().map(|e| (e.1, e.2)).collect();
            (log, queries)
        },
        |(log, queries)| black_box(replay_verify_slice(log, queries).1),
    )?;
    replay_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("zedrlog3_replay_verify_2048_to_16384", &replay_rep)
}

#[test]
fn pmu_cap_narrow_o1_and_negative_controls() -> TestRes {
    let narrow_o1 = check_scaling(
        "cap_narrow_o1_const_1024_to_8192",
        1_024,
        RUNS,
        |n| n as u32,
        |&seed| {
            let mut acc = 0u64;
            let parent = NetGrant(Cidr4(0x0A00_0000, 8), PortRange(1024, 65535));
            for i in 0..256u32 {
                let child = NetGrant(
                    Cidr4(0x0A00_0000 | ((seed ^ i) & 0x00FF_FFFF), 24),
                    PortRange(8000, 8080 + (i & 31) as u16),
                );
                if let Some(n) = parent.narrow(child) {
                    acc = acc.wrapping_add(u64::from(n.1.1));
                }
            }
            black_box(acc)
        },
    )?;
    narrow_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        narrow_o1.work_ratio <= CONST_HARD_LIMIT,
        "O(1) cap narrow work_ratio {:.2}x > {CONST_HARD_LIMIT:.2}x",
        narrow_o1.work_ratio
    );

    let quad = check_scaling(
        "neg_ctrl_quadratic_exceeds_linear",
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
