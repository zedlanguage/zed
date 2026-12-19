//! Zero-trust Lean 4 (`--trust=0`) verification, executable Rust mirror conformance,
//! and `zed-benchkit` hardware-PMU `1x -> 8x` scaling tests for
//! `verify/lean/ZedVerify/PersistWalAcid.lean`.

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fs;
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PersistErr {
    SchemaMismatch,
    UniqueCollision,
    CorruptFrame,
    TruncatedTail,
    IoFailure,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SchemaFp(u64, u64, u64, u64, u64);

impl SchemaFp {
    const fn v(ver: u64, hash: u64) -> Self {
        Self(ver, hash, 1, 2, 0)
    }
    const fn eq_fp(self, o: Self) -> bool {
        self.0 == o.0 && self.1 == o.1
    }
    const fn handshake(self, live: Self) -> Result<(), PersistErr> {
        if self.2 != live.2 || live.3 < self.3 || self.4 != live.4 || !self.eq_fp(live) {
            Err(PersistErr::SchemaMismatch)
        } else {
            Ok(())
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Row(u64, Option<u64>);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WalOp {
    Put(u64, Row),
    Del(u64),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Table {
    rows: HashMap<u64, Row>,
    uniq: HashMap<u64, u64>,
}

impl Table {
    fn unique_inv(&self) -> bool {
        let mut seen = HashMap::with_capacity(self.rows.len());
        for (&k, &Row(_, uq)) in &self.rows {
            if let Some(u) = uq
                && (seen.insert(u, k).is_some() || self.uniq.get(&u) != Some(&k))
            {
                return false;
            }
        }
        seen.len() == self.uniq.len()
    }

    fn validate_batch(&self, ops: &[WalOp]) -> Result<HashSet<u64>, PersistErr> {
        let (mut wk, mut seen_u) = (
            HashSet::with_capacity(ops.len()),
            HashSet::with_capacity(ops.len()),
        );
        for &op in ops {
            if !wk.insert(match op {
                WalOp::Put(k, _) | WalOp::Del(k) => k,
            }) {
                return Err(PersistErr::UniqueCollision);
            }
        }
        for &op in ops {
            if let WalOp::Put(_, Row(_, Some(u))) = op
                && (self.uniq.get(&u).is_some_and(|o| !wk.contains(o)) || !seen_u.insert(u))
            {
                return Err(PersistErr::UniqueCollision);
            }
        }
        Ok(wk)
    }

    fn apply_validated(&mut self, wk: &HashSet<u64>, ops: &[WalOp]) {
        for &k in wk {
            if let Some(Row(_, Some(u))) = self.rows.remove(&k) {
                self.uniq.remove(&u);
            }
        }
        for &op in ops {
            if let WalOp::Put(k, r) = op {
                if let Some(u) = r.1 {
                    self.uniq.insert(u, k);
                }
                self.rows.insert(k, r);
            }
        }
    }
}

const fn hdr_hash(s: SchemaFp, g: u64) -> u64 {
    s.0.wrapping_mul(37)
        .wrapping_add(s.1.wrapping_mul(19))
        .wrapping_add(g.wrapping_mul(11))
        .wrapping_add(5)
}

fn chain_hash(prev: u64, fg: u64, s: SchemaFp, ops: &[WalOp]) -> u64 {
    let oh = ops.iter().rev().fold(0u64, |acc, &op| {
        let h = match op {
            WalOp::Put(k, Row(p, u)) => (k + 1)
                .wrapping_mul(131)
                .wrapping_add((p + 1).wrapping_mul(17))
                .wrapping_add(u.map_or(0, |x| x + 1).wrapping_mul(31))
                .wrapping_add(1),
            WalOp::Del(k) => (k + 1).wrapping_mul(131).wrapping_add(2),
        };
        h.wrapping_add(257u64.wrapping_mul(acc))
    });
    prev.wrapping_mul(31)
        .wrapping_add(fg.wrapping_mul(17))
        .wrapping_add(s.0.wrapping_mul(7))
        .wrapping_add(s.1.wrapping_mul(13))
        .wrapping_add(oh)
        .wrapping_add(1)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum WalRec {
    Commit(u64, SchemaFp, u64, u64, Vec<WalOp>),
    Uncommitted(Vec<WalOp>),
    TornTail,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Strict,
    Truncate,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Journal(SchemaFp, u64, Table, SchemaFp, u64, u64, Vec<WalRec>);
#[derive(Clone, Debug, PartialEq, Eq)]
struct Recovered(u64, u64, Table, Journal);

fn scan_wal(
    exp: SchemaFp,
    mode: Mode,
    bg: u64,
    hh: u64,
    recs: &[WalRec],
) -> Result<(usize, u64, u64), PersistErr> {
    let (mut eg, mut ph, mut n) = (bg, hh, 0usize);
    for rec in recs {
        match rec {
            WalRec::TornTail | WalRec::Uncommitted(_) => match mode {
                Mode::Truncate => break,
                Mode::Strict => return Err(PersistErr::TruncatedTail),
            },
            WalRec::Commit(fg, sch, p, fh, ops) => {
                if !exp.eq_fp(*sch) {
                    return Err(PersistErr::SchemaMismatch);
                }
                if *fg != eg + 1 || *p != ph || *fh != chain_hash(ph, *fg, *sch, ops) {
                    return Err(PersistErr::CorruptFrame);
                }
                (eg, ph, n) = (*fg, *fh, n + 1);
            }
        }
    }
    Ok((n, eg, ph))
}

fn recover(exp: SchemaFp, mode: Mode, j: &Journal) -> Result<Recovered, PersistErr> {
    if !exp.eq_fp(j.0) || !exp.eq_fp(j.3) {
        return Err(PersistErr::SchemaMismatch);
    }
    if j.4 != j.1 || j.5 != hdr_hash(j.3, j.4) {
        return Err(PersistErr::CorruptFrame);
    }
    let (n, ge, he) = scan_wal(exp, mode, j.4, j.5, &j.6)?;
    let mut table = j.2.clone();
    for rec in &j.6[..n] {
        if let WalRec::Commit(_, _, _, _, ops) = rec {
            let wk = table.validate_batch(ops)?;
            table.apply_validated(&wk, ops);
        }
    }
    let mut cleaned = j.clone();
    cleaned.6.truncate(n);
    Ok(Recovered(ge, he, table, cleaned))
}

struct LiveStore(SchemaFp, u64, u64, Table, Journal);

impl LiveStore {
    fn new(s: SchemaFp) -> Self {
        let h0 = hdr_hash(s, 0);
        let j = Journal(s, 0, Table::default(), s, 0, h0, Vec::new());
        Self(s, 0, h0, Table::default(), j)
    }

    fn commit(&mut self, s: SchemaFp, ops: Vec<WalOp>, io_ok: bool) -> Result<u64, PersistErr> {
        if !self.0.eq_fp(s) {
            return Err(PersistErr::SchemaMismatch);
        }
        let wk = self.3.validate_batch(&ops)?;
        if !io_ok {
            return Err(PersistErr::IoFailure);
        }
        let ng = self.1 + 1;
        let fh = chain_hash(self.2, ng, self.0, &ops);
        self.3.apply_validated(&wk, &ops);
        self.4.6.push(WalRec::Commit(ng, self.0, self.2, fh, ops));
        (self.1, self.2) = (ng, fh);
        Ok(ng)
    }

    fn checkpoint(&mut self) {
        let h = hdr_hash(self.0, self.1);
        self.2 = h;
        self.4 = Journal(
            self.0,
            self.1,
            self.3.clone(),
            self.0,
            self.1,
            h,
            Vec::new(),
        );
    }
}

fn resolve_lean_bin() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let c = PathBuf::from(std::env::var("HOME").ok()?).join(".elan/bin/lean");
    c.is_file().then_some(c)
}

fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut d) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        match (d, b[i], b.get(i + 1).copied().unwrap_or(0)) {
            (_, b'/', b'-') => (d, i) = (d + 1, i + 2),
            (n, b'-', b'/') if n > 0 => (d, i) = (n - 1, i + 2),
            (n, c, _) if n > 0 => {
                if c == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            (0, b'-', b'-') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            (_, c, _) => {
                out.push(c as char);
                i += 1;
            }
        }
    }
    out
}

fn assert_linear(label: &str, r: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        r.metric, r.work_ratio, r.bytes_ratio
    );
    r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !r.work_ratio.is_finite() || r.work_ratio <= 0.0 || r.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            r.work_ratio
        )
        .into());
    }
    if r.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work {:.2}x > {PREFERRED_RATIO:.2}x",
            r.work_ratio
        );
    }
    if r.bytes_ratio
        .is_some_and(|b| !b.is_finite() || b >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn lean_persist_wal_acid_passes_zero_trust_and_hygiene_check() -> TestRes {
    let lean_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/PersistWalAcid.lean");
    let raw = fs::read_to_string(&lean_path)?;
    let stripped = strip_lean_comments(&raw);
    const BAD: [&str; 10] = [
        "sorry",
        "admit",
        "axiom ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "implemented_by",
        "partial def",
        "@[extern]",
    ];
    for bad in BAD {
        assert!(!stripped.contains(bad), "forbidden Lean bypass `{bad}`");
    }
    let thms: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        thms.len() >= 24,
        "expected >= 24 public theorems, got {}",
        thms.len()
    );
    for thm in &thms {
        assert!(
            raw.contains(&format!("#print axioms ZedVerify.PersistWalAcid.{thm}")),
            "missing guard `{thm}`"
        );
    }
    let lean_bin = resolve_lean_bin().ok_or("lean binary not found")?;
    let out = Command::new(&lean_bin)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&lean_path)
        .output()?;
    assert!(
        out.status.success(),
        "lean failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

#[test]
fn rust_mirror_persist_wal_acid_conformance() -> TestRes {
    let (v1, v2) = (SchemaFp::v(1, 0xA1B2_C3D4), SchemaFp::v(2, 0xE5F6_0708));
    assert!(v1.handshake(v1).is_ok() && v1.handshake(v2) == Err(PersistErr::SchemaMismatch));
    let mut st = LiveStore::new(v1);
    let mk = |k, p, u| vec![WalOp::Put(k, Row(p, u))];
    for (g, k, p, u) in [
        (1, 1, 10, Some(100)),
        (2, 2, 20, Some(200)),
        (3, 3, 30, None),
        (4, 4, 40, None),
    ] {
        assert_eq!(st.commit(v1, mk(k, p, u), true), Ok(g));
    }
    assert!(st.3.unique_inv());
    let snap = st.3.clone();
    assert!(st.commit(v1, mk(5, 50, Some(100)), true) == Err(PersistErr::UniqueCollision));
    assert!(st.commit(v2, mk(5, 50, Some(500)), true) == Err(PersistErr::SchemaMismatch));
    assert!(st.commit(v1, mk(5, 50, Some(500)), false) == Err(PersistErr::IoFailure));
    assert_eq!(st.3, snap);
    let swap = vec![
        WalOp::Put(1, Row(11, Some(200))),
        WalOp::Put(2, Row(22, Some(100))),
    ];
    assert_eq!(st.commit(v1, swap, true), Ok(5));
    assert!(st.3.unique_inv());
    let mut crashed = st.4.clone();
    crashed
        .6
        .extend([WalRec::Uncommitted(vec![WalOp::Del(1)]), WalRec::TornTail]);
    assert!(recover(v1, Mode::Strict, &crashed) == Err(PersistErr::TruncatedTail));
    let r1 = recover(v1, Mode::Truncate, &crashed).map_err(|e| format!("{e:?}"))?;
    assert!(r1.0 == st.1 && r1.2 == st.3 && r1.2.unique_inv());
    let r2 = recover(v1, Mode::Truncate, &r1.3).map_err(|e| format!("{e:?}"))?;
    let rs = recover(v1, Mode::Strict, &r1.3).map_err(|e| format!("{e:?}"))?;
    assert!(r2 == r1 && rs == r1);
    assert!(recover(v2, Mode::Truncate, &r1.3) == Err(PersistErr::SchemaMismatch));
    st.checkpoint();
    let mut cp = st.4.clone();
    cp.6.push(WalRec::TornTail);
    let rcp = recover(v1, Mode::Truncate, &cp).map_err(|e| format!("{e:?}"))?;
    assert!(rcp.0 == st.1 && rcp.2 == st.3);
    Ok(())
}

#[test]
fn pmu_persist_wal_acid_1x_to_8x_scaling() -> TestRes {
    let v1 = SchemaFp::v(1, 0xA1B2_C3D4);
    let wal_rep = check_scaling(
        "persist_wal_commit_and_recover_256_to_2048",
        256,
        RUNS,
        |n| n,
        |&n| {
            let mut s = LiveStore::new(v1);
            for i in 0..(n as u64) {
                let _ = s.commit(v1, vec![WalOp::Put(i, Row(i * 3, Some(i + 10_000)))], true);
            }
            let r1 = recover(v1, Mode::Truncate, &s.4);
            black_box(r1.map_or(0, |r| r.2.rows.len()))
        },
    )?;
    wal_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("persist_wal_commit_and_recover_256_to_2048", &wal_rep)?;

    let scan_rep = check_scaling(
        "persist_wal_torn_tail_scan_zero_alloc_512_to_4096",
        512,
        RUNS,
        |n| {
            let mut s = LiveStore::new(v1);
            for i in 0..(n as u64) {
                let _ = s.commit(v1, vec![WalOp::Put(i, Row(i, Some(i)))], true);
            }
            s.4.6.push(WalRec::TornTail);
            s.4
        },
        |j| {
            let res = scan_wal(v1, Mode::Truncate, j.4, j.5, &j.6);
            black_box(res.map_or(0, |(len, g, h)| len as u64 ^ g ^ h))
        },
    )?;
    scan_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear(
        "persist_wal_torn_tail_scan_zero_alloc_512_to_4096",
        &scan_rep,
    )?;

    let hs_rep = check_scaling(
        "persist_schema_handshake_const_256_to_2048",
        256,
        RUNS,
        |n| SchemaFp(v1.0, v1.1, v1.2, 2 + (n as u64 & 1), v1.4),
        |&live| black_box(v1.handshake(live).is_ok()),
    )?;
    hs_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: CONST_HARD_LIMIT,
    })?;
    hs_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_persist_wal_acid_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_lcg",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0x1234_5678_9ABC_DEF0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add((i ^ j) as u64 | 1);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u8; n]),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
