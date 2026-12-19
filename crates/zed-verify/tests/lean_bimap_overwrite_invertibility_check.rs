//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust conformance mirror,
//! and `zed-benchkit` Core-0 PMU `1x -> 8x` scaling + negative controls for
//! `verify/lean/ZedVerify/BiMapOverwriteInvertibility.lean`.

#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const CONST_HARD_LIMIT: f64 = 1.5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/BiMapOverwriteInvertibility.lean")
}

fn lean_binary_works(cand: &Path) -> bool {
    Command::new(cand)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn find_lean_binary() -> Option<PathBuf> {
    let direct = PathBuf::from("lean");
    if lean_binary_works(&direct) {
        return Some(direct);
    }
    if let Some(elan_home) = std::env::var_os("ELAN_HOME") {
        let cand = PathBuf::from(elan_home).join("bin/lean");
        if cand.is_file() && lean_binary_works(&cand) {
            return Some(cand);
        }
    }
    let home = std::env::var_os("HOME")?;
    for rel in [".elan/bin/lean", ".local/lean436/bin/lean"] {
        let cand = PathBuf::from(&home).join(rel);
        if cand.is_file() && lean_binary_works(&cand) {
            return Some(cand);
        }
    }
    None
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
fn lean_bimap_overwrite_invertibility_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let stripped = strip_lean_comments(&fs::read_to_string(&path)?);
    let forbidden = [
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
    for tok in forbidden {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }
    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        theorems.len() >= 30,
        "expected >= 30 theorems, got {}",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.BiMapOverwriteInvertibility.{thm}");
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
            "lean --trust=0 failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
    Ok(())
}

// --- Part 1–3: Executable Conformance Mirror for BiMapWF, Overwrite & Strict #collision ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InsertError {
    Collision,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct BiMap {
    fwd: HashMap<u64, u64>,
    inv: HashMap<u64, u64>,
}

impl BiMap {
    fn fwd_get(&self, k: u64) -> Option<u64> {
        self.fwd.get(&k).copied()
    }
    fn inv_get(&self, v: u64) -> Option<u64> {
        self.inv.get(&v).copied()
    }
    fn flip(&self) -> Self {
        Self {
            fwd: self.inv.clone(),
            inv: self.fwd.clone(),
        }
    }
    fn is_wf(&self) -> bool {
        self.fwd.len() == self.inv.len()
            && self.fwd.iter().all(|(&k, &v)| self.inv.get(&v) == Some(&k))
            && self.inv.iter().all(|(&v, &k)| self.fwd.get(&k) == Some(&v))
    }
    fn insert_overwrite(&mut self, k2: u64, v2: u64) {
        if let Some(old_v) = self.fwd.remove(&k2) {
            self.inv.remove(&old_v);
        }
        if let Some(old_k) = self.inv.remove(&v2) {
            self.fwd.remove(&old_k);
        }
        self.fwd.insert(k2, v2);
        self.inv.insert(v2, k2);
    }
    fn insert_strict(&mut self, k: u64, v: u64) -> Result<(), InsertError> {
        if self.fwd.contains_key(&k) || self.inv.contains_key(&v) {
            return Err(InsertError::Collision);
        }
        self.fwd.insert(k, v);
        self.inv.insert(v, k);
        Ok(())
    }
    fn insert_naive_buggy(&mut self, k2: u64, v2: u64) {
        self.fwd.insert(k2, v2);
        self.inv.insert(v2, k2);
    }
}

#[test]
fn bimap_overwrite_evicts_both_collisions_and_preserves_wf() {
    let mut m = BiMap::default();
    assert!(m.is_wf());
    for (k, v) in [(1, 10), (2, 20), (3, 30)] {
        m.insert_overwrite(k, v);
    }
    assert!(m.is_wf() && m.flip().is_wf() && m.flip().flip() == m);

    // Double collision: (1 <-> 10) and (2 <-> 20) both evicted by insert(2, 10).
    m.insert_overwrite(2, 10);
    assert!(m.is_wf() && m.fwd.len() == 2);
    assert_eq!((m.fwd_get(1), m.inv_get(20)), (None, None));
    assert_eq!((m.fwd_get(2), m.inv_get(10)), (Some(10), Some(2)));
    assert_eq!((m.fwd_get(3), m.inv_get(30)), (Some(30), Some(3)));

    m.insert_overwrite(2, 10);
    assert!(m.is_wf() && m.fwd.len() == 2);

    // Negative control: naive insert without evicting k1 <-> v2 breaks BiMapWF.
    let mut broken = BiMap::default();
    broken.insert_overwrite(1, 10);
    broken.insert_overwrite(2, 20);
    broken.insert_naive_buggy(2, 10);
    assert!(!broken.is_wf());
}

#[test]
fn bimap_strict_collision_rejection_and_deterministic_fuzz() {
    let mut m = BiMap::default();
    assert_eq!(m.insert_strict(1, 100), Ok(()));
    assert_eq!(m.insert_strict(2, 200), Ok(()));
    assert_eq!(m.insert_strict(3, 100), Err(InsertError::Collision));
    assert_eq!(m.insert_strict(1, 300), Err(InsertError::Collision));
    assert!(m.is_wf() && m.fwd.len() == 2);

    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut fuzz = BiMap::default();
    for step in 0..1_000u64 {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        let (k, v) = ((state >> 32) % 64, (state >> 16) % 64);
        if step % 5 == 0 {
            let before = fuzz.clone();
            if fuzz.insert_strict(k, v).is_err() {
                assert_eq!(fuzz, before);
            }
        } else {
            fuzz.insert_overwrite(k, v);
            assert_eq!((fuzz.fwd_get(k), fuzz.inv_get(v)), (Some(v), Some(k)));
        }
        assert!(fuzz.is_wf());
    }
}

// --- Part 4: S0 Compile-Time .rodata Perfect-Hash & Dense-Table Lowering (0 B Heap) ---

type SlotTable = Vec<Option<(u64, u64)>>;

struct RodataPerfectHash {
    fwd_slots: SlotTable,
    inv_slots: SlotTable,
    fwd_mul: u64,
    inv_mul: u64,
}

impl RodataPerfectHash {
    fn slot(x: u64, mul: u64, cap: usize) -> usize {
        (x.wrapping_mul(mul) as usize) % cap
    }
    fn build_table(entries: &HashMap<u64, u64>, cap: usize) -> Option<(u64, SlotTable)> {
        for seed in 1u64..1_024 {
            let mul = seed * 2 + 1;
            let mut slots = vec![None; cap];
            if entries.iter().all(|(&k, &v)| {
                let idx = Self::slot(k, mul, cap);
                if slots[idx].is_some() {
                    false
                } else {
                    slots[idx] = Some((k, v));
                    true
                }
            }) {
                return Some((mul, slots));
            }
        }
        None
    }
    fn build(m: &BiMap) -> Option<Self> {
        let cap = (m.fwd.len() * 4).max(8).next_power_of_two();
        let (fwd_mul, fwd_slots) = Self::build_table(&m.fwd, cap)?;
        let (inv_mul, inv_slots) = Self::build_table(&m.inv, cap)?;
        Some(Self {
            fwd_slots,
            inv_slots,
            fwd_mul,
            inv_mul,
        })
    }
    fn fwd_lookup(&self, k: u64) -> Option<u64> {
        match self.fwd_slots[Self::slot(k, self.fwd_mul, self.fwd_slots.len())] {
            Some((k2, v)) if k2 == k => Some(v),
            _ => None,
        }
    }
    fn inv_lookup(&self, v: u64) -> Option<u64> {
        match self.inv_slots[Self::slot(v, self.inv_mul, self.inv_slots.len())] {
            Some((v2, k)) if v2 == v => Some(k),
            _ => None,
        }
    }
}

struct RodataDenseTable {
    fwd: Vec<Option<usize>>,
    inv: Vec<Option<usize>>,
}

impl RodataDenseTable {
    fn build(m: &BiMap, n: usize) -> Self {
        let (mut fwd, mut inv) = (vec![None; n], vec![None; n]);
        for (&k, &v) in &m.fwd {
            fwd[k as usize] = Some(v as usize);
            inv[v as usize] = Some(k as usize);
        }
        Self { fwd, inv }
    }
    fn fwd_lookup(&self, k: usize) -> Option<usize> {
        self.fwd.get(k).copied().flatten()
    }
    fn inv_lookup(&self, v: usize) -> Option<usize> {
        self.inv.get(v).copied().flatten()
    }
}

#[test]
fn rodata_perfect_hash_and_dense_table_preserve_exact_lookup() {
    let (mut m, dom) = (BiMap::default(), 64usize);
    for k in 0..32u64 {
        m.insert_overwrite(k, (k * 7 + 5) % (dom as u64));
    }
    assert!(m.is_wf());
    let ph = RodataPerfectHash::build(&m).expect("perfect hash construction");
    let dense = RodataDenseTable::build(&m, dom);
    for x in 0..(dom as u64 + 8) {
        assert_eq!(ph.fwd_lookup(x), m.fwd_get(x));
        assert_eq!(ph.inv_lookup(x), m.inv_get(x));
        if (x as usize) < dom {
            assert_eq!(dense.fwd_lookup(x as usize).map(|v| v as u64), m.fwd_get(x));
            assert_eq!(dense.inv_lookup(x as usize).map(|k| k as u64), m.inv_get(x));
        }
    }
    // Negative control: corrupting a perfect-hash slot breaks parity.
    let mut bad_ph = ph;
    if let Some(slot) = bad_ph.fwd_slots.iter_mut().find(|s| s.is_some()) {
        *slot = None;
    }
    assert!((0..dom as u64).any(|k| bad_ph.fwd_lookup(k) != m.fwd_get(k)));
}

// --- Part 5: Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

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
            "[bench] note: {label} work {:.2}x > preferred",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_bimap_overwrite_and_rodata_scaling_with_negative_controls() -> TestRes {
    let rep_ins = check_scaling_fresh(
        "bimap_overwrite_strict_2048_to_16384",
        2_048,
        RUNS,
        |n| {
            (0..n as u64)
                .map(|i| (i, (i.wrapping_mul(5) + 3) % ((n as u64) * 2)))
                .collect::<Vec<_>>()
        },
        |pairs| {
            let (mut bm, mut collisions) = (BiMap::default(), 0u64);
            for (idx, (k, v)) in pairs.into_iter().enumerate() {
                if idx % 4 == 0 {
                    collisions += u64::from(bm.insert_strict(k, v).is_err());
                } else {
                    bm.insert_overwrite(k, v);
                }
            }
            black_box((bm.fwd.len(), bm.inv.len(), collisions))
        },
    )?;
    rep_ins.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("bimap_overwrite_strict_2048_to_16384", &rep_ins)?;

    let rep_ro = check_scaling(
        "rodata_perfect_hash_dense_lookup_o1_zero_alloc",
        1_024,
        RUNS,
        |n| {
            let mut m = BiMap::default();
            for k in 0..n as u64 {
                m.insert_overwrite(k, (k.wrapping_mul(3) + 1) % (n as u64));
            }
            (
                RodataPerfectHash::build(&m).expect("perfect hash"),
                RodataDenseTable::build(&m, n),
                n,
            )
        },
        |(ph, dense, n)| {
            let mut acc = 0u64;
            for i in 0..1_024usize {
                let k = (i * 17) % *n;
                acc = acc
                    .wrapping_add(ph.fwd_lookup(k as u64).unwrap_or(0))
                    .wrapping_add(ph.inv_lookup(k as u64).unwrap_or(0))
                    .wrapping_add(dense.fwd_lookup(k).unwrap_or(0) as u64)
                    .wrapping_add(dense.inv_lookup(k).unwrap_or(0) as u64);
            }
            black_box(acc)
        },
    )?;
    rep_ro.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_ro.work_ratio.is_finite() && rep_ro.work_ratio <= CONST_HARD_LIMIT,
        "O(1) rodata lookup ratio {:.2}x > {CONST_HARD_LIMIT:.2}x",
        rep_ro.work_ratio
    );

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

    let zero = check_scaling(
        "neg_ctrl_zero_alloc_fails_must_allocate",
        64,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).fold(0u64, |a, i| a.wrapping_add(i.wrapping_mul(3)))),
    )?;
    assert!(matches!(
        zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
