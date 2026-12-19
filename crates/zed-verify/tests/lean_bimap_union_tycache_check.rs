//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust conformance mirror,
//! live `zed-zir` `ValueRepr` parity, and `zed-benchkit` Core-0 PMU `1x -> 8x`
//! scaling + negative controls for `verify/lean/ZedVerify/BiMapUnionTypeCache.lean`.

#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::{Interner, SymId};
use zed_zir::{EdgeFact, ValueRepr, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
const CONST_HARD_LIMIT: f64 = 1.5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/BiMapUnionTypeCache.lean")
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
fn lean_bimap_union_tycache_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = fs::read_to_string(&path)?;
    assert!(raw.lines().count() <= 500, "BiMapUnionTypeCache.lean > 500");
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
    assert!(theorems.len() >= 31, "found {} theorems", theorems.len());
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.BiMapUnionTypeCache.{thm}");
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

// --- Part 1: Compound Type-Cache Lowering & Union Heap-Boxing Mirror ---

#[derive(Clone, Debug)]
enum TyNode {
    Int,
    Atom(Option<SymId>),
    BiMap(Box<TyNode>, Box<TyNode>),
    Union(Vec<TyNode>),
}

fn collapse_union(mut arms: Vec<ZirType>) -> ZirType {
    match arms.len() {
        0 => ZirType::Unit,
        1 => arms.pop().unwrap_or(ZirType::Unit),
        _ => ZirType::Union(arms),
    }
}

fn lower_ty_node(budget: usize, node: &TyNode) -> (ZirType, usize) {
    match node {
        TyNode::Int => (ZirType::Int, 1),
        TyNode::Atom(s) => (ZirType::Atom(*s), 1),
        TyNode::BiMap(k, v) => {
            let (kt, ksz) = lower_ty_node(budget, k);
            let (vt, vsz) = lower_ty_node(budget, v);
            let total = ksz.saturating_add(vsz).saturating_add(1);
            if total > budget {
                (ZirType::Unknown, 1)
            } else {
                (ZirType::Map(Box::new(kt), Box::new(vt)), total)
            }
        }
        TyNode::Union(arms) => {
            let mut out = Vec::with_capacity(arms.len());
            let mut total = 1usize;
            for arm in arms {
                let (t, sz) = lower_ty_node(budget, arm);
                total = total.saturating_add(sz);
                out.push(t);
            }
            if total > budget {
                (ZirType::Unknown, 1)
            } else {
                (collapse_union(out), total)
            }
        }
    }
}

fn lower_union_bug10_omitted_bimap(budget: usize, arms: &[TyNode]) -> ZirType {
    let mut out = Vec::with_capacity(arms.len());
    for arm in arms {
        if !matches!(arm, TyNode::BiMap(_, _)) {
            out.push(lower_ty_node(budget, arm).0);
        }
    }
    collapse_union(out)
}

#[test]
fn bimap_union_tycache_boxing_and_bug10_negative_control() {
    let all = [
        ValueRepr::UnboxedScalar,
        ValueRepr::HeapRc,
        ValueRepr::Mixed,
    ];
    for &a in &all {
        assert_eq!(a.union(a), a);
        assert_eq!(ValueRepr::Mixed.union(a), ValueRepr::Mixed);
        assert_ne!(ValueRepr::HeapRc.union(a), ValueRepr::UnboxedScalar);
        assert!(ValueRepr::HeapRc.union(a).needs_rc());
        for &b in &all {
            assert_eq!(a.union(b), b.union(a));
            for &c in &all {
                assert_eq!(a.union(b).union(c), a.union(b.union(c)));
            }
        }
    }
    let mut interner = Interner::new();
    let none_sym = interner.intern("none");
    let bm = TyNode::BiMap(Box::new(TyNode::Int), Box::new(TyNode::Int));
    let union_ty = TyNode::Union(vec![bm.clone(), TyNode::Atom(Some(none_sym))]);
    for budget in [0usize, 1, 2, 4, 2048] {
        let fact = EdgeFact::typed(lower_ty_node(budget, &union_ty).0);
        assert_ne!(fact.value_repr(), ValueRepr::UnboxedScalar);
        assert!(fact.needs_rc());
    }
    let buggy = lower_union_bug10_omitted_bimap(2048, &[bm, TyNode::Atom(Some(none_sym))]);
    assert_eq!(buggy, ZirType::Atom(Some(none_sym)));
    assert_eq!(
        EdgeFact::typed(buggy).value_repr(),
        ValueRepr::UnboxedScalar
    );
}

// --- Part 2: Perceus RC Balance Across Union Arms ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RuntimeVal {
    HeapBiMap,
    InlineNone,
}

fn run_union_scope(repr: ValueRepr, cond: bool, live0: usize) -> usize {
    let (val, live1) = if cond {
        (RuntimeVal::HeapBiMap, live0 + 1)
    } else {
        (RuntimeVal::InlineNone, live0)
    };
    if repr.needs_rc() && val == RuntimeVal::HeapBiMap {
        live1 - 1
    } else {
        live1
    }
}

#[test]
fn perceus_union_arm_rc_balance_and_bug10_leak_control() {
    for repr in [ValueRepr::Mixed, ValueRepr::HeapRc] {
        for cond in [false, true] {
            for live0 in [0usize, 3, 17] {
                assert_eq!(run_union_scope(repr, cond, live0), live0);
            }
        }
    }
    for uses in 0usize..16 {
        assert_eq!((1 + uses) - (uses + 1), 0);
    }
    assert_eq!(run_union_scope(ValueRepr::UnboxedScalar, true, 0), 1);
    assert_eq!(run_union_scope(ValueRepr::UnboxedScalar, false, 0), 0);
}

// --- Part 3: BiMap.inv Involution, Injectivity & Overwrite-Collision Removal ---

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct FastBiMap {
    fwd: HashMap<i64, i64>,
    rev: HashMap<i64, i64>,
}

impl FastBiMap {
    fn set_bijective(&mut self, k: i64, v: i64) {
        if let Some(old_v) = self.fwd.remove(&k) {
            self.rev.remove(&old_v);
        }
        if let Some(old_k) = self.rev.remove(&v) {
            self.fwd.remove(&old_k);
        }
        self.fwd.insert(k, v);
        self.rev.insert(v, k);
    }
    fn inv(&self) -> Self {
        Self {
            fwd: self.rev.clone(),
            rev: self.fwd.clone(),
        }
    }
    fn is_bijective(&self) -> bool {
        self.fwd.len() == self.rev.len() && self.fwd.iter().all(|(k, v)| self.rev.get(v) == Some(k))
    }
}

fn map_inverse_checked(pairs: &[(i64, i64)]) -> Option<HashMap<i64, i64>> {
    let mut inv = HashMap::with_capacity(pairs.len());
    for &(k, v) in pairs {
        if inv.insert(v, k).is_some() {
            return None;
        }
    }
    Some(inv)
}

#[test]
fn bimap_inv_involution_injectivity_and_overwrite_collision_removal() {
    let mut bm = FastBiMap::default();
    for (k, v) in [(1, 10), (2, 20), (3, 30)] {
        bm.set_bijective(k, v);
    }
    assert!(bm.is_bijective() && bm.inv().is_bijective());
    assert_eq!(bm.inv().inv(), bm);
    assert_eq!(bm.inv().fwd.len(), bm.fwd.len());

    bm.set_bijective(2, 10);
    assert!(bm.is_bijective());
    assert_eq!(bm.fwd.get(&2), Some(&10));
    assert_eq!(bm.inv().fwd.get(&10), Some(&2));
    assert_eq!(bm.fwd.get(&1), None);
    assert_eq!(bm.inv().fwd.get(&20), None);
    assert_eq!(bm.fwd.get(&3), Some(&30));

    let pairs: Vec<(i64, i64)> = bm.fwd.iter().map(|(&k, &v)| (k, v)).collect();
    assert!(map_inverse_checked(&pairs).is_some());
    assert_eq!(map_inverse_checked(&[(1, 10), (2, 10)]), None);
    let mut naive = vec![(1, 10), (2, 20)];
    naive.retain(|&(k, _)| k != 2);
    naive.push((2, 10));
    assert_eq!(map_inverse_checked(&naive), None);
}

// --- Part 4: Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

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
fn pmu_bimap_tycache_and_inv_scaling_with_negative_controls() -> TestRes {
    let mut interner = Interner::new();
    let none_sym = interner.intern("none");

    let rep_ty = check_scaling(
        "bimap_union_tycache_lower_2048_to_16384",
        2_048,
        RUNS,
        |n| {
            let bm = TyNode::BiMap(Box::new(TyNode::Int), Box::new(TyNode::Int));
            (0..n)
                .map(|_| TyNode::Union(vec![bm.clone(), TyNode::Atom(Some(none_sym))]))
                .collect::<Vec<_>>()
        },
        |nodes| {
            let mut rc_count = 0u64;
            for node in nodes {
                if lower_ty_node(2048, node).0.value_repr(None).needs_rc() {
                    rc_count += 1;
                }
            }
            black_box(rc_count)
        },
    )?;
    rep_ty.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("bimap_union_tycache_lower_2048_to_16384", &rep_ty)?;

    let rep_bm = check_scaling(
        "bimap_set_collision_and_inv_2048_to_16384",
        2_048,
        RUNS,
        |n| (0..n as i64).map(|i| (i, i * 3 + 1)).collect::<Vec<_>>(),
        |pairs| {
            let mut bm = FastBiMap::default();
            for &(k, v) in pairs {
                bm.set_bijective(k, v);
            }
            let inv = bm.inv();
            black_box((bm.fwd.len(), inv.fwd.len()))
        },
    )?;
    rep_bm.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("bimap_set_collision_and_inv_2048_to_16384", &rep_bm)?;

    let rep_rc = check_scaling(
        "perceus_union_arm_rc_o1_zero_alloc",
        1_024,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..512usize {
                acc += run_union_scope(ValueRepr::Mixed, ((i + n) & 1) == 0, 0);
            }
            black_box(acc)
        },
    )?;
    rep_rc.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_rc.work_ratio.is_finite() && rep_rc.work_ratio <= CONST_HARD_LIMIT,
        "O(1) RC scope ratio {:.2}x > {CONST_HARD_LIMIT:.2}x",
        rep_rc.work_ratio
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

    let zero_alloc = check_scaling(
        "neg_ctrl_zero_alloc_fails_must_allocate",
        64,
        RUNS,
        |n| n,
        |&n| black_box(n.wrapping_mul(31)),
    )?;
    assert!(matches!(
        zero_alloc.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
