//! Zero-trust Lean 4 (`--trust=0`) gate, conformance vectors, negative controls,
//! and hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/ConstMapTupleKeySound.lean`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_hash::FastHashMap;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/ConstMapTupleKeySound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = std::env::var_os("HOME")?;
    [".elan/bin/lean", ".local/lean436/bin/lean"]
        .into_iter()
        .map(|rel| PathBuf::from(&home).join(rel))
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
fn lean_const_map_tuple_key_zero_trust_gate() {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path).expect("read ConstMapTupleKeySound.lean");
    assert!(
        raw.lines().count() <= 500,
        "ConstMapTupleKeySound.lean > 500 LOC"
    );

    let stripped = strip_lean_comments(&raw);
    let bad = concat!(
        "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|",
        "Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|",
        "partial def|@[implemented_by|@[extern",
    );
    for tok in bad.split('|') {
        assert!(!stripped.contains(tok), "forbidden token `{tok}`");
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        theorems.len() >= 26,
        "expected >= 26 theorems, got {}",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.ConstMapTupleKey.{thm}");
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
            "lean --trust=0 failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
}

// --- Executable Mirror of ConstMapTupleKeySound.lean ---

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ScalarKey {
    Int(i64),
    Bool(bool),
    Atom(u32),
    Str(&'static str),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ConstKey {
    Scalar(ScalarKey),
    Tuple(Vec<ScalarKey>),
}

type ConstMap = Vec<(ConstKey, i64)>;

fn k_int(n: i64) -> ConstKey {
    ConstKey::Scalar(ScalarKey::Int(n))
}
fn k_tup(xs: &[i64]) -> ConstKey {
    ConstKey::Tuple(xs.iter().copied().map(ScalarKey::Int).collect())
}

fn map_lookup(m: &[(ConstKey, i64)], q: &ConstKey) -> Option<i64> {
    m.iter().find(|(k, _)| k == q).map(|(_, v)| *v)
}

fn map_set_update(mut m: ConstMap, k: ConstKey, v: i64) -> ConstMap {
    if let Some(slot) = m.iter_mut().find(|(ek, _)| *ek == k) {
        slot.1 = v;
    } else {
        m.push((k, v));
    }
    m
}

fn dedup_map_make_indexed(raw: &[(ConstKey, i64)]) -> ConstMap {
    let mut entries: ConstMap = Vec::with_capacity(raw.len());
    let mut seen: FastHashMap<ConstKey, usize> =
        FastHashMap::with_capacity_and_hasher(raw.len(), Default::default());
    for (k, v) in raw {
        if let Some(&idx) = seen.get(k) {
            entries[idx].1 = *v;
        } else {
            seen.insert(k.clone(), entries.len());
            entries.push((k.clone(), *v));
        }
    }
    entries
}

fn decide_dynamic_lower(m: &[(ConstKey, i64)], crypto: bool) -> bool {
    !crypto && !m.iter().any(|(k, _)| matches!(k, ConstKey::Tuple(_)))
}

fn naive_pred_tag(k: &ConstKey) -> Option<&ScalarKey> {
    match k {
        ConstKey::Scalar(s) => Some(s),
        ConstKey::Tuple(_) => None,
    }
}

fn contiguous_int_range(entries: &[(ConstKey, i64)]) -> Option<(i64, i64)> {
    if entries.len() < 2 {
        return None;
    }
    let (mut lo, mut hi) = (i64::MAX, i64::MIN);
    for (k, _) in entries {
        let ConstKey::Scalar(ScalarKey::Int(v)) = k else {
            return None;
        };
        lo = lo.min(*v);
        hi = hi.max(*v);
    }
    (i128::from(hi) - i128::from(lo) + 1 == entries.len() as i128).then_some((lo, hi))
}

fn affine_int_offset(entries: &[(ConstKey, i64)]) -> Option<i64> {
    if entries.len() < 2 {
        return None;
    }
    let mut delta: Option<i64> = None;
    for (k, v) in entries {
        let ConstKey::Scalar(ScalarKey::Int(kn)) = k else {
            return None;
        };
        let d = v.checked_sub(*kn)?;
        match delta {
            None => delta = Some(d),
            Some(prev) if prev == d => {}
            Some(_) => return None,
        }
    }
    delta
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ZirNodeKind {
    ConstUnit,
    PrimMapInverse,
    PrimMapSet,
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RemapOp {
    MapInverse,
    MapSet,
    OtherOp,
}

impl RemapOp {
    const fn expected_prim(self) -> ZirNodeKind {
        match self {
            Self::MapInverse => ZirNodeKind::PrimMapInverse,
            Self::MapSet => ZirNodeKind::PrimMapSet,
            Self::OtherOp => ZirNodeKind::Other,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RemapInfo(usize, RemapOp);

fn remaps_wf(nodes: &[ZirNodeKind], remaps: &[RemapInfo]) -> bool {
    remaps
        .iter()
        .all(|r| nodes.get(r.0).copied() == Some(r.1.expected_prim()))
}

fn prune_remaps(nodes: &[ZirNodeKind], remaps: &mut Vec<RemapInfo>) {
    remaps.retain(|r| nodes.get(r.0).copied() == Some(r.1.expected_prim()));
}

// --- Part 1 & Part 2 Conformance + Negative Controls ---

#[test]
fn map_set_overwrite_and_tuple_bailout_conformance() {
    let tk1 = k_tup(&[1, 2]);
    let tk2 = k_tup(&[1, 3]);
    let sk = ConstKey::Scalar(ScalarKey::Atom(42));
    let raw = vec![
        (tk1.clone(), 10),
        (sk.clone(), 20),
        (tk1.clone(), 99),
        (tk2.clone(), 30),
        (sk.clone(), 77),
    ];
    let dedup = dedup_map_make_indexed(&raw);
    assert_eq!(dedup.len(), 3);
    for q in [&tk1, &tk2, &sk, &ConstKey::Scalar(ScalarKey::Bool(true))] {
        let lww = raw.iter().rev().find(|(k, _)| k == q).map(|(_, v)| *v);
        assert_eq!(map_lookup(&dedup, q), lww);
    }

    let m1 = map_set_update(
        map_set_update(dedup.clone(), tk1.clone(), 5),
        tk1.clone(),
        8,
    );
    let m2 = map_set_update(dedup.clone(), tk1.clone(), 8);
    assert_eq!(m1, m2);
    assert_eq!(m2.len(), dedup.len());
    let fresh = ConstKey::Scalar(ScalarKey::Str("k"));
    assert_eq!(
        map_set_update(dedup.clone(), fresh.clone(), 1).len(),
        dedup.len() + 1
    );
    let ab = map_set_update(
        map_set_update(dedup.clone(), tk1.clone(), 11),
        sk.clone(),
        22,
    );
    let ba = map_set_update(
        map_set_update(dedup.clone(), sk.clone(), 22),
        tk1.clone(),
        11,
    );
    for q in [&tk1, &tk2, &sk, &fresh] {
        assert_eq!(map_lookup(&ab, q), map_lookup(&ba, q));
    }

    assert!(!decide_dynamic_lower(&dedup, false));
    assert!(!decide_dynamic_lower(&dedup, true));
    assert!(map_lookup(&m2, &tk1).is_some());
    let scalar_only = vec![(sk, 1), (fresh, 2)];
    assert!(decide_dynamic_lower(&scalar_only, false));
    assert!(
        scalar_only
            .iter()
            .all(|(k, _)| !matches!(k, ConstKey::Tuple(_)))
    );

    // Negative controls: first-write-wins diverges; unprotected Unit fallback collides tuples.
    assert_ne!(map_lookup(&raw, &tk1), map_lookup(&dedup, &tk1));
    assert_ne!(tk1, tk2);
    assert_eq!(naive_pred_tag(&tk1), naive_pred_tag(&tk2));
}

// --- Part 3 & Part 4 Conformance + Negative Controls ---

#[test]
fn range_affine_and_remap_pruning_conformance() {
    let delta = 17i64;
    let contig: ConstMap = (-3..=4).map(|k| (k_int(k), k + delta)).collect();
    assert_eq!(contiguous_int_range(&contig), Some((-3, 4)));
    assert_eq!(affine_int_offset(&contig), Some(delta));
    for q in -8..=9 {
        let k = k_int(q);
        let in_rng = (-3..=4).contains(&q);
        assert_eq!(map_lookup(&contig, &k).is_some(), in_rng);
        assert_eq!(map_lookup(&contig, &k), in_rng.then_some(q + delta));
    }
    assert!(map_lookup(&contig, &k_tup(&[0])).is_none());

    let gapped = vec![(k_int(0), 10), (k_int(2), 12)];
    assert_eq!(contiguous_int_range(&gapped), None);
    assert_ne!(
        map_lookup(&gapped, &k_int(1)).is_some(),
        (0..=2).contains(&1)
    );
    let non_affine = vec![(k_int(0), 5), (k_int(1), 7)];
    assert_eq!(affine_int_offset(&non_affine), None);

    // Part 4 (Wave 4 Bug #1): Dead MapInverse NodeRemapInfo pruning consistency:
    let mut nodes = vec![
        ZirNodeKind::PrimMapInverse,
        ZirNodeKind::PrimMapSet,
        ZirNodeKind::Other,
    ];
    let mut remaps = vec![
        RemapInfo(0, RemapOp::MapInverse),
        RemapInfo(1, RemapOp::MapSet),
        RemapInfo(2, RemapOp::OtherOp),
    ];
    assert!(remaps_wf(&nodes, &remaps));
    nodes[0] = ZirNodeKind::ConstUnit;
    assert!(!remaps_wf(&nodes, &remaps));
    prune_remaps(&nodes, &mut remaps);
    assert!(remaps_wf(&nodes, &remaps));
    assert_eq!(remaps.len(), 2);
    assert!(remaps.iter().all(|r| r.0 != 0));
    let snapshot = remaps.clone();
    prune_remaps(&nodes, &mut remaps);
    assert_eq!(remaps, snapshot);
}

// --- Part 5: Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

fn assert_linear_report(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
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
        eprintln!("[bench] note: {label} {:.2}x > preferred", rep.work_ratio);
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_const_map_o1_and_linear_scaling() -> BenchRes {
    let rep_o1 = check_scaling(
        "const_map_o1_range_affine_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            let es: ConstMap = (0..n as i64).map(|k| (k_int(k), k + 41)).collect();
            (
                contiguous_int_range(&es).unwrap_or((0, 0)),
                affine_int_offset(&es).unwrap_or(0),
            )
        },
        |&((lo, hi), delta)| {
            let (mut acc, mut q) = (0i64, lo.wrapping_sub(3));
            for _ in 0..4_096 {
                if q >= lo && q <= hi {
                    acc = acc.wrapping_add(q.wrapping_add(delta));
                }
                q = q
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407)
                    & 0xFFFF;
            }
            black_box(acc)
        },
    )?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    let rep_dedup = check_scaling(
        "const_map_dedup_map_make_4k_to_32k",
        4_096,
        RUNS,
        |n| {
            (0..n as i64)
                .map(|i| (k_int(i % (n as i64 / 2).max(1)), i))
                .collect::<Vec<_>>()
        },
        |raw| black_box(dedup_map_make_indexed(raw).len()),
    )?;
    rep_dedup.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("const_map_dedup_map_make_4k_to_32k", &rep_dedup)?;

    let rep_prune = check_scaling(
        "const_map_prune_remaps_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            let nodes: Vec<ZirNodeKind> = (0..n)
                .map(|i| {
                    if i % 2 == 0 {
                        ZirNodeKind::ConstUnit
                    } else {
                        ZirNodeKind::PrimMapInverse
                    }
                })
                .collect();
            let remaps: Vec<RemapInfo> =
                (0..n).map(|i| RemapInfo(i, RemapOp::MapInverse)).collect();
            (nodes, remaps)
        },
        |(nodes, remaps)| {
            let mut work = remaps.clone();
            prune_remaps(nodes, &mut work);
            black_box(work.len())
        },
    )?;
    rep_prune.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("const_map_prune_remaps_10k_to_80k", &rep_prune)
}

#[test]
fn pmu_const_map_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut state = 0x9E37_79B9_7F4A_7C15u64;
            for i in 0..n {
                for j in 0..n {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add((i ^ j) as u64);
                }
            }
            black_box(state)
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
