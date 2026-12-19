//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust mirror conformance,
//! and Core-0 hardware-PMU `1x -> 8x` verification + negative controls for
//! `verify/lean/ZedVerify/NichePointerSlabSound.lean`: (1) 8B nullable pointer-niche
//! bijection, (2) 16B slab disjointness + Perceus `rc == 1` reuse, (3) tree parity.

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
const SLAB_NODE_BYTES: u64 = 16;
const PTR_ALIGN: u64 = 8;
const NULL_NICHE: u64 = 0;

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/NichePointerSlabSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [".local/lean436/bin/lean", ".elan/bin/lean"]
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
fn lean_niche_pointer_slab_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let stripped = strip_lean_comments(&std::fs::read_to_string(&path)?);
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
        theorems.len() >= 40,
        "found only {} theorems",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.NichePointerSlabSound.{thm}");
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
            "lean --trust=0 failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
    Ok(())
}
// --- Part 1: 8-Byte Nullable Pointer-Niche Bijection ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnitPtrUnion {
    Unit,
    Ptr(u64),
}

const fn valid_ptr(addr: u64) -> Option<u64> {
    if addr != NULL_NICHE && addr.is_multiple_of(PTR_ALIGN) {
        Some(addr)
    } else {
        None
    }
}

const fn encode_niche(u: UnitPtrUnion) -> u64 {
    match u {
        UnitPtrUnion::Unit => NULL_NICHE,
        UnitPtrUnion::Ptr(p) => p,
    }
}

const fn decode_niche(raw: u64) -> Option<UnitPtrUnion> {
    if !raw.is_multiple_of(PTR_ALIGN) {
        None
    } else if raw == NULL_NICHE {
        Some(UnitPtrUnion::Unit)
    } else {
        Some(UnitPtrUnion::Ptr(raw))
    }
}

#[test]
fn niche_pointer_bijection_and_negative_controls() -> TestRes {
    let leaf_word = encode_niche(UnitPtrUnion::Unit);
    assert_eq!(leaf_word, NULL_NICHE);
    assert_eq!(decode_niche(leaf_word), Some(UnitPtrUnion::Unit));
    for k in 1u64..=256 {
        let ptr = valid_ptr(k * PTR_ALIGN).ok_or("aligned ptr")?;
        let w = encode_niche(UnitPtrUnion::Ptr(ptr));
        assert_ne!(w, leaf_word);
        assert_eq!(w % PTR_ALIGN, 0);
        let decoded = decode_niche(w).ok_or("valid niche word")?;
        assert_eq!(decoded, UnitPtrUnion::Ptr(ptr));
        assert_eq!(encode_niche(decoded), w);
    }
    assert_eq!(valid_ptr(0), None);
    for bad in [1u64, 2, 3, 4, 7, 12, 0x1004, u64::MAX] {
        assert_eq!(valid_ptr(bad), None);
        assert_eq!(decode_niche(bad), None);
    }
    Ok(())
}
// --- Part 2: 16-Byte Fixed-Size Slab Allocation & Perceus rc == 1 Reuse ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SlabNode(u64, u64, u32);

#[derive(Clone, Debug)]
struct Slab {
    base: u64,
    slots: Vec<Option<SlabNode>>,
    next_free: usize,
}

impl Slab {
    fn new(base: u64, capacity: usize) -> Option<Self> {
        (base != 0 && base.is_multiple_of(SLAB_NODE_BYTES)).then(|| Self {
            base,
            slots: vec![None; capacity],
            next_free: 0,
        })
    }
    fn lookup_niche(&self, w: u64) -> Option<SlabNode> {
        if w < self.base || !(w - self.base).is_multiple_of(SLAB_NODE_BYTES) {
            return None;
        }
        self.slots
            .get(((w - self.base) / SLAB_NODE_BYTES) as usize)
            .copied()
            .flatten()
    }
    fn alloc_fresh(&mut self, left: u64, right: u64) -> Option<u64> {
        let slot = self.next_free;
        if slot >= self.slots.len() {
            return None;
        }
        self.slots[slot] = Some(SlabNode(left, right, 1));
        self.next_free += 1;
        Some(self.base + (slot as u64) * SLAB_NODE_BYTES)
    }
    fn try_reuse_unique(&mut self, slot: usize, left: u64, right: u64) -> bool {
        match self.slots.get_mut(slot) {
            Some(entry @ Some(SlabNode(_, _, 1))) if slot < self.next_free => {
                *entry = Some(SlabNode(left, right, 1));
                true
            }
            _ => false,
        }
    }
}

#[test]
fn slab_16b_disjointness_and_perceus_reuse_soundness() -> TestRes {
    assert!(Slab::new(0, 8).is_none());
    assert!(Slab::new(0x1008, 8).is_none());
    let mut slab = Slab::new(0x1000_0000, 16).ok_or("valid slab")?;
    let w0 = slab.alloc_fresh(NULL_NICHE, NULL_NICHE).ok_or("slot 0")?;
    let w1 = slab.alloc_fresh(w0, NULL_NICHE).ok_or("slot 1")?;
    assert_eq!(w0 % PTR_ALIGN, 0);
    assert_eq!(w1 % SLAB_NODE_BYTES, 0);
    assert_eq!(w1 - w0, SLAB_NODE_BYTES);

    let before_nf = slab.next_free;
    assert!(slab.try_reuse_unique(1, NULL_NICHE, w0));
    assert_eq!(slab.next_free, before_nf);
    assert_eq!(
        slab.lookup_niche(w0),
        Some(SlabNode(NULL_NICHE, NULL_NICHE, 1))
    );
    assert_eq!(slab.lookup_niche(w1), Some(SlabNode(NULL_NICHE, w0, 1)));

    slab.slots[0] = Some(SlabNode(NULL_NICHE, NULL_NICHE, 2));
    assert!(!slab.try_reuse_unique(0, NULL_NICHE, NULL_NICHE));
    assert!(!slab.try_reuse_unique(2, NULL_NICHE, NULL_NICHE));
    Ok(())
}
// --- Part 3: Boxed vs Pointer-Niche Tree Equality, Size & Checksum ---

#[derive(Clone, Debug, PartialEq, Eq)]
enum BoxedTree {
    Leaf,
    Node(Box<BoxedTree>, Box<BoxedTree>),
}

impl BoxedTree {
    fn metrics(&self) -> (usize, u64, u64) {
        match self {
            Self::Leaf => (0, 1, 1),
            Self::Node(l, r) => {
                let ((il, sl, cl), (ir, sr, cr)) = (l.metrics(), r.metrics());
                let chk = 1u64
                    .wrapping_add(3u64.wrapping_mul(cl))
                    .wrapping_add(7u64.wrapping_mul(cr));
                (1 + il + ir, 1 + sl + sr, chk)
            }
        }
    }
}

fn alloc_boxed_tree(slab: &mut Slab, tree: &BoxedTree) -> Option<u64> {
    match tree {
        BoxedTree::Leaf => Some(NULL_NICHE),
        BoxedTree::Node(l, r) => {
            let (wl, wr) = (alloc_boxed_tree(slab, l)?, alloc_boxed_tree(slab, r)?);
            slab.alloc_fresh(wl, wr)
        }
    }
}

fn decode_tree(slab: &Slab, fuel: usize, w: u64) -> Option<BoxedTree> {
    if fuel == 0 {
        return None;
    }
    if w == NULL_NICHE {
        return Some(BoxedTree::Leaf);
    }
    let SlabNode(l, r, _) = slab.lookup_niche(w)?;
    Some(BoxedTree::Node(
        Box::new(decode_tree(slab, fuel - 1, l)?),
        Box::new(decode_tree(slab, fuel - 1, r)?),
    ))
}

fn niche_size_and_checksum(slab: &Slab, w: u64) -> Option<(u64, u64)> {
    if w == NULL_NICHE {
        return Some((1, 1));
    }
    let SlabNode(l, r, _) = slab.lookup_niche(w)?;
    let (sl, cl) = niche_size_and_checksum(slab, l)?;
    let (sr, cr) = niche_size_and_checksum(slab, r)?;
    let chk = 1u64
        .wrapping_add(3u64.wrapping_mul(cl))
        .wrapping_add(7u64.wrapping_mul(cr));
    Some((1 + sl + sr, chk))
}

fn niche_struct_eq(slab: &Slab, w1: u64, w2: u64) -> Option<bool> {
    match (w1 == NULL_NICHE, w2 == NULL_NICHE) {
        (true, true) => Some(true),
        (true, false) | (false, true) => Some(false),
        (false, false) => {
            let (SlabNode(l1, r1, _), SlabNode(l2, r2, _)) =
                (slab.lookup_niche(w1)?, slab.lookup_niche(w2)?);
            Some(niche_struct_eq(slab, l1, l2)? && niche_struct_eq(slab, r1, r2)?)
        }
    }
}

fn build_asymmetric_tree(nodes: usize) -> BoxedTree {
    if nodes == 0 {
        BoxedTree::Leaf
    } else {
        let left_n = (nodes - 1) / 3;
        BoxedTree::Node(
            Box::new(build_asymmetric_tree(left_n)),
            Box::new(build_asymmetric_tree((nodes - 1) - left_n)),
        )
    }
}

#[test]
fn boxed_vs_niche_tree_equality_size_checksum_parity() -> TestRes {
    let leaf = || Box::new(BoxedTree::Leaf);
    let pair = || Box::new(BoxedTree::Node(leaf(), leaf()));
    let trees = [
        BoxedTree::Leaf,
        BoxedTree::Node(pair(), leaf()),
        BoxedTree::Node(leaf(), pair()),
        build_asymmetric_tree(63),
    ];
    let total_slots: usize = trees.iter().map(|t| t.metrics().0).sum();
    let mut slab = Slab::new(0x2000_0000, total_slots).ok_or("slab")?;
    let mut words = Vec::with_capacity(trees.len());
    for t in &trees {
        words.push(alloc_boxed_tree(&mut slab, t).ok_or("alloc tree")?);
    }
    assert_eq!(slab.next_free, total_slots);

    for (t, &w) in trees.iter().zip(words.iter()) {
        let (_, size, chk) = t.metrics();
        assert_eq!(decode_tree(&slab, 128, w).as_ref(), Some(t));
        assert_eq!(niche_size_and_checksum(&slab, w), Some((size, chk)));
    }
    assert_ne!(trees[1].metrics().2, trees[2].metrics().2);
    for (i, t1) in trees.iter().enumerate() {
        for (j, t2) in trees.iter().enumerate() {
            assert_eq!(niche_struct_eq(&slab, words[i], words[j]), Some(t1 == t2));
        }
    }
    assert_eq!(decode_tree(&slab, 16, 0x2000_0004), None);
    assert_eq!(decode_tree(&slab, 0, words[0]), None);
    Ok(())
}
// --- Part 4: Core-0 Hardware-PMU 1x -> 8x Verification & Negative Controls ---

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?}",
        rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio,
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

fn alloc_balanced_inner(slab: &mut Slab, nodes: usize) -> Option<u64> {
    if nodes == 0 {
        return Some(NULL_NICHE);
    }
    let left_n = (nodes - 1) / 2;
    let wl = alloc_balanced_inner(slab, left_n)?;
    let wr = alloc_balanced_inner(slab, (nodes - 1) - left_n)?;
    slab.alloc_fresh(wl, wr)
}

fn alloc_balanced_slab(n: usize) -> (Slab, u64) {
    let mut slab = Slab {
        base: 0x4000_0000,
        slots: vec![None; n],
        next_free: 0,
    };
    let root = alloc_balanced_inner(&mut slab, n).unwrap_or(NULL_NICHE);
    (slab, root)
}

#[test]
fn pmu_slab_tree_linear_scaling() -> TestRes {
    let alloc_rep = check_scaling(
        "slab_16b_alloc_256_to_2048",
        256,
        RUNS,
        |n| n,
        |&n| {
            let (slab, root) = alloc_balanced_slab(n);
            black_box((slab.next_free, root))
        },
    )?;
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("slab_16b_alloc_256_to_2048", &alloc_rep)?;

    let walk_rep = check_scaling(
        "niche_tree_checksum_walk_512_to_4096",
        512,
        RUNS,
        alloc_balanced_slab,
        |(slab, root)| black_box(niche_size_and_checksum(slab, *root)),
    )?;
    walk_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("niche_tree_checksum_walk_512_to_4096", &walk_rep)
}

#[test]
fn pmu_niche_o1_and_negative_controls() -> TestRes {
    let lookup_o1 = check_scaling(
        "niche_slab_lookup_o1_1024_to_8192",
        1_024,
        RUNS,
        |n| {
            let (slab, root) = alloc_balanced_slab(n);
            (slab, root, n - 1)
        },
        |(slab, root, last_slot)| {
            let mut acc = 0u64;
            for step in 0..256u64 {
                if let Some(ptr) = valid_ptr(*root) {
                    let w = encode_niche(UnitPtrUnion::Ptr(ptr));
                    acc = acc.wrapping_add(w ^ step ^ (*last_slot as u64));
                    if let Some(SlabNode(l, r, rc)) = slab.lookup_niche(w) {
                        acc = acc.wrapping_add(l ^ r ^ u64::from(rc));
                    }
                }
            }
            black_box(acc)
        },
    )?;
    lookup_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(lookup_o1.work_ratio <= CONST_HARD_LIMIT);

    let quad = check_scaling(
        "neg_ctrl_quadratic_exceeds_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let acc = (0..n).fold(0u64, |a, i| {
                (0..n).fold(a, |b, j| b.wrapping_add((i ^ j) as u64))
            });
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
