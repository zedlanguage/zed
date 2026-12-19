//! Zero-trust Lean 4 (`--trust=0`) verification, executable Rust mirror conformance,
//! and `zed-benchkit` hardware-PMU `1x -> 8x` scaling tests for
//! `verify/lean/ZedVerify/FlatSlabFreelist.lean`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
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
const HEADER_SIZE: usize = 24;
const FLAT_SLAB_MAX_CAP: usize = 64;
const BUCKET_POOL_LIMIT: usize = 64;
const DEAD_SLAB_FLAG: u16 = 0x2000;
const DEAD_SLAB_NONE_RAW: u64 = (1u64 << 62) | 4;
const CONST_HARD_LIMIT: f64 = 1.5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ObjTag {
    FlatI64,
    FlatF64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RcHeaderMirror {
    refcount: u64,
    tag: ObjTag,
    aux: u8,
    flags: u16,
    len: u32,
    cap: u32,
    reserved: u32,
}

impl RcHeaderMirror {
    const fn fresh(tag: ObjTag, len: u32, cap: u32) -> Self {
        Self {
            refcount: 1,
            tag,
            aux: 0,
            flags: 0,
            len,
            cap,
            reserved: 0,
        }
    }
    const fn mark_dead(self, link: u64) -> Self {
        Self {
            refcount: link,
            flags: self.flags | DEAD_SLAB_FLAG,
            ..self
        }
    }
    const fn reinit(_old: Self, tag: ObjTag, len: u32, cap: u32) -> Self {
        Self::fresh(tag, len, cap)
    }
}

const fn flat_layout_bytes(cap: usize) -> usize {
    HEADER_SIZE + cap * 8
}

const fn bucket_for_cap(cap: usize) -> Option<usize> {
    if cap == 0 || cap > FLAT_SLAB_MAX_CAP {
        None
    } else {
        Some(cap - 1)
    }
}

const fn bucket_for_size(bytes: usize) -> Option<usize> {
    let d = bytes.wrapping_sub(HEADER_SIZE + 8);
    if (d & 7) == 0 && (d >> 3) < FLAT_SLAB_MAX_CAP {
        Some(d >> 3)
    } else {
        None
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SlabBlock {
    id: u64,
    bytes: usize,
    hdr: RcHeaderMirror,
}

#[derive(Default)]
struct PoolHeapMirror {
    buckets: Vec<Vec<SlabBlock>>,
    live_objects: usize,
    live_bytes: usize,
    max_live_bytes: Option<usize>,
    total_allocs: usize,
    total_deallocs: usize,
    next_id: u64,
}

impl PoolHeapMirror {
    fn new(max_live_bytes: Option<usize>) -> Self {
        Self {
            buckets: vec![Vec::new(); FLAT_SLAB_MAX_CAP],
            max_live_bytes,
            next_id: 1,
            ..Self::default()
        }
    }
    fn pooled_len(&self) -> usize {
        self.buckets.iter().map(Vec::len).sum()
    }
    fn conserved(&self) -> bool {
        self.live_objects + self.pooled_len() + self.total_deallocs == self.total_allocs
    }
    fn alloc_flat(&mut self, tag: ObjTag, cap: usize, len: u32) -> Result<SlabBlock, &'static str> {
        let bytes = flat_layout_bytes(cap);
        if self
            .max_live_bytes
            .is_some_and(|lim| self.live_bytes + bytes > lim)
        {
            return Err("oom");
        }
        let blk = if let Some(b) = bucket_for_size(bytes)
            && let Some(mut rec) = self.buckets[b].pop()
        {
            debug_assert_eq!(rec.bytes, bytes);
            rec.hdr = RcHeaderMirror::reinit(rec.hdr, tag, len, cap as u32);
            rec
        } else {
            let id = self.next_id;
            (self.next_id, self.total_allocs) = (id + 1, self.total_allocs + 1);
            SlabBlock {
                id,
                bytes,
                hdr: RcHeaderMirror::fresh(tag, len, cap as u32),
            }
        };
        (self.live_objects, self.live_bytes) = (self.live_objects + 1, self.live_bytes + bytes);
        Ok(blk)
    }
    fn release_block(&mut self, mut blk: SlabBlock) {
        (self.live_objects, self.live_bytes) = (self.live_objects - 1, self.live_bytes - blk.bytes);
        if let Some(b) = bucket_for_size(blk.bytes)
            && self.buckets[b].len() < BUCKET_POOL_LIMIT
        {
            blk.hdr = blk.hdr.mark_dead(DEAD_SLAB_NONE_RAW);
            self.buckets[b].push(blk);
        } else {
            self.total_deallocs += 1;
        }
    }
    fn drain_dealloc(&mut self) {
        for b in &mut self.buckets {
            self.total_deallocs += b.len();
            b.clear();
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UniqueDropErr {
    DeadSlabUaf,
    PoisonedRcNotOne,
}

struct UniqueDropHeapMirror {
    poison: bool,
    trips: u64,
    live_objs: usize,
    live_bytes: usize,
    freelist: Vec<u64>,
    hdr: RcHeaderMirror,
    live_refs: usize,
}

impl UniqueDropHeapMirror {
    fn sample(poison: bool, rc: u64, live_refs: usize) -> Self {
        let mut hdr = RcHeaderMirror::fresh(ObjTag::FlatI64, 4, 4);
        hdr.refcount = rc;
        Self {
            poison,
            trips: 0,
            live_objs: 1,
            live_bytes: 56,
            freelist: Vec::new(),
            hdr,
            live_refs,
        }
    }
    fn drop_unique(&mut self) -> Result<(), UniqueDropErr> {
        if (self.hdr.flags & DEAD_SLAB_FLAG) != 0 {
            self.trips += 1;
            return Err(UniqueDropErr::DeadSlabUaf);
        }
        if self.poison && self.hdr.refcount != 1 {
            self.trips += 1;
            return Err(UniqueDropErr::PoisonedRcNotOne);
        }
        self.hdr = self.hdr.mark_dead(DEAD_SLAB_NONE_RAW);
        self.live_refs = self.live_refs.saturating_sub(1);
        self.live_objs = self.live_objs.saturating_sub(1);
        self.live_bytes = self.live_bytes.saturating_sub(56);
        self.freelist.push(0x1000);
        Ok(())
    }
}

fn resolve_lean_bin() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    PathBuf::from(std::env::var("HOME").ok()?)
        .join(".elan/bin/lean")
        .canonicalize()
        .ok()
}

fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut d) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        match (d, (b[i], b.get(i + 1).copied().unwrap_or(0))) {
            (_, (b'/', b'-')) => (d, i) = (d + 1, i + 2),
            (n, (b'-', b'/')) if n > 0 => (d, i) = (n - 1, i + 2),
            (n, (b'\n', _)) if n > 0 => (out.push('\n'), i += 1).0,
            (n, _) if n > 0 => i += 1,
            (0, (b'-', b'-')) => {
                i += b[i..]
                    .iter()
                    .position(|&c| c == b'\n')
                    .unwrap_or(b.len() - i)
            }
            _ => (out.push(b[i] as char), i += 1).0,
        }
    }
    out
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    let w = rep.work_ratio;
    if !w.is_finite() || w <= 0.0 || w >= HARD_LIMIT_RATIO {
        return Err(format!("{label}: work {w:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    if w > PREFERRED_RATIO {
        eprintln!("[bench] note: {label} work {w:.2}x > {PREFERRED_RATIO:.2}x");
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
fn lean_flat_slab_freelist_passes_zero_trust_and_hygiene_check() -> TestRes {
    let lean_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/FlatSlabFreelist.lean");
    let raw = fs::read_to_string(&lean_path)?;
    let stripped = strip_lean_comments(&raw);
    let banned = [
        "sorry",
        "admit",
        "axiom ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "implemented_by",
        "partial def",
    ];
    for bad in banned {
        assert!(!stripped.contains(bad), "forbidden Lean bypass `{bad}`");
    }
    let thms: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        thms.len() >= 23,
        "expected >= 23 public theorems, got {}",
        thms.len()
    );
    for thm in &thms {
        assert!(
            raw.contains(&format!("#print axioms ZedVerify.FlatSlabFreelist.{thm}")),
            "missing `{thm}`"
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
fn rust_mirror_exact_bucketing_and_24b_header_reinit() {
    for cap in 0..=128usize {
        assert_eq!(bucket_for_cap(cap), bucket_for_size(flat_layout_bytes(cap)));
    }
    for c1 in 1..=FLAT_SLAB_MAX_CAP {
        for c2 in 1..=FLAT_SLAB_MAX_CAP {
            if bucket_for_cap(c1) == bucket_for_cap(c2) {
                assert_eq!(c1, c2);
            }
        }
    }
    for bytes in 0..=600usize {
        let valid = (32..=536).contains(&bytes) && (bytes - 32).is_multiple_of(8);
        assert_eq!(bucket_for_size(bytes).is_some(), valid, "bytes={bytes}");
    }
    let mut dirty = RcHeaderMirror::fresh(ObjTag::FlatI64, 19, 32);
    (dirty.aux, dirty.flags, dirty.reserved) = (7, 0x0015, 99);
    let dead = dirty.mark_dead(DEAD_SLAB_NONE_RAW);
    assert_ne!(dead.flags & DEAD_SLAB_FLAG, 0);
    assert_eq!(
        RcHeaderMirror::reinit(dead, ObjTag::FlatF64, 5, 32),
        RcHeaderMirror::fresh(ObjTag::FlatF64, 5, 32)
    );
}

#[test]
fn rust_mirror_budget_oom_conservation_and_poisoned_unique_drop() -> TestRes {
    let mut heap = PoolHeapMirror::new(Some(48));
    let b1 = heap.alloc_flat(ObjTag::FlatI64, 3, 3)?;
    heap.release_block(b1);
    assert_eq!(
        (heap.live_objects, heap.live_bytes, heap.pooled_len()),
        (0, 0, 1)
    );
    assert!(heap.conserved());
    let b2 = heap.alloc_flat(ObjTag::FlatF64, 3, 2)?;
    assert_eq!(
        (b2.id, b2.hdr.tag, b2.hdr.flags),
        (b1.id, ObjTag::FlatF64, 0)
    );
    assert!(heap.alloc_flat(ObjTag::FlatI64, 3, 3).is_err());
    assert_eq!(
        (heap.live_objects, heap.live_bytes, heap.pooled_len()),
        (1, 48, 0)
    );
    assert!(heap.conserved());
    heap.release_block(b2);
    heap.drain_dealloc();
    assert_eq!(
        (heap.live_objects, heap.pooled_len(), heap.total_deallocs),
        (0, 0, heap.total_allocs)
    );
    for bad_rc in [0u64, 2, u64::MAX, 1u64 << 63] {
        let mut h = UniqueDropHeapMirror::sample(true, bad_rc, 2);
        assert_eq!(h.drop_unique(), Err(UniqueDropErr::PoisonedRcNotOne));
        assert_eq!((h.trips, h.live_objs, h.live_bytes), (1, 1, 56));
        assert!(h.freelist.is_empty());
    }
    let mut unchecked = UniqueDropHeapMirror::sample(false, 2, 2);
    assert_eq!(unchecked.drop_unique(), Ok(()));
    assert!(!unchecked.freelist.is_empty() && unchecked.live_refs == 1 && unchecked.trips == 0);
    assert_eq!(unchecked.drop_unique(), Err(UniqueDropErr::DeadSlabUaf));
    assert_eq!(unchecked.trips, 1);
    Ok(())
}

#[test]
fn pmu_flat_slab_freelist_1x_to_8x_scaling() -> TestRes {
    let recycle_rep = check_scaling(
        "flat_slab_recycle_loop_256_to_2048",
        256,
        RUNS,
        |n| {
            let mut h = PoolHeapMirror::new(None);
            let warm: Vec<_> = (1..=8usize)
                .filter_map(|c| h.alloc_flat(ObjTag::FlatI64, c, c as u32).ok())
                .collect();
            for blk in warm {
                h.release_block(blk);
            }
            (RefCell::new(h), n)
        },
        |(cell, n)| {
            let (mut h, mut acc) = (cell.borrow_mut(), 0u64);
            for i in 0..*n {
                let cap = (i & 7) + 1;
                let tag = if (i & 1) == 0 {
                    ObjTag::FlatI64
                } else {
                    ObjTag::FlatF64
                };
                if let Ok(blk) = h.alloc_flat(tag, cap, cap as u32) {
                    acc = acc.wrapping_add(blk.id ^ u64::from(blk.hdr.len));
                    h.release_block(blk);
                }
            }
            black_box(acc)
        },
    )?;
    recycle_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("flat_slab_recycle_loop_256_to_2048", &recycle_rep)?;

    let alloc_rep = check_scaling(
        "flat_slab_fresh_alloc_drain_256_to_2048",
        256,
        RUNS,
        |n| n,
        |&n| {
            let (mut h, mut live) = (PoolHeapMirror::new(None), Vec::with_capacity(n));
            for i in 0..n {
                let cap = (i & 7) + 1;
                if let Ok(blk) = h.alloc_flat(ObjTag::FlatI64, cap, cap as u32) {
                    live.push(blk);
                }
            }
            for blk in live {
                h.release_block(blk);
            }
            h.drain_dealloc();
            black_box(h.total_deallocs)
        },
    )?;
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("flat_slab_fresh_alloc_drain_256_to_2048", &alloc_rep)?;

    let const_rep = check_scaling(
        "flat_slab_bucket_reinit_const",
        256,
        RUNS,
        |n| n,
        |&n| {
            let cap = (n % FLAT_SLAB_MAX_CAP) + 1;
            let b = bucket_for_size(flat_layout_bytes(cap)).unwrap_or(0);
            let dead =
                RcHeaderMirror::fresh(ObjTag::FlatI64, 9, cap as u32).mark_dead(DEAD_SLAB_NONE_RAW);
            let h = RcHeaderMirror::reinit(dead, ObjTag::FlatF64, cap as u32, cap as u32);
            black_box(b ^ (h.flags as usize) ^ (h.cap as usize))
        },
    )?;
    const_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: CONST_HARD_LIMIT,
    })?;
    const_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let a = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u8; n]),
    )?;
    assert!(matches!(
        a.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
