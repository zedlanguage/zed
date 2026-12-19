//! Zero-trust Lean 4 (`--trust=0`) verification, executable Rust mirror conformance,
//! and Core-0 hardware-PMU `1x -> 8x` scaling tests for
//! `verify/lean/ZedVerify/Utf8ReadFacetSlice.lean`.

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
const CONST_HARD_LIMIT: f64 = 1.5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SliceErr {
    OutOfBounds,
    NonBoundary,
}

const fn is_cont(b: u8) -> bool {
    b >= 0x80 && b < 0xC0
}

const fn lead_width(b: u8) -> usize {
    match b {
        0x00..=0x7F => 1,
        0xC2..=0xDF => 2,
        0xE0..=0xEF => 3,
        0xF0..=0xF4 => 4,
        _ => 0,
    }
}

fn is_valid_utf8_bytes(xs: &[u8]) -> bool {
    let mut i = 0usize;
    while i < xs.len() {
        let (b0, w) = (xs[i], lead_width(xs[i]));
        if w == 0 || i + w > xs.len() || (1..w).any(|k| !is_cont(xs[i + k])) {
            return false;
        }
        let b1 = if w >= 2 { xs[i + 1] } else { 0 };
        if (b0 == 0xE0 && b1 < 0xA0)
            || (b0 == 0xED && b1 >= 0xA0)
            || (b0 == 0xF0 && b1 < 0x90)
            || (b0 == 0xF4 && b1 >= 0x90)
        {
            return false;
        }
        i += w;
    }
    true
}

fn is_boundary_dec(xs: &[u8], pos: usize) -> bool {
    pos == xs.len() || xs.get(pos).is_some_and(|&b| !is_cont(b))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SliceView {
    buf_id: u64,
    lo: usize,
    hi: usize,
}

impl SliceView {
    fn slice_checked(self, xs: &[u8], sub_lo: usize, sub_hi: usize) -> Result<Self, SliceErr> {
        if sub_lo > sub_hi || sub_hi > self.hi - self.lo {
            return Err(SliceErr::OutOfBounds);
        }
        let (lo, hi) = (self.lo + sub_lo, self.lo + sub_hi);
        if !is_boundary_dec(xs, lo) || !is_boundary_dec(xs, hi) {
            return Err(SliceErr::NonBoundary);
        }
        Ok(Self {
            buf_id: self.buf_id,
            lo,
            hi,
        })
    }
}

#[derive(Clone, Debug)]
struct FacetState {
    buf_id: u64,
    bytes: Vec<u8>,
    rc: usize,
    facets: Vec<SliceView>,
}

impl FacetState {
    fn new(buf_id: u64, bytes: Vec<u8>, cap: usize) -> Result<Self, SliceErr> {
        if !is_valid_utf8_bytes(&bytes) {
            return Err(SliceErr::NonBoundary);
        }
        Ok(Self {
            buf_id,
            bytes,
            rc: 1,
            facets: Vec::with_capacity(cap),
        })
    }
    fn read_bytes(&self, v: SliceView) -> &[u8] {
        &self.bytes[v.lo..v.hi]
    }
    fn open_facet(&mut self, lo: usize, hi: usize) -> Result<SliceView, SliceErr> {
        let root = SliceView {
            buf_id: self.buf_id,
            lo: 0,
            hi: self.bytes.len(),
        };
        self.subslice_facet(root, lo, hi)
    }
    fn subslice_facet(
        &mut self,
        p: SliceView,
        lo: usize,
        hi: usize,
    ) -> Result<SliceView, SliceErr> {
        let v = p.slice_checked(&self.bytes, lo, hi)?;
        self.rc += 1;
        self.facets.push(v);
        Ok(v)
    }
    fn close_facet(&mut self) -> bool {
        let popped = self.facets.pop().is_some();
        if popped {
            self.rc -= 1;
        }
        popped
    }
    fn try_mutate_backing(&mut self, next: Vec<u8>) -> Result<bool, SliceErr> {
        if !is_valid_utf8_bytes(&next) {
            return Err(SliceErr::NonBoundary);
        }
        if self.rc != 1 {
            return Ok(false);
        }
        self.bytes = next;
        Ok(true)
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn resolve_lean_bin() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    [
        ("ELAN_HOME", "bin/lean"),
        ("HOME", ".elan/bin/lean"),
        ("HOME", "lean4/bin/lean"),
    ]
    .into_iter()
    .filter_map(|(v, rel)| std::env::var_os(v).map(|b| PathBuf::from(b).join(rel)))
    .find(|p| p.is_file())
}

fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut d) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        match (d, b[i], b.get(i + 1).copied().unwrap_or(0)) {
            (_, b'/', b'-') => (d, i) = (d + 1, i + 2),
            (n, b'-', b'/') if n > 0 => (d, i) = (n - 1, i + 2),
            (n, b'\n', _) if n > 0 => {
                out.push('\n');
                i += 1;
            }
            (n, _, _) if n > 0 => i += 1,
            (0, b'-', b'-') => {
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

fn assert_const_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: CONST_HARD_LIMIT,
    })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio.is_finite() && rep.work_ratio > 0.0 && rep.work_ratio < HARD_LIMIT_RATIO
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!("[bench] note: {label} > {PREFERRED_RATIO:.2}x");
    }
    assert!(
        !rep.bytes_ratio
            .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    );
    Ok(())
}

fn build_mixed_utf8_buf(target_bytes: usize) -> Vec<u8> {
    let u = "aé€🦀".as_bytes();
    let mut out = Vec::with_capacity(target_bytes + u.len());
    while out.len() < target_bytes {
        out.extend_from_slice(u);
    }
    out
}

#[test]
fn lean_utf8_readfacet_slice_passes_zero_trust_and_hygiene_check() -> TestRes {
    let lean_path = repo_root().join("verify/lean/ZedVerify/Utf8ReadFacetSlice.lean");
    let raw = fs::read_to_string(&lean_path)?;
    assert!(
        raw.lines().count() <= 500,
        "Utf8ReadFacetSlice.lean exceeds 500 LOC"
    );
    let stripped = strip_lean_comments(&raw);
    for bad in "sorry|admit|axiom |unsafe |opaque |native_decide|sorryAx|Lean.ofReduceBool|Lean.trustCompiler|debug.skipKernelTC|partial def|@[implemented_by|@[extern".split('|') {
        assert!(!stripped.contains(bad), "forbidden Lean bypass `{bad}`");
    }
    let thms: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        thms.len() >= 29,
        "expected >= 29 theorems, got {}",
        thms.len()
    );
    for thm in &thms {
        assert!(
            raw.contains(&format!("#print axioms ZedVerify.Utf8ReadFacetSlice.{thm}")),
            "missing axiom guard `{thm}`"
        );
    }
    let lean_bin = resolve_lean_bin().ok_or("lean binary not found")?;
    let out = Command::new(&lean_bin)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&lean_path)
        .output()?;
    assert!(
        out.status.success(),
        "lean --trust=0 failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!String::from_utf8_lossy(&out.stdout).contains("sorryAx"));
    Ok(())
}

#[test]
fn rust_mirror_utf8_byte_and_sequence_validity() {
    for b in 0u8..=255 {
        assert!(!((lead_width(b) > 0) && is_cont(b)) && lead_width(b) <= 4);
    }
    for bad in [0xC0u8, 0xC1, 0xF5, 0xFE, 0xFF] {
        assert!(lead_width(bad) == 0 && !is_cont(bad));
    }
    let chk = |c: &[u8], ok: bool| {
        assert_eq!(
            (is_valid_utf8_bytes(c), std::str::from_utf8(c).is_ok()),
            (ok, ok)
        )
    };
    for c in [
        b"".as_slice(),
        b"Hello, ZedPL!",
        "aé€🦀".as_bytes(),
        &[0xC2, 0x80],
        &[0xDF, 0xBF],
        &[0xE0, 0xA0, 0x80],
        &[0xED, 0x9F, 0xBF],
        &[0xF0, 0x90, 0x80, 0x80],
        &[0xF4, 0x8F, 0xBF, 0xBF],
    ] {
        chk(c, true);
    }
    for c in [
        [0x80u8].as_slice(),
        &[0xC0, 0xAF],
        &[0xC1, 0xBF],
        &[0xC2],
        &[0xE0, 0x80, 0xAF],
        &[0xED, 0xA0, 0x80],
        &[0xF0, 0x80, 0x80, 0x80],
        &[0xF4, 0x90, 0x80, 0x80],
        &[0xF5, 0x80, 0x80, 0x80],
        &[0xF0, 0x9F, 0xA6],
    ] {
        chk(c, false);
    }
}

#[test]
fn rust_mirror_slice_composition_and_readfacet_non_aliasing() -> TestRes {
    let text = "aé€🦀aé€🦀";
    let mut st = FacetState::new(7, text.as_bytes().to_vec(), 8).map_err(|_| "init")?;
    assert_eq!(st.rc, 1);

    let f1 = st.open_facet(1, 16).map_err(|_| "open f1")?;
    assert_eq!((st.rc, st.read_bytes(f1)), (2, "é€🦀aé€".as_bytes()));
    assert!(std::str::from_utf8(st.read_bytes(f1)).is_ok());

    let f2 = st.subslice_facet(f1, 2, 12).map_err(|_| "subslice")?;
    assert_eq!((st.rc, f2.lo, f2.hi), (3, 3, 13));
    assert_eq!(st.read_bytes(f2), "€🦀aé".as_bytes());
    assert_eq!(st.read_bytes(f1), "é€🦀aé€".as_bytes());

    assert_eq!(st.open_facet(10, 5), Err(SliceErr::OutOfBounds));
    assert_eq!(st.open_facet(0, 21), Err(SliceErr::OutOfBounds));
    assert_eq!(st.open_facet(2, 10), Err(SliceErr::NonBoundary));
    assert_eq!(st.open_facet(0, 7), Err(SliceErr::NonBoundary));
    assert_eq!(st.subslice_facet(f1, 1, 5), Err(SliceErr::NonBoundary));

    assert!(
        !st.try_mutate_backing(b"mutated".to_vec())
            .map_err(|_| "m")?
    );
    assert_eq!(st.bytes, text.as_bytes());
    assert!(st.close_facet() && st.close_facet() && st.rc == 1);
    assert!(
        st.try_mutate_backing(b"safe-unique".to_vec())
            .map_err(|_| "m2")?
    );
    assert_eq!(st.bytes, b"safe-unique");
    Ok(())
}

#[test]
fn pmu_utf8_readfacet_slice_1x_to_8x_scaling() -> TestRes {
    let slice_rep = check_scaling(
        "utf8_slice_view_o1_compose_4k_to_32k",
        4096,
        RUNS,
        build_mixed_utf8_buf,
        |buf| {
            let root = SliceView {
                buf_id: 1,
                lo: 0,
                hi: buf.len(),
            };
            let mid = (buf.len() / 20) * 10;
            let v = root
                .slice_checked(buf, 10, mid + 20)
                .ok()
                .and_then(|v| v.slice_checked(buf, 10, 20).ok());
            black_box(v.map_or(0, |v| v.lo ^ v.hi))
        },
    )?;
    assert_const_report("utf8_slice_view_o1_compose_4k_to_32k", &slice_rep)?;

    let facet_rep = check_scaling(
        "readfacet_open_subslice_close_o1_4k_to_32k",
        4096,
        RUNS,
        |n| {
            RefCell::new(
                FacetState::new(42, build_mixed_utf8_buf(n), 4).unwrap_or_else(|_| unreachable!()),
            )
        },
        |cell| {
            let mut st = cell.borrow_mut();
            let hi = (st.bytes.len() / 10) * 10;
            let f = st
                .open_facet(10, hi - 10)
                .ok()
                .and_then(|f| st.subslice_facet(f, 0, 10).ok());
            let b0 = f.map_or(0, |f| st.read_bytes(f)[0]);
            let _ = (st.close_facet(), st.close_facet());
            black_box((b0, st.rc))
        },
    )?;
    assert_const_report("readfacet_open_subslice_close_o1_4k_to_32k", &facet_rep)?;

    let val_rep = check_scaling(
        "utf8_validate_and_boundary_scan_4k_to_32k",
        4096,
        RUNS,
        build_mixed_utf8_buf,
        |buf| {
            let ok = is_valid_utf8_bytes(buf);
            let bounds = (0..=buf.len()).filter(|&i| is_boundary_dec(buf, i)).count();
            black_box((ok, bounds))
        },
    )?;
    val_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("utf8_validate_and_boundary_scan_4k_to_32k", &val_rep)?;

    let cow_rep = check_scaling(
        "readfacet_cow_materialize_4k_to_32k",
        4096,
        RUNS,
        |n| {
            let mut st =
                FacetState::new(9, build_mixed_utf8_buf(n), 2).unwrap_or_else(|_| unreachable!());
            let hi = st.bytes.len();
            let f = st.open_facet(0, hi).unwrap_or_else(|_| unreachable!());
            (st, f)
        },
        |(st, f)| {
            let v = st.read_bytes(*f).to_vec();
            black_box((is_valid_utf8_bytes(&v), v))
        },
    )?;
    cow_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("readfacet_cow_materialize_4k_to_32k", &cow_rep)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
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

    let zero_rep = check_scaling(
        "neg_ctrl_zero_alloc",
        1024,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i as u64 | 1);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        zero_rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: CONST_HARD_LIMIT
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
