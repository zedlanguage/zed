//! Zero-trust Lean 4 (`--trust=0`) verification, executable Rust mirror conformance,
//! and `zed-benchkit` Core-0 hardware-PMU `1x -> 8x` scaling checks for
//! `verify/lean/ZedVerify/UmpBytesMutBuilderSound.lean` (all 9 UMP-8 `Bytes` PrimOps).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::BTreeSet;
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
enum BytesErr {
    OutOfBounds,
}

fn shift_forward_loop(s: &mut [u8], src: usize, dst: usize, count: usize) {
    for i in 0..count {
        s[dst + i] = s[src + i];
    }
}

fn in_place_shift(s: &mut [u8], src: usize, dst: usize, count: usize) {
    if dst < src {
        shift_forward_loop(s, src, dst, count);
    } else if src < dst {
        for i in (0..count).rev() {
            s[dst + i] = s[src + i];
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct MutBytesBuf {
    buf_id: u64,
    rc: usize,
    len: usize,
    storage: Vec<u8>,
}

impl MutBytesBuf {
    fn with_cap(cap: usize) -> Self {
        let storage = vec![0u8; cap];
        Self {
            buf_id: 0,
            rc: 1,
            len: 0,
            storage,
        }
    }
    fn view(&self) -> &[u8] {
        &self.storage[..self.len]
    }
    fn push_bytes(&mut self, extra: &[u8]) {
        let needed = self.len + extra.len();
        if self.rc == 1 && needed <= self.storage.len() {
            self.storage[self.len..needed].copy_from_slice(extra);
            self.len = needed;
            return;
        }
        let cap = if self.rc == 1 {
            needed.max(self.storage.len().saturating_mul(2))
        } else {
            needed
        };
        let mut next = vec![0u8; cap];
        next[..self.len].copy_from_slice(self.view());
        next[self.len..needed].copy_from_slice(extra);
        (self.buf_id, self.rc, self.len, self.storage) = (self.buf_id + 1, 1, needed, next);
    }
    fn append_slice(&mut self, src: &Self, s: usize, e: usize) -> Result<(), BytesErr> {
        if s > e || e > src.len {
            return Err(BytesErr::OutOfBounds);
        }
        self.push_bytes(&src.view()[s..e]);
        Ok(())
    }
    fn set_at(&mut self, idx: usize, b: u8) -> Result<(), BytesErr> {
        if idx >= self.len {
            return Err(BytesErr::OutOfBounds);
        }
        if self.rc != 1 {
            (self.storage, self.buf_id, self.rc) = (self.view().to_vec(), self.buf_id + 1, 1);
        }
        self.storage[idx] = b;
        Ok(())
    }
    fn shift_range(&mut self, src: usize, dst: usize, count: usize) -> Result<(), BytesErr> {
        if src.checked_add(count).is_none_or(|e| e > self.len)
            || dst.checked_add(count).is_none_or(|e| e > self.len)
        {
            return Err(BytesErr::OutOfBounds);
        }
        if self.rc != 1 {
            (self.storage, self.buf_id, self.rc) = (self.view().to_vec(), self.buf_id + 1, 1);
        }
        in_place_shift(&mut self.storage[..self.len], src, dst, count);
        Ok(())
    }
    fn get_u32_le(&self, i: usize) -> Result<u32, BytesErr> {
        read_le::<4>(self.view(), i).map(u32::from_le_bytes)
    }
    fn get_u64_le(&self, i: usize) -> Result<u64, BytesErr> {
        read_le::<8>(self.view(), i).map(u64::from_le_bytes)
    }
}

fn read_le<const N: usize>(xs: &[u8], idx: usize) -> Result<[u8; N], BytesErr> {
    let end = idx.checked_add(N).ok_or(BytesErr::OutOfBounds)?;
    xs.get(idx..end)
        .and_then(|s| s.try_into().ok())
        .ok_or(BytesErr::OutOfBounds)
}

fn pure_shift_range(xs: &[u8], s: usize, d: usize, c: usize) -> Result<Vec<u8>, BytesErr> {
    let oob = s.checked_add(c).is_none_or(|e| e > xs.len())
        || d.checked_add(c).is_none_or(|e| e > xs.len());
    if oob {
        return Err(BytesErr::OutOfBounds);
    }
    Ok([&xs[..d], &xs[s..s + c], &xs[d + c..]].concat())
}

fn resolve_lean_cmd() -> Option<(PathBuf, Option<PathBuf>)> {
    if let Some(b) = std::env::var_os("LEAN_BIN")
        .map(PathBuf::from)
        .filter(|p| p.is_file())
    {
        return Some((b, None));
    }
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some((PathBuf::from("lean"), None));
    }
    let home = std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan"));
    [Some(PathBuf::from("/working_dir/.elan")), home]
        .into_iter()
        .flatten()
        .find_map(|e| {
            let b = e.join("bin/lean");
            b.is_file().then_some((b, Some(e)))
        })
}

fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut d) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        let pair = (b[i], b.get(i + 1).copied().unwrap_or(0));
        match (d, pair) {
            (_, (b'/', b'-')) => (d, i) = (d + 1, i + 2),
            (n, (b'-', b'/')) if n > 0 => (d, i) = (n - 1, i + 2),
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

fn forbidden_hits(src: &str) -> Vec<&'static str> {
    let s = strip_lean_comments(src);
    let mut hits = Vec::new();
    const BAD: &str = "sorry admit axiom unsafe opaque native_decide sorryAx Lean.ofReduceBool Lean.trustCompiler debug.skipKernelTC";
    for tok in s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')) {
        hits.extend(
            BAD.split_whitespace()
                .filter(|&b| tok == b || tok.strip_suffix(b).is_some_and(|p| p.ends_with('.'))),
        );
    }
    hits.extend(
        ["@[implemented_by", "@[extern", "partial def"]
            .into_iter()
            .filter(|p| s.contains(p)),
    );
    hits
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    let bad_w =
        !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO;
    if bad_w {
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!("[bench] note: {label} > {PREFERRED_RATIO:.2}x");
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
fn lean_ump8_bytes_builder_zero_trust_gate() -> TestRes {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/UmpBytesMutBuilderSound.lean");
    let raw = fs::read_to_string(&path)?;
    assert!(forbidden_hits(&raw).is_empty(), "forbidden Lean constructs");
    for bad in [
        "theorem b : False := by sorry",
        "axiom f : False",
        "partial def s : Nat := s",
        "@[implemented_by x] def f := 1",
        "@[extern \"c\"] def g : Nat := 0",
        "theorem t : True := by native_decide",
    ] {
        assert!(!forbidden_hits(bad).is_empty(), "missed `{bad}`");
    }

    let stripped = strip_lean_comments(&raw);
    let (mut theorems, mut guards) = (BTreeSet::new(), BTreeSet::new());
    for line in stripped.lines() {
        let t = line.trim();
        if let Some(name) = t
            .strip_prefix("theorem ")
            .and_then(|r| r.split_whitespace().next())
        {
            theorems.insert(format!("ZedVerify.UmpBytesMutBuilderSound.{name}"));
        }
        if let Some(pos) = t.find("#print axioms ")
            && let Some(name) = t[pos + "#print axioms ".len()..].split_whitespace().next()
        {
            guards.insert(name.to_owned());
        }
    }
    assert_eq!(theorems.len(), 24, "expected 24 public theorems");
    assert_eq!(theorems, guards, "1:1 #print axioms guard mismatch");
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    let (lean_bin, elan_home) = resolve_lean_cmd().ok_or("lean 4 binary not found")?;
    let mut cmd = Command::new(&lean_bin);
    if let Some(eh) = elan_home {
        cmd.env("ELAN_HOME", eh);
    }
    let out = cmd
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&path)
        .output()?;
    assert!(
        out.status.success(),
        "lean --trust=0 failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    Ok(())
}

#[test]
fn rust_mirror_le_roundtrip_and_bounds_conformance() -> TestRes {
    let u32s = [0u32, 1, 0xFF, 0x0102_0304, 0xDEAD_BEEF, u32::MAX];
    let u64s = [
        0u64,
        1,
        0xFF,
        0x0102_0304_0506_0708,
        0xCAFE_BABE_DEAD_BEEF,
        u64::MAX,
    ];
    let (mut rt, mut pure) = (MutBytesBuf::with_cap(128), Vec::<u8>::new());
    let (mut offs32, mut offs64) = (Vec::new(), Vec::new());

    for &v in &u32s {
        let off = rt.len;
        rt.push_bytes(&v.to_le_bytes());
        pure.extend_from_slice(&v.to_le_bytes());
        assert_eq!(
            (
                rt.get_u32_le(off),
                read_le::<4>(&pure, off).map(u32::from_le_bytes)
            ),
            (Ok(v), Ok(v))
        );
        offs32.push((off, v));
    }
    for &v in &u64s {
        let off = rt.len;
        rt.push_bytes(&v.to_le_bytes());
        pure.extend_from_slice(&v.to_le_bytes());
        assert_eq!(
            (
                rt.get_u64_le(off),
                read_le::<8>(&pure, off).map(u64::from_le_bytes)
            ),
            (Ok(v), Ok(v))
        );
        offs64.push((off, v));
    }
    assert_eq!((rt.buf_id, rt.storage.len(), rt.rc), (0, 128, 1));
    assert_eq!(rt.view(), pure.as_slice());
    assert!(offs32.iter().all(|&(o, v)| rt.get_u32_le(o) == Ok(v)));
    assert!(offs64.iter().all(|&(o, v)| rt.get_u64_le(o) == Ok(v)));
    for i in [rt.len - 3, usize::MAX - 1] {
        assert_eq!(rt.get_u32_le(i), Err(BytesErr::OutOfBounds));
    }
    for i in [rt.len - 7, usize::MAX - 3] {
        assert_eq!(rt.get_u64_le(i), Err(BytesErr::OutOfBounds));
    }
    Ok(())
}

#[test]
fn rust_mirror_shift_overlap_cow_and_alias_isolation() -> TestRes {
    let (mut rt, mut pure) = (MutBytesBuf::with_cap(32), Vec::<u8>::new());
    for b in 1u8..=16u8 {
        rt.push_bytes(&[b]);
        pure.push(b);
    }
    let mut src = MutBytesBuf::with_cap(8);
    src.push_bytes(b"ABCDEFGH");
    assert_eq!(rt.append_slice(&src, 2, 6), Ok(()));
    pure.extend_from_slice(&b"ABCDEFGH"[2..6]);
    assert_eq!(rt.append_slice(&src, 5, 3), Err(BytesErr::OutOfBounds));
    assert_eq!(rt.append_slice(&src, 0, 9), Err(BytesErr::OutOfBounds));
    assert_eq!(rt.set_at(4, 0xEE), Ok(()));
    pure[4] = 0xEE;
    assert_eq!(rt.set_at(rt.len, 0), Err(BytesErr::OutOfBounds));

    for (s, d, c) in [
        (4, 1, 8),
        (1, 4, 8),
        (6, 6, 5),
        (0, 0, 0),
        (10, 2, 9),
        (2, 10, 9),
    ] {
        assert_eq!(rt.shift_range(s, d, c), Ok(()));
        pure = pure_shift_range(&pure, s, d, c).map_err(|_| "pure shift")?;
        assert_eq!(rt.view(), pure.as_slice());
        assert_eq!((rt.buf_id, rt.storage.len(), rt.rc), (0, 32, 1));
    }
    for (s, d, c) in [(rt.len - 2, 0, 3), (0, rt.len - 2, 3), (usize::MAX, 0, 1)] {
        assert_eq!(rt.shift_range(s, d, c), Err(BytesErr::OutOfBounds));
    }

    // Negative control: naive forward copy on overlapping src < dst corrupts data.
    let mut corrupt = vec![1u8, 2, 3, 4];
    shift_forward_loop(&mut corrupt, 0, 1, 3);
    assert_eq!(corrupt, vec![1, 1, 1, 1]);
    assert_ne!(
        corrupt,
        pure_shift_range(&[1, 2, 3, 4], 0, 1, 3).map_err(|_| "s")?
    );

    // Shared (rc > 1) CoW isolation across push, set_at, and shift_range.
    let mut alias = rt.clone();
    alias.rc = 2;
    let (snap, orig_id) = (alias.view().to_vec(), alias.buf_id);
    let (mut c_push, mut c_set, mut c_shift) = (alias.clone(), alias.clone(), alias.clone());
    c_push.push_bytes(&[0x99]);
    assert_eq!(c_set.set_at(0, 0x77), Ok(()));
    assert_eq!(c_shift.shift_range(0, 3, 6), Ok(()));
    for c in [&c_push, &c_set, &c_shift] {
        assert_ne!(c.buf_id, orig_id);
        assert_eq!((c.rc, alias.view()), (1, snap.as_slice()));
    }
    Ok(())
}

#[test]
fn pmu_ump8_bytes_builder_1x_to_8x_scaling() -> TestRes {
    let build_rep = check_scaling(
        "ump8_bytes_push_get_le",
        1024,
        RUNS,
        |n| n,
        |&n| {
            let (mut b, mut acc) = (MutBytesBuf::with_cap(n * 13), 0u64);
            for i in 0..n {
                b.push_bytes(&[(i & 0xFF) as u8]);
                let o32 = b.len;
                b.push_bytes(&(i as u32).to_le_bytes());
                let o64 = b.len;
                b.push_bytes(&(i as u64).wrapping_mul(0x9E37_79B9).to_le_bytes());
                acc ^= u64::from(b.get_u32_le(o32).unwrap_or(0)) ^ b.get_u64_le(o64).unwrap_or(0);
            }
            black_box((b.len, acc))
        },
    )?;
    build_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("ump8_bytes_push_get_le", &build_rep)?;

    let shift_rep = check_scaling(
        "ump8_bytes_shift_zero_alloc",
        4096,
        RUNS,
        |n| {
            let mut b = MutBytesBuf::with_cap(n + 64);
            b.storage[..n + 64].fill(0x5A);
            b.len = n + 64;
            (RefCell::new(b), n)
        },
        |(cell, n)| {
            let mut b = cell.borrow_mut();
            let _ = (b.shift_range(0, 16, *n), b.shift_range(16, 0, *n));
            for i in (0..*n).step_by(32) {
                let _ = b.set_at(i, (i & 0xFF) as u8);
            }
            black_box((b.get_u32_le(0).ok(), b.get_u64_le(*n).ok()))
        },
    )?;
    shift_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("ump8_bytes_shift_zero_alloc", &shift_rep)?;

    let get_rep = check_scaling(
        "ump8_bytes_get_le_const",
        1024,
        RUNS,
        |n| {
            let mut b = MutBytesBuf::with_cap(n + 16);
            b.storage[..n + 16].fill(0x3C);
            b.len = n + 16;
            (b, n)
        },
        |(b, n)| {
            black_box(u64::from(b.get_u32_le(*n).unwrap_or(0)) ^ b.get_u64_le(*n + 4).unwrap_or(0))
        },
    )?;
    get_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: CONST_HARD_LIMIT,
    })?;
    get_rep.assert_bytes(BytesExpectation::ExpectZero)?;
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
    Ok(())
}
