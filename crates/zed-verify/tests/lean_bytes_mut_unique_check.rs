//! Zero-trust Lean 4 (`--trust=0`) verification, executable Rust mirror conformance,
//! and `zed-benchkit` hardware-PMU `1x -> 8x` scaling tests for
//! `verify/lean/ZedVerify/BytesMutUnique.lean`.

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
const SMALL_INLINE_CAP: usize = 14;
const CONST_HARD_LIMIT: f64 = 1.5;

#[derive(Clone, Debug, PartialEq, Eq)]
enum BytesErr {
    OutOfBounds,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct MutBytesBuf {
    rc: usize,
    len: usize,
    storage: Vec<u8>,
}

impl MutBytesBuf {
    fn with_cap(cap: usize) -> Self {
        Self {
            rc: 1,
            len: 0,
            storage: vec![0u8; cap],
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
        (self.rc, self.len, self.storage) = (1, needed, next);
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
            (self.storage, self.rc) = (self.view().to_vec(), 1);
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
            (self.storage, self.rc) = (self.view().to_vec(), 1);
        }
        self.storage.copy_within(src..src + count, dst);
        Ok(())
    }
}

fn pure_shift_range(xs: &[u8], s: usize, d: usize, c: usize) -> Result<Vec<u8>, BytesErr> {
    if s.checked_add(c).is_none_or(|e| e > xs.len())
        || d.checked_add(c).is_none_or(|e| e > xs.len())
    {
        return Err(BytesErr::OutOfBounds);
    }
    Ok([&xs[..d], &xs[s..s + c], &xs[d + c..]].concat())
}

#[derive(Clone, Debug, Default)]
struct RevBytesWriter {
    chunks: Vec<Vec<u8>>,
    head_buf: [u8; SMALL_INLINE_CAP],
    head_len: usize,
    head_heap: Vec<u8>,
    len: usize,
}

impl RevBytesWriter {
    fn head_slice(&self) -> &[u8] {
        if self.head_heap.is_empty() {
            &self.head_buf[..self.head_len]
        } else {
            &self.head_heap
        }
    }
    fn put_bytes(&mut self, bs: &[u8]) {
        if bs.is_empty() {
            return;
        }
        let hlen = self.head_slice().len();
        if self.head_heap.is_empty() && hlen + bs.len() <= SMALL_INLINE_CAP {
            self.head_buf.copy_within(0..hlen, bs.len());
            self.head_buf[..bs.len()].copy_from_slice(bs);
            self.head_len = hlen + bs.len();
            self.len += bs.len();
            return;
        }
        if hlen > 0 {
            let flushed = if self.head_heap.is_empty() {
                self.head_buf[..self.head_len].to_vec()
            } else {
                std::mem::take(&mut self.head_heap)
            };
            self.chunks.push(flushed);
            self.head_len = 0;
        }
        if bs.len() <= SMALL_INLINE_CAP {
            self.head_buf[..bs.len()].copy_from_slice(bs);
            self.head_len = bs.len();
        } else {
            self.head_heap = bs.to_vec();
        }
        self.len += bs.len();
    }
    fn put_pb_varint(&mut self, n: u64) {
        let mut buf = [0u8; 10];
        let k = encode_pb_varint_into(n, &mut buf);
        self.put_bytes(&buf[..k]);
    }
    fn put_pb_len_head(&mut self, field_num: u64, payload_len: usize) {
        self.put_pb_varint(payload_len as u64);
        self.put_pb_varint((field_num << 3) | 2);
    }
    fn emit_pb_len_field(&mut self, field_num: u64, payload: &[u8]) {
        let mark = self.len;
        self.put_bytes(payload);
        self.put_pb_len_head(field_num, self.len - mark);
    }
    fn finish(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.len);
        out.extend_from_slice(self.head_slice());
        for c in self.chunks.iter().rev() {
            out.extend_from_slice(c);
        }
        out
    }
}

fn encode_pb_varint_into(mut n: u64, dst: &mut [u8; 10]) -> usize {
    let mut i = 0;
    loop {
        if n < 128 {
            dst[i] = n as u8;
            return i + 1;
        }
        dst[i] = ((n & 0x7F) as u8) | 0x80;
        n >>= 7;
        i += 1;
    }
}

fn fwd_pb_len_field(field_num: u64, payload: &[u8]) -> Vec<u8> {
    let (mut tb, mut lb) = ([0u8; 10], [0u8; 10]);
    let tn = encode_pb_varint_into((field_num << 3) | 2, &mut tb);
    let ln = encode_pb_varint_into(payload.len() as u64, &mut lb);
    let mut out = Vec::with_capacity(tn + ln + payload.len());
    out.extend_from_slice(&tb[..tn]);
    out.extend_from_slice(&lb[..ln]);
    out.extend_from_slice(payload);
    out
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
}

fn resolve_lean_bin() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let cand = PathBuf::from(std::env::var("HOME").ok()?).join(".elan/bin/lean");
    cand.is_file().then_some(cand)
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

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio,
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
fn lean_bytes_mut_unique_passes_zero_trust_and_hygiene_check() -> TestRes {
    let lean_path = repo_root().join("verify/lean/ZedVerify/BytesMutUnique.lean");
    let raw = fs::read_to_string(&lean_path)?;
    let stripped = strip_lean_comments(&raw);
    for bad in [
        "sorry",
        "admit",
        "axiom ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "implemented_by",
        "partial def",
    ] {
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
            raw.contains(&format!("#print axioms ZedVerify.BytesMutUnique.{thm}")),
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
        "lean --trust=0 failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

#[test]
fn rust_mirror_bytes_mut_unique_equiv_and_oob_preservation() -> TestRes {
    let (mut rt, mut pure) = (MutBytesBuf::with_cap(32), Vec::<u8>::new());
    rt.push_bytes(&[0xAA]);
    pure.push(0xAA);
    rt.push_bytes(&0x1122_3344u32.to_le_bytes());
    pure.extend_from_slice(&0x1122_3344u32.to_le_bytes());
    rt.push_bytes(&0x0102_0304_0506_0708u64.to_le_bytes());
    pure.extend_from_slice(&0x0102_0304_0506_0708u64.to_le_bytes());
    assert_eq!((rt.view(), rt.storage.len()), (pure.as_slice(), 32));

    let mut src = MutBytesBuf::with_cap(8);
    src.push_bytes(b"abcdefgh");
    assert_eq!(rt.append_slice(&src, 2, 6), Ok(()));
    pure.extend_from_slice(&b"abcdefgh"[2..6]);
    assert_eq!(rt.view(), pure.as_slice());
    assert_eq!(rt.append_slice(&src, 5, 3), Err(BytesErr::OutOfBounds));
    assert_eq!(rt.append_slice(&src, 0, 9), Err(BytesErr::OutOfBounds));

    assert_eq!(rt.set_at(3, 0xFE), Ok(()));
    pure[3] = 0xFE;
    assert_eq!(rt.view(), pure.as_slice());
    assert_eq!(rt.set_at(rt.len, 0x00), Err(BytesErr::OutOfBounds));

    for (s, d, c) in [(1, 4, 6), (5, 2, 7), (3, 3, 5), (0, 0, 0)] {
        assert_eq!(rt.shift_range(s, d, c), Ok(()));
        pure = pure_shift_range(&pure, s, d, c).map_err(|_| "shift")?;
        assert_eq!(rt.view(), pure.as_slice());
    }
    assert_eq!(rt.shift_range(rt.len - 2, 0, 3), Err(BytesErr::OutOfBounds));
    assert_eq!(
        pure_shift_range(&pure, pure.len() - 2, 0, 3),
        Err(BytesErr::OutOfBounds)
    );

    let mut shared = rt.clone();
    shared.rc = 2;
    let snap = shared.view().to_vec();
    shared.push_bytes(&[0x99]);
    assert_eq!(
        (rt.view(), shared.rc, shared.view()[shared.len - 1]),
        (snap.as_slice(), 1, 0x99)
    );
    Ok(())
}

#[test]
fn rust_mirror_rev_bytes_writer_pb_len_bit_exact_vs_two_pass() {
    for &sz in &[0usize, 1, 3, 13, 14, 15, 127, 128, 300, 16_384] {
        let payload: Vec<u8> = (0..sz).map(|i| (i.wrapping_mul(31) & 0xFF) as u8).collect();
        let mut w = RevBytesWriter::default();
        w.emit_pb_len_field(2, &payload);
        assert_eq!(w.finish(), fwd_pb_len_field(2, &payload), "size={sz}");
    }
    let (inner, tail) = (b"hello-nested-protobuf-payload", [0x08u8, 0x96, 0x01]);
    let mut w = RevBytesWriter::default();
    let mark = w.len;
    w.put_bytes(&tail);
    w.emit_pb_len_field(2, inner);
    w.put_pb_len_head(5, w.len - mark);
    let mut exp = fwd_pb_len_field(2, inner);
    exp.extend_from_slice(&tail);
    assert_eq!(w.finish(), fwd_pb_len_field(5, &exp));

    let mut bad = RevBytesWriter::default();
    bad.put_bytes(b"ABC");
    bad.put_pb_varint((1 << 3) | 2);
    bad.put_pb_varint(3);
    assert_ne!(bad.finish(), fwd_pb_len_field(1, b"ABC"));
}

#[test]
fn pmu_bytes_mut_unique_and_rev_writer_1x_to_8x_scaling() -> TestRes {
    let push_rep = check_scaling(
        "bytes_mut_unique_push_1k_to_8k",
        1024,
        RUNS,
        |n| n,
        |&n| {
            let mut b = MutBytesBuf::with_cap(n * 13);
            for i in 0..n {
                b.push_bytes(&[(i & 0xFF) as u8]);
                b.push_bytes(&(i as u32).to_le_bytes());
                b.push_bytes(&(i as u64).wrapping_mul(0x9E37_79B9).to_le_bytes());
            }
            black_box(b.len)
        },
    )?;
    push_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("bytes_mut_unique_push_1k_to_8k", &push_rep)?;

    let mut_rep = check_scaling(
        "bytes_mut_unique_set_shift_4k_to_32k",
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
            let _ = b.shift_range(0, 16, *n);
            for i in (0..*n).step_by(16) {
                let _ = b.set_at(i, (i & 0xFF) as u8);
            }
            black_box(b.storage[*n])
        },
    )?;
    mut_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("bytes_mut_unique_set_shift_4k_to_32k", &mut_rep)?;

    let rev_rep = check_scaling(
        "rev_bytes_writer_pb_len_256_to_2048",
        256,
        RUNS,
        |n| (n, [0x42u8; 64]),
        |&(n, ref rec)| {
            let mut w = RevBytesWriter::default();
            for i in 0..n {
                w.emit_pb_len_field(((i & 7) + 1) as u64, black_box(rec));
            }
            black_box(w.finish())
        },
    )?;
    rev_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("rev_bytes_writer_pb_len_256_to_2048", &rev_rep)?;

    let inline_rep = check_scaling(
        "rev_bytes_writer_small_inline_const",
        1024,
        RUNS,
        |n| n as u64,
        |&seed| {
            let mut w = RevBytesWriter::default();
            w.emit_pb_len_field((seed & 7) + 1, &[1, 2, 3, 4]);
            black_box(w.head_slice()[0])
        },
    )?;
    inline_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: CONST_HARD_LIMIT,
    })?;
    inline_rep.assert_bytes(BytesExpectation::ExpectZero)?;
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
