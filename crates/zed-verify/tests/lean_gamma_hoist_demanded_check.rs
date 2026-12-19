//! Zero-trust Lean 4 (`--trust=0`) check, 1-to-1 executable conformance mirror,
//! and Core-0 hardware-PMU `1x -> 8x` verification for
//! `verify/lean/ZedVerify/GammaHoistDemandedSound.lean`
//! (`crates/zed-opt/src/{gamma_hoist_sink,demanded_bits*}.rs`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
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

fn lean_proof_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/GammaHoistDemandedSound.lean")
}

fn find_lean_binary() -> Option<(PathBuf, Option<PathBuf>)> {
    if let Some(bin) = std::env::var_os("LEAN_BIN").map(PathBuf::from)
        && bin.is_file()
    {
        return Some((bin, None));
    }
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some((PathBuf::from("lean"), None));
    }
    let shared_elan = PathBuf::from("/working_dir/.elan");
    let shared_lean = shared_elan.join("bin/lean");
    if shared_lean.is_file() {
        return Some((shared_lean, Some(shared_elan)));
    }
    let home = PathBuf::from(std::env::var_os("HOME")?);
    [
        "lean4/bin/lean",
        ".local/lean436/bin/lean",
        ".elan/bin/lean",
    ]
    .into_iter()
    .map(|rel| home.join(rel))
    .find(|cand| cand.is_file())
    .map(|p| (p, None))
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

fn forbidden_hits(src: &str) -> Vec<&'static str> {
    let s = strip_lean_comments(src);
    let mut hits = Vec::new();
    const BAD: &[&str] = &[
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "opaque",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "debug.skipKernelTC",
    ];
    for tok in s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')) {
        for &b in BAD {
            if tok == b || tok.strip_suffix(b).is_some_and(|p| p.ends_with('.')) {
                hits.push(b);
            }
        }
    }
    for pat in ["@[implemented_by", "@[extern", "partial def"] {
        if s.contains(pat) {
            hits.push(pat);
        }
    }
    hits
}

#[test]
fn lean_gamma_hoist_demanded_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
    assert!(forbidden_hits(&raw).is_empty(), "forbidden Lean constructs");
    for bad in [
        "theorem bad : False := by sorry",
        "axiom fake : False",
        "partial def spin : Nat := spin",
        "@[implemented_by foo] def f := 1",
    ] {
        assert!(!forbidden_hits(bad).is_empty());
    }
    let stripped = strip_lean_comments(&raw);
    let (mut theorems, mut guards) = (BTreeSet::new(), BTreeSet::new());
    for line in stripped.lines() {
        let t = line.trim();
        if let Some(name) = t
            .strip_prefix("theorem ")
            .and_then(|r| r.split_whitespace().next())
        {
            theorems.insert(format!("ZedVerify.GammaHoistDemandedSound.{name}"));
        }
        if let Some(pos) = t.find("#print axioms ")
            && let Some(name) = t[pos + "#print axioms ".len()..].split_whitespace().next()
        {
            guards.insert(name.to_owned());
        }
    }
    assert!(theorems.len() >= 23, "expected >= 23 theorems");
    assert_eq!(theorems, guards, "missing #print axioms guard");
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    let (lean, elan_home) = find_lean_binary().ok_or("lean 4 binary not found")?;
    let mut cmd = Command::new(&lean);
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

// --- Part 1 & 2: Gamma Hoist & Single-Branch Sink Mirror ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PrimOp {
    Add,
    Sub,
    Mul,
    BitAnd,
    BitOr,
    BitXor,
    Div,
    Mod,
    Shl,
    Shr,
    Effectful,
    SecretOp,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Domain(i128, i128);

fn total_pure(op: PrimOp, da: Option<Domain>, db: Option<Domain>) -> bool {
    match op {
        PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Mul
        | PrimOp::BitAnd
        | PrimOp::BitOr
        | PrimOp::BitXor => true,
        PrimOp::Div => db.is_some_and(|b| {
            (b.0 > 0 || b.1 < 0)
                && (b.0 > -1 || b.1 < -1 || da.is_some_and(|a| a.0 > i128::from(i64::MIN)))
        }),
        PrimOp::Mod => db.is_some_and(|b| b.0 >= 1),
        PrimOp::Shl | PrimOp::Shr => db.is_some_and(|b| b.0 >= 0 && b.1 <= 63),
        PrimOp::Effectful | PrimOp::SecretOp => false,
    }
}

fn eval_prim(op: PrimOp, a: i64, b: i64) -> Option<i64> {
    match op {
        PrimOp::Add => Some(a.wrapping_add(b)),
        PrimOp::Sub => Some(a.wrapping_sub(b)),
        PrimOp::Mul => Some(a.wrapping_mul(b)),
        PrimOp::BitAnd => Some(a & b),
        PrimOp::BitOr => Some(a | b),
        PrimOp::BitXor => Some(a ^ b),
        PrimOp::Div => (!(b == 0 || (a == i64::MIN && b == -1))).then(|| a.wrapping_div(b)),
        PrimOp::Mod => (b > 0).then(|| a.wrapping_rem(b)),
        PrimOp::Shl => (0..=63).contains(&b).then(|| a.wrapping_shl(b as u32)),
        PrimOp::Shr => (0..=63).contains(&b).then(|| a.wrapping_shr(b as u32)),
        PrimOp::Effectful | PrimOp::SecretOp => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BranchUse {
    Unused,
    Single(usize),
    Multi,
}

const fn merge_br(c: BranchUse, b: usize) -> BranchUse {
    match c {
        BranchUse::Unused => BranchUse::Single(b),
        BranchUse::Single(k) if k == b => BranchUse::Single(b),
        BranchUse::Single(_) | BranchUse::Multi => BranchUse::Multi,
    }
}

// --- Part 3: KnownBits & DemandedBits 64-Bit Mirror ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct KnownBits(u64, u64);

impl KnownBits {
    const fn sound(self, x: u64) -> bool {
        (self.0 & self.1) == 0 && (x & self.0) == 0 && (x & self.1) == self.1
    }
    const fn exact(self) -> Option<u64> {
        if (self.0 | self.1) == u64::MAX {
            Some(self.1)
        } else {
            None
        }
    }
    const fn bit_not(self) -> Self {
        Self(self.1, self.0)
    }
    const fn bit_and(self, o: Self) -> Self {
        Self(self.0 | o.0, self.1 & o.1)
    }
    const fn bit_or(self, o: Self) -> Self {
        Self(self.0 & o.0, self.1 | o.1)
    }
    const fn bit_xor(self, o: Self) -> Self {
        Self(
            (self.0 & o.0) | (self.1 & o.1),
            (self.0 & o.1) | (self.1 & o.0),
        )
    }
}

const fn low_mask(k: u32) -> u64 {
    if k >= 64 { u64::MAX } else { (1u64 << k) - 1 }
}

const fn demanded_ashr_mask(dem: u64, k: u32) -> u64 {
    let hi = if k != 0 && (dem & !(u64::MAX >> k)) != 0 {
        1u64 << 63
    } else {
        0
    };
    (dem << k) | hi
}

#[test]
fn gamma_hoist_sink_and_demanded_bits_conformance() {
    for op in [
        PrimOp::Add,
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
    ] {
        assert!(total_pure(op, None, None));
    }
    let min_p1 = Domain(i128::from(i64::MIN) + 1, 100);
    assert!(total_pure(PrimOp::Div, Some(min_p1), Some(Domain(-5, -1))));
    assert!(!total_pure(PrimOp::Div, None, None));
    assert!(!total_pure(
        PrimOp::Div,
        Some(Domain(i128::from(i64::MIN), 10)),
        Some(Domain(-1, -1))
    ));
    assert!(!total_pure(PrimOp::Mod, None, Some(Domain(0, 9))));
    assert!(total_pure(PrimOp::Mod, None, Some(Domain(1, 9))));
    assert!(total_pure(PrimOp::Shl, None, Some(Domain(0, 63))));
    assert!(!total_pure(PrimOp::Shr, None, Some(Domain(0, 64))));
    assert!(!total_pure(PrimOp::Effectful, None, None));
    assert!(!total_pure(PrimOp::SecretOp, None, None));
    assert_eq!(eval_prim(PrimOp::Div, i64::MIN, -1), None);
    assert_eq!(eval_prim(PrimOp::Div, 42, 0), None);
    assert_eq!(eval_prim(PrimOp::Mod, 42, 0), None);
    assert_eq!(eval_prim(PrimOp::Shl, 1, 64), None);

    assert_eq!(merge_br(BranchUse::Unused, 2), BranchUse::Single(2));
    assert_eq!(merge_br(BranchUse::Single(2), 2), BranchUse::Single(2));
    assert_eq!(merge_br(BranchUse::Single(2), 3), BranchUse::Multi);
    assert_eq!(merge_br(BranchUse::Multi, 0), BranchUse::Multi);

    let vals: [u64; 8] = [
        0,
        1,
        u64::MAX,
        i64::MIN as u64,
        i64::MAX as u64,
        0x5555_5555_5555_5555,
        0xAAAA_AAAA_AAAA_AAAA,
        0x0123_4567_89AB_CDEF,
    ];
    for &a in &vals {
        assert_eq!(a ^ a, 0);
        assert_eq!(!!a, a);
        for &b in &vals {
            let (m1, m2) = (0x00FF_00FF_FFFF_0F0Fu64, 0x0F0F_F0F0_00FF_FFFFu64);
            assert_eq!((a & m1) & m2, a & (m1 & m2));
            assert_eq!((a | m1) | m2, a | (m1 | m2));
            for k in [0u32, 1, 7, 16, 32, 63, 64] {
                let m = low_mask(k);
                assert_eq!(a.wrapping_add(b) & m, (a & m).wrapping_add(b & m) & m);
            }
            let ka = KnownBits(!a & 0x0F0F_0F0F_0F0F_0F0F, a & 0x0F0F_0F0F_0F0F_0F0F);
            let kb = KnownBits(!b & 0xF0F0_F0F0_F0F0_F0F0, b & 0xF0F0_F0F0_F0F0_F0F0);
            assert!(ka.sound(a) && kb.sound(b));
            assert!(ka.bit_not().sound(!a));
            assert!(ka.bit_and(kb).sound(a & b));
            assert!(ka.bit_or(kb).sound(a | b));
            assert!(ka.bit_xor(kb).sound(a ^ b));
            assert_eq!(KnownBits(!a, a).exact(), Some(a));
        }
        for c1 in [0u32, 3, 17, 31] {
            for c2 in [0u32, 5, 19, 32] {
                if c1 + c2 <= 63 {
                    assert_eq!((a << c1) << c2, a << (c1 + c2));
                    assert_eq!(((a as i64) >> c1) >> c2, (a as i64) >> (c1 + c2));
                }
            }
        }
    }
    // Negative control: non-contiguous mask does NOT distribute over addition
    assert_ne!(
        (1u64.wrapping_add(1)) & 2,
        ((1u64 & 2).wrapping_add(1u64 & 2)) & 2
    );
    for k in [0u32, 1, 7, 31, 63] {
        let (dem, a) = (0xF000_0000_00FF_00FFu64, 0x8123_4567_89AB_CDEFu64);
        let a_shl = (a & (dem >> k)) | (0xDEAD_BEEF_CAFE_BABE & !(dem >> k));
        assert_eq!((a << k) & dem, (a_shl << k) & dem);
        let am = demanded_ashr_mask(dem, k);
        let a_shr = (a & am) | (0xDEAD_BEEF_CAFE_BABE & !am);
        assert_eq!(
            (((a as i64) >> k) as u64) & dem,
            (((a_shr as i64) >> k) as u64) & dem
        );
    }
}

// --- Part 4: Core-0 Hardware-PMU 1x -> 8x Scaling & Fail-Closed Negative Controls ---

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
        return Err(format!("{label}: work_ratio {:.2}x out of range", rep.work_ratio).into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio {br:.2}x >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_demanded_bits_narrow_linear_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "demanded_bits_prop_10k_to_80k",
        10_000,
        RUNS,
        |n| n as u64,
        |&n| {
            let (mut acc, mut dem) = (0x0123_4567_89AB_CDEFu64, 0xFFFF_00FF_00FF_FFFFu64);
            for i in 0..n {
                let am = demanded_ashr_mask(dem, (i & 31) as u32);
                let ka = KnownBits(!acc & 0x0F0F_0F0F_0F0F_0F0F, acc & 0x0F0F_0F0F_0F0F_0F0F);
                let kb = KnownBits(!am & 0xF0F0_F0F0_F0F0_F0F0, am & 0xF0F0_F0F0_F0F0_F0F0);
                let ko = ka.bit_and(kb).bit_xor(ka.bit_or(kb));
                acc = acc.wrapping_add(ko.0 ^ ko.1 ^ am);
                dem = dem.rotate_left(3) ^ (i & low_mask(16));
            }
            black_box((acc, dem))
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("demanded_bits_prop_10k_to_80k", &rep)
}

#[test]
fn pmu_gamma_hoist_sink_linear_alloc_and_negative_controls() -> TestRes {
    let rep = check_scaling(
        "gamma_hoist_sink_plan_256_to_2048",
        256,
        RUNS,
        |n| {
            let ops = [PrimOp::Add, PrimOp::BitAnd, PrimOp::Div, PrimOp::Shl];
            (0..n)
                .map(|i| (ops[i % 4], i as i64, ((i % 31) + 1) as i64))
                .collect::<Vec<_>>()
        },
        |items| {
            let mut plan = Vec::with_capacity(items.len());
            let mut bu = BranchUse::Unused;
            for (idx, &(op, a, b)) in items.iter().enumerate() {
                let v = if total_pure(op, None, Some(Domain(1, 32))) {
                    eval_prim(op, a, b).unwrap_or(0)
                } else {
                    0
                };
                bu = merge_br(bu, idx & 1);
                plan.push(v);
            }
            black_box((plan.len(), plan.last().copied().unwrap_or(0), bu))
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("gamma_hoist_sink_plan_256_to_2048", &rep)?;

    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        256,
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
        256,
        RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
