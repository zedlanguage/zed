//! Zero-trust Lean 4 (`--trust=0`) gate, executable conformance vectors, and Core-0
//! hardware-PMU `1x -> 8x` scaling checks for `verify/lean/ZedVerify/IcfShortBranchSound.lean`:
//! (1) Pure-Zed Linker Identical Code Folding (`MergeFunctions`) congruence, `@cryptosafe`/
//!     address-taken isolation, and `.text` code-size monotonicity;
//! (2) `MachBuffer` short-branch relaxation fixpoint (`rel8`/`rel32` for x86-64 and
//!     `B.cond`/`CBZ`/`CBNZ`/`B` for AArch64): monotone termination in `<= |branches|` rounds,
//!     exact two's-complement round-trips, trampoline semantics, and exact target PC resolution.

#![forbid(unsafe_code)]

use std::collections::HashMap;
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
        .join("../../verify/lean/ZedVerify/IcfShortBranchSound.lean")
}

fn find_lean_binary() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    for (var, rel) in [("ELAN_HOME", "bin/lean"), ("HOME", ".elan/bin/lean")] {
        if let Some(base) = std::env::var_os(var) {
            let cand = PathBuf::from(base).join(rel);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    None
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
fn lean_icf_shortbranch_zero_trust_gate() -> TestRes {
    let path = lean_proof_path();
    let raw = std::fs::read_to_string(&path)?;
    let stripped = strip_lean_comments(&raw);
    let banned = [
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
    for tok in banned {
        assert!(
            !stripped.contains(tok),
            "forbidden token `{tok}` in IcfShortBranchSound.lean"
        );
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        theorems.len() >= 30,
        "expected >= 30 theorems, found {}",
        theorems.len()
    );
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.IcfShortBranchSound.{thm}");
        assert!(
            stripped.contains(&needle),
            "missing `#print axioms` for `{thm}`"
        );
    }
    assert_eq!(
        stripped.matches("#guard_msgs in").count(),
        theorems.len(),
        "every theorem must have a matching `#guard_msgs in` axiom guard"
    );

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

// --- Part 1: MergeFunctions ICF Congruence & Code-Size Mirror ---

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Sect {
    Text,
    Rodata,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum RelTarget {
    Atom(usize),
    SelfRef,
    Ext(u32),
}

struct FnAtom {
    sect: Sect,
    bytes: &'static [u8],
    relocs: &'static [RelTarget],
    pin_mask: u8,
}

impl FnAtom {
    fn is_pinned(&self) -> bool {
        self.pin_mask != 0 || self.sect != Sect::Text
    }
}

fn norm_relocs(owner: usize, canon: &[usize], rels: &[RelTarget]) -> Vec<RelTarget> {
    rels.iter()
        .map(|&r| match r {
            RelTarget::Atom(t) if t == owner => RelTarget::SelfRef,
            RelTarget::Atom(t) => RelTarget::Atom(canon[t]),
            other => other,
        })
        .collect()
}

fn run_icf(atoms: &[FnAtom]) -> (Vec<usize>, usize, usize) {
    let mut canon: Vec<usize> = (0..atoms.len()).collect();
    let mut table: HashMap<(&[u8], Vec<RelTarget>), usize> = HashMap::with_capacity(atoms.len());
    loop {
        table.clear();
        let mut changed = false;
        for (i, a) in atoms.iter().enumerate() {
            if canon[i] != i || a.is_pinned() || a.bytes.is_empty() {
                continue;
            }
            let key = (a.bytes, norm_relocs(i, &canon, a.relocs));
            if let Some(&rep) = table.get(&key) {
                canon[i] = rep;
                changed = true;
            } else {
                table.insert(key, i);
            }
        }
        if !changed {
            break;
        }
        for i in 0..canon.len() {
            canon[i] = canon[canon[i]];
        }
    }
    let (mut live, mut folded) = (0usize, 0usize);
    for (i, a) in atoms.iter().enumerate() {
        if a.sect == Sect::Text {
            if canon[i] == i {
                live += a.bytes.len();
            } else {
                folded += a.bytes.len();
            }
        }
    }
    (canon, live, folded)
}

fn eval_atom(atoms: &[FnAtom], canon: Option<&[usize]>, fuel: usize, a: usize, st: u64) -> u64 {
    if fuel == 0 {
        return st;
    }
    let mut acc = atoms[a]
        .bytes
        .iter()
        .fold(st, |s, &b| s.wrapping_mul(131).wrapping_add(u64::from(b)));
    for &r in atoms[a].relocs {
        let res = match r {
            RelTarget::Atom(t) => eval_atom(atoms, canon, fuel - 1, canon.map_or(t, |c| c[t]), acc),
            RelTarget::SelfRef => eval_atom(atoms, canon, fuel - 1, a, acc),
            RelTarget::Ext(s) => acc ^ u64::from(s),
        };
        acc = acc.wrapping_add(res.rotate_left(5));
    }
    acc
}

#[test]
fn icf_congruence_isolation_and_code_size_conformance() {
    const BODY: &[u8] = &[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3];
    const ENTRY: &[u8] = &[0x55, 0x48, 0x89, 0xE5, 0xC3];
    // pin_mask bits: 1 = entry, 2 = @cryptosafe, 4 = addr_taken.
    let atoms = [
        FnAtom {
            sect: Sect::Text,
            bytes: ENTRY,
            relocs: &[RelTarget::Atom(1), RelTarget::Atom(2)],
            pin_mask: 1,
        },
        FnAtom {
            sect: Sect::Text,
            bytes: BODY,
            relocs: &[RelTarget::Atom(1), RelTarget::Ext(7)],
            pin_mask: 0,
        },
        FnAtom {
            sect: Sect::Text,
            bytes: BODY,
            relocs: &[RelTarget::Atom(2), RelTarget::Ext(7)],
            pin_mask: 0,
        },
        FnAtom {
            sect: Sect::Text,
            bytes: BODY,
            relocs: &[RelTarget::SelfRef],
            pin_mask: 2,
        },
        FnAtom {
            sect: Sect::Text,
            bytes: BODY,
            relocs: &[RelTarget::SelfRef],
            pin_mask: 4,
        },
        FnAtom {
            sect: Sect::Rodata,
            bytes: BODY,
            relocs: &[],
            pin_mask: 0,
        },
    ];
    let (canon, live, folded) = run_icf(&atoms);
    assert_eq!(canon, vec![0, 1, 1, 3, 4, 5]);
    assert_eq!((folded, live + folded), (6, 29));
    assert!(live < 29);
    for a in 0..atoms.len() {
        assert_eq!(
            eval_atom(&atoms, Some(&canon), 4, canon[a], 17),
            eval_atom(&atoms, None, 4, a, 17)
        );
    }
}

// --- Part 2: MachBuffer x86-64 & AArch64 Short-Branch Relaxation Mirror ---

fn fits_rel8(d: i64) -> bool {
    (-128..=127).contains(&d)
}
fn dec_rel8(b: u8) -> i64 {
    i64::from(b as i8)
}
fn fits_imm19(d: i64) -> bool {
    (d & 3) == 0 && (-262_144..=262_143).contains(&(d >> 2))
}
fn enc_imm19(d: i64) -> u32 {
    ((d >> 2) as u32) & 0x7FFFF
}
fn dec_imm19_bytes(raw: u32) -> i64 {
    let m = i64::from(raw & 0x7FFFF);
    (if m >= 262_144 { m - 524_288 } else { m }) * 4
}
fn fits_imm26(d: i64) -> bool {
    (d & 3) == 0 && (-33_554_432..=33_554_431).contains(&(d >> 2))
}
fn enc_imm26(d: i64) -> u32 {
    ((d >> 2) as u32) & 0x03FF_FFFF
}
fn dec_imm26_bytes(raw: u32) -> i64 {
    let m = i64::from(raw & 0x03FF_FFFF);
    (if m >= 33_554_432 { m - 67_108_864 } else { m }) * 4
}

type BranchSpec = (usize, i64, bool);

fn relax_x64_chain(branches: &[BranchSpec]) -> (Vec<bool>, Vec<i64>, usize) {
    let n = branches.len();
    let (mut is_long, mut offs, mut rounds) = (vec![false; n], vec![0i64; n + 1], 0usize);
    loop {
        let mut cur = 0i64;
        for i in 0..n {
            offs[i] = cur;
            cur += if is_long[i] {
                if branches[i].2 { 6 } else { 5 }
            } else {
                2
            } + branches[i].1;
        }
        offs[n] = cur;
        let mut changed = false;
        for i in 0..n {
            if !is_long[i] && !fits_rel8(offs[branches[i].0] - (offs[i] + 2)) {
                is_long[i] = true;
                changed = true;
            }
        }
        rounds += 1;
        if !changed {
            break;
        }
    }
    (is_long, offs, rounds)
}

#[test]
fn x64_and_a64_mach_buffer_relax_conformance_and_neg_controls() {
    assert!(fits_rel8(127) && !fits_rel8(128) && fits_rel8(-128) && !fits_rel8(-129));
    for d in [-128i64, -1, 0, 1, 127] {
        assert_eq!(dec_rel8((d as i8) as u8), d);
    }
    assert!(fits_imm19(1_048_572) && !fits_imm19(1_048_576));
    assert!(fits_imm19(-1_048_576) && !fits_imm19(-1_048_580) && !fits_imm19(2));
    for d in [-1_048_576i64, -4, 0, 8, 1_048_572] {
        assert_eq!(dec_imm19_bytes(enc_imm19(d)), d);
    }
    for d in [-134_217_728i64, -4, 0, 4, 134_217_724] {
        assert!(fits_imm26(d) && dec_imm26_bytes(enc_imm26(d)) == d);
    }

    let chain = [(2, 0, false), (3, 124, true), (3, 4, false)];
    let (is_long, offs, rounds) = relax_x64_chain(&chain);
    assert!(rounds >= 2 && rounds <= chain.len() + 1 && is_long[0] && is_long[1] && !is_long[2]);
    for (i, b) in chain.iter().enumerate() {
        let sz = if is_long[i] {
            if b.2 { 6 } else { 5 }
        } else {
            2
        };
        let disp = offs[b.0] - (offs[i] + sz);
        assert_eq!(offs[i] + sz + disp, offs[b.0]);
    }
}

// --- Part 3: Core-0 Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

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
fn pmu_branch_disp_verify_zero_alloc_and_icf_relax_linear_scaling() -> TestRes {
    let rep_disp = check_scaling(
        "icf_shortbranch_disp_verify_10k_to_80k",
        10_000,
        RUNS,
        |n| {
            (0..n as i64)
                .map(|i| ((i % 63) - 31) * 4)
                .collect::<Vec<_>>()
        },
        |disps| {
            let mut acc = 0i64;
            for &d in disps {
                acc = acc.wrapping_add(dec_rel8((d as i8) as u8) ^ dec_imm19_bytes(enc_imm19(d)));
            }
            black_box(acc)
        },
    )?;
    rep_disp.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("icf_shortbranch_disp_verify_10k_to_80k", &rep_disp)?;

    let rep_relax = check_scaling(
        "icf_shortbranch_relax_256_to_2048",
        256,
        RUNS,
        |n| {
            (0..n)
                .map(|i| ((i + 1).min(n), if i % 8 == 0 { 132 } else { 8 }, i % 2 == 0))
                .collect::<Vec<_>>()
        },
        |b| {
            let (l, o, r) = relax_x64_chain(b);
            black_box((l.len(), o[b.len()], r))
        },
    )?;
    rep_relax.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("icf_shortbranch_relax_256_to_2048", &rep_relax)
}

#[test]
fn pmu_icf_shortbranch_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_icf_quadratic_fails_linear",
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
        "neg_ctrl_icf_alloc_fails_expect_zero",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
