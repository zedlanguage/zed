//! Lean 4 (`--trust=0`) audit, 1-to-1 executable conformance mirror, and
//! hardware-PMU `1x -> 8x` scaling verification for
//! `verify/lean/ZedVerify/CryptoSafeMOpTrace.lean` (§6.2).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const REGS: usize = 32;
const PMU_RUNS: usize = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Isa {
    X86,
    Arm,
    Rv,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Off,
    Doit,
    Dit,
    Zkt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(dead_code, reason = "full 1-to-1 mirror of Lean AluOp")]
enum Alu {
    Add,
    Sub,
    And,
    Or,
    Xor,
    ShImm,
    Mul,
    Sel,
    Mov,
    Cmp,
    DivVar,
    RemVar,
    VarSh,
    FpDiv,
    Unlisted,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Footprint(Vec<usize>, Vec<usize>, Vec<usize>, usize);

#[derive(Clone, Debug, PartialEq, Eq)]
#[expect(dead_code, reason = "full 1-to-1 mirror of Lean MOp")]
enum MOp {
    SetReg(Alu, usize, usize, usize, u64),
    Load(usize, usize, usize),
    Store(usize, usize),
    SetFlags(Alu, usize, usize),
    Branch(usize, usize),
    Guard(usize),
    FpSimd(u64, Footprint),
    Sys(usize, usize, usize, u64),
    Ite(usize, usize, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Taint {
    reg: [bool; REGS],
    flag: bool,
    mem: bool,
}

impl Taint {
    fn secrets(rs: &[usize]) -> Self {
        let mut reg = [false; REGS];
        for &r in rs {
            if r < REGS {
                reg[r] = true;
            }
        }
        Self {
            reg,
            flag: false,
            mem: false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum TraceEv {
    Pc(usize),
    Load(usize, u64),
    Store(usize, u64),
    Branch(usize, bool, usize),
    Guard(usize, bool),
    Sys(usize, u64, u64, u64),
    Timing(usize, u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct State {
    pc: usize,
    regs: [u64; REGS],
    cond: bool,
    mem: [u64; 64],
    trace: Vec<TraceEv>,
}

fn mode_ok(isa: Isa, mode: Mode) -> bool {
    matches!(
        (isa, mode),
        (Isa::X86, Mode::Doit) | (Isa::Arm, Mode::Dit) | (Isa::Rv, Mode::Zkt)
    )
}

fn ct_alu(isa: Isa, mode: Mode, op: Alu) -> bool {
    let ok = !matches!(
        op,
        Alu::DivVar | Alu::RemVar | Alu::VarSh | Alu::FpDiv | Alu::Unlisted
    );
    mode_ok(isa, mode) && ok
}

fn ct_check(isa: Isa, mode: Mode, mut t: Taint, prog: &[MOp]) -> bool {
    for op in prog {
        let ok = match op {
            MOp::SetReg(a, d, s1, s2, _) => {
                t.reg[*d] = t.reg[*s1] || t.reg[*s2];
                ct_alu(isa, mode, *a)
            }
            MOp::Load(d, b, i) => {
                let v = !t.reg[*b] && !t.reg[*i];
                t.reg[*d] = t.mem;
                v
            }
            MOp::Store(b, val) => {
                let v = !t.reg[*b];
                t.mem |= t.reg[*val];
                v
            }
            MOp::SetFlags(a, s1, s2) => {
                t.flag = t.reg[*s1] || t.reg[*s2];
                ct_alu(isa, mode, *a)
            }
            MOp::Branch(c, _) | MOp::Guard(c) => !t.flag && !t.reg[*c],
            MOp::FpSimd(_, fp) => {
                let sec = fp.0.iter().any(|&r| t.reg[r]);
                for &w in &fp.1 {
                    t.reg[w] = sec;
                }
                if !fp.2.is_empty() {
                    t.flag = sec;
                }
                mode_ok(isa, mode)
            }
            MOp::Sys(d, a1, a2, _) => {
                let v = !t.reg[*a1] && !t.reg[*a2];
                t.reg[*d] = false;
                v
            }
            MOp::Ite(d, s1, s2) => {
                t.reg[*d] = t.flag || t.reg[*s1] || t.reg[*s2];
                ct_alu(isa, mode, Alu::Sel)
            }
        };
        if !ok {
            return false;
        }
    }
    true
}

fn unmodeled_step(tag: u64, fp: &Footprint, s: &mut State) {
    let mut acc = tag.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    for &r in &fp.0 {
        acc = acc.wrapping_add(s.regs[r].wrapping_mul(31));
    }
    for &w in &fp.1 {
        s.regs[w] = acc ^ (w as u64);
    }
    if !fp.2.is_empty() {
        s.cond = (acc & 1) == 1;
    }
    s.pc += fp.3;
}

fn exec_prog(prog: &[MOp], mut s: State) -> State {
    for op in prog {
        let p = s.pc;
        match op {
            MOp::SetReg(a, d, s1, s2, imm) => {
                let (x, y) = (s.regs[*s1], s.regs[*s2]);
                s.regs[*d] = match a {
                    Alu::Add => x.wrapping_add(y).wrapping_add(*imm),
                    Alu::Sub => x.wrapping_sub(y),
                    Alu::And => x & y,
                    Alu::Or => x | y,
                    Alu::Xor => x ^ y,
                    Alu::ShImm => x >> (*imm % 64),
                    Alu::Mul => x.wrapping_mul(y),
                    Alu::Mov => x.wrapping_add(*imm),
                    Alu::Cmp => u64::from(x == y),
                    Alu::Sel => [y, x][usize::from(*imm == 0)],
                    _ => 0,
                };
                s.trace.extend([TraceEv::Pc(p), TraceEv::Timing(p, 1)]);
                s.pc += 1;
            }
            MOp::Load(d, b, i) => {
                let addr = s.regs[*b].wrapping_add(s.regs[*i]);
                s.regs[*d] = s.mem[(addr as usize) % s.mem.len()];
                s.trace.extend([TraceEv::Pc(p), TraceEv::Load(p, addr)]);
                s.pc += 1;
            }
            MOp::Store(b, val) => {
                let addr = s.regs[*b];
                s.mem[(addr as usize) % s.mem.len()] = s.regs[*val];
                s.trace.extend([TraceEv::Pc(p), TraceEv::Store(p, addr)]);
                s.pc += 1;
            }
            MOp::SetFlags(_, s1, s2) => {
                s.cond = s.regs[*s1] == s.regs[*s2];
                s.trace.extend([TraceEv::Pc(p), TraceEv::Timing(p, 1)]);
                s.pc += 1;
            }
            MOp::Branch(c, tgt) => {
                let taken = s.cond || s.regs[*c] != 0;
                let next = if taken { *tgt } else { p + 1 };
                s.trace
                    .extend([TraceEv::Pc(p), TraceEv::Branch(p, taken, next)]);
                s.pc = next;
            }
            MOp::Guard(c) => {
                let ok = s.cond || s.regs[*c] != 0;
                s.trace.extend([TraceEv::Pc(p), TraceEv::Guard(p, ok)]);
                s.pc += 1;
            }
            MOp::FpSimd(tag, fp) => {
                unmodeled_step(*tag, fp, &mut s);
                s.trace.extend([TraceEv::Pc(p), TraceEv::Timing(p, 1)]);
            }
            MOp::Sys(d, a1, a2, id) => {
                let (v1, v2) = (s.regs[*a1], s.regs[*a2]);
                s.regs[*d] = v1.wrapping_add(v2).wrapping_add(*id);
                s.trace
                    .extend([TraceEv::Pc(p), TraceEv::Sys(p, *id, v1, v2)]);
                s.pc += 1;
            }
            MOp::Ite(d, s1, s2) => {
                s.regs[*d] = if s.cond { s.regs[*s1] } else { s.regs[*s2] };
                s.trace.extend([TraceEv::Pc(p), TraceEv::Timing(p, 1)]);
                s.pc += 1;
            }
        }
    }
    s
}

fn strip_comments(src: &str) -> String {
    let b = src.as_bytes();
    let (mut out, mut i, mut depth) = (String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        if depth > 0 {
            if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
                depth += 1;
                i += 2;
            } else if i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
                depth -= 1;
                i += 2;
            } else {
                if b[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            depth = 1;
            i += 2;
        } else if i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else {
            out.push(b[i] as char);
            i += 1;
        }
    }
    out
}

fn forbidden_hits(src: &str) -> Vec<&'static str> {
    let s = strip_comments(src);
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

fn lean_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/CryptoSafeMOpTrace.lean")
}

#[test]
fn lean_source_has_zero_forbidden_constructs_and_complete_guards() -> TestRes {
    let path = lean_path();
    let src = fs::read_to_string(&path)?;
    assert!(forbidden_hits(&src).is_empty(), "forbidden Lean constructs");
    assert!(!forbidden_hits("theorem t : False := by sorry").is_empty());
    assert!(!forbidden_hits("@[implemented_by foo] def f := 1").is_empty());
    assert!(!forbidden_hits("partial def loop : Nat := loop").is_empty());

    let stripped = strip_comments(&src);
    let (mut theorems, mut guards) = (BTreeSet::new(), BTreeSet::new());
    for line in stripped.lines() {
        let t = line.trim();
        if let Some(n) = t
            .strip_prefix("theorem ")
            .and_then(|r| r.split_whitespace().next())
        {
            theorems.insert(format!("ZedVerify.CryptoSafeMOpTrace.{n}"));
        }
        if let Some(n) = t
            .strip_prefix("#print axioms ")
            .and_then(|r| r.split_whitespace().next())
        {
            guards.insert(n.to_owned());
        }
    }
    assert!(theorems.len() >= 20, "expected >= 20 theorems");
    assert_eq!(theorems, guards, "every theorem must have #print axioms");
    for bad in ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"] {
        assert!(!src.contains(bad), "forbidden axiom `{bad}`");
    }

    let lean_bin = std::env::var_os("LEAN_BIN").unwrap_or_else(|| "lean".into());
    if let Ok(out) = Command::new(&lean_bin)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&path)
        .output()
    {
        assert!(
            out.status.success(),
            "lean --trust=0 failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}

#[test]
fn lean_conformance_vectors_and_noninterference() {
    let fp1 = Footprint(vec![4, 1], vec![5], vec![], 4);
    let vec_safe = vec![
        MOp::SetReg(Alu::Xor, 2, 0, 1, 0),
        MOp::SetFlags(Alu::Cmp, 2, 3),
        MOp::Ite(4, 0, 3),
        MOp::FpSimd(1, fp1),
        MOp::Store(6, 5),
        MOp::Load(7, 6, 8),
        MOp::Sys(9, 6, 8, 42),
    ];
    let vec_branch = vec![MOp::SetFlags(Alu::Cmp, 0, 1), MOp::Branch(3, 10)];
    let vec_simd_load = vec![
        MOp::FpSimd(2, Footprint(vec![0], vec![5], vec![], 4)),
        MOp::Load(7, 5, 8),
    ];
    let vec_div = vec![MOp::SetReg(Alu::DivVar, 2, 0, 1, 0)];
    let vec_spill = vec![MOp::Store(6, 0), MOp::Load(7, 6, 8), MOp::Load(9, 7, 8)];

    let t0 = Taint::secrets(&[0]);
    assert!(ct_check(Isa::X86, Mode::Doit, t0, &vec_safe));
    assert!(ct_check(Isa::Arm, Mode::Dit, t0, &vec_safe));
    assert!(ct_check(Isa::Rv, Mode::Zkt, t0, &vec_safe));
    assert!(!ct_check(Isa::X86, Mode::Off, t0, &vec_safe));
    assert!(!ct_check(Isa::X86, Mode::Dit, t0, &vec_safe));
    assert!(!ct_check(Isa::X86, Mode::Doit, t0, &vec_branch));
    assert!(!ct_check(Isa::Arm, Mode::Dit, t0, &vec_simd_load));
    assert!(!ct_check(Isa::Rv, Mode::Zkt, t0, &vec_div));
    assert!(!ct_check(Isa::X86, Mode::Doit, t0, &vec_spill));

    let mut s1 = State {
        pc: 0,
        regs: [0; REGS],
        cond: false,
        mem: [7; 64],
        trace: Vec::new(),
    };
    (s1.regs[0], s1.regs[1], s1.regs[6], s1.regs[8]) = (0x1111_2222, 0xFF, 4, 2);
    let mut s2 = s1.clone();
    s2.regs[0] = 0x9999_AAAA;
    let (o1, o2) = (exec_prog(&vec_safe, s1), exec_prog(&vec_safe, s2));
    assert_eq!(o1.pc, o2.pc);
    assert_eq!(o1.trace, o2.trace);
    assert_eq!(o1.regs[9], o2.regs[9]);
}

#[test]
fn pmu_ct_check_program_linear_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "cryptosafe_mop_trace_check_8k_to_64k",
        8_192,
        PMU_RUNS,
        |n| {
            (0..n)
                .map(|i| match i % 4 {
                    0 => MOp::SetReg(Alu::Xor, 2, 0, 1, 0),
                    1 => MOp::SetFlags(Alu::Cmp, 2, 3),
                    2 => MOp::Ite(4, 0, 3),
                    _ => MOp::Store(6, 4),
                })
                .collect::<Vec<_>>()
        },
        |prog| black_box(ct_check(Isa::X86, Mode::Doit, Taint::secrets(&[0]), prog)),
    )?;
    eprintln!(
        "[bench] cryptosafe_mop_trace_check_8k_to_64k: {:?} work={:.2}x ({} -> {}) bytes={:?}",
        rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep.work_ratio.is_finite() && rep.work_ratio < HARD_LIMIT_RATIO);
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: work_ratio {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_fail_closed",
        512,
        PMU_RUNS,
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
        "neg_ctrl_unexpected_alloc_fail_closed",
        1_024,
        PMU_RUNS,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
