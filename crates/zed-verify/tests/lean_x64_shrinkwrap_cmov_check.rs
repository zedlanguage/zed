//! Zero-trust Lean 4 (`--trust=0`) gate, executable Rust mirror conformance,
//! and Core-0 hardware-PMU `1x -> 8x` scaling + fail-closed negative controls
//! for `verify/lean/ZedVerify/X64ShrinkwrapCmov.lean` (Wave 5C-1 `#193`:
//! `zed/backend/x64_full/opt_shrinkwrap_cmov.zed`).

#![forbid(unsafe_code)]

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
const STLF_MAX_SLOTS: usize = 16;

fn resolve_lean_bin() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let home = std::env::var_os("HOME")?;
    [".elan/bin/lean", ".local/lean436/bin/lean"]
        .into_iter()
        .map(|rel| PathBuf::from(&home).join(rel))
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

#[test]
fn lean_x64_shrinkwrap_cmov_zero_trust_gate() -> TestRes {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../verify/lean/ZedVerify/X64ShrinkwrapCmov.lean");
    let raw = fs::read_to_string(&path)?;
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
        assert!(!stripped.contains(tok), "forbidden Lean token `{tok}`");
    }

    let theorems: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(theorems.len() >= 26, "expected >= 26 theorems");
    for thm in &theorems {
        let needle = format!("#print axioms ZedVerify.X64ShrinkwrapCmov.{thm}");
        assert!(stripped.contains(&needle), "missing axiom guard `{thm}`");
    }
    assert_eq!(stripped.matches("#guard_msgs in").count(), theorems.len());

    let lean_bin = resolve_lean_bin().ok_or("lean binary not found")?;
    let out = Command::new(&lean_bin)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&path)
        .output()?;
    assert!(
        out.status.success(),
        "lean --trust=0 failed:\n{}",
        String::from_utf8_lossy(&out.stderr),
    );
    Ok(())
}

// --- Part 1: Early-Return Shrink-Wrapping Mirror ---

#[derive(Clone, Debug, PartialEq, Eq)]
struct FrameState {
    rax: i64,
    rsp: i64,
    callee: [i64; 6],
    stack: Vec<i64>,
}

fn prologue(n: i64, rs: &[usize], mut s: FrameState) -> FrameState {
    for &r in rs {
        s.rsp -= 8;
        s.stack.push(s.callee[r]);
    }
    s.rsp -= n;
    s
}

fn epilogue(n: i64, rs: &[usize], mut s: FrameState) -> FrameState {
    s.rsp += n;
    for &r in rs.iter().rev() {
        if let Some(v) = s.stack.pop() {
            (s.rsp, s.callee[r]) = (s.rsp + 8, v);
        }
    }
    s
}

// --- Part 2: General CMOV If-Conversion Mirror ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    Ok(i64),
    Trap(u8),
}

enum ArmExpr {
    Const(i64),
    Var(usize),
    Add(Box<ArmExpr>, Box<ArmExpr>),
    Sdiv(Box<ArmExpr>, Box<ArmExpr>),
    LoadMem(usize, usize),
}

fn is_pure_trap_free(e: &ArmExpr) -> bool {
    match e {
        ArmExpr::Const(_) | ArmExpr::Var(_) => true,
        ArmExpr::Add(a, b) => is_pure_trap_free(a) && is_pure_trap_free(b),
        ArmExpr::Sdiv(_, _) | ArmExpr::LoadMem(_, _) => false,
    }
}

fn eval_arm(env: &[i64], mem: &[i64], e: &ArmExpr) -> Outcome {
    match e {
        ArmExpr::Const(v) => Outcome::Ok(*v),
        ArmExpr::Var(id) => Outcome::Ok(env[*id]),
        ArmExpr::Add(a, b) => match (eval_arm(env, mem, a), eval_arm(env, mem, b)) {
            (Outcome::Ok(x), Outcome::Ok(y)) => Outcome::Ok(x.wrapping_add(y)),
            (Outcome::Trap(c), _) | (_, Outcome::Trap(c)) => Outcome::Trap(c),
        },
        ArmExpr::Sdiv(a, b) => match (eval_arm(env, mem, a), eval_arm(env, mem, b)) {
            (Outcome::Ok(_), Outcome::Ok(0)) => Outcome::Trap(1),
            (Outcome::Ok(x), Outcome::Ok(y)) => Outcome::Ok(x / y),
            (Outcome::Trap(c), _) | (_, Outcome::Trap(c)) => Outcome::Trap(c),
        },
        ArmExpr::LoadMem(idx, bound) if *idx < *bound => Outcome::Ok(mem[*idx]),
        ArmExpr::LoadMem(_, _) => Outcome::Trap(2),
    }
}

fn exec_cmov1(cond: bool, t: &ArmExpr, e: &ArmExpr, env: &[i64], mem: &[i64]) -> Outcome {
    match (eval_arm(env, mem, t), eval_arm(env, mem, e)) {
        (Outcome::Ok(vt), Outcome::Ok(ve)) => Outcome::Ok(if cond { vt } else { ve }),
        (Outcome::Trap(c), _) | (_, Outcome::Trap(c)) => Outcome::Trap(c),
    }
}

// --- Part 3 & 4: Pow2 Remainder + 16-Slot STLF Cache Mirror ---

fn dyn_urem_pow2(x: u64, d: u64) -> u64 {
    debug_assert!(d > 0);
    if (d & (d - 1)) == 0 {
        x & (d - 1)
    } else {
        x % d
    }
}

#[derive(Clone, Copy)]
struct StlfEntry {
    base: i64,
    off: i64,
    width: u8,
    val: i64,
    alias: i64,
}

#[derive(Default)]
struct StlfCache {
    entries: Vec<StlfEntry>,
}

fn store_conflicts(st: &StlfEntry, e: &StlfEntry) -> bool {
    if st.base < 0
        || e.base < 0
        || !matches!(st.width, 1 | 2 | 4 | 8)
        || !matches!(e.width, 1 | 2 | 4 | 8)
    {
        true
    } else if st.base == e.base {
        st.off < e.off + i64::from(e.width) && e.off < st.off + i64::from(st.width)
    } else {
        !(st.alias > 0 && e.alias > 0 && st.alias != e.alias)
    }
}

impl StlfCache {
    fn record_store(&mut self, base: i64, off: i64, width: u8, val: i64, alias: i64) {
        if base < 0 || !matches!(width, 1 | 2 | 4 | 8) {
            self.entries.clear();
            return;
        }
        let st = StlfEntry {
            base,
            off,
            width,
            val,
            alias,
        };
        self.entries.retain(|e| !store_conflicts(&st, e));
        if self.entries.len() >= STLF_MAX_SLOTS {
            self.entries.pop();
        }
        self.entries.insert(0, st);
    }

    fn lookup_load(&self, base: i64, off: i64, width: u8) -> Option<i64> {
        if base < 0 || !matches!(width, 1 | 2 | 4 | 8) {
            return None;
        }
        self.entries
            .iter()
            .find(|e| e.base == base && e.off == off && e.width == width)
            .map(|e| e.val)
    }
}

#[test]
fn rust_mirror_shrinkwrap_cmov_pow2_stlf_conformance_and_negatives() {
    let init = FrameState {
        rax: 0,
        rsp: 1024,
        callee: [11, 22, 33, 44, 55, 66],
        stack: vec![999],
    };
    let slow = |mut s: FrameState| {
        (s.callee[0], s.callee[2], s.rax) = (-1, -2, 777);
        s
    };
    for cond in [true, false] {
        let sw = if cond {
            FrameState {
                rax: 42,
                ..init.clone()
            }
        } else {
            epilogue(32, &[0, 2], slow(prologue(32, &[0, 2], init.clone())))
        };
        let mut p = prologue(32, &[0, 2], init.clone());
        if cond {
            p.rax = 42;
        } else {
            p = slow(p);
        }
        let uw = epilogue(32, &[0, 2], p);
        assert_eq!(sw, uw);
        assert_eq!(
            (sw.rsp, sw.callee, sw.stack),
            (init.rsp, init.callee, init.stack.clone())
        );
    }
    assert_ne!(
        epilogue(32, &[0, 2], prologue(16, &[0, 2], init.clone())).rsp,
        init.rsp
    );

    let (env, mem) = ([10i64, 25], [5i64; 16]);
    let pure_t = ArmExpr::Add(Box::new(ArmExpr::Var(0)), Box::new(ArmExpr::Const(7)));
    let pure_e = ArmExpr::Add(Box::new(ArmExpr::Var(1)), Box::new(ArmExpr::Const(-3)));
    assert!(is_pure_trap_free(&pure_t) && is_pure_trap_free(&pure_e));
    for cond in [true, false] {
        let br = eval_arm(&env, &mem, if cond { &pure_t } else { &pure_e });
        assert_eq!(exec_cmov1(cond, &pure_t, &pure_e, &env, &mem), br);
    }
    let trap_div = ArmExpr::Sdiv(Box::new(ArmExpr::Const(10)), Box::new(ArmExpr::Const(0)));
    let trap_oob = ArmExpr::LoadMem(100, 16);
    assert!(!is_pure_trap_free(&trap_div) && !is_pure_trap_free(&trap_oob));
    assert_ne!(
        exec_cmov1(true, &pure_t, &trap_div, &env, &mem),
        eval_arm(&env, &mem, &pure_t)
    );
    assert_ne!(
        exec_cmov1(false, &trap_oob, &pure_e, &env, &mem),
        eval_arm(&env, &mem, &pure_e)
    );

    for x in [0u64, 1, 7, 63, 64, 65, 1023, 1_000_003, u64::MAX] {
        for d in [1u64, 2, 3, 4, 6, 8, 15, 16, 64, 100, 1024, 1 << 20] {
            assert_eq!(dyn_urem_pow2(x, d), x % d);
        }
    }
    let (nx, nd) = (black_box(7u64), black_box(6u64));
    assert!(nx & (nd - 1) != nx % nd && nd & (nd - 1) != 0);

    let mut c = StlfCache::default();
    c.record_store(1, 0, 8, 42, 1);
    c.record_store(1, 0, 8, 84, 1);
    c.record_store(2, 0, 8, 99, 2);
    assert_eq!(
        (c.lookup_load(1, 0, 8), c.lookup_load(2, 0, 8)),
        (Some(84), Some(99))
    );
    c.record_store(1, 4, 4, 7, 1);
    assert_eq!(
        (c.lookup_load(1, 0, 8), c.lookup_load(1, 4, 4)),
        (None, Some(7))
    );
    c.record_store(3, 0, 8, 55, 0);
    assert_eq!(
        (c.lookup_load(1, 4, 4), c.lookup_load(2, 0, 8)),
        (None, None)
    );
    c.entries.clear();
    assert_eq!(c.lookup_load(3, 0, 8), None);
    for slot in 0..24i64 {
        c.record_store(1, slot * 8, 8, slot + 100, 1);
        assert!(c.entries.len() <= STLF_MAX_SLOTS);
    }
    assert_eq!(c.lookup_load(1, 23 * 8, 8), Some(123));
}

// --- Part 5: Core-0 Hardware-PMU 1x -> 8x Scaling & Negative Controls ---

fn log_report(label: &str, rep: &ScalingReport) {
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
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    log_report(label, rep);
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
    if rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!("{label}: bytes_ratio >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    Ok(())
}

#[test]
fn pmu_x64_shrinkwrap_cmov_1x_to_8x_scaling() -> TestRes {
    let rep_o1 = check_scaling(
        "x64_sw_cmov_fast_exit_o1",
        1024,
        RUNS,
        |n| n as u64,
        |&seed| {
            let mut acc = 0u64;
            for k in 0..8u64 {
                let d = 1u64 << ((seed + k) & 7);
                let rem = dyn_urem_pow2(seed.wrapping_mul(31).wrapping_add(k), d);
                acc = acc.wrapping_add(if (rem & 1) == 0 { rem + 3 } else { rem ^ 7 });
            }
            black_box(acc)
        },
    )?;
    log_report("x64_sw_cmov_fast_exit_o1", &rep_o1);
    rep_o1.assert_work(WorkExpectation::Sublinear {
        max_ratio: CONST_HARD_LIMIT,
    })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_cmov = check_scaling(
        "x64_cmov_pow2_rem_linear_4k_to_32k",
        4096,
        RUNS,
        |n| {
            (0..n as u64)
                .map(|i| i.wrapping_mul(17).wrapping_add(5))
                .collect::<Vec<_>>()
        },
        |xs| {
            let mut acc = 0u64;
            for (i, &v) in xs.iter().enumerate() {
                let d = 1u64 << ((i & 7) + 1);
                let r = dyn_urem_pow2(v, d);
                acc = acc.wrapping_add(if r < 8 {
                    v.wrapping_add(r)
                } else {
                    v.wrapping_sub(r)
                });
            }
            black_box(acc)
        },
    )?;
    rep_cmov.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("x64_cmov_pow2_rem_linear_4k_to_32k", &rep_cmov)?;

    let rep_stlf = check_scaling(
        "x64_stlf_16slot_stream_256_to_2048",
        256,
        RUNS,
        |n| n,
        |&n| {
            let mut cache = StlfCache::default();
            let mut out = Vec::with_capacity(n);
            for i in 0..n as i64 {
                let off = (i & 15) * 8;
                cache.record_store(1, off, 8, i * 3 + 1, 1);
                out.push(cache.lookup_load(1, off, 8).unwrap_or(-1));
            }
            black_box(out)
        },
    )?;
    rep_stlf.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("x64_stlf_16slot_stream_256_to_2048", &rep_stlf)
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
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
        |&n| black_box(vec![0u64; n]),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
