//! Differential 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! `live_objects() == 0`, `@cryptosafe` fail-closed guard, and `zed-benchkit` hardware-PMU
//! `1x -> 8x` scaling + negative controls for the general Levenshtein C-parity optimizations
//! (`ssa_fast_loop_opt*`, `ssa_fast_loop_2d*`, `ssa_fast_loop_2d_skew*`, `ssa_fast_loop_stack*`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

/// 2D Levenshtein DP covering stack 1D `init_row` (`<= 64`) and heap fallback (`> 64`),
/// 2D row-swapping ping-pong, skewed 2x unroll-and-jam (even & odd `m`), and `same_pure_expr`.
const LEV_2D_MULTI_SRC: &str = r#"
lev_pair(a: [int], b: [int]) -> int {
  m = a.len;
  n = b.len;
  if m == 0 { n } else if n == 0 { m } else {
    init_row = loop j {
      initial .row: [int] = [];
      while j <= n;
      row' = row.push(j);
    }.row;
    final_row = loop i {
      initial .row: [int] = init_row;
      while i < m;
      ai = a[i] else #outOfBounds -> 0;
      next = loop j {
        initial .out: [int] = [i + 1];
        initial .left: int = i + 1;
        while j < n;
        bj = b[j] else #outOfBounds -> 0;
        cost = if ai == bj then 0 else 1;
        diag = row[j] else #outOfBounds -> 0;
        up = row[j + 1] else #outOfBounds -> 0;
        v = min(min(up + 1, left + 1), diag + cost);
        left' = v;
        out' = out.push(v);
      };
      row' = next.out;
    }.row;
    final_row[n] else #outOfBounds -> 0
  }
}

make_seq(len: int[0..=200], seed: int[1..=100]) -> [int] = loop i {
  initial .out: [int] = [];
  while i < len;
  out' = out.push((i * 7 + seed) mod 5);
}.out;

run_even_odd_and_large() -> int {
  a8 = make_seq(8, 1);
  b8 = make_seq(8, 2);
  a9 = make_seq(9, 3);
  a1 = make_seq(1, 1);
  b1 = make_seq(1, 2);
  a70 = make_seq(4, 1);
  b70 = make_seq(70, 2);
  lev_pair(a8, b8) + lev_pair(a9, b8) * 100 + lev_pair(a1, b1) * 10000 + lev_pair(a70, b70)
}

main() -> int = run_even_odd_and_large();
"#;

/// `f64` 2D row-swapping DP (exercises `FlatF64` stack 1D + 2D ping-pong + skewed 2x)
/// plus a non-skewable 2D loop (uses `j` in value arithmetic -> single-row 2D fast path).
const F64_AND_NONSKEW_2D_SRC: &str = r#"
dp_f64(m: int[1..=32], n: int[2..=32]) -> int {
  init = loop j {
    initial .row: [f64] = [];
    while j <= n;
    row' = row.push(1.0);
  }.row;
  fin = loop i {
    initial .row: [f64] = init;
    while i < m;
    next = loop j {
      initial .out: [f64] = [0.5];
      initial .left: f64 = 0.5;
      while j < n;
      d = row[j] else #outOfBounds -> 0.0;
      u = row[j + 1] else #outOfBounds -> 0.0;
      v = (d + u + left) * 0.25;
      left' = v;
      out' = out.push(v);
    };
    row' = next.out;
  }.row;
  x = fin[n] else #outOfBounds -> 0.0;
  if x > 0.0 { 1 } else { 0 }
}

dp_non_skew(m: int[1..=16], n: int[2..=16]) -> int {
  init = loop j {
    initial .row: [int] = [];
    while j <= n;
    row' = row.push(j);
  }.row;
  fin = loop i {
    initial .row: [int] = init;
    while i < m;
    next = loop j {
      initial .out: [int] = [i];
      while j < n;
      d = row[j] else #outOfBounds -> 0;
      u = row[j + 1] else #outOfBounds -> 0;
      out' = out.push((d + u + j) mod 97);
    };
    row' = next.out;
  }.row;
  fin[n] else #outOfBounds -> 0
}

main() -> int = dp_f64(5, 8) * 1000 + dp_non_skew(5, 8);
"#;

/// `@cryptosafe` 2D DP must bypass data-dependent fast-loop versioning and stay 4-way identical.
const CRYPTOSAFE_2D_SRC: &str = r#"
@cryptosafe
cs_dp(a: [int], b: [int]) -> int {
  m = a.len;
  n = b.len;
  init_row = loop j {
    initial .row: [int] = [];
    while j <= n;
    row' = row.push(j);
  }.row;
  final_row = loop i {
    initial .row: [int] = init_row;
    while i < m;
    ai = a[i] else #outOfBounds -> 0;
    next = loop j {
      initial .out: [int] = [i + 1];
      initial .left: int = i + 1;
      while j < n;
      bj = b[j] else #outOfBounds -> 0;
      cost = if ai == bj then 0 else 1;
      diag = row[j] else #outOfBounds -> 0;
      up = row[j + 1] else #outOfBounds -> 0;
      v = min(min(up + 1, left + 1), diag + cost);
      left' = v;
      out' = out.push(v);
    };
    row' = next.out;
  }.row;
  final_row[n] else #outOfBounds -> 0
}
main() -> int = cs_dp([1, 2, 3, 4], [1, 3, 2, 4]);
"#;

/// Scaling harness: runs `lev_pair` `reps` times on fixed arrays (`n = 20` stack fast path
/// vs `n = 80` heap fallback).
const SCALE_LEV_SRC: &str = r#"
lev_pair(a: [int], b: [int]) -> int {
  m = a.len;
  n = b.len;
  if m == 0 { n } else if n == 0 { m } else {
    init_row = loop j {
      initial .row: [int] = [];
      while j <= n;
      row' = row.push(j);
    }.row;
    final_row = loop i {
      initial .row: [int] = init_row;
      while i < m;
      ai = a[i] else #outOfBounds -> 0;
      next = loop j {
        initial .out: [int] = [i + 1];
        initial .left: int = i + 1;
        while j < n;
        bj = b[j] else #outOfBounds -> 0;
        cost = if ai == bj then 0 else 1;
        diag = row[j] else #outOfBounds -> 0;
        up = row[j + 1] else #outOfBounds -> 0;
        v = min(min(up + 1, left + 1), diag + cost);
        left' = v;
        out' = out.push(v);
      };
      row' = next.out;
    }.row;
    final_row[n] else #outOfBounds -> 0
  }
}

bench_reps(a: [int], b: [int], reps: int[1..=2000]) -> int = loop k {
  initial total = 0;
  while k < reps;
  total' = total + lev_pair(a, b);
  total'
};

make_seq(len: int[1..=128], seed: int[1..=10]) -> [int] = loop i {
  initial .out: [int] = [];
  while i < len;
  out' = out.push((i * 3 + seed) mod 7);
}.out;

main() -> int = bench_reps(make_seq(12, 1), make_seq(12, 2), 2);
"#;

fn run_four_way_and_aot(src: &str, tag: &str) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert!(
        rep.kernel_canonical == rep.jit_pre_pe_canonical
            && rep.kernel_canonical == rep.jit_post_pe_canonical
            && rep.kernel_canonical == rep.aot_canonical,
        "[{tag}] 4-way mismatch: kernel={} pre={} post={} aot={}",
        rep.kernel_canonical,
        rep.jit_pre_pe_canonical,
        rep.jit_post_pe_canonical,
        rep.aot_canonical
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int")?;
    assert_eq!(
        format!("int:{val}"),
        rep.kernel_canonical,
        "[{tag}] JIT result != kernel"
    );
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin: PathBuf = std::env::temp_dir().join(format!(
        "zed_fast_loop_2d_beat_c_{tag}_{}_{seq}",
        std::process::id()
    ));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    let aot_out = String::from_utf8(run.stdout)?;
    assert_eq!(aot_out.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

#[test]
fn four_way_differential_parity_2d_skew_stack_f64_and_cryptosafe() -> TestRes {
    run_four_way_and_aot(LEV_2D_MULTI_SRC, "lev_2d_multi")?;
    run_four_way_and_aot(F64_AND_NONSKEW_2D_SRC, "f64_nonskew_2d")?;
    run_four_way_and_aot(CRYPTOSAFE_2D_SRC, "cryptosafe_2d")?;
    Ok(())
}

struct RepsFixture {
    reps: OwnedWord,
}

#[test]
fn hardware_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "scale_lev.zed",
        SCALE_LEV_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let make_sym = unit.interner.get("make_seq").ok_or("missing make_seq")?;
    let bench_sym = unit
        .interner
        .get("bench_reps")
        .ok_or("missing bench_reps")?;
    let rt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    let (a20, b20) = {
        let mut r = rt.borrow_mut();
        let a =
            jit.call_by_name_owned(make_sym, &mut r, &[&OwnedWord::int(20), &OwnedWord::int(1)])?;
        let b =
            jit.call_by_name_owned(make_sym, &mut r, &[&OwnedWord::int(20), &OwnedWord::int(2)])?;
        (a, b)
    };

    // 1. Positive control: 1x -> 8x linear scaling (`reps = 20 -> 160`) on 2D skewed stack fast path.
    let rep = check_scaling(
        "lev_2d_skew_stack_linear",
        20,
        5,
        |n| RepsFixture {
            reps: OwnedWord::int(n as i64),
        },
        |fx| {
            let mut r = rt.borrow_mut();
            let out = jit
                .call_by_name_owned(bench_sym, &mut r, &[&a20, &b20, &fx.reps])
                .expect("bench_reps call");
            let v = out
                .as_ref(&r.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            r.heap.release(out).expect("release");
            black_box(v)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "2D skew work ratio {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep.work_ratio
    );
    // With Loop-Result Record SROA + stack-1D init_row + 2D stack scratch, n <= 64 does ZERO heap allocs!
    rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 1b. Positive control (heap path, n = 70 > 64): linear work AND linear heap bytes (`MustAllocate`).
    let (a70, b70) = {
        let mut r = rt.borrow_mut();
        let a =
            jit.call_by_name_owned(make_sym, &mut r, &[&OwnedWord::int(8), &OwnedWord::int(1)])?;
        let b =
            jit.call_by_name_owned(make_sym, &mut r, &[&OwnedWord::int(70), &OwnedWord::int(2)])?;
        (a, b)
    };
    let rep_heap = check_scaling(
        "lev_2d_heap_fallback_linear",
        20,
        5,
        |n| RepsFixture {
            reps: OwnedWord::int(n as i64),
        },
        |fx| {
            let mut r = rt.borrow_mut();
            let out = jit
                .call_by_name_owned(bench_sym, &mut r, &[&a70, &b70, &fx.reps])
                .expect("bench_reps heap call");
            let v = out
                .as_ref(&r.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            r.heap.release(out).expect("release");
            black_box(v)
        },
    )?;
    rep_heap.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep_heap.work_ratio <= LINEAR_WORK_CAP,
        "2D heap work ratio {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep_heap.work_ratio
    );
    rep_heap.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_heap.bytes_ratio.unwrap_or(f64::INFINITY) <= LINEAR_WORK_CAP,
        "2D heap bytes ratio {:?} > {LINEAR_WORK_CAP:.2}x",
        rep_heap.bytes_ratio
    );
    {
        let mut r = rt.borrow_mut();
        r.heap.release(a70)?;
        r.heap.release(b70)?;
    }

    // 2. Negative control A: `ExpectZero` MUST fail with `UnexpectedAllocation` on allocating closure.
    let neg_alloc = check_scaling(
        "lev_2d_neg_expect_zero_fails_on_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Negative control B: `WorkExpectation::Linear` MUST fail on quadratic O(n^2) closure.
    let neg_quad = check_scaling(
        "lev_2d_neg_quadratic_fails_linear",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j));
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        Ok(rep_q) => {
            assert!(
                rep_q
                    .assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
                    .is_err()
            );
        }
        Err(other) => return Err(format!("unexpected quadratic control error: {other}").into()),
    }

    {
        let mut r = rt.borrow_mut();
        r.heap.release(a20)?;
        r.heap.release(b20)?;
        assert_eq!(r.heap.live_objects(), 0, "RC leak after scaling tests");
    }
    Ok(())
}

const BRANCH_MATRIX_SRC: &str = r#"
make_f64_seq(n: int[2..=64]) -> [f64] = loop i {
  initial .a: [f64] = [];
  while i < n;
  a' = a.push(1.5);
}.a;

// 1D FlatF64 shift-register loop with invariant f64 scalar + off>0 non-shift + non-iv idx.
f64_shift_1d(a: [f64], n: int[2..=64], k: f64) -> int {
  out = loop j {
    initial .res: [f64] = [0.0];
    while j < n - 1;
    x = a[j] else #outOfBounds -> 0.0;
    y = a[j + 1] else #outOfBounds -> 0.0;
    res' = res.push(x + y + k);
  }.res;
  off1 = loop j {
    initial .s: f64 = 0.0;
    while j < n - 1;
    y = a[j + 1] else #outOfBounds -> 0.0;
    s' = s + y;
  }.s;
  strided = loop j {
    initial .s: f64 = 0.0;
    while j < 4;
    y = a[j * 2] else #outOfBounds -> 0.0;
    s' = s + y;
  }.s;
  v = out[n - 1] else #outOfBounds -> 0.0;
  if v + off1 + strided > 0.0 { 1 } else { 0 }
}

// 2D loop where outer reads a[i] & a[i+1] inside an if (Gamma alias) and inner reads b[j] & b[j+1] inside an if!
two_d_multi_ext_offsets(a: [int], b: [int], m: int[2..=16], n: int[2..=16]) -> int {
  init = loop j {
    initial .r: [int] = [];
    while j <= n;
    r' = r.push(j);
  }.r;
  fin = loop i {
    initial .row: [int] = init;
    while i < m - 1;
    ai = if m > 0 { (a[i] else #outOfBounds -> 0) + (a[i + 1] else #outOfBounds -> 0) } else { 0 };
    nxt = loop j {
      initial .cur: [int] = [i + 1];
      while j < n - 1;
      bj = if n > 0 { (b[j] else #outOfBounds -> 0) + (b[j + 1] else #outOfBounds -> 0) } else { 0 };
      r0 = row[j] else #outOfBounds -> 0;
      r1 = row[j + 1] else #outOfBounds -> 0;
      d1 = 1 + r1;
      d2 = 1 + r0;
      c = if d1 < d2 { d1 } else { d2 };
      cur' = cur.push(c + ((ai + bj) mod 2));
    }.cur;
    row' = nxt;
  }.row;
  fin[n - 1] else #outOfBounds -> 0
}

// Helper for Apply-in-outer rejection.
tiny_id(x: int) -> int = if x <= 0 { 1 } else { tiny_id(x - 1) + 1 };

// Extra 2D & Stack-1D rejection shapes covering remaining plan/inner/stack branches.
more_reject_shapes(a: [int], b: [int], n: int[2..=8]) -> int {
  m = n - 1;
  // Two inner Thetas in outer loop.
  r_two = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    t1 = loop j {
      initial .c: [int] = [i];
      while j < m;
      v = row[j] else #outOfBounds -> 0;
      c' = c.push(v);
    }.c;
    t2 = loop j {
      initial .c: [int] = [i];
      while j < m;
      v = t1[j] else #outOfBounds -> 0;
      c' = c.push(v);
    }.c;
    row' = t2;
  }.row;
  // Apply in outer loop.
  r_app = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    s = tiny_id(i);
    nxt = loop j {
      initial .c: [int] = [s];
      while j < m;
      v = row[j] else #outOfBounds -> 0;
      c' = c.push(v);
    }.c;
    row' = nxt;
  }.row;
  // Inner bound depends on outer iv (j < i + 1).
  r_tri = loop i {
    initial .row: [int] = [0, 1, 2, 3, 4];
    while i < m;
    nxt = loop j {
      initial .c: [int] = [i];
      while j < i;
      v = row[j] else #outOfBounds -> 0;
      c' = c.push(v);
    }.c;
    row' = nxt;
  }.row;
  // Bool seed elem + post-inner ArrayLen.
  r_bool = loop i {
    initial .row: [bool] = [true, false];
    while i < m;
    nxt = loop j {
      initial .c: [bool] = [true];
      while j < 1;
      v = row[j] else #outOfBounds -> false;
      c' = c.push(v);
    }.c;
    row' = nxt;
  }.row;
  // Inner loop with NO row[j] read (only b[j]).
  r_norow = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    nxt = loop j {
      initial .c: [int] = [i];
      while j < m;
      v = b[j] else #outOfBounds -> 0;
      c' = c.push(v);
    }.c;
    row' = nxt;
  }.row;
  // Outer reads row[i] directly.
  r_orow = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    ri = row[i] else #outOfBounds -> 0;
    nxt = loop j {
      initial .c: [int] = [ri];
      while j < m;
      v = row[j] else #outOfBounds -> 0;
      c' = c.push(v);
    }.c;
    row' = nxt;
  }.row;
  // Stack-1D rejections: double push, ArrayGet inside push loop, bool push, push to other array.
  s_dbl = loop i {
    initial .r: [int] = [];
    while i < n;
    t = a.push(i);
    r' = r.push(t.len());
  }.r;
  s_app = loop i {
    initial .r: [int] = [];
    while i < n;
    r' = r.push(tiny_id(i));
  }.r;
  s_mk = loop i {
    initial .r: [int] = [];
    while i < n;
    r' = [i];
  }.r;
  // Inner ArraySet rejection (keeps single flat push on c) + outer Gamma(Apply) + post-inner ArrayLen.
  r_set = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    nxt = loop j {
      initial .c: [int] = [i];
      while j < m;
      v = row[j] else #outOfBounds -> 0;
      b2 = b.set(0, v) else #outOfBounds -> b;
      c' = c.push(v + (b2.len() mod 2));
    }.c;
    row' = nxt;
  }.row;
  r_gapp = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    s = if i > 0 { tiny_id(i) } else { 0 };
    nxt = loop j {
      initial .c: [int] = [s];
      while j < m;
      v = row[j] else #outOfBounds -> 0;
      c' = c.push(v);
    }.c;
    row' = nxt;
  }.row;
  r_post = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    nxt = loop j {
      initial .c: [int] = [i];
      while j < m;
      v = row[j] else #outOfBounds -> 0;
      c' = c.push(v);
    }.c;
    row' = if nxt.len() > 0 { nxt } else { row };
  }.row;
  s_get = loop i {
    initial .r: [int] = [];
    while i < n;
    v = a[i] else #outOfBounds -> 0;
    r' = r.push(v);
  }.r;
  s_bool = loop i {
    initial .r: [bool] = [];
    while i < n;
    r' = r.push(i > 0);
  }.r;
  s_other = loop i {
    initial .r: [int] = [];
    while i < n;
    r' = a.push(i);
  }.r;
  r_big = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    nxt = loop j {
      initial .c: [int] = [i];
      while j < m;
      v = row[j] else #_ -> 0;
      t = if m > 0 {
        x0 = v + 1; x1 = x0 + 1; x2 = x1 + 1; x3 = x2 + 1; x4 = x3 + 1;
        x5 = x4 + 1; x6 = x5 + 1; x7 = x6 + 1; x8 = x7 + 1; x9 = x8 + 1;
        y0 = x9 + 1; y1 = y0 + 1; y2 = y1 + 1; y3 = y2 + 1; y4 = y3 + 1;
        y5 = y4 + 1; y6 = y5 + 1; y7 = y6 + 1; y8 = y7 + 1; y9 = y8 + 1;
        z0 = y9 + 1; z1 = z0 + 1; z2 = z1 + 1; z3 = z2 + 1; z4 = z3 + 1;
        z5 = z4 + 1; z6 = z5 + 1; z7 = z6 + 1; z8 = z7 + 1; z9 = z8 + 1;
        z9
      } else { v };
      c' = c.push(t);
    }.c;
    row' = nxt;
  }.row;
  r_tag = loop i {
    initial .row: [f64] = [0.0, 1.0, 2.0, 3.0];
    while i < m;
    _nxt = loop j {
      initial .c: [int] = [i];
      while j < m;
      v = row[j] else #_ -> 0.0;
      c' = c.push(if v > 0.0 { 1 } else { 0 });
    }.c;
    row' = [0.0, 1.0, 2.0, 3.0];
  }.row;
  s_two = r_two.len() + r_app.len() + r_tri.len() + r_bool.len() + r_norow.len() + r_orow.len();
  s_two + s_dbl.len() + s_app.len() + s_mk.len() + r_set.len() + r_gapp.len() + r_post.len() + s_get.len() + s_bool.len() + s_other.len() + r_big.len() + r_tag.len()
}

// 2D skewed loop with an extra carried scalar (carried_is_push_elem == false) + Gamma pre-node.
skew_extra_carried(a: [int], b: [int], m: int[2..=32], n: int[2..=32]) -> int {
  init = loop j {
    initial .r: [int] = [];
    while j <= n;
    r' = r.push(j);
  }.r;
  fin = loop i {
    initial .row: [int] = init;
    while i < m;
    ai = a[i] else #outOfBounds -> 0;
    bonus = if ai > 3 { 1 } else { 0 };
    nxt = loop j {
      initial .cur: [int] = [i + 1];
      initial .acc: int = bonus;
      while j < n;
      bj = b[j] else #outOfBounds -> 0;
      r0 = row[j] else #outOfBounds -> 0;
      r1 = row[j + 1] else #outOfBounds -> 0;
      cell = if ai == bj { r0 } else {
        d1 = r1 + 1;
        d2 = r0 + 1;
        if d1 < d2 { d1 } else { d2 }
      };
      cur' = cur.push(cell + (acc mod 2));
      acc' = acc + 1;
    }.cur;
    row' = nxt;
  }.row;
  fin[n] else #outOfBounds -> -1
}

// Stack-1D fast (n <= 64) + slow fallback (n > 64) + FlatF64 stack-1D.
stack_1d_paths(n: int[2..=128]) -> int {
  tmp = loop i {
    initial .r: [int] = [];
    while i < n;
    r' = r.push(i * 2);
  }.r;
  last = tmp[n - 1] else #outOfBounds -> 0;
  ftmp = loop i {
    initial .fr: [f64] = [];
    while i < 8;
    fr' = fr.push(2.0);
  }.fr;
  last + ftmp.len()
}

// 2D rejection shapes (2 mutable slots, inner iv0 != 0).
reject_2d_shapes(a: [int], n: int[2..=16]) -> int {
  m = n - 1;
  r1 = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    initial .extra: int = 0;
    while i < m;
    nxt = loop j {
      initial .cur: [int] = [i];
      while j < 3;
      v = row[j] else #outOfBounds -> 0;
      cur' = cur.push(v + 1);
    }.cur;
    row' = nxt;
    extra' = extra + 1;
  };
  r2 = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    nxt = loop {
      initial .cur: [int] = [i];
      initial .j: int = 1;
      while j < 3;
      v = row[j] else #outOfBounds -> 0;
      cur' = cur.push(v + 1);
      j' = j + 1;
    }.cur;
    row' = nxt;
  }.row;
  v1 = r1.row[2] else #outOfBounds -> 0;
  v2 = r2[2] else #outOfBounds -> 0;
  v3 = a[0] else #outOfBounds -> 0;
  v1 + v2 + v3 + r1.extra + n
}

// 1D fast loop with >8 invariant scalars (hits budget == 0) + ArraySet (hits has_array_set = true).
opt_budget_and_set(a: [int], n: int[2..=16], k0: int, k1: int, k2: int, k3: int, k4: int, k5: int, k6: int, k7: int, k8: int) -> int {
  s1 = loop j {
    initial .acc: int = 0;
    while j < n - 1;
    x = a[j] else #outOfBounds -> 0;
    y = a[j + 1] else #outOfBounds -> 0;
    t = if x > 0 { (x + k0) * (y + k1) + (x + k2) + (y + k3) + (x + k4) } else { (x + k5) + (y + k6) + (x + k7) + (y + k8) };
    acc' = acc + t;
  }.acc;
  b = loop j {
    initial .arr: [int] = a;
    while j < n - 1;
    x = a[j] else #outOfBounds -> 0;
    y = a[j + 1] else #outOfBounds -> 0;
    arr' = arr.set(j, x + y) else #outOfBounds -> arr;
  }.arr;
  s1 + (b[0] else #outOfBounds -> 0)
}

@fuel(500)
fueled_sum(a: [int], n: int[2..=16]) -> int | #fuelExhausted = loop i {
  initial .s: int = 0;
  while i < n;
  v = a[i] else #outOfBounds -> 0;
  s' = s + v;
}.s;

// Additional 2D plan/inner rejection shapes for coverage.
plan_reject_shapes(a: [int], b: [int], n: int[2..=16]) -> int {
  m = n - 1;
  // 1. Triangular inner bound (j < i) -> inner_bound_vid == outer_iv_pvid.
  r1 = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    nxt = loop j {
      initial .cur: [int] = [i];
      while j < i;
      v = row[j] else #outOfBounds -> 0;
      cur' = cur.push(v + 1);
    }.cur;
    row' = nxt;
  }.row;
  // 2. Inner non-simple induction (j + 2).
  r2 = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    nxt = loop {
      initial .cur: [int] = [i];
      initial .j: int = 0;
      while j < m;
      v = row[j] else #outOfBounds -> 0;
      cur' = cur.push(v + 1);
      j' = j + 2;
    }.cur;
    row' = nxt;
  }.row;
  // 3. Inner seed is not ArrayMake (seeded from a).
  r3 = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    nxt = loop j {
      initial .cur: [int] = a;
      while j < m;
      v = row[j] else #outOfBounds -> 0;
      cur' = cur.push(v + 1);
    }.cur;
    row' = nxt;
  }.row;
  // 4. Inner loop with default else arm + non-IV index row[0] and outer a[0].
  r4 = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    ai = a[0] else _ -> 0;
    nxt = loop j {
      initial .cur: [int] = [i + ai];
      while j < m;
      v = row[0] else _ -> 0;
      cur' = cur.push(v + 1);
    }.cur;
    row' = nxt;
  }.row;
  // 4b. Valid 2D loop with wildcard default else arm inside inner loop.
  r4b = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    ai = a[i] else _ -> 0;
    nxt = loop j {
      initial .cur: [int] = [i + ai];
      while j < m;
      v = row[j] else _ -> 0;
      u = b[j] else _ -> 0;
      cur' = cur.push(v + u);
    }.cur;
    row' = nxt;
  }.row;
  // 5. Post-inner ArrayGet node.
  r5 = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    nxt = loop j {
      initial .cur: [int] = [i];
      while j < m;
      v = row[j] else #outOfBounds -> 0;
      cur' = cur.push(v + 1);
    }.cur;
    tail = a[i] else #outOfBounds -> 0;
    row' = if tail >= 0 { nxt } else { nxt };
  }.row;
  // 6. Guarded inner theta with non-empty false branch.
  r6 = loop i {
    initial .row: [int] = [0, 1, 2, 3];
    while i < m;
    nxt = if m > 0 {
      loop j {
        initial .cur: [int] = [i];
        while j < m;
        v = row[j] else #outOfBounds -> 0;
        cur' = cur.push(v + 1);
      }.cur
    } else {
      [i, i + 1]
    };
    row' = nxt;
  }.row;
  (r1[0] else #outOfBounds -> 0) + (r2[0] else #outOfBounds -> 0)
    + (r3[0] else #outOfBounds -> 0) + (r4[0] else #outOfBounds -> 0) + (r4b[0] else #outOfBounds -> 0)
    + (r5[0] else #outOfBounds -> 0) + (r6[0] else #outOfBounds -> 0)
}

// Aliased stack-1D init_row: read init_row AFTER the 2D loop so Perceus retains it (rc == STACK_UNIQ_RC + 1).
// Soundness requires the 2D fast path NOT to overwrite init_row in-place when aliased.
aliased_init_row_2d(m: int[1..=16], n: int[2..=16]) -> int {
  init = loop j {
    initial .row: [int] = [];
    while j <= n;
    row' = row.push(j * 3 + 7);
  }.row;
  fin = loop i {
    initial .row: [int] = init;
    while i < m;
    next = loop j {
      initial .out: [int] = [i + 1];
      while j < n;
      d = row[j] else #outOfBounds -> 0;
      u = row[j + 1] else #outOfBounds -> 0;
      out' = out.push(d + u + 1);
    };
    row' = next.out;
  }.row;
  (init[0] else #outOfBounds -> -1)
    + (init[n] else #outOfBounds -> -1)
    + (fin[n] else #outOfBounds -> -1)
}

main() -> int {
  fa = make_f64_seq(12);
  fsum = f64_shift_1d(fa, 12, 0.5);
  a = loop i {
    initial .r: [int] = [];
    while i < 12;
    r' = r.push((i * 3) mod 7);
  }.r;
  b = loop i {
    initial .r: [int] = [];
    while i < 12;
    r' = r.push((i * 5) mod 7);
  }.r;
  sk = skew_extra_carried(a, b, 12, 12);
  s_fast = stack_1d_paths(16);
  s_slow = stack_1d_paths(80);
  rej = reject_2d_shapes(a, 4);
  m2 = two_d_multi_ext_offsets(a, b, 6, 6);
  mr = more_reject_shapes(a, b, 4);
  fl = fueled_sum(a, 6) else #fuelExhausted -> 0;
  ob = opt_budget_and_set(a, 6, 1, 2, 3, 4, 5, 6, 7, 8, 9);
  pr = plan_reject_shapes(a, b, 4);
  al = aliased_init_row_2d(5, 8);
  sk + s_fast + s_slow + rej + fsum + m2 + mr + fl + ob + pr + al
}
"#;

#[test]
fn fast_loop_beat_c_branch_matrix() -> TestRes {
    run_four_way_and_aot(BRANCH_MATRIX_SRC, "branch_matrix")
}
