//! Wave O23: 4-way differential parity, soundness negative controls, and
//! `zed-benchkit` hardware-PMU `1x -> 8x` scaling for self-tail mutable
//! flat-vector LICM, preheader symbolic BCE (`Bound` + `Decr`), pointer-invariant
//! fast-path certification, and pure-`Int` push specialization.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig, SyntaxMode,
    compile_source, compile_source_with_mode, run_jit, verify_differential,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const HEAP_SIFT_PARITY_SRC: &str = r#"
local sift_up(h: [int], pos: int) -> [int] =
  if pos == 0 { h }
  else {
    p = (pos - 1) div 2;
    cv = h[pos] else #outOfBounds -> 0;
    pv = h[p] else #outOfBounds -> 0;
    if cv < pv {
      h1 = h.set(pos, pv) else #outOfBounds -> h;
      h2 = h1.set(p, cv) else #outOfBounds -> h1;
      sift_up(h2, p)
    } else { h }
  };

local sift_down(h: [int], sz: int, pos: int) -> [int] = {
  l = pos * 2 + 1;
  if l >= sz { h }
  else {
    r = l + 1;
    lv = h[l] else #outOfBounds -> 0;
    best = if r < sz {
      rv = h[r] else #outOfBounds -> 0;
      if rv < lv then r else l
    } else { l };
    pv = h[pos] else #outOfBounds -> 0;
    bv = h[best] else #outOfBounds -> 0;
    if bv < pv {
      h1 = h.set(pos, bv) else #outOfBounds -> h;
      h2 = h1.set(best, pv) else #outOfBounds -> h1;
      sift_down(h2, sz, best)
    } else { h }
  }
};

local push_n(h: [int], i: int, n: int) -> [int] =
  if i >= n { h }
  else {
    v = ((n - i) * 37 + 13) mod 997;
    h1 = h.push(v);
    h2 = sift_up(h1, i);
    push_n(h2, i + 1, n)
  };

local pop_sum(h: [int], sz: int, acc: int) -> int =
  if sz <= 0 { acc }
  else {
    top = h[0] else #outOfBounds -> 0;
    nsz = sz - 1;
    last = h[nsz] else #outOfBounds -> 0;
    h1 = h.set(0, last) else #outOfBounds -> h;
    h2 = sift_down(h1, nsz, 0);
    pop_sum(h2, nsz, acc * 3 + top)
  };

main() -> int = {
  h = push_n([], 0, 12);
  pop_sum(h, 12, 0)
};
"#;

const NEGATIVE_CONTROLS_SRC: &str = r#"
local sift_up_neg(h: [int], pos: int) -> [int] =
  if pos == 0 { h }
  else {
    p = (pos - 1) div 2;
    cv = h[pos] else #outOfBounds -> -1;
    pv = h[p] else #outOfBounds -> -1;
    if cv < pv {
      h1 = h.set(pos, pv) else #outOfBounds -> h;
      h2 = h1.set(p, cv) else #outOfBounds -> h1;
      sift_up_neg(h2, p)
    } else { h }
  };

local sift_down_neg(h: [int], sz: int, pos: int) -> [int] = {
  l = pos * 2 + 1;
  if l >= sz { h }
  else {
    lv = h[l] else #outOfBounds -> 9999;
    pv = h[pos] else #outOfBounds -> 9999;
    if lv < pv {
      h1 = h.set(pos, lv) else #outOfBounds -> h;
      h2 = h1.set(l, pv) else #outOfBounds -> h1;
      sift_down_neg(h2, sz, l)
    } else { h }
  }
};

local sum_arr(a: [int], i: int, n: int, acc: int) -> int =
  if i >= n { acc }
  else {
    v = a[i] else #outOfBounds -> 0;
    sum_arr(a, i + 1, n, acc + v)
  };

main() -> int = {
  orig = [50, 40, 30, 10];
  // 1. Shared (rc > 1) COW: orig must remain unmodified after sift_up_neg.
  up = sift_up_neg(orig, 3);
  // 2. OOB init_idx >= len: preheader BCE fails safely to slow path.
  oob1 = sift_up_neg([10, 20, 30], 99);
  // 3. OOB bound > len: preheader Bound BCE fails safely to slow path.
  oob2 = sift_down_neg([30, 10, 20], 99, 0);
  s_orig = sum_arr(orig, 0, 4, 0);
  s_up = sum_arr(up, 0, 4, 0);
  s_oob1 = sum_arr(oob1, 0, 3, 0);
  s_oob2 = sum_arr(oob2, 0, 3, 0);
  u0 = up[0] else #outOfBounds -> -1;
  o0 = orig[0] else #outOfBounds -> -1;
  o0 * 100000 + u0 * 1000 + s_orig + s_up + s_oob1 + s_oob2
};
"#;

const PMU_HEAP_BENCH_SRC: &str = r#"
sift_down_bench(h: [int], sz: int, pos: int) -> [int] = {
  l = pos * 2 + 1;
  if l >= sz { h }
  else {
    r = l + 1;
    lv = h[l] else #outOfBounds -> 0;
    best = if r < sz {
      rv = h[r] else #outOfBounds -> 0;
      if rv < lv then r else l
    } else { l };
    pv = h[pos] else #outOfBounds -> 0;
    bv = h[best] else #outOfBounds -> 0;
    if bv < pv {
      h1 = h.set(pos, bv) else #outOfBounds -> h;
      h2 = h1.set(best, pv) else #outOfBounds -> h1;
      sift_down_bench(h2, sz, best)
    } else { h }
  }
};

sift_rounds(h: [int], sz: int, rounds: int) -> [int] =
  if rounds <= 0 { h }
  else {
    h1 = h.set(0, 1000000 + rounds) else #outOfBounds -> h;
    h2 = sift_down_bench(h1, sz, 0);
    sift_rounds(h2, sz, rounds - 1)
  };

make_heap(n: int) -> [int] = loop i {
  initial .h: [int] = [];
  while i < n;
  h' = h.push(i);
}.h;

bench_inplace_sift(n: int) -> int = {
  h = make_heap(256);
  h2 = sift_rounds(h, 256, n);
  h2[0] else #outOfBounds -> -1
};

main() -> int = bench_inplace_sift(16);
"#;

fn assert_4way_parity(name: &str, src: &str, expected: &str) -> TestRes {
    let compiled = compile_source(&format!("{name}.zed"), src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "unexpected diagnostics for {name}:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "heap leak in {name}");

    let speed = verify_differential(name, src, &OracleConfig::default())?;
    let fast = verify_differential(
        &format!("{name}_fast"),
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert!(
        speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} bytes >= {}",
        speed.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert_eq!(speed.kernel_canonical, expected);
    assert_eq!(speed.jit_pre_pe_canonical, expected);
    assert_eq!(speed.jit_post_pe_canonical, expected);
    assert_eq!(speed.aot_canonical, expected);
    assert_eq!(fast.kernel_canonical, expected);
    assert_eq!(fast.aot_canonical, expected);
    Ok(())
}

fn compile_jit_entry(
    src: &str,
    entry: &str,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let cu = compile_source_with_mode(
        "o23_pmu.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(zed_driver::DiagFormat::Plain).into());
    }
    let res = cu.staged.residual.as_ref().ok_or("missing residual")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(entry))
        .map(|(id, _)| id)
        .ok_or("missing entry func")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}

#[test]
fn wave_o23_four_way_parity_heap_sift_and_negative_controls() -> TestRes {
    assert_4way_parity("wave_o23_heap_sift", HEAP_SIFT_PARITY_SRC, "int:18201598")?;
    assert_4way_parity(
        "wave_o23_negative_controls",
        NEGATIVE_CONTROLS_SRC,
        "int:5010380",
    )?;
    Ok(())
}

#[test]
fn wave_o23_pmu_scaling_1x_to_8x_inplace_and_push_and_neg_ctrl() -> TestRes {
    let (jit_sift, fid_sift) = compile_jit_entry(PMU_HEAP_BENCH_SRC, "bench_inplace_sift")?;
    let (jit_make, fid_make) = compile_jit_entry(PMU_HEAP_BENCH_SRC, "make_heap")?;

    // Warm up & verify zero leaks.
    let ctx = RefCell::new(RtContext::new(256));
    {
        let mut c = ctx.borrow_mut();
        let r_arg = OwnedWord::int(16);
        let out = jit_sift.call_func_owned(fid_sift, &mut c, &[&r_arg])?;
        c.heap.release(out)?;
        assert_eq!(c.heap.live_objects(), 0);
    }

    // 1. In-place self-tail sift_down loop: O(n) work, constant-sized heap (0 per-round allocs).
    let rep_sift = check_scaling(
        "wave_o23_inplace_sift_rounds",
        1_000,
        5,
        |n| n,
        |&n| {
            let mut c = ctx.borrow_mut();
            let rounds = OwnedWord::int(n as i64);
            let out = jit_sift
                .call_func_owned(fid_sift, &mut c, &[&rounds])
                .expect("bench_inplace_sift");
            let w = out.as_raw_word();
            c.heap.release(out).expect("release out");
            black_box(w)
        },
    )?;
    rep_sift.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep_sift.work_ratio <= PREFERRED_RATIO,
            "sift work_ratio={:.2}x",
            rep_sift.work_ratio
        );
    }

    // 2. Pure-Int flat push loop: O(n) work, MustAllocate.
    let rep_push = check_scaling(
        "wave_o23_flat_int_push",
        2_000,
        5,
        |n| n,
        |&n| {
            let mut c = ctx.borrow_mut();
            let sz = OwnedWord::int(n as i64);
            let h = jit_make
                .call_func_owned(fid_make, &mut c, &[&sz])
                .expect("make_heap");
            let w = h.as_raw_word();
            c.heap.release(h).expect("release h");
            black_box(w)
        },
    )?;
    rep_push.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_push.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep_push.work_ratio <= PREFERRED_RATIO,
            "push work_ratio={:.2}x",
            rep_push.work_ratio
        );
    }

    // 3. Negative control: quadratic work must fail WorkLimitExceeded.
    let neg = check_scaling(
        "wave_o23_negative_quadratic",
        256,
        5,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded negative control, got {neg:?}"
    );
    Ok(())
}

const LICM_INVARIANT_AND_EXIT_SRC: &str = r#"
local fill_dec(a: [int], pos: int) -> [int] =
  if pos > 0 {
    p = (pos - 1) div 2;
    cv = a[pos] else #outOfBounds -> 0;
    pv = a[p] else #outOfBounds -> 0;
    a1 = a.set(pos, pv + 1) else #outOfBounds -> a;
    a2 = a1.set(p, cv + 1) else #outOfBounds -> a1;
    fill_dec(a2, p)
  } else { a };

local keep_rec(x: [int], k: int) -> { arr: [int], k: int } = { .arr = x; .k = k; };

local exit_escape_get_set(n: int) -> int = {
  res = loop i {
    initial .a = [1, 2, 3, 4];
    initial .out = 0;
    if i >= n {
      p1 = keep_rec(a, 1);
      v0 = a[0] else #outOfBounds -> 0;
      a2 = a.set(0, v0 + 5) else #outOfBounds -> a;
      v1 = a2[0] else #outOfBounds -> 0;
      v2 = p1.arr[0] else #outOfBounds -> 0;
      a' = a2;
      out' = v0 + v1 + v2;
      break;
    } else {
      a' = a.set(i mod 4, i + 10) else #outOfBounds -> a;
    }
  };
  res.out
};

local union_loop(flag: bool) -> int = {
  u: [int] | int = if flag then [10, 20, 30] else 7;
  res = loop i {
    while i < 3;
    initial .x = u;
    x' = if x is int { x + 1 } else { x };
  };
  rx = res.x;
  if rx is int { rx } else { 30 }
};

main() -> int = {
  a0 = fill_dec([10, 20, 30, 40, 50], 4);
  s0 = (a0[0] else #outOfBounds -> 0) + (a0[4] else #outOfBounds -> 0);
  s1 = exit_escape_get_set(4);
  s2 = union_loop(true) + union_loop(false);
  s0 + s1 + s2
};
"#;

#[test]
fn wave_o23_licm_exit_escape_union_and_invariant_ok() -> TestRes {
    assert_4way_parity(
        "wave_o23_licm_inv_exit_union",
        LICM_INVARIANT_AND_EXIT_SRC,
        "int:113",
    )?;
    Ok(())
}
