//! Core-0 Hardware-PMU & 4-Way `< 1 MB` Stripped ELF Parity Suite for:
//! - Part A: Inline `FlatMap` `Int` + `#atom` + `SmallString` probe + `Theta` LICM + `@cryptosafe`.
//! - Part B: Unique `FlatMap` (`rc == 1`) in-place counter increment loop (`0 -> 0 B` heap).
//! - Part C: Counted `ArrayPush` preallocation (`FlatI64` + boxed `ObjTag::Array`) & `O(1)` allocs.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitArg, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_FLAT_MAP_AND_PUSH: &str = r#"
type LookupMap = Map(int | #alpha | #beta | #gamma | #delta | Utf8String, int);
type CounterMap = Map(int | #a | #b, int);

make_lookup_map() -> LookupMap = {
  0 -> 10, 1 -> 20, 2 -> 30, 3 -> 40,
  4 -> 50, 5 -> 60, 6 -> 70, 7 -> 80,
  #alpha -> 101, #beta -> 202, #gamma -> 303, #delta -> 404,
  "k0" -> 11, "k1" -> 22, "k2" -> 33, "k3" -> 44
};

bench_map_lookup(m: LookupMap, n: int[0..=200000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v1 = m[i mod 8] else #notFound -> 0;
  ak = if (i mod 2) == 0 { #alpha } else { #beta };
  v2 = m[ak] else #notFound -> 0;
  sk = if (i mod 2) == 0 { "k0" } else { "k1" };
  v3 = m[sk] else #notFound -> 0;
  hit = if m.contains(#gamma) && !m.contains(999) { 1 } else { 0 };
  acc' = (acc + v1 + v2 + v3 + hit) mod 1000003;
}.acc;

@cryptosafe
crypto_lookup(m: LookupMap, k: int) -> int = m[k] else #notFound -> -1;

make_counter_map() -> CounterMap = {
  0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0,
  #a -> 0, #b -> 0
};

bench_map_inc(m: CounterMap, n: int[0..=200000]) -> CounterMap = loop i {
  initial .cur = m;
  while i < n;
  k = i mod 4;
  v = cur[k] else #notFound -> 0;
  cur1 = cur.set(k, v + 1);
  ak = if (i mod 2) == 0 { #a } else { #b };
  av = cur1[ak] else #notFound -> 0;
  cur' = cur1.set(ak, av + 1);
}.cur;

sum_counter_map(m: CounterMap) -> int {
  a0 = m[0] else #notFound -> 0;
  a1 = m[1] else #notFound -> 0;
  a2 = m[2] else #notFound -> 0;
  a3 = m[3] else #notFound -> 0;
  aa = m[#a] else #notFound -> 0;
  ab = m[#b] else #notFound -> 0;
  a0 + a1 + a2 + a3 + aa + ab
}

bench_push_int(n: int[0..=100000]) -> int {
  arr = loop i {
    initial .out = [];
    while i < n;
    out' = out.push(i * 3 + 1);
  }.out;
  if arr.len > 0 {
    first = arr[0] else #outOfBounds -> 0;
    last = arr[arr.len - 1] else #outOfBounds -> 0;
    arr.len + first + last
  } else { 0 }
}

bench_push_boxed(n: int[0..=100000]) -> int {
  arr = loop i {
    initial .out = [];
    while i < n;
    tag = if (i mod 2) == 0 { "even" } else { "odd" };
    out' = out.push(tag);
  }.out;
  arr.len
}

bench_push_edge_cases() -> int {
  e0 = bench_push_int(0);
  b0 = bench_push_boxed(0);
  shared = [10, 20];
  p1 = shared.push(30);
  p2 = shared.push(40);
  e0 + b0 + shared.len + p1[2] + p2[2]
}

main() -> int {
  lm = make_lookup_map();
  r1 = bench_map_lookup(lm, 32);
  r2 = crypto_lookup(lm, 3) + crypto_lookup(lm, 99);
  cm = bench_map_inc(make_counter_map(), 32);
  r3 = sum_counter_map(cm);
  r4 = bench_push_int(32) + bench_push_boxed(32) + bench_push_edge_cases();
  r1 + r2 + r3 + r4
}
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn compile_jit(unit: &CompiledUnit, opt: bool) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: if opt { OptLevel::Speed } else { OptLevel::Fast },
            enable_proof_opts: opt,
        },
    )?)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

#[test]
fn flat_map_and_push_4way_differential_parity_and_stripped_elf() -> TestRes {
    verify_differential_with_mode(
        "perf_flat_map_push_4way",
        SRC_FLAT_MAP_AND_PUSH,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    Ok(())
}

#[test]
fn part_a_flat_map_lookup_int_atom_str_pmu_and_speedup() -> TestRes {
    let rel = compile_at("fmp_rel", SRC_FLAT_MAP_AND_PUSH, MiddleEndLevel::Release)?;
    let jit_rel = compile_jit(&rel, true)?;
    let off = compile_at("fmp_off", SRC_FLAT_MAP_AND_PUSH, MiddleEndLevel::Off)?;
    let jit_off = compile_jit(&off, false)?;

    let f_mk_rel = find_func(&rel, "make_lookup_map")?;
    let f_lu_rel = find_func(&rel, "bench_map_lookup")?;
    let f_cr_rel = find_func(&rel, "crypto_lookup")?;
    let f_mk_off = find_func(&off, "make_lookup_map")?;
    let f_lu_off = find_func(&off, "bench_map_lookup")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let map_rel = jit_rel.call_func_owned(f_mk_rel, &mut ctx, &[])?;
    let map_off = jit_off.call_func_owned(f_mk_off, &mut ctx, &[])?;

    let k3 = OwnedWord::int(3);
    let k99 = OwnedWord::int(99);
    let cr_hit = jit_rel.call_func_owned(f_cr_rel, &mut ctx, &[&map_rel, &k3])?;
    let cr_miss = jit_rel.call_func_owned(f_cr_rel, &mut ctx, &[&map_rel, &k99])?;
    assert_eq!(cr_hit.as_int(), Some(40));
    assert_eq!(cr_miss.as_int(), Some(-1));
    ctx.heap.release(cr_hit)?;
    ctx.heap.release(cr_miss)?;

    let small: usize = 512;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );
    let r_rel = jit_rel.call_func_owned(f_lu_rel, &mut ctx, &[&map_rel, &n_s])?;
    let r_off = jit_off.call_func_owned(f_lu_off, &mut ctx, &[&map_off, &n_s])?;
    assert_eq!(r_rel.as_int(), r_off.as_int());
    ctx.heap.release(r_rel)?;
    ctx.heap.release(r_off)?;

    let m_rel = check_scaling(
        "flat_map_lookup_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_rel
                .call_func_owned(f_lu_rel, &mut ctx, &[&map_rel, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let m_off = check_scaling(
        "flat_map_lookup_off_baseline",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_off
                .call_func_owned(f_lu_off, &mut ctx, &[&map_off, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    ctx.heap.release(map_rel)?;
    ctx.heap.release(map_off)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let speedup = m_off.work_large as f64 / m_rel.work_large.max(1) as f64;
    eprintln!(
        "[perf-flat-map-lookup] metric={:?} ratio={:.2}x ({}->{}) bytes={}->{} off/rel={:.2}x",
        m_rel.metric,
        m_rel.work_ratio,
        m_rel.work_small,
        m_rel.work_large,
        m_rel.bytes_small,
        m_rel.bytes_large,
        speedup,
    );
    m_rel.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(m_rel.work_ratio <= PREFERRED_RATIO);
    m_rel.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        speedup >= 1.5,
        "expected >= 1.5x lookup speedup vs --opt off, got {speedup:.2}x"
    );
    Ok(())
}

#[test]
fn part_b_flat_map_unique_counter_inc_pmu_zero_heap() -> TestRes {
    let rel = compile_at("fmi_rel", SRC_FLAT_MAP_AND_PUSH, MiddleEndLevel::Release)?;
    let jit_rel = compile_jit(&rel, true)?;
    let off = compile_at("fmi_off", SRC_FLAT_MAP_AND_PUSH, MiddleEndLevel::Off)?;
    let jit_off = compile_jit(&off, false)?;

    let f_mk_rel = find_func(&rel, "make_counter_map")?;
    let f_inc_rel = find_func(&rel, "bench_map_inc")?;
    let f_sum_rel = find_func(&rel, "sum_counter_map")?;
    let f_mk_off = find_func(&off, "make_counter_map")?;
    let f_inc_off = find_func(&off, "bench_map_inc")?;

    let ctx_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let map_rel = {
        let mut ctx = ctx_cell.borrow_mut();
        jit_rel.call_func_owned(f_mk_rel, &mut ctx, &[])?
    };
    let map_off = {
        let mut ctx = ctx_cell.borrow_mut();
        jit_off.call_func_owned(f_mk_off, &mut ctx, &[])?
    };

    let small: usize = 512;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );
    let slot_rel = RefCell::new(Some(map_rel));
    let m_rel = check_scaling(
        "flat_map_inc_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let mut ctx = ctx_cell.borrow_mut();
            let cur = slot_rel
                .borrow_mut()
                .take()
                .unwrap_or_else(|| OwnedWord::int(0));
            let mut args = [JitArg::Move(cur), JitArg::Borrow(arg)];
            let next = jit_rel
                .call_func_move(f_inc_rel, &mut ctx, &mut args)
                .unwrap_or_else(|_| OwnedWord::int(0));
            let raw = next.payload_bits();
            *slot_rel.borrow_mut() = Some(next);
            black_box(raw)
        },
    )?;

    let slot_off = RefCell::new(Some(map_off));
    let m_off = check_scaling(
        "flat_map_inc_off_baseline",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let mut ctx = ctx_cell.borrow_mut();
            let cur = slot_off
                .borrow_mut()
                .take()
                .unwrap_or_else(|| OwnedWord::int(0));
            let mut args = [JitArg::Move(cur), JitArg::Borrow(arg)];
            let next = jit_off
                .call_func_move(f_inc_off, &mut ctx, &mut args)
                .unwrap_or_else(|_| OwnedWord::int(0));
            let raw = next.payload_bits();
            *slot_off.borrow_mut() = Some(next);
            black_box(raw)
        },
    )?;

    {
        let mut ctx = ctx_cell.borrow_mut();
        if let Some(mr) = slot_rel.borrow_mut().take() {
            let s = jit_rel.call_func_owned(f_sum_rel, &mut ctx, &[&mr])?;
            assert!(s.as_int().unwrap_or(0) > 0);
            ctx.heap.release(s)?;
            ctx.heap.release(mr)?;
        }
        if let Some(mo) = slot_off.borrow_mut().take() {
            ctx.heap.release(mo)?;
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let speedup = m_off.work_large as f64 / m_rel.work_large.max(1) as f64;
    eprintln!(
        "[perf-flat-map-inc] metric={:?} ratio={:.2}x ({}->{}) bytes={}->{} off/rel={:.2}x",
        m_rel.metric,
        m_rel.work_ratio,
        m_rel.work_small,
        m_rel.work_large,
        m_rel.bytes_small,
        m_rel.bytes_large,
        speedup,
    );
    m_rel.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(m_rel.work_ratio <= PREFERRED_RATIO);
    m_rel.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        speedup >= 1.5,
        "expected >= 1.5x map-inc speedup vs --opt off, got {speedup:.2}x"
    );
    Ok(())
}

#[test]
fn part_c_array_push_prealloc_int_boxed_pmu_and_negative_controls() -> TestRes {
    let rel = compile_at("push_rel", SRC_FLAT_MAP_AND_PUSH, MiddleEndLevel::Release)?;
    let jit_rel = compile_jit(&rel, true)?;
    let off = compile_at("push_off", SRC_FLAT_MAP_AND_PUSH, MiddleEndLevel::Off)?;
    let jit_off = compile_jit(&off, false)?;

    let f_int_rel = find_func(&rel, "bench_push_int")?;
    let f_box_rel = find_func(&rel, "bench_push_boxed")?;
    let f_int_off = find_func(&off, "bench_push_int")?;
    let f_box_off = find_func(&off, "bench_push_boxed")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    for (label, f_r, f_o, small) in [
        ("push_int", f_int_rel, f_int_off, 512usize),
        ("push_boxed", f_box_rel, f_box_off, 2048usize),
    ] {
        let (n_s, n_l) = (
            OwnedWord::int(small as i64),
            OwnedWord::int((small * 8) as i64),
        );
        let v_r = jit_rel.call_func_owned(f_r, &mut ctx, &[&n_s])?;
        let v_o = jit_off.call_func_owned(f_o, &mut ctx, &[&n_s])?;
        assert_eq!(v_r.as_int(), v_o.as_int());
        ctx.heap.release(v_r)?;
        ctx.heap.release(v_o)?;

        let m_r = check_scaling_fresh(
            label,
            small,
            3,
            |n| (n, RtContext::new(DEFAULT_STACK_LIMIT)),
            |(n, mut rt)| {
                let arg = if n == small { &n_s } else { &n_l };
                let w = jit_rel
                    .call_func_owned(f_r, &mut rt, &[arg])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                black_box(w.as_int().unwrap_or(0))
            },
        )?;
        let m_o = check_scaling_fresh(
            &format!("{label}_off"),
            small,
            3,
            |n| (n, RtContext::new(DEFAULT_STACK_LIMIT)),
            |(n, mut rt)| {
                let arg = if n == small { &n_s } else { &n_l };
                let w = jit_off
                    .call_func_owned(f_o, &mut rt, &[arg])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                black_box(w.as_int().unwrap_or(0))
            },
        )?;
        let speedup = m_o.work_large as f64 / m_r.work_large.max(1) as f64;
        eprintln!(
            "[perf-{label}] metric={:?} work={:.2}x ({}->{}) bytes={}->{} off/rel={:.2}x",
            m_r.metric,
            m_r.work_ratio,
            m_r.work_small,
            m_r.work_large,
            m_r.bytes_small,
            m_r.bytes_large,
            speedup,
        );
        m_r.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
        assert!(m_r.work_ratio <= 9.0);
        m_r.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(m_r.bytes_ratio.unwrap_or(f64::INFINITY) <= 9.0);
        assert!(
            speedup >= 1.5,
            "expected >= 1.5x {label} speedup vs --opt off, got {speedup:.2}x"
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Fail-closed negative controls: WorkLimitExceeded & UnexpectedAllocation.
    let err_work = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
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
    assert!(matches!(
        err_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let rep_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len())
        },
    )?;
    let err_alloc = rep_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(
        err_alloc,
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
