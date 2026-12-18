//! UMP Algebraic Map/Set Query Fusion & Intermediate Materialization Elision
//! (`map_query_fuse`) 4-way `< 1 MB` stripped AOT ELF parity, `BytesExpectation::ExpectZero`
//! Core-0 hardware-PMU `1x -> 8x` scaling, and all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source, inspect_elf64, run_jit, verify_differential,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const BENCH_SRC: &str = r#"
make_set_even(m: int) -> Set(int) = loop i {
  initial s: Set(int) = Set();
  while i < m;
  s' = s.insert(i * 2);
  s'
};

make_set_three(m: int) -> Set(int) = loop i {
  initial s: Set(int) = Set();
  while i < m;
  s' = s.insert(i * 3);
  s'
};

make_set_five(m: int) -> Set(int) = loop i {
  initial s: Set(int) = Set();
  while i < m;
  s' = s.insert(i * 5);
  s'
};

make_map_range(m: int) -> Map(int, int) = loop i {
  initial mp: Map(int, int) = Map();
  while i < m;
  mp' = mp.set(i, i * 7 + 3);
  mp'
};

bench_set_union_contains(a: Set(int), b: Set(int), n: int) -> int = loop i {
  initial acc: int = 0;
  while i < n;
  k = i mod 64;
  hit = if a.union(b).contains(k) then 1 else 0;
  acc' = acc + hit;
  acc'
};

bench_set_inter_diff_contains(a: Set(int), b: Set(int), c: Set(int), n: int) -> int = loop i {
  initial acc: int = 0;
  while i < n;
  k = i mod 64;
  hit = if a.inter(b).diff(c).contains(k) then 1 else 0;
  acc' = acc + hit;
  acc'
};

bench_map_keys_values_len(m: Map(int, int), n: int) -> int = loop i {
  initial acc: int = 0;
  while i < n;
  acc' = acc + m.keys.len + m.values.len;
  acc'
};

bench_map_update_queries(m: Map(int, int), n: int) -> int = loop i {
  initial acc: int = 0;
  while i < n;
  k = i mod 32;
  v = i * 3 + 1;
  m_ins = m.set(k, v);
  got = m_ins[k] else #notFound -> -1;
  has_ins = if m_ins.contains(k) then 1 else 0;
  has_rem = if m.remove(k).contains(k) then 1 else 0;
  miss = m_ins[k + 100] else #notFound -> -1;
  acc' = acc + got + has_ins - has_rem + miss;
  acc'
};

main() -> int = {
  a = make_set_even(32);
  b = make_set_three(32);
  c = make_set_five(16);
  m = make_map_range(32);
  bench_set_union_contains(a, b, 128)
    + bench_set_inter_diff_contains(a, b, c, 128)
    + bench_map_keys_values_len(m, 64)
    + bench_map_update_queries(m, 64)
};
"#;

struct CompiledBench {
    jit: JitModule,
    interner: Interner,
}

impl CompiledBench {
    fn build(level: MiddleEndLevel) -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source(
            "perf_map_query_fuse.zed",
            BENCH_SRC,
            CompileConfig::at(level),
        )?;
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn call_owned(
    ctx: &mut RtContext,
    bench: &CompiledBench,
    sym: SymId,
    args: &[&OwnedWord],
) -> Result<OwnedWord, Box<dyn Error>> {
    bench
        .jit
        .call_by_name_owned(sym, ctx, args)
        .map_err(|e| format!("JIT call failed: {e}").into())
}

fn call_i64_with_n(
    ctx: &mut RtContext,
    bench: &CompiledBench,
    sym: SymId,
    ins: &[OwnedWord],
    n_w: &OwnedWord,
) -> i64 {
    match ins {
        [a] => call_i64_args(ctx, bench, sym, &[a, n_w]),
        [a, b] => call_i64_args(ctx, bench, sym, &[a, b, n_w]),
        [a, b, c] => call_i64_args(ctx, bench, sym, &[a, b, c, n_w]),
        _ => call_i64_args(ctx, bench, sym, &[n_w]),
    }
}

fn call_i64_args(
    ctx: &mut RtContext,
    bench: &CompiledBench,
    sym: SymId,
    args: &[&OwnedWord],
) -> i64 {
    let mut err_msg: Option<String> = None;
    let mut out_val: i64 = -1;
    match bench.jit.call_by_name_owned(sym, ctx, args) {
        Ok(out) => {
            match out.as_ref(&ctx.heap) {
                Ok(wref) => match wref.as_int() {
                    Some(v) => out_val = v,
                    None => err_msg = Some("non-int JIT result".to_owned()),
                },
                Err(e) => err_msg = Some(e.to_string()),
            }
            if let Err(e) = ctx.heap.release(out) {
                err_msg = Some(e.to_string());
            }
        }
        Err(e) => err_msg = Some(e.to_string()),
    }
    assert_eq!(err_msg, None, "JIT entry call failed");
    out_val
}

fn scalar_word(v: usize) -> Result<OwnedWord, Box<dyn Error>> {
    let n = i64::try_from(v)?;
    Ok(OwnedWord::from_scalar(Word::int(n))?)
}

fn verify_zero_alloc_case(
    name: &str,
    before: &CompiledBench,
    after: &CompiledBench,
    small_n: usize,
    build_inputs: impl Fn(&mut RtContext, &CompiledBench) -> Result<Vec<OwnedWord>, Box<dyn Error>>,
) -> BenchRes {
    let sym_before = before.sym(name)?;
    let sym_after = after.sym(name)?;

    // Parity check at small_n before benchmarking.
    let mut pctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let b_args = build_inputs(&mut pctx, before)?;
    let a_args = build_inputs(&mut pctx, after)?;
    let n_word = scalar_word(small_n)?;
    let b_refs: Vec<&OwnedWord> = b_args.iter().chain(std::iter::once(&n_word)).collect();
    let a_refs: Vec<&OwnedWord> = a_args.iter().chain(std::iter::once(&n_word)).collect();
    let v_before = call_i64_args(&mut pctx, before, sym_before, &b_refs);
    let v_after = call_i64_args(&mut pctx, after, sym_after, &a_refs);
    assert_eq!(v_before, v_after, "{name}: BEFORE != AFTER at n={small_n}");
    for w in b_args.into_iter().chain(a_args) {
        pctx.heap.release(w)?;
    }
    assert_eq!(pctx.heap.live_objects(), 0, "{name}: parity heap leak");

    // 1x -> 8x Core-0 PMU scaling on AFTER (fused): ExpectZero heap bytes.
    let rep_after = check_scaling(
        name,
        small_n,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let inputs = build_inputs(&mut ctx, after).ok();
            let nw = scalar_word(n).ok();
            (RefCell::new(ctx), inputs, nw)
        },
        |(ctx_cell, inputs, nw)| {
            let mut ctx = ctx_cell.borrow_mut();
            let mut res = 0i64;
            if let (Some(ins), Some(n_w)) = (inputs.as_ref(), nw.as_ref()) {
                res = call_i64_with_n(&mut ctx, after, sym_after, ins, n_w);
            }
            black_box(res)
        },
    )?;
    rep_after.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_after.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_after.work_ratio <= LINEAR_WORK_CAP,
        "{name}: work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep_after.work_ratio
    );

    // Measure BEFORE (unfused) to verify intermediate allocation was eliminated.
    let rep_before = check_scaling(
        &format!("{name}_before"),
        small_n,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let inputs = build_inputs(&mut ctx, before).ok();
            let nw = scalar_word(n).ok();
            (RefCell::new(ctx), inputs, nw)
        },
        |(ctx_cell, inputs, nw)| {
            let mut ctx = ctx_cell.borrow_mut();
            let mut res = 0i64;
            if let (Some(ins), Some(n_w)) = (inputs.as_ref(), nw.as_ref()) {
                res = call_i64_with_n(&mut ctx, before, sym_before, ins, n_w);
            }
            black_box(res)
        },
    )?;
    assert!(
        rep_before.bytes_large > 0,
        "{name}: expected BEFORE (unfused) to allocate heap bytes"
    );
    let speedup = rep_before.work_large as f64 / (rep_after.work_large.max(1) as f64);
    eprintln!(
        "MAP_QUERY_FUSE_PMU {name}: after_ratio={:.2}x after_bytes=({}->{}) \
         before_work={} after_work={} speedup={:.2}x before_bytes={} metric={:?}",
        rep_after.work_ratio,
        rep_after.bytes_small,
        rep_after.bytes_large,
        rep_before.work_large,
        rep_after.work_large,
        speedup,
        rep_before.bytes_large,
        rep_after.metric
    );
    Ok(())
}

#[test]
fn map_query_fuse_four_way_parity_and_stripped_elf() -> BenchRes {
    let rep = verify_differential("map_query_fuse", BENCH_SRC, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF {} >= 1 MB",
        rep.aot_size_bytes
    );

    let rel = compile_source(
        "perf_map_query_fuse_aot.zed",
        BENCH_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    let jit_run = run_jit(&rel, &RunConfig::default(), None)?;
    assert_eq!(jit_run.live_objects, 0, "live_objects != 0");

    let out_path = std::env::temp_dir().join("zed_perf_map_query_fuse_aot");
    let _ = fs::remove_file(&out_path);
    let build = build_aot(&rel, &BuildConfig::new(out_path))?;
    let bytes = fs::read(&build.binary.path)?;
    let _ = fs::remove_file(&build.binary.path);
    check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(elf.debug_bytes, 0, "stripped ELF has debug bytes");
    Ok(())
}

#[test]
fn map_query_fuse_pmu_scaling_and_negative_controls() -> BenchRes {
    let before = CompiledBench::build(MiddleEndLevel::Off)?;
    let after = CompiledBench::build(MiddleEndLevel::Release)?;

    verify_zero_alloc_case(
        "bench_set_union_contains",
        &before,
        &after,
        1_024,
        |ctx, b| {
            let m = scalar_word(32)?;
            let sa = call_owned(ctx, b, b.sym("make_set_even")?, &[&m])?;
            let sb = call_owned(ctx, b, b.sym("make_set_three")?, &[&m])?;
            Ok(vec![sa, sb])
        },
    )?;

    verify_zero_alloc_case(
        "bench_set_inter_diff_contains",
        &before,
        &after,
        1_024,
        |ctx, b| {
            let m = scalar_word(32)?;
            let m5 = scalar_word(16)?;
            let sa = call_owned(ctx, b, b.sym("make_set_even")?, &[&m])?;
            let sb = call_owned(ctx, b, b.sym("make_set_three")?, &[&m])?;
            let sc = call_owned(ctx, b, b.sym("make_set_five")?, &[&m5])?;
            Ok(vec![sa, sb, sc])
        },
    )?;

    verify_zero_alloc_case(
        "bench_map_keys_values_len",
        &before,
        &after,
        1_024,
        |ctx, b| {
            let m = scalar_word(32)?;
            let mp = call_owned(ctx, b, b.sym("make_map_range")?, &[&m])?;
            Ok(vec![mp])
        },
    )?;

    // Negative control 1 (neg_super): quadratic O(n^2) work rejected by Linear expectation.
    let neg_super = check_scaling(
        "mqf_neg_super_quad",
        128,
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
    assert!(
        matches!(neg_super, Err(BenchError::WorkLimitExceeded { .. })),
        "neg_super: quadratic workload must fail with WorkLimitExceeded, got {neg_super:?}"
    );

    // Negative control 2 (neg_sub): constant-work LCG loop rejected by Linear expectation.
    let neg_sub = check_scaling(
        "mqf_neg_sub_lcg",
        1_024,
        3,
        |n| n,
        |&_n| {
            let mut s = 1u64;
            for i in 0..4_096usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err(),
        "neg_sub: constant LCG workload must fail Linear check"
    );

    // Negative control 3 (neg_alloc): unfused MiddleEndLevel::Off must fail ExpectZero.
    let sym_off = before.sym("bench_set_union_contains")?;
    let neg_alloc = check_scaling(
        "mqf_neg_alloc_unfused",
        256,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let m = scalar_word(32).ok();
            let sa = m.as_ref().and_then(|mw| {
                call_owned(&mut ctx, &before, before.sym("make_set_even").ok()?, &[mw]).ok()
            });
            let sb = m.as_ref().and_then(|mw| {
                call_owned(&mut ctx, &before, before.sym("make_set_three").ok()?, &[mw]).ok()
            });
            let nw = scalar_word(n).ok();
            (RefCell::new(ctx), sa, sb, nw)
        },
        |(ctx_cell, sa, sb, nw)| {
            let mut ctx = ctx_cell.borrow_mut();
            let mut res = 0i64;
            if let (Some(a), Some(b), Some(n_w)) = (sa.as_ref(), sb.as_ref(), nw.as_ref()) {
                res = call_i64_args(&mut ctx, &before, sym_off, &[a, b, n_w]);
            }
            black_box(res)
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "neg_alloc: expected UnexpectedAllocation, got bytes_small={}",
        neg_alloc.bytes_small
    );
    Ok(())
}
