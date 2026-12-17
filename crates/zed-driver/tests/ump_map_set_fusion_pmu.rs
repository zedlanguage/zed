//! Phase UMP-4 hardware-PMU `1x -> 8x` scaling, `BytesExpectation::ExpectZero`
//! zero-allocation proof, BEFORE vs AFTER speedup measurement, and negative
//! controls for Algebraic Map & Set Cross-Function Fusion (Laws M1, M2a, M2b, M3).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, MiddleEndLevel, compile_source};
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
build_map_rem(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m1 = m.set(i, i * 10);
  m' = if i == 5 then m1.remove(5) else m1;
  m'
};
query_has(n: int) -> int = if build_map_rem(n).contains(n - 1) then 1 else 0;

build_mod_map(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m1 = m.set(i mod 7, i * 3 + 1);
  m' = if i == 10 then m1.remove(3) else m1;
  m'
};
query_get(n: int) -> int = build_mod_map(n)[2] else #notFound -> -1;

build_affine(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i * 2 + 1, i * 3 + 2);
  m'
};
count_affine(n: int) -> int = build_affine(n).len;
sum_affine_vals(n: int) -> int = build_affine(n).values >< (+) else #empty -> 0;

build_mod_keys(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i mod 7, i * 5);
  m'
};
max_mod_key(n: int) -> int = build_mod_keys(n).keys >< (max) else #empty -> -1;

build_set_rem(n: int) -> Set(int) = loop i {
  initial s: Set(int) = Set();
  while i < n;
  s1 = s.insert(i);
  s' = if i == 4 then s1.remove(4) else s1;
  s'
};
has_in_set(n: int) -> int = if build_set_rem(n).contains(n - 1) then 1 else 0;

build_set_inj(n: int) -> Set(int) = loop i {
  initial s: Set(int) = Set();
  while i < n;
  s' = s.insert(i * 2 + 1);
  s'
};
count_set(n: int) -> int = build_set_inj(n).len;

build_mod_neg(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i mod 7, i);
  m'
};
count_mod_neg(n: int) -> int = build_mod_neg(n).len;

main() -> int = query_has(10) + query_get(15) + count_affine(10) + sum_affine_vals(10)
  + max_mod_key(25) + has_in_set(10) + count_set(10) + count_mod_neg(20);
"#;

struct CompiledBench {
    jit: JitModule,
    interner: Interner,
}

impl CompiledBench {
    fn build(level: MiddleEndLevel) -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source("ump4_pmu_bench.zed", BENCH_SRC, CompileConfig::at(level))?;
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

fn call_i64(ctx: &mut RtContext, bench: &CompiledBench, sym: SymId, n: usize) -> i64 {
    let mut err_msg: Option<String> = None;
    let mut out_val: i64 = -1;
    let arg_res = i64::try_from(n)
        .map_err(|e| e.to_string())
        .and_then(|v| OwnedWord::from_scalar(Word::int(v)).map_err(|e| e.to_string()));
    match arg_res {
        Ok(arg) => match bench.jit.call_by_name_owned(sym, ctx, &[&arg]) {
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
        },
        Err(e) => err_msg = Some(e),
    }
    assert_eq!(err_msg, None, "JIT entry call failed");
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after call");
    out_val
}

fn verify_fused_case(
    ctx: &mut RtContext,
    before: &CompiledBench,
    after: &CompiledBench,
    name: &str,
    small_n: usize,
) -> BenchRes {
    let sym_after = after.sym(name)?;
    let sym_before = before.sym(name)?;

    // Parity check at small_n before benchmarking
    let v_before = call_i64(ctx, before, sym_before, small_n);
    let v_after = call_i64(ctx, after, sym_after, small_n);
    assert_eq!(v_before, v_after, "{name}: BEFORE != AFTER at n={small_n}");

    // 1x -> 8x scaling on fused (AFTER)
    let rep_after = check_scaling(
        name,
        small_n,
        5,
        |n| n,
        |&n| black_box(call_i64(ctx, after, sym_after, n)),
    )?;
    rep_after.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_after.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_after.work_ratio <= LINEAR_WORK_CAP,
        "{name}: work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep_after.work_ratio
    );

    // Measure BEFORE (unfused) at same scale for speedup reporting
    let rep_before = check_scaling(
        &format!("{name}_before"),
        small_n,
        3,
        |n| n,
        |&n| black_box(call_i64(ctx, before, sym_before, n)),
    )?;
    let speedup = rep_before.work_large as f64 / (rep_after.work_large.max(1) as f64);
    eprintln!(
        "UMP4_PMU {name}: after_ratio={:.2}x after_bytes=({:?}->{:?}) before_work={} after_work={} speedup={:.2}x before_bytes={:?} metric={:?}",
        rep_after.work_ratio,
        rep_after.bytes_small,
        rep_after.bytes_large,
        rep_before.work_large,
        rep_after.work_large,
        speedup,
        rep_before.bytes_large,
        rep_after.metric
    );
    assert!(
        rep_before.bytes_large > 0,
        "{name}: expected BEFORE (unfused) to allocate heap bytes"
    );
    Ok(())
}

#[test]
fn ump4_map_set_fusion_pmu_scaling_and_negative_controls() -> BenchRes {
    let before = CompiledBench::build(MiddleEndLevel::Off)?;
    let after = CompiledBench::build(MiddleEndLevel::Release)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    for name in [
        "query_has",
        "query_get",
        "count_affine",
        "sum_affine_vals",
        "max_mod_key",
        "has_in_set",
        "count_set",
    ] {
        verify_fused_case(&mut ctx, &before, &after, name, 1_000)?;
    }

    // Negative control A: non-injective count_mod_neg MUST NOT fuse (allocates heap bytes)
    let sym_neg = after.sym("count_mod_neg")?;
    let rep_neg = check_scaling(
        "ump4_neg_non_injective_map_len",
        512,
        3,
        |n| n,
        |&n| black_box(call_i64(&mut ctx, &after, sym_neg, n)),
    )?;
    assert!(
        matches!(
            rep_neg.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation for non-injective MapLen, got {:?}",
        rep_neg.bytes_small
    );

    // Negative control B: quadratic work rejected by check_scaling
    let quad = check_scaling(
        "ump4_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
