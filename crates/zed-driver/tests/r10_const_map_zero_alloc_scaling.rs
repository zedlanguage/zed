//! Hardware-PMU `1x -> 8x` scaling & `BytesExpectation::ExpectZero` verification
//! for zero-allocation constant-map lowering (`const_map_lower`):
//! 1. Constant-key lookups on module-level `local MAP = { ... };` allocate **0 heap bytes**
//!    and scale linearly over `N` loop iterations (`live_objects() == 0`).
//! 2. Dynamic runtime-key lookups (`A64_LOGIC[op]`, `A64_LOGIC.contains(op)`, `CODE_MAP[k]`)
//!    on module-level constant maps allocate **0 heap bytes** (`BytesExpectation::ExpectZero`)
//!    and scale `O(1)` per lookup via native `match_plan` switch jump tables (`live_objects() == 0`).
//! 3. Negative controls prove dynamic non-constant map construction allocates heap bytes
//!    (`ExpectZero` fails with `UnexpectedAllocation`) and quadratic work fails with
//!    `WorkLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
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
local A64_LOGIC = {
  #bic -> 1,
  #orn -> 2,
  #eon -> 3,
  #add -> 4,
  #sub -> 5,
  #mul -> 6,
  #div -> 7,
  #xor -> 8,
};

local CODE_MAP = {
  0 -> 11,
  1 -> 22,
  2 -> 33,
  3 -> 44,
  4 -> 55,
  5 -> 66,
  6 -> 77,
  7 -> 88,
};

type LogicOp = #bic | #orn | #eon | #add | #sub | #mul | #div | #xor;

pick_op(i: int) -> LogicOp {
  r = i mod 8;
  if r == 0 {
    #bic
  } else if r == 1 {
    #orn
  } else if r == 2 {
    #eon
  } else if r == 3 {
    #add
  } else if r == 4 {
    #sub
  } else if r == 5 {
    #mul
  } else if r == 6 {
    #div
  } else {
    #xor
  }
}

bench_const_key_loop(n: int) -> int = loop {
  initial i = 0;
  initial .acc = 0;
  while i < n;
  v = A64_LOGIC[#eon] + A64_LOGIC.len + (if A64_LOGIC.contains(#bic) { 1 } else { 0 });
  acc' = acc + v + (i mod 4);
  i' = i + 1;
}.acc;

bench_dynamic_key_loop(n: int) -> int = loop {
  initial i = 0;
  initial .acc = 0;
  while i < n;
  op = pick_op(i);
  k = i mod 8;
  v1 = A64_LOGIC[op];
  v2 = if A64_LOGIC.contains(op) { 1 } else { 0 };
  v3 = CODE_MAP[k];
  v4 = if CODE_MAP.contains(k) { 1 } else { 0 };
  acc' = acc + v1 + v2 + v3 + v4;
  i' = i + 1;
}.acc;

bench_nonconst_map_alloc(n: int) -> int = loop {
  initial i = 0;
  initial .acc = 0;
  while i < n;
  m = { 0 -> i, 1 -> i + 1 };
  v = m[i mod 2] else #notFound -> 0;
  acc' = acc + v;
  i' = i + 1;
}.acc;

main() -> int = bench_const_key_loop(8) + bench_dynamic_key_loop(8) + bench_nonconst_map_alloc(4);
"#;

struct CompiledBench {
    jit: JitModule,
    interner: Interner,
}

impl CompiledBench {
    fn build() -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(
            "const_map_bench.zed",
            BENCH_SRC,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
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

#[test]
fn const_map_constant_and_dynamic_key_zero_alloc_pmu_scaling() -> BenchRes {
    let bench = CompiledBench::build()?;
    let sym_const = bench.sym("bench_const_key_loop")?;
    let sym_dyn = bench.sym("bench_dynamic_key_loop")?;
    let sym_nonconst = bench.sym("bench_nonconst_map_alloc")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Constant-key loop: 0 heap bytes allocated across 1x -> 8x iterations
    let rep_const = check_scaling(
        "const_map_const_key_zero_alloc_4096_to_32768",
        4_096,
        5,
        |n| n,
        |&n| black_box(call_i64(&mut ctx, &bench, sym_const, n)),
    )?;
    rep_const.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_const.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_const.work_ratio <= LINEAR_WORK_CAP,
        "const-key work ratio {} exceeded {LINEAR_WORK_CAP}",
        rep_const.work_ratio
    );
    eprintln!(
        "CONST_KEY_PMU: work={:.2}x bytes=({:?} -> {:?}) metric={:?}",
        rep_const.work_ratio, rep_const.bytes_small, rep_const.bytes_large, rep_const.metric
    );

    // 2. Dynamic-key loop (Atom + Int keys, MapGet + MapContains): 0 heap bytes allocated!
    let rep_dyn = check_scaling(
        "const_map_dynamic_key_zero_alloc_4096_to_32768",
        4_096,
        5,
        |n| n,
        |&n| black_box(call_i64(&mut ctx, &bench, sym_dyn, n)),
    )?;
    rep_dyn.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_dyn.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_dyn.work_ratio <= LINEAR_WORK_CAP,
        "dynamic-key work ratio {} exceeded {LINEAR_WORK_CAP}",
        rep_dyn.work_ratio
    );
    eprintln!(
        "DYNAMIC_KEY_PMU: work={:.2}x bytes=({:?} -> {:?}) metric={:?}",
        rep_dyn.work_ratio, rep_dyn.bytes_small, rep_dyn.bytes_large, rep_dyn.metric
    );

    // 3. Negative control A: non-constant map MUST allocate heap bytes (ExpectZero rejects it!)
    let rep_nonconst = check_scaling(
        "const_map_neg_nonconst_must_alloc",
        128,
        3,
        |n| n,
        |&n| black_box(call_i64(&mut ctx, &bench, sym_nonconst, n)),
    )?;
    assert!(
        matches!(
            rep_nonconst.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation for non-constant map, got {:?}",
        rep_nonconst.bytes_small
    );

    // 4. Negative control B: quadratic work rejected by check_scaling
    let quad = check_scaling(
        "const_map_neg_quadratic",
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
