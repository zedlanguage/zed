//! Hardware-PMU `1x -> 8x` scaling & negative-control verification for Wave O35:
//! 1. Fused mutual tail-call `scan_loop`/`probe_loop` with forwarded-param range
//!    checks and nested `UnboxedBool` `band`/`bor` scales linearly with
//!    `BytesExpectation::ExpectZero` and `live_objects() == 0`.
//! 2. Recursive `binary_trees` allocation + checksum scales linearly under
//!    `BytesExpectation::MustAllocate` with `live_objects() == 0`.
//! 3. Negative controls verify quadratic work fails with `WorkLimitExceeded` and
//!    unexpected heap allocation fails under `ExpectZero`.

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

const SCALING_SRC: &str = r#"
local scan_loop(i: int[0..=262144], n: int[0..=262144], acc: int, cur: int) -> int =
  if i >= n { acc + cur } else {
    raw = 65 + (i * 37) mod 64;
    ca = (i mod 7) == 0;
    cf = (i mod 3) == 0;
    k0 = (i mod 5) == 0;
    flip = ca || (cf && k0);
    low = if flip && raw >= 65 && raw <= 90 { raw + 32 } else { raw };
    is_alpha = low >= 97 && low <= 122;
    if is_alpha {
      scan_loop(min(i + 1, 262144), n, acc, cur + (low - 96))
    } else {
      probe_loop(min(i + 1, 262144), n, acc, cur)
    }
  };

local probe_loop(i: int[0..=262144], n: int[0..=262144], acc: int, cur: int) -> int =
  if cur == 0 {
    scan_loop(i, n, acc, 0)
  } else {
    scan_loop(i, n, acc + (cur mod 1009), 0)
  };

bench_scan_fused(n: int[0..=262144]) -> int = scan_loop(0, n, 0, 0);

type Tree = #leaf | #node(Tree, Tree);

local make_tree(d: int[0..=12]) -> Tree =
  if d == 0 { #leaf } else { #node(make_tree(d - 1), make_tree(d - 1)) };

local check_tree(t: Tree) -> int = match t {
  #leaf -> 1,
  #node(l, r) -> 1 + check_tree(l) + check_tree(r),
};

bench_trees(iters: int[0..=4096]) -> int = loop i {
  initial .acc = 0;
  while i < iters;
  acc' = acc + check_tree(make_tree(6));
}.acc;

bench_quad_neg(n: int[0..=4096]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  inner = loop j {
    initial .s = 0;
    while j < n;
    s' = s + ((i + j) mod 7);
  }.s;
  acc' = acc + inner;
}.acc;

main() -> int = bench_scan_fused(32) + bench_trees(2);
"#;

struct CompiledBench {
    jit: JitModule,
    interner: Interner,
}

impl CompiledBench {
    fn build() -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(
            "wave_o35_scaling.zed",
            SCALING_SRC,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        let me = unit
            .middle_end
            .as_ref()
            .ok_or("missing middle_end report")?;
        assert!(me.contify_sccs_fused >= 1, "expected scan/probe SCC fusion");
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
fn r10_wave_o35_pmu_scaling_and_negative_controls() -> BenchRes {
    let bench = CompiledBench::build()?;
    let scan_sym = bench.sym("bench_scan_fused")?;
    let tree_sym = bench.sym("bench_trees")?;
    let quad_sym = bench.sym("bench_quad_neg")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Fused mutual-tail-call scan/probe loop: O(N) work, ZERO heap bytes.
    let scan_rep = check_scaling(
        "wave_o35_scan_fused_2048_to_16384",
        2_048,
        5,
        |n| n,
        |&n| black_box(call_i64(&mut ctx, &bench, scan_sym, n)),
    )?;
    scan_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    scan_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(scan_rep.work_ratio <= LINEAR_WORK_CAP);
    eprintln!(
        "WAVE_O35_SCAN_FUSED_PMU: work={:.2}x bytes=({:?} -> {:?}) metric={:?}",
        scan_rep.work_ratio, scan_rep.bytes_small, scan_rep.bytes_large, scan_rep.metric
    );

    // 2. Binary trees allocation + checksum: O(N) work, O(N) heap bytes, 0 leaks.
    let tree_rep = check_scaling(
        "wave_o35_binary_trees_16_to_128",
        16,
        5,
        |n| n,
        |&n| black_box(call_i64(&mut ctx, &bench, tree_sym, n)),
    )?;
    tree_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    tree_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(tree_rep.work_ratio <= LINEAR_WORK_CAP);
    eprintln!(
        "WAVE_O35_TREES_PMU: work={:.2}x bytes={:?} ({:?} -> {:?}) metric={:?}",
        tree_rep.work_ratio,
        tree_rep.bytes_ratio,
        tree_rep.bytes_small,
        tree_rep.bytes_large,
        tree_rep.metric
    );

    // 3. Negative control: quadratic work must fail with WorkLimitExceeded.
    let quad_err = check_scaling(
        "wave_o35_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| black_box(call_i64(&mut ctx, &bench, quad_sym, n)),
    )
    .expect_err("quadratic negative control must fail");
    assert!(
        matches!(quad_err, BenchError::WorkLimitExceeded { .. }),
        "expected WorkLimitExceeded, got {quad_err:?}"
    );

    // 4. Negative control: heap-allocating trees under ExpectZero must fail.
    let alloc_err = tree_rep
        .assert_bytes(BytesExpectation::ExpectZero)
        .expect_err("allocating workload under ExpectZero must fail");
    assert!(
        matches!(alloc_err, BenchError::UnexpectedAllocation { .. }),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
