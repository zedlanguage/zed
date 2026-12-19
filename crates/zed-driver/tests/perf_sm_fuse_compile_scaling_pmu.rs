//! Compile-time Core-0 Hardware-PMU scaling and 4-way differential parity suite for
//! `zed-opt::sm_fuse` (`try_fuse_inter_once` & incremental `live_module_nodes`).
//!
//! Proves:
//! 1. `O(N)` compile-time `RetiredInstructions` and heap-allocated bytes (`1x -> 8x`) on
//!    multi-function modules containing non-loop inter-proc array helper pipelines (previously
//!    triggering `2 * N` full-module `ZirModule::clone()` calls -> `O(N^2)` compile time).
//! 2. 4-way `< 1 MB` stripped AOT ELF differential parity (`zed-kernel == Pre-PE JIT ==
//!    Post-PE JIT == stripped AOT ELF`, `debug_bytes == 0`, `0` compiler symbols,
//!    `ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`) with bit-exact residual ZIR.
//! 3. All 3 fail-closed negative controls (`WorkLimitExceeded`, `BytesLimitExceeded`,
//!    `UnexpectedAllocation` / `WorkBelowMinimum`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source, verify_differential,
};
use zed_opt::sm_fuse::{SmFuseConfig, fuse_state_machines};
use zed_zir::{NodeKind, PrimOp, ZirModule, alpha_hash_module, validate_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_4WAY_PARITY: &str = r#"
make_pair(x: int) -> [int] = [x, x + 1];

sum_pair(xs: [int]) -> int {
  a = xs[0] else #outOfBounds -> 0;
  b = xs[1] else #outOfBounds -> 0;
  a + b
}

produce_sm(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push(i * 3 + 1);
  out'
};

consume_sm(xs: [int]) -> int = loop j {
  initial acc: int = 0;
  while j < xs.len;
  v = xs[j] else #outOfBounds -> 0;
  acc' = acc + v;
  acc'
};

intra_sm(n: int) -> int {
  mid = loop i {
    initial out: [int] = [];
    while i < n;
    out' = out.push(i * 2 + 5);
    out'
  };
  loop j {
    initial acc: int = 0;
    while j < mid.len;
    v = mid[j] else #outOfBounds -> 0;
    acc' = acc + v;
    acc'
  }
}

main() -> int {
  p = sum_pair(make_pair(17));
  inter = consume_sm(produce_sm(32));
  intra = intra_sm(24);
  p + inter + intra
}
"#;

fn build_multi_fn_source(n_funcs: usize) -> String {
    let mut src = String::with_capacity(n_funcs * 96 + 512);
    src.push_str(
        "make_pair(x: int) -> [int] = [x, x + 1];\n\
         sum_pair(xs: [int]) -> int {\n\
           a = xs[0] else #outOfBounds -> 0;\n\
           b = xs[1] else #outOfBounds -> 0;\n\
           a + b\n\
         }\n\
         produce_sm(n: int) -> [int] = loop i {\n\
           initial out: [int] = [];\n\
           while i < n;\n\
           out' = out.push(i * 3 + 1);\n\
           out'\n\
         };\n\
         consume_sm(xs: [int]) -> int = loop j {\n\
           initial acc: int = 0;\n\
           while j < xs.len;\n\
           v = xs[j] else #outOfBounds -> 0;\n\
           acc' = acc + v;\n\
           acc'\n\
         };\n",
    );
    for idx in 0..n_funcs {
        src.push_str(&format!(
            "helper_{idx}(x: int) -> int = sum_pair(make_pair(x + {idx}));\n"
        ));
    }
    src.push_str(
        "main() -> int {\n  base = consume_sm(produce_sm(16));\n  base + helper_0(3)\n}\n",
    );
    src
}

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(level))?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn count_array_make_or_push_in_func(
    module: &ZirModule,
    interner: &zed_intern::Interner,
    name: &str,
) -> usize {
    let Some(sym) = interner.get(name) else {
        return usize::MAX;
    };
    let Some((_, func)) = module.funcs.iter_enumerated().find(|(_, f)| f.name == sym) else {
        return usize::MAX;
    };
    let mut stack = vec![func.body];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    if matches!(
                        node.kind,
                        NodeKind::Prim(PrimOp::ArrayMake | PrimOp::ArrayPush)
                    ) {
                        count += 1;
                    }
                    if let NodeKind::Theta { body } = node.kind {
                        stack.push(body);
                    } else if let NodeKind::Gamma { branches, .. } = node.kind {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                }
            }
        }
    }
    count
}

#[test]
fn sm_fuse_compile_time_scaling_1x_to_8x_pmu() -> TestRes {
    let base_small = compile_at(
        "sm_fuse_scale_s",
        &build_multi_fn_source(64),
        MiddleEndLevel::Off,
    )?;
    let base_large = compile_at(
        "sm_fuse_scale_l",
        &build_multi_fn_source(512),
        MiddleEndLevel::Off,
    )?;
    let mod_small = base_small
        .residual()
        .ok_or("missing small residual")?
        .residual_module
        .clone();
    let mod_large = base_large
        .residual()
        .ok_or("missing large residual")?
        .residual_module
        .clone();

    let mut observed_rollbacks = 0usize;
    let mut observed_fusions = 0usize;

    // 1. Direct `fuse_state_machines` scaling on 16 vs 128 functions (each with non-loop
    //    `sum_pair(make_pair(x))` inter-proc pairs that previously cloned ZirModule 2x per fn).
    let report = check_scaling_fresh(
        "sm_fuse_multi_fn_compile_1x_to_8x",
        64,
        3,
        |n| {
            if n == 64 {
                (mod_small.clone(), &base_small.interner)
            } else {
                (mod_large.clone(), &base_large.interner)
            }
        },
        |(mut m, interner)| {
            let res = fuse_state_machines(&mut m, interner, &SmFuseConfig::release());
            observed_rollbacks += res.stats.rollbacks;
            observed_fusions += res.stats.total_fusions();
            black_box((m.nodes.len(), res.stats.total_fusions()))
        },
    )?;

    assert_eq!(
        observed_rollbacks, 0,
        "non-loop inter-proc array helpers must be rejected without speculative rollback"
    );
    assert!(
        observed_fusions >= 2,
        "expected inter-proc fusion to fire on produce_sm/consume_sm, got {observed_fusions}"
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "sm_fuse work_ratio {:.2}x > {PREFERRED_RATIO}x",
        report.work_ratio
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "sm_fuse bytes_ratio {:.2}x > {PREFERRED_RATIO}x",
            br
        );
    }
    eprintln!("[sm-fuse-pmu] report={report:?}");
    Ok(())
}

#[test]
fn sm_fuse_4way_stripped_elf_parity_and_bit_exact_zir() -> TestRes {
    let report = verify_differential(
        "sm_fuse_4way_parity",
        SRC_4WAY_PARITY,
        &OracleConfig::default(),
    )?;
    assert_eq!(report.kernel_canonical, "int:2227");
    assert_eq!(report.jit_pre_pe_canonical, "int:2227");
    assert_eq!(report.jit_post_pe_canonical, "int:2227");
    assert_eq!(report.aot_canonical, "int:2227");
    let aot_size = report.aot_size_bytes;
    assert!(
        aot_size > 0 && aot_size < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {aot_size} B must be < {MAX_STANDALONE_AOT_BYTES} B"
    );

    // Verify deterministic bit-exact residual ZIR alpha-hash across repeated runs.
    let rel_a = compile_at("sm_fuse_rel_a", SRC_4WAY_PARITY, MiddleEndLevel::Release)?;
    let rel_b = compile_at("sm_fuse_rel_b", SRC_4WAY_PARITY, MiddleEndLevel::Release)?;
    let mod_a = &rel_a.residual().ok_or("missing rel_a")?.residual_module;
    let mod_b = &rel_b.residual().ok_or("missing rel_b")?.residual_module;
    validate_module(mod_a)?;
    validate_module(mod_b)?;
    let hash_a = alpha_hash_module(mod_a, &rel_a.interner)?;
    let hash_b = alpha_hash_module(mod_b, &rel_b.interner)?;
    assert_eq!(
        hash_a, hash_b,
        "residual ZIR alpha-hash must be deterministic"
    );
    assert_eq!(
        count_array_make_or_push_in_func(mod_a, &rel_a.interner, "intra_sm"),
        0,
        "intra_sm must fuse with zero residual ArrayMake/ArrayPush"
    );
    eprintln!(
        "[sm-fuse-4way] canonical={} aot_size={aot_size} B",
        report.kernel_canonical
    );
    Ok(())
}

#[test]
fn sm_fuse_all_three_negative_controls_fail_closed() -> TestRes {
    // 1. Quadratic CPU work fails closed with WorkLimitExceeded.
    let work_err = check_scaling(
        "sm_fuse_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x5a5a);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(work_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {work_err:?}"
    );

    // 2. Quadratic heap allocation fails closed with BytesLimitExceeded.
    let bytes_err = check_scaling(
        "sm_fuse_neg_quadratic_bytes",
        32,
        3,
        |n| n,
        |&n| {
            let buf = vec![1u8; n * n * 4];
            black_box(buf.len())
        },
    );
    assert!(
        matches!(
            bytes_err,
            Err(BenchError::BytesLimitExceeded { .. } | BenchError::WorkLimitExceeded { .. })
        ),
        "expected BytesLimitExceeded or WorkLimitExceeded, got {bytes_err:?}"
    );

    // 3. Unexpected allocation on ExpectZero fails closed with UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "sm_fuse_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let buf = vec![0u8; n * 64];
            black_box(buf.len())
        },
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );

    // 4. Constant-time / DCE workload on Linear expectation fails closed with WorkBelowMinimum.
    let dce_rep = check_scaling(
        "sm_fuse_neg_dce_const_work",
        64,
        3,
        |n| n,
        |&_n| {
            let mut acc = 0u64;
            for i in 0..512u64 {
                acc = acc.wrapping_add(i ^ 0x1234);
            }
            black_box(acc)
        },
    )?;
    let dce_err = dce_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 });
    assert!(
        matches!(dce_err, Err(BenchError::WorkBelowMinimum { .. })),
        "expected WorkBelowMinimum, got {dce_err:?}"
    );
    Ok(())
}
