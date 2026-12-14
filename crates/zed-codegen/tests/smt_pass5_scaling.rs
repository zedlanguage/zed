//! Hardware-PMU `1x -> 8x` scaling test for Offline Z3 SMT Pass 5 (`ssa_range_opt`
//! 8-way range-check fusion + algebraic folds + `ssa_select_opt` branchless select),
//! proving strictly linear `O(n)` compile-time scaling (`<= 9.0x` work & heap bytes)
//! and `O(1)` zero-allocation `fuse_range_bounds` scaling, plus negative controls.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::ssa_range_opt::fuse_range_bounds;
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_span::SourceMap;
use zed_zir::PrimOp;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_pass5_source(n: usize) -> String {
    let mut s = String::new();
    for i in 0..n {
        let lo = (i % 20) as i64;
        let hi = lo + 30;
        s.push_str(&format!(
            "f{i}(x: int[0..=100]) -> int {{\n\
             \x20 b = if x <= {lo} || x > {hi} then 1 else 0;\n\
             \x20 c = if x <= {lo} || x >= {hi} then shl(x, 1) else x - x;\n\
             \x20 d = bitAnd(x, x) + bitOr(x, x) + bitXor(x, x);\n\
             \x20 b + c + d\n}}\n"
        ));
    }
    s.push_str(
        "main() -> int = f0(42);
",
    );
    s
}

fn assert_linear(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} failed Linear work expectation: {rep:?}",
        rep.name
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} failed MustAllocate: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn smt_pass5_scaling_linear_o1_and_negative_control() -> Result<(), Box<dyn Error>> {
    // 1. O(n) compile-time scaling of Pass 5 range-check fusion + algebraic folds + select opt (16 -> 128).
    let compile_rep = check_scaling_allocating(
        "smt_pass5_codegen_compile_16_to_128",
        16,
        3,
        |n| {
            let src = build_pass5_source(n);
            let mut sources = SourceMap::new();
            let fid = sources
                .add_file(format!("smt5_scale_{n}.zed"), src.clone())
                .expect("add_file");
            let mut interner = Interner::new();
            let atoms = AtomTable::from_interner(&mut interner);
            let (p, r, t) = zed_check::check_module_source(fid, &src, &mut interner);
            assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
            let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)
                .expect("elaborate");
            (elab.module, elab.rc_plan, atoms)
        },
        |(m, rc, atoms)| {
            let cfg = JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: *atoms,
            };
            let compiled = JitModule::compile(m, rc, cfg).expect("compile");
            black_box(compiled)
        },
    )?;
    assert_linear(&compile_rep);

    // 2. O(1) zero-allocation scaling of fuse_range_bounds.
    let o1_rep = check_scaling(
        "smt_pass5_fuse_range_bounds_o1",
        64,
        5,
        |n| n as i64,
        |&base| {
            let mut acc = 0u64;
            for i in 0..256i64 {
                if let Some(p) =
                    fuse_range_bounds(false, PrimOp::Le, base + i, PrimOp::Gt, base + i + 50)
                {
                    acc = acc.wrapping_add(p.width);
                }
            }
            black_box(acc)
        },
    )?;
    assert!(
        o1_rep.work_ratio <= 1.5,
        "O(1) fuse_range_bounds ratio {:.2}x > 1.5x",
        o1_rep.work_ratio
    );
    assert!(o1_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok());

    // 3. Negative control: quadratic O(n^2) workload must fail with WorkLimitExceeded.
    let quad = check_scaling(
        "smt_pass5_quadratic_neg_control",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add(black_box(x ^ y));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
    );
    Ok(())
}
