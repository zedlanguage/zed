//! `O(n log n)` 1x-vs-8x hardware-PMU scaling benchmarks for `zed-opt` fold
//! plans, canonical/compensated/exact float reducers, and ZIR `Theta` extraction.
//!
//! All benchmarks execute sequentially from one test entry point so concurrent
//! threads cannot contaminate [`CountingAllocator`]'s process-wide byte counter.

use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_hash::SplitMix64;
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{
    CanonicalF64Tree, Determinism, ExactF64Accumulator, NeumaierF64Tree, extract_fold_plans,
    module_fold_digest, reduce_canonical_tree,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    println!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn gen_floats(n: usize) -> Vec<f64> {
    let mut rng = SplitMix64::new(0xF01D_5CA1);
    (0..n)
        .map(|_| {
            let raw = rng.next_u64();
            let exp = ((raw >> 52) % 400 + 820) << 52;
            let sign = raw & (1u64 << 63);
            let frac = raw & ((1u64 << 52) - 1);
            f64::from_bits(sign | exp | frac)
        })
        .collect()
}

fn bench_canonical_f64_tree() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_opt_canonical_f64_tree_sum",
        16_384,
        3,
        gen_floats,
        |xs| {
            let mut tree = CanonicalF64Tree::new(|a, b| a + b);
            for &x in xs {
                tree.push(x);
            }
            black_box(tree.finish())
        },
    )?;
    assert_scaling(&report, BytesExpectation::ExpectZero)
}

fn bench_neumaier_f64_tree() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_opt_neumaier_f64_tree_sum",
        16_384,
        3,
        gen_floats,
        |xs| {
            let mut tree = NeumaierF64Tree::new();
            for &x in xs {
                tree.push(x);
            }
            black_box(tree.finish())
        },
    )?;
    assert_scaling(&report, BytesExpectation::ExpectZero)
}

fn bench_exact_f64_accumulator() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_opt_exact_f64_accumulator",
        8_192,
        3,
        gen_floats,
        |xs| {
            let mut acc = ExactF64Accumulator::identity();
            for &x in xs {
                acc.push(x);
            }
            black_box(acc.to_f64())
        },
    )?;
    assert_scaling(&report, BytesExpectation::ExpectZero)
}

fn bench_generic_canonical_tree_bigint() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_opt_generic_canonical_tree_int",
        2_048,
        3,
        |n| {
            let base = i128::from(i64::MAX) + 1;
            (0..n)
                .map(|i| Int::from(base + i128::try_from(i).unwrap_or(0)))
                .collect::<Vec<_>>()
        },
        |xs| {
            let res = reduce_canonical_tree(xs.iter().cloned(), |a, b| Ok::<_, ()>(a.add(&b)));
            let _ = black_box(res);
        },
    )?;
    assert_scaling(&report, BytesExpectation::MustAllocate)
}

fn try_build_multi_theta_module(n: usize) -> Result<ZirModule, zed_zir::ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::F64));
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_arr = EdgeFact::typed(arr_ty);

    let (fid, root, params) = b.begin_function(
        interner.intern("multi_reduce"),
        &[ParamSpec::new(f_arr.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, i0) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int.clone(), sp)?;
    let (_, z0) = b.emit_const(root, ConstVal::F64(CanonF64::new(-0.0)), f_f64.clone(), sp)?;

    let mut last_out = z0;
    for _ in 0..n {
        let (body, bp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f_int.clone()),
                ParamSpec::new(f_f64.clone()),
                ParamSpec::new(f_arr.clone()),
            ],
        )?;
        let (_, elem) = b.emit_prim(body, PrimOp::ArrayGet, &[bp[2], bp[0]], f_f64.clone(), sp)?;
        let (_, acc_next) = b.emit_prim(body, PrimOp::Add, &[bp[1], elem], f_f64.clone(), sp)?;
        let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), f_int.clone(), sp)?;
        let (_, i_next) = b.emit_prim(body, PrimOp::Add, &[bp[0], one], f_int.clone(), sp)?;
        let (_, len) = b.emit_prim(body, PrimOp::ArrayLen, &[bp[2]], f_int.clone(), sp)?;
        let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[i_next, len], f_bool.clone(), sp)?;
        b.set_region_results(body, &[cont, i_next, acc_next, bp[2]])?;
        let (_, outs) = b.emit_theta(
            root,
            body,
            &[i0, last_out, params[0]],
            &[f_int.clone(), f_f64.clone(), f_arr.clone()],
            sp,
        )?;
        last_out = outs[1];
    }
    b.set_region_results(root, &[last_out])?;
    Ok(b.finish())
}

fn bench_extract_fold_plans_zir() -> Result<(), BenchError> {
    let sanity_module = try_build_multi_theta_module(4);
    assert!(sanity_module.is_ok(), "multi-theta ZIR build failed");
    if let Ok(module) = sanity_module {
        let extracted = extract_fold_plans(&module, Determinism::BitIdentical);
        assert!(extracted.is_ok(), "fold extraction failed");
        if let Ok(folds) = extracted {
            assert_eq!(folds.len(), 4);
        }
    }

    let report = check_scaling(
        "zed_opt_extract_fold_plans_zir",
        64,
        3,
        try_build_multi_theta_module,
        |module_res| {
            if let Ok(module) = module_res
                && let Ok(folds) = extract_fold_plans(module, Determinism::BitIdentical)
            {
                let digest = module_fold_digest(&folds);
                let _ = black_box((folds.len(), digest));
            }
        },
    )?;
    assert_scaling(&report, BytesExpectation::MustAllocate)
}

#[test]
fn zed_opt_scaling_suite() -> Result<(), BenchError> {
    bench_canonical_f64_tree()?;
    bench_neumaier_f64_tree()?;
    bench_exact_f64_accumulator()?;
    bench_generic_canonical_tree_bigint()?;
    bench_extract_fold_plans_zir()?;
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
