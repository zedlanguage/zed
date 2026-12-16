//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for `zed-zir` Slice A (`validate_module`, Perceus `plan_module_rc` +
//! `verify_rc_balance`, `tree_shake_module` + `alpha_hash_module`, and
//! zero-allocation `O(1)` GF(2) layout swizzle solver).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::layout::{SwizzleSpec, apply_gf2_masks, solve_layout_gf2_stack};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, TreeShakeRoots,
    ZirModule, ZirType, alpha_hash_module, plan_module_rc, tree_shake_module, validate_module,
    verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(rep, bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

/// Builds a linear chain of `n` heap-RC string ops ending in a 2-branch `Gamma`.
fn build_rc_chain_module(n: usize) -> ZirModule {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let mut b = ModuleBuilder::new();
    let Ok((_, root, ps)) = b.begin_function(
        interner.intern("rc_chain"),
        &[ParamSpec::new(bool_f), ParamSpec::new(str_f.clone())],
        true,
        syn,
    ) else {
        return b.finish();
    };
    let Ok((_, c_tok)) = b.emit_const(root, ConstVal::Str("x".to_string()), str_f.clone(), syn)
    else {
        return b.finish();
    };
    let mut cur = ps[1];
    for _ in 0..n {
        let Ok((_, nxt)) = b.emit_prim(root, PrimOp::SeqConcat, &[cur, c_tok], str_f.clone(), syn)
        else {
            return b.finish();
        };
        cur = nxt;
    }
    let Ok((r_t, pt)) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])
    else {
        return b.finish();
    };
    let _ = b.set_region_results(r_t, &[pt[0]]);
    let Ok((r_e, _)) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])
    else {
        return b.finish();
    };
    if let Ok((_, c_alt)) = b.emit_const(r_e, ConstVal::Str("y".to_string()), str_f.clone(), syn) {
        let _ = b.set_region_results(r_e, &[c_alt]);
    }
    if let Ok((_, outs)) = b.emit_gamma(root, ps[0], &[cur], &[r_t, r_e], &[str_f], syn) {
        let _ = b.set_region_results(root, &[outs[0]]);
    }
    b.finish()
}

/// Builds a module with `n` live chained functions and `n` unreachable dead functions.
fn build_shake_hash_module(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let mut prev_live = None;

    for i in 0..n {
        let name = interner.intern(&format!("live_{i}"));
        let Ok((fid, rid, ps)) =
            b.begin_function(name, &[ParamSpec::new(int_f.clone())], i + 1 == n, syn)
        else {
            return (b.finish(), interner);
        };
        let Ok((_, c_one)) = b.emit_const(rid, ConstVal::Int(Int::from(1i64)), int_f.clone(), syn)
        else {
            return (b.finish(), interner);
        };
        let Ok((_, sum)) = b.emit_prim(rid, PrimOp::Add, &[ps[0], c_one], int_f.clone(), syn)
        else {
            return (b.finish(), interner);
        };
        let out_v = if let Some(callee) = prev_live {
            let Ok((_, outs)) = b.emit_apply(
                rid,
                ApplyTarget::Direct(callee),
                &[sum],
                std::slice::from_ref(&int_f),
                syn,
            ) else {
                return (b.finish(), interner);
            };
            outs[0]
        } else {
            sum
        };
        let _ = b.set_region_results(rid, &[out_v]);
        prev_live = Some(fid);

        let dname = interner.intern(&format!("dead_{i}"));
        let Ok((_, drid, _)) = b.begin_function(dname, &[], false, syn) else {
            return (b.finish(), interner);
        };
        if let Ok((_, dc)) =
            b.emit_const(drid, ConstVal::Int(Int::from(i as i64)), int_f.clone(), syn)
        {
            let _ = b.set_region_results(drid, &[dc]);
        }
    }
    if let Some(entry) = prev_live {
        b.set_entry(entry);
    }
    (b.finish(), interner)
}

#[test]
fn t01_pmu_validate_module_linear_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "zir_slice_a_validate_module_linear",
        256,
        3,
        build_rc_chain_module,
        |m| {
            let ok = validate_module(m).is_ok();
            black_box(ok);
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn t02_pmu_rc_plan_and_verify_linear_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "zir_slice_a_rc_plan_and_verify_linear",
        256,
        3,
        build_rc_chain_module,
        |m| {
            if let Ok(plan) = plan_module_rc(m) {
                let ok = verify_rc_balance(m, &plan).is_ok();
                black_box((plan.regions.len(), ok));
            }
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn t03_pmu_tree_shake_and_alpha_hash_linear_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "zir_slice_a_tree_shake_alpha_hash_linear",
        64,
        3,
        build_shake_hash_module,
        |(m, interner)| {
            if let Ok((shaken, stats)) = tree_shake_module(m, &TreeShakeRoots::EntryAndExported)
                && let Ok(digest) = alpha_hash_module(&shaken, interner)
            {
                black_box((stats.funcs_after, digest));
            }
        },
    )?;
    eprintln!("{rep:?}");
    assert_work_expectation(&rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(&rep, BytesExpectation::MustAllocate)?;
    if rep.work_ratio >= 10.5 {
        return Err(format!("{} work ratio {:.2}x >= 10.5x", rep.name, rep.work_ratio).into());
    }
    Ok(())
}

#[test]
fn t04_pmu_layout_gf2_swizzle_o1_zero_alloc() -> TestRes {
    let spec = SwizzleSpec::new(4, 0, 4, 16)?;
    let masks = spec.basis_masks();
    let rep = check_scaling(
        "zir_slice_a_layout_gf2_solve_o1_zero_alloc",
        1,
        3,
        |n| n as u64,
        |&seed| {
            if let Ok(sol) = solve_layout_gf2_stack(16, &masks) {
                let y = apply_gf2_masks(black_box(seed ^ 0x1234u64), &sol.inverse_cols[..16]);
                black_box((sol.rank, y));
            }
        },
    )?;
    eprintln!("{rep:?}");
    assert_work_expectation(&rep, WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_bytes_ratio(&rep, BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn t05_neg_ctrl_quadratic_fails_closed() -> TestRes {
    let res = check_scaling(
        "zir_slice_a_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {res:?}"
    );
    Ok(())
}

#[test]
fn t06_neg_ctrl_unexpected_alloc_fails_closed() -> TestRes {
    let rep = check_scaling(
        "zir_slice_a_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    let err = assert_bytes_ratio(&rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {err:?}"
    );
    Ok(())
}
