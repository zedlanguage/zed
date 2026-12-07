//! Hardware-PMU `1x -> 8x` scaling benchmarks and active negative controls for
//! `PB10` `P1-1` (deep nested outer liveness), `P1-2` (wide `Gamma` restitution),
//! `P1-3` (wide `ElseHandle` forwarding), and `P1-4` (demand-driven ownership).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueId, ZirModule,
    ZirType, plan_module_rc, verify_rc_balance,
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

/// Builds a chain of `depth` nested `Gamma`s where `depth` outer string values
/// defined in the root are referenced inside the deepest leaf (`O(D log D)` instead of `O(D^2)`).
fn build_deep_nested_gamma_module(depth: usize) -> ZirModule {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let mut b = ModuleBuilder::new();
    let mut params = Vec::with_capacity(depth + 1);
    params.push(ParamSpec::new(bool_f.clone()));
    for _ in 0..depth {
        params.push(ParamSpec::new(str_f.clone()));
    }
    let Ok((_, root, root_ps)) = b.begin_function(interner.intern("deep_nest"), &params, true, syn)
    else {
        return b.finish();
    };
    let cond = root_ps[0];
    let outer_strs: Vec<ValueId> = root_ps[1..].to_vec();

    // Build nested gamma regions from outermost to innermost, storing branch pairs.
    let mut frames: Vec<(zed_zir::RegionId, zed_zir::RegionId, zed_zir::RegionId)> =
        Vec::with_capacity(depth);
    let mut cur_parent = root;
    for _ in 0..depth {
        let Ok((r_then, _)) = b.create_region(RegionKind::GammaBranch, &[]) else {
            return b.finish();
        };
        let Ok((r_else, _)) = b.create_region(RegionKind::GammaBranch, &[]) else {
            return b.finish();
        };
        if let Ok((_, c_false)) = b.emit_const(r_else, ConstVal::Bool(false), bool_f.clone(), syn) {
            let _ = b.set_region_results(r_else, &[c_false]);
        }
        frames.push((cur_parent, r_then, r_else));
        cur_parent = r_then;
    }

    // Innermost leaf directly references all `depth` root strings.
    let mut leaf_acc = cond;
    for &ov in &outer_strs {
        if let Ok((_, eq)) = b.emit_prim(cur_parent, PrimOp::Eq, &[ov, ov], bool_f.clone(), syn) {
            leaf_acc = eq;
        }
    }
    let _ = b.set_region_results(cur_parent, &[leaf_acc]);

    // Close gammas bottom-up so each parent yields its gamma output.
    for (parent, r_then, r_else) in frames.into_iter().rev() {
        if let Ok((_, go)) = b.emit_gamma(
            parent,
            cond,
            &[],
            &[r_then, r_else],
            std::slice::from_ref(&bool_f),
            syn,
        ) {
            let _ = b.set_region_results(parent, &[go[0]]);
        }
    }
    b.finish()
}

/// Builds a wide `Gamma` forwarding `width` string parameters across two branches.
fn build_wide_gamma_module(width: usize) -> ZirModule {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let mut b = ModuleBuilder::new();
    let mut root_specs = Vec::with_capacity(width + 1);
    root_specs.push(ParamSpec::new(bool_f));
    for _ in 0..width {
        root_specs.push(ParamSpec::new(str_f.clone()));
    }
    let Ok((_, root, rps)) =
        b.begin_function(interner.intern("wide_gamma"), &root_specs, true, syn)
    else {
        return b.finish();
    };
    let branch_specs: Vec<ParamSpec> = (0..width).map(|_| ParamSpec::new(str_f.clone())).collect();
    let Ok((r0, p0)) = b.create_region(RegionKind::GammaBranch, &branch_specs) else {
        return b.finish();
    };
    let Ok((r1, p1)) = b.create_region(RegionKind::GammaBranch, &branch_specs) else {
        return b.finish();
    };
    let _ = b.set_region_results(r0, &p0);
    let _ = b.set_region_results(r1, &p1);
    let out_facts: Vec<EdgeFact> = (0..width).map(|_| str_f.clone()).collect();
    if let Ok((_, outs)) = b.emit_gamma(root, rps[0], &rps[1..], &[r0, r1], &out_facts, syn) {
        let _ = b.set_region_results(root, &outs);
    }
    b.finish()
}

/// Builds a wide `ElseHandle` forwarding `width` string parameters into body and handler.
fn build_wide_else_module(width: usize) -> ZirModule {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let tag_sym = interner.intern("err");
    let mut b = ModuleBuilder::new();
    let specs: Vec<ParamSpec> = (0..width).map(|_| ParamSpec::new(str_f.clone())).collect();
    let Ok((_, root, rps)) = b.begin_function(interner.intern("wide_else"), &specs, true, syn)
    else {
        return b.finish();
    };
    let Ok((r_body, p_body)) = b.create_region(RegionKind::ElseBody, &specs) else {
        return b.finish();
    };
    let _ = b.set_region_results(r_body, &[p_body[0]]);
    let mut h_specs = Vec::with_capacity(width + 1);
    h_specs.push(ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(
        tag_sym,
    )))));
    h_specs.extend(specs);
    let Ok((r_arm, p_arm)) = b.create_region(RegionKind::ElseHandler, &h_specs) else {
        return b.finish();
    };
    let _ = b.set_region_results(r_arm, &[p_arm[1]]);
    if let Ok((_, outs)) = b.emit_else_handle(
        root,
        r_body,
        &[ElseArm {
            atom: tag_sym,
            handler: r_arm,
        }],
        None,
        &rps,
        std::slice::from_ref(&str_f),
        syn,
    ) {
        let _ = b.set_region_results(root, &[outs[0]]);
    }
    b.finish()
}

fn assert_rc_plan_valid(m: &ZirModule) -> TestRes {
    let plan = plan_module_rc(m)?;
    verify_rc_balance(m, &plan)?;
    Ok(())
}

#[test]
fn b10_rc_deep_nesting_scales_linearly_1x_to_8x() -> TestRes {
    assert_rc_plan_valid(&build_deep_nested_gamma_module(64))?;
    let rep = check_scaling(
        "b10_rc_deep_nested_gamma_64_to_512",
        64,
        3,
        build_deep_nested_gamma_module,
        |m| {
            let plan = plan_module_rc(m);
            if let Ok(ref p) = plan {
                let _ = verify_rc_balance(m, p);
            }
            black_box(plan.is_ok());
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn b10_rc_wide_gamma_and_else_scale_linearly_1x_to_8x() -> TestRes {
    assert_rc_plan_valid(&build_wide_gamma_module(64))?;
    let rep_g = check_scaling(
        "b10_rc_wide_gamma_64_to_512",
        64,
        3,
        build_wide_gamma_module,
        |m| {
            let plan = plan_module_rc(m);
            if let Ok(ref p) = plan {
                let _ = verify_rc_balance(m, p);
            }
            black_box(plan.is_ok());
        },
    )?;
    assert_linear(&rep_g, BytesExpectation::MustAllocate)?;

    assert_rc_plan_valid(&build_wide_else_module(64))?;
    let rep_e = check_scaling(
        "b10_rc_wide_else_64_to_512",
        64,
        3,
        build_wide_else_module,
        |m| {
            let plan = plan_module_rc(m);
            if let Ok(ref p) = plan {
                let _ = verify_rc_balance(m, p);
            }
            black_box(plan.is_ok());
        },
    )?;
    assert_linear(&rep_e, BytesExpectation::MustAllocate)
}

#[test]
fn b10_rc_scaling_negative_controls_must_fail() -> TestRes {
    let rep_quad = check_scaling(
        "b10_rc_neg_ctrl_quadratic",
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
            black_box(acc);
        },
    );
    assert!(
        matches!(rep_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail WorkLimitExceeded check: {rep_quad:?}"
    );

    let rep_alloc = check_scaling(
        "b10_rc_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            assert_bytes_ratio(&rep_alloc, BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating negative control must fail ExpectZero check: {rep_alloc:?}"
    );
    Ok(())
}
