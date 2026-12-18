//! Exhaustive unit and ZIR-pass tests for [`super`] (`fast_div_const`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{ModuleBuilder, ParamSpec};

use super::*;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn iv_fact(lo: i64, hi: i64) -> EdgeFact {
    closed_int_fact(lo, hi)
}

fn param(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

#[test]
fn plan_boundary_values_exact_for_all_common_divisors() {
    let divisors = [
        2_u64,
        3,
        4,
        5,
        7,
        8,
        9,
        10,
        12,
        16,
        31,
        64,
        97,
        100,
        256,
        1000,
        3808,
        65_536,
        1_000_000_007,
    ];
    let max_bounds = [0_u64, 1, 9, 96, 1000, 65_535, 1_000_000, (1_u64 << 31) - 1];
    for &d in &divisors {
        for &max_x in &max_bounds {
            let Some(plan) = compute_fast_div_const_plan(max_x, d) else {
                assert!(
                    compute_fast_div_const_plan(max_x, d).is_some(),
                    "expected plan for max_x={max_x}, d={d}"
                );
                continue;
            };
            let mut probes = vec![
                0,
                1,
                d.saturating_sub(1),
                d,
                d.saturating_add(1),
                d.saturating_mul(2).saturating_sub(1),
                d.saturating_mul(2),
                max_x.saturating_sub(1),
                max_x,
            ];
            probes.retain(|&x| x <= max_x);
            for x in probes {
                assert_eq!(
                    plan.eval_div(x),
                    x / d,
                    "div mismatch for x={x}, d={d}, max_x={max_x}, plan={plan:?}"
                );
                assert_eq!(
                    plan.eval_mod(x, d),
                    x % d,
                    "mod mismatch for x={x}, d={d}, max_x={max_x}, plan={plan:?}"
                );
                if let FastDivConstPlan::MulShift { multiplier, .. } = plan {
                    let prod = u128::from(x) * u128::from(multiplier);
                    assert!(
                        prod <= i64::MAX as u128,
                        "i64 overflow for x={x}, m={multiplier}, d={d}"
                    );
                }
            }
        }
    }
}

#[test]
fn plan_brute_force_zero_to_twenty_thousand() {
    let max_x = 20_000_u64;
    for d in [2_u64, 3, 7, 10, 31, 97, 100, 1000] {
        let Some(plan) = compute_fast_div_const_plan(max_x, d) else {
            assert!(
                compute_fast_div_const_plan(max_x, d).is_some(),
                "missing plan for d={d}"
            );
            continue;
        };
        for x in 0..=max_x {
            assert_eq!(plan.eval_div(x), x / d, "div x={x} d={d}");
            assert_eq!(plan.eval_mod(x, d), x % d, "mod x={x} d={d}");
        }
    }
}

#[test]
fn plan_fails_closed_on_invalid_or_overflow_inputs() {
    let max_i64 = i64::MAX as u64;
    assert_eq!(compute_fast_div_const_plan(100, 0), None);
    assert_eq!(compute_fast_div_const_plan(100, 1), None);
    assert_eq!(compute_fast_div_const_plan(100, max_i64 + 1), None);
    assert_eq!(compute_fast_div_const_plan(max_i64 + 1, 10), None);
    // Power-of-two works all the way up to i64::MAX.
    assert_eq!(
        compute_fast_div_const_plan(max_i64, 8),
        Some(FastDivConstPlan::Pow2 { shift: 3, mask: 7 })
    );
    // Non-power-of-two with max_x == i64::MAX cannot fit x * m in i64 -> must fail closed.
    for d in [3_u64, 7, 10, 31, 97, 100, 1000] {
        assert_eq!(
            compute_fast_div_const_plan(max_i64, d),
            None,
            "d={d} at i64::MAX must fail closed"
        );
    }
    // Very large non-power-of-two divisor exceeding 2^62 with max_x >= d also fails closed.
    assert_eq!(
        compute_fast_div_const_plan(max_i64, (1_u64 << 62) + 1),
        None
    );
    // TrivialSmall triggers when max_x < d.
    assert_eq!(
        compute_fast_div_const_plan(96, 97),
        Some(FastDivConstPlan::TrivialSmall)
    );
}

#[test]
fn zir_pass_rewrites_pow2_mulshift_and_trivial_small_and_is_idempotent() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [param(iv_fact(0, 1_000_000)), param(iv_fact(0, 9))];
    let (fid, root, pv) = b.begin_function(interner.intern("f"), &params, true, sp())?;
    b.set_entry(fid);
    let (x, small) = (pv[0], pv[1]);

    let (_, c8) = b.emit_const(root, ConstVal::Int(Int::from(8)), iv_fact(8, 8), sp())?;
    let (_, c10) = b.emit_const(root, ConstVal::Int(Int::from(10)), iv_fact(10, 10), sp())?;
    let (_, c97) = b.emit_const(root, ConstVal::Int(Int::from(97)), iv_fact(97, 97), sp())?;

    let (_, d8) = b.emit_prim(
        root,
        PrimOp::Div,
        &[x, c8],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, m8) = b.emit_prim(
        root,
        PrimOp::Mod,
        &[x, c8],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, d10) = b.emit_prim(
        root,
        PrimOp::Div,
        &[x, c10],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, m97) = b.emit_prim(
        root,
        PrimOp::Mod,
        &[x, c97],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, td) = b.emit_prim(
        root,
        PrimOp::Div,
        &[small, c10],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, tm) = b.emit_prim(
        root,
        PrimOp::Mod,
        &[small, c10],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;

    let (_, s0) = b.emit_prim(
        root,
        PrimOp::Add,
        &[d8, m8],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, s1) = b.emit_prim(
        root,
        PrimOp::Add,
        &[s0, d10],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, s2) = b.emit_prim(
        root,
        PrimOp::Add,
        &[s1, m97],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, s3) = b.emit_prim(
        root,
        PrimOp::Add,
        &[s2, td],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, res) = b.emit_prim(
        root,
        PrimOp::Add,
        &[s3, tm],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(root, &[res])?;

    let mut module = b.finish();
    let rep = fast_div_const(&mut module)?;
    assert_eq!(rep.pow2_divs, 1);
    assert_eq!(rep.pow2_mods, 1);
    assert_eq!(rep.mulshift_divs, 1);
    assert_eq!(rep.mulshift_mods, 1);
    assert_eq!(rep.trivial_small, 2);
    assert_eq!(rep.cryptosafe_rewritten, 0);
    assert_eq!(rep.skipped_unbounded_or_overflow, 0);
    assert_eq!(rep.total_rewrites(), 6);
    assert!(rep.changed());

    // Zero Div/Mod nodes remain in the module.
    let remaining = module
        .nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Div | PrimOp::Mod)))
        .count();
    assert_eq!(remaining, 0);

    // Output edge facts are tightened.
    assert_eq!(zir_int_closed_i128(&module, d8), Some((0, 1_000_000 >> 3)));
    assert_eq!(zir_int_closed_i128(&module, m8), Some((0, 7)));
    assert_eq!(zir_int_closed_i128(&module, d10), Some((0, 100_000)));
    assert_eq!(zir_int_closed_i128(&module, m97), Some((0, 96)));
    assert_eq!(zir_int_closed_i128(&module, td), Some((0, 0)));

    // Second pass is strictly idempotent.
    let rep2 = fast_div_const(&mut module)?;
    assert!(!rep2.changed());
    assert_eq!(rep2.total_rewrites(), 0);
    Ok(())
}

#[test]
fn zir_pass_fails_closed_on_signed_unbounded_overflow_and_effectful() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [
        param(iv_fact(-100, 100)),
        param(EdgeFact::typed(ZirType::Int)),
        param(iv_fact(0, i64::MAX)),
        param(iv_fact(0, 100)),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("g"), &params, true, sp())?;
    b.set_entry(fid);
    let (signed_x, unbounded_x, huge_x, dyn_d) = (pv[0], pv[1], pv[2], pv[3]);

    let (_, c10) = b.emit_const(root, ConstVal::Int(Int::from(10)), iv_fact(10, 10), sp())?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), iv_fact(1, 1), sp())?;

    let (_, d_signed) = b.emit_prim(
        root,
        PrimOp::Div,
        &[signed_x, c10],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, d_unb) = b.emit_prim(
        root,
        PrimOp::Mod,
        &[unbounded_x, c10],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, d_huge) = b.emit_prim(
        root,
        PrimOp::Div,
        &[huge_x, c10],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, d_one) = b.emit_prim(
        root,
        PrimOp::Div,
        &[dyn_d, c1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let mut eff_fact = EdgeFact::typed(ZirType::Int);
    eff_fact.purity = Purity::Impure;
    let (_, d_eff) = b.emit_prim(root, PrimOp::Div, &[dyn_d, c10], eff_fact, sp())?;

    let (_, s0) = b.emit_prim(
        root,
        PrimOp::Add,
        &[d_signed, d_unb],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, s1) = b.emit_prim(
        root,
        PrimOp::Add,
        &[s0, d_huge],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, s2) = b.emit_prim(
        root,
        PrimOp::Add,
        &[s1, d_one],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, res) = b.emit_prim(
        root,
        PrimOp::Add,
        &[s2, d_eff],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(root, &[res])?;

    let mut module = b.finish();
    let rep = fast_div_const(&mut module)?;
    assert!(!rep.changed());
    assert_eq!(rep.skipped_unbounded_or_overflow, 3);
    let div_mod_count = module
        .nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Div | PrimOp::Mod)))
        .count();
    assert_eq!(div_mod_count, 5);
    Ok(())
}

#[test]
fn zir_pass_rewrites_cryptosafe_branchlessly_without_introducing_gamma() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [param(iv_fact(0, 1_000_000))];
    let (fid, root, pv) = b.begin_function(interner.intern("ct_mod97"), &params, true, sp())?;
    b.set_entry(fid);
    let x = pv[0];
    let (_, c97) = b.emit_const(root, ConstVal::Int(Int::from(97)), iv_fact(97, 97), sp())?;
    let (_, q) = b.emit_prim(
        root,
        PrimOp::Div,
        &[x, c97],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, r) = b.emit_prim(
        root,
        PrimOp::Mod,
        &[x, c97],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(
        root,
        PrimOp::Add,
        &[q, r],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(root, &[sum])?;

    let mut module = b.finish();
    module.cryptosafe_funcs.push(fid);

    let rep = fast_div_const(&mut module)?;
    assert_eq!(rep.mulshift_divs, 1);
    assert_eq!(rep.mulshift_mods, 1);
    assert_eq!(rep.cryptosafe_rewritten, 2);
    // Constant-time guarantee: zero Gamma/branch nodes introduced, zero Div/Mod left.
    let has_gamma = module
        .nodes
        .values()
        .any(|n| matches!(n.kind, NodeKind::Gamma { .. }));
    let has_div_mod = module
        .nodes
        .values()
        .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Div | PrimOp::Mod)));
    assert!(!has_gamma);
    assert!(!has_div_mod);
    Ok(())
}
