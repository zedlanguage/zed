//! Comprehensive branch & edge-case coverage suite for `zed_opt::symbolic::integral`,
//! `integral_elem`, and `zir` Boolean `Gamma` lifting (`R9-04/symbolic-surface-and-unit-calculus`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::symbolic::{
    BinderAssumptions, BinderSpec, NoClosedFormReason, SymArena, SymCarrier, SymId, SymRefusal,
    WorkBudget, from_zir_region, integral,
};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn ass1(c: SymCarrier) -> BinderAssumptions {
    let mut a = BinderAssumptions::new();
    a.push(BinderSpec::new(c));
    a
}

fn ass2(c: SymCarrier) -> BinderAssumptions {
    let mut a = BinderAssumptions::new();
    a.push(BinderSpec::new(c));
    a.push(BinderSpec::new(c));
    a
}

#[test]
fn integral_reason_atoms_zero_bool_and_budget_edges() {
    assert_eq!(
        NoClosedFormReason::NotInCarrier.atom_name(),
        "#notInCarrier"
    );
    assert_eq!(
        NoClosedFormReason::NotElementary.atom_name(),
        "#notElementary"
    );
    assert_eq!(
        NoClosedFormReason::OutsideFragment { at: SymId(0) }.atom_name(),
        "#outsideFragment"
    );

    let mut a = SymArena::new();
    // Bool carrier fails closed with CarrierMismatch.
    let bv = a.var(0, SymCarrier::Bool);
    assert!(matches!(
        integral(
            &mut a,
            bv,
            0,
            1,
            &ass1(SymCarrier::Bool),
            WorkBudget::new(64)
        ),
        Err(SymRefusal::CarrierMismatch { .. })
    ));

    // Zero polynomial integrates cleanly to constant `c_var`.
    let z = a.rat(Rat::zero());
    let r = integral(&mut a, z, 0, 1, &ass1(SymCarrier::Rat), WorkBudget::new(64))
        .expect("integral(0) = c");
    assert_eq!(r.expr, a.var(1, SymCarrier::Rat));

    // Invalid SymId & BudgetExceeded paths.
    assert!(matches!(
        integral(
            &mut a,
            SymId(9999),
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(64)
        ),
        Err(SymRefusal::InvalidSymId { .. })
    ));
    let x = a.var(0, SymCarrier::F64);
    let e1 = a.exp(x);
    let e2 = a.sin(x);
    let e3 = a.cos(x);
    let s1 = a.add(e1, e2);
    let s = a.add(s1, e3);
    let berr = integral(&mut a, s, 0, 1, &ass1(SymCarrier::F64), WorkBudget::new(1));
    assert!(
        matches!(berr, Err(SymRefusal::BudgetExceeded { .. })),
        "expected BudgetExceeded, got {berr:?}"
    );
    // BudgetExceeded during polynomial expansion hits `Err(other) => Err(other)` in integrate_core:
    let xr = a.var(0, SymCarrier::Rat);
    let cr1 = a.rat(Rat::one());
    let xp1 = a.add(xr, cr1);
    let cr4 = a.rat(Rat::from_int(Int::from(4)));
    let poly_big = a.pow(xp1, cr4);
    assert!(matches!(
        integral(
            &mut a,
            poly_big,
            0,
            1,
            &ass1(SymCarrier::Rat),
            WorkBudget::new(1)
        ),
        Err(SymRefusal::BudgetExceeded { .. })
    ));
}

#[test]
fn integral_elementary_sums_scales_pows_and_carriers() {
    let mut a = SymArena::new();
    let x = a.var(0, SymCarrier::F64);
    let y = a.var(1, SymCarrier::F64);
    let c2 = a.f64(CanonF64::new(2.0));
    let c3 = a.f64(CanonF64::new(3.0));
    let cm1 = a.f64(CanonF64::new(-1.0));
    let c1 = a.f64(CanonF64::new(1.0));

    // Composite sum/sub/neg with left-mul, right-mul, div-by-const, poly term, const term,
    // and linear substitutions with slope +1, -1, +2.
    let two_x = a.mul(c2, x);
    let neg_x = a.mul(cm1, x);
    let u = a.add(two_x, c1);
    let t_exp = a.exp(u);
    let t_exp_l = a.mul(c3, t_exp);
    let t_sin = a.sin(neg_x);
    let t_sin_r = a.mul(t_sin, c2);
    let t_cos = a.cos(x);
    let t_cos_d = a.div(t_cos, c3);
    let t_log = a.log(u);
    let t_recip = a.div(c3, u);
    let t_recip_1 = a.div(c1, u);
    let exp_x = a.exp(x);
    let t_neg_exp = a.neg(exp_x);
    let t_poly = a.mul(x, x);
    let poly_p1 = a.add(t_poly, c1);
    let t_scaled_poly = a.mul(c3, poly_p1);
    let sum1 = a.add(t_exp_l, t_sin_r);
    let sum2 = a.sub(sum1, t_cos_d);
    let sum3 = a.add(sum2, t_log);
    let sum4 = a.add(sum3, t_recip);
    let sum5 = a.add(sum4, t_recip_1);
    let sum6 = a.add(sum5, t_neg_exp);
    let sum7 = a.add(sum6, t_poly);
    let sum8 = a.add(sum7, t_scaled_poly);
    let sum9 = a.add(sum8, y);
    let res = integral(
        &mut a,
        sum9,
        0,
        2,
        &ass2(SymCarrier::F64),
        WorkBudget::new(4096),
    )
    .expect("full elementary sum integrates");
    assert_ne!(res.expr, sum9);

    // Degree > MAX_POLY_DEGREE bypasses polynomial fast-path and exercises `integrate_pow`
    // with `next_n >= 0` on `Int`, plus `require_float_carrier` rejections on `Int`:
    let xi = a.var(0, SymCarrier::Int);
    let ci1 = a.i64(1);
    let ui = a.add(xi, ci1);
    let c65_i = a.i64(65);
    let u65_i = a.pow(ui, c65_i);
    assert!(matches!(
        integral(
            &mut a,
            u65_i,
            0,
            1,
            &ass1(SymCarrier::Int),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotInCarrier
        })
    ));
    let exp_xi = a.exp(xi);
    let sin_xi = a.sin(xi);
    let log_xi = a.log(xi);
    for trans_i in [exp_xi, sin_xi, log_xi] {
        assert!(matches!(
            integral(
                &mut a,
                trans_i,
                0,
                1,
                &ass1(SymCarrier::Int),
                WorkBudget::new(1024)
            ),
            Err(SymRefusal::NoClosedForm {
                reason: NoClosedFormReason::NotInCarrier
            })
        ));
    }

    // Non-integer float exponent fails closed with OutsideFragment (exercises const_i64 None):
    let c_half = a.f64(CanonF64::new(1.5));
    let p_half = a.pow(u, c_half);
    assert!(matches!(
        integral(
            &mut a,
            p_half,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { .. }
        })
    ));

    // Scaled polynomial with non-polynomial constant factor `exp(y) * x` exercises
    // `integrate_elementary_core` polynomial fast-path after peeling constant factors!
    let exp_y = a.exp(y);
    let exp_y_x = a.mul(exp_y, x);
    assert!(
        integral(
            &mut a,
            exp_y_x,
            0,
            2,
            &ass2(SymCarrier::F64),
            WorkBudget::new(1024)
        )
        .is_ok()
    );

    // Match-linear edges: `exp(x + y)` (other var -> Err(false)) and `exp(0.0 * x + 1.0)` (max_deg == 0 -> Err(false)):
    let x_plus_y = a.add(x, y);
    let exp_xy = a.exp(x_plus_y);
    assert!(matches!(
        integral(
            &mut a,
            exp_xy,
            0,
            2,
            &ass2(SymCarrier::F64),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { .. }
        })
    ));
    let zero_f = a.f64(CanonF64::new(0.0));
    let zx = a.mul(zero_f, x);
    let zxp1 = a.add(zx, c1);
    let exp_z = a.exp(zxp1);
    assert!(matches!(
        integral(
            &mut a,
            exp_z,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { .. }
        })
    ));
    // `is_one_node` false branch via `2.0 / (2x + 1)` and `x^2 / (2x + 1)` and `2.0f32 / (2x + 1)`:
    let two_over_u = a.div(c2, u);
    assert!(
        integral(
            &mut a,
            two_over_u,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    let xf_t = a.var(0, SymCarrier::F32);
    let cf1_t = a.f32(CanonF32::new(1.0));
    let cf2_t = a.f32(CanonF32::new(2.0));
    let uf_t = a.add(xf_t, cf1_t);
    let two_f32_over_uf = a.div(cf2_t, uf_t);
    assert!(
        integral(
            &mut a,
            two_f32_over_uf,
            0,
            1,
            &ass1(SymCarrier::F32),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    // Diamond DAG inside `depends_on_var` (`!seen.insert(id)` -> line 422) + unit slope `a = 1` in `div_by_rat` (`1 / (x + 1)`):
    let xp1_d = a.add(x, c1);
    let recip_unit_slope = a.div(c1, xp1_d);
    let exp_x_d = a.exp(x);
    assert!(
        integral(
            &mut a,
            recip_unit_slope,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    // Non-literal constant numerator `y / (x + 1)` exercises `is_one_node` `_ => false` branch:
    let y_over_xp1 = a.div(y, xp1_d);
    assert!(
        integral(
            &mut a,
            y_over_xp1,
            0,
            2,
            &ass2(SymCarrier::F64),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    // Diamond constant factor `(y*y + y*y) * exp(x)` hits `!seen.insert(id)` in `depends_on_var`:
    let y_sq = a.mul(y, y);
    let y_diam = a.add(y_sq, y_sq);
    let y_diam_exp = a.mul(y_diam, exp_x_d);
    assert!(
        integral(
            &mut a,
            y_diam_exp,
            0,
            2,
            &ass2(SymCarrier::F64),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    // Subtraction of elementary functions exercises SymNode::Sub in eval_f64 certification:
    let sin_x_sub = a.sin(x);
    let sub_elem = a.sub(exp_x, sin_x_sub);
    assert!(
        integral(
            &mut a,
            sub_elem,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        )
        .is_ok()
    );

    // `is_one_node` & `is_zero_node` across Int, Rat, F32, F64 and non-one numerator `2.0 / log(x)`:
    let xf0 = a.var(0, SymCarrier::F32);
    let log_xf = a.log(xf0);
    let cf1 = a.f32(CanonF32::new(1.0));
    let cf0 = a.f32(CanonF32::new(0.0));
    assert!(
        integral(
            &mut a,
            cf0,
            0,
            1,
            &ass1(SymCarrier::F32),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    let f32_li = a.div(cf1, log_xf);
    assert!(matches!(
        integral(
            &mut a,
            f32_li,
            0,
            1,
            &ass1(SymCarrier::F32),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotElementary
        })
    ));
    let log_x_f64 = a.log(x);
    let two_over_log = a.div(c2, log_x_f64);
    assert!(matches!(
        integral(
            &mut a,
            two_over_log,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotElementary
        })
    ));
    let x_over_log = a.div(x, log_x_f64);
    assert!(matches!(
        integral(
            &mut a,
            x_over_log,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::OutsideFragment { .. }
        })
    ));
    let c0_i = a.i64(0);
    assert!(
        integral(
            &mut a,
            c0_i,
            0,
            1,
            &ass1(SymCarrier::Int),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    let c0_f64 = a.f64(CanonF64::new(0.0));
    assert!(
        integral(
            &mut a,
            c0_f64,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        )
        .is_ok()
    );

    // Pow forms: (2x+1)^3, (2x+1)^(-1) -> log, (2x+1)^(-2) over f64, f32, rat, and int.
    let p_pos = a.pow(u, c3);
    assert!(
        integral(
            &mut a,
            p_pos,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    let p_m1 = a.pow(u, cm1);
    assert!(
        integral(
            &mut a,
            p_m1,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    let cm2 = a.f64(CanonF64::new(-2.0));
    let p_m2 = a.pow(u, cm2);
    assert!(
        integral(
            &mut a,
            p_m2,
            0,
            1,
            &ass1(SymCarrier::F64),
            WorkBudget::new(1024)
        )
        .is_ok()
    );

    // F32 carrier with negative pow `(2x+1)^(-2)`, `1/(2x+1)`, and `exp(2x)`
    // (exercises ConstF32 in const_i64, const_from_i64, div_by_rat, is_one_node, eval_f64):
    let xf = a.var(0, SymCarrier::F32);
    let cf1 = a.f32(CanonF32::new(1.0));
    let cf2 = a.f32(CanonF32::new(2.0));
    let cfm2 = a.f32(CanonF32::new(-2.0));
    let two_xf = a.mul(cf2, xf);
    let uf = a.add(two_xf, cf1);
    let pf_neg = a.pow(uf, cfm2);
    assert!(
        integral(
            &mut a,
            pf_neg,
            0,
            1,
            &ass1(SymCarrier::F32),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    let recip_f32 = a.div(cf1, uf);
    assert!(
        integral(
            &mut a,
            recip_f32,
            0,
            1,
            &ass1(SymCarrier::F32),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    let ef = a.exp(uf);
    assert!(
        integral(
            &mut a,
            ef,
            0,
            1,
            &ass1(SymCarrier::F32),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    // Int carrier with negative power `(2x+1)^(-2)` exercises ConstInt in const_i64 + NotInCarrier!
    let xi_p = a.var(0, SymCarrier::Int);
    let ci_m2 = a.i64(-2);
    let pi_neg = a.pow(xi_p, ci_m2);
    assert!(matches!(
        integral(
            &mut a,
            pi_neg,
            0,
            1,
            &ass1(SymCarrier::Int),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotInCarrier
        })
    ));

    // Rat carrier: (2x+1)^(-2) succeeds, (2x+1)^(-1) & 1/(2x+1) fail #notInCarrier.
    let xr = a.var(0, SymCarrier::Rat);
    let cr2 = a.rat(Rat::from_int(Int::from(2)));
    let crm2 = a.rat(Rat::from_int(Int::from(-2)));
    let crm1 = a.rat(Rat::from_int(Int::from(-1)));
    let cr1 = a.rat(Rat::from_int(Int::from(1)));
    let two_xr = a.mul(cr2, xr);
    let ur = a.add(two_xr, cr1);
    let pr_m2 = a.pow(ur, crm2);
    assert!(
        integral(
            &mut a,
            pr_m2,
            0,
            1,
            &ass1(SymCarrier::Rat),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
    let pr_m1 = a.pow(ur, crm1);
    assert!(matches!(
        integral(
            &mut a,
            pr_m1,
            0,
            1,
            &ass1(SymCarrier::Rat),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotInCarrier
        })
    ));
    let recip_r = a.div(cr1, ur);
    assert!(matches!(
        integral(
            &mut a,
            recip_r,
            0,
            1,
            &ass1(SymCarrier::Rat),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotInCarrier
        })
    ));

    // Int carrier: (x + 1)^2 fails #notInCarrier via integrate_pow, x^0 succeeds via pow/poly.
    let xi = a.var(0, SymCarrier::Int);
    let ci1 = a.i64(1);
    let ci2 = a.i64(2);
    let ci0 = a.i64(0);
    let xip1 = a.add(xi, ci1);
    let pi_bad = a.pow(xip1, ci2);
    assert!(matches!(
        integral(
            &mut a,
            pi_bad,
            0,
            1,
            &ass1(SymCarrier::Int),
            WorkBudget::new(1024)
        ),
        Err(SymRefusal::NoClosedForm {
            reason: NoClosedFormReason::NotInCarrier
        })
    ));
    let pi_ok = a.pow(xi, ci0);
    assert!(
        integral(
            &mut a,
            pi_ok,
            0,
            1,
            &ass1(SymCarrier::Int),
            WorkBudget::new(1024)
        )
        .is_ok()
    );
}

#[test]
fn integral_all_liouville_witnesses_and_outside_fragment_edges() {
    let mut a = SymArena::new();
    let x = a.var(0, SymCarrier::F64);
    let y = a.var(1, SymCarrier::F64);
    let c1 = a.f64(CanonF64::new(1.0));
    let c2 = a.f64(CanonF64::new(2.0));
    let c3 = a.f64(CanonF64::new(3.0));
    let x2 = a.mul(x, x);
    let x_pow2 = a.pow(x, c2);
    let sin_x = a.sin(x);
    let cos_x = a.cos(x);
    let exp_x = a.exp(x);
    let log_x = a.log(x);

    // All Liouville #notElementary witnesses (exp(x^k) k>=2, sin(x)/x, cos(x)/x, exp(x)/(ax+b), 1/log(x)):
    let x3 = a.mul(x2, x);
    let x2p1 = a.add(x2, c1);
    let xp1 = a.add(x, c1);
    let xp2 = a.add(x, c2);
    let witnesses = [
        a.exp(x2),
        a.exp(x_pow2),
        a.exp(x3),
        a.div(sin_x, x),
        a.div(cos_x, x),
        a.div(exp_x, x),
        a.div(exp_x, xp1),
        a.div(c1, log_x),
    ];
    for w in witnesses {
        assert!(
            matches!(
                integral(
                    &mut a,
                    w,
                    0,
                    1,
                    &ass1(SymCarrier::F64),
                    WorkBudget::new(1024)
                ),
                Err(SymRefusal::NoClosedForm {
                    reason: NoClosedFormReason::NotElementary
                })
            ),
            "expected NotElementary for {w:?}"
        );
    }

    // Outside-fragment forms:
    let outside = [
        a.sin(exp_x),
        a.cos(x2),
        a.log(x2p1),
        a.exp(sin_x),
        a.div(c1, x2p1),
        a.pow(x, y),
        a.pow(sin_x, c3),
        a.div(xp1, xp2),
        a.mul(sin_x, cos_x),
        a.div(exp_x, x2p1),
    ];
    for (idx, o) in outside.into_iter().enumerate() {
        let got = integral(
            &mut a,
            o,
            0,
            2,
            &ass2(SymCarrier::F64),
            WorkBudget::new(1024),
        );
        assert!(
            matches!(
                got,
                Err(SymRefusal::NoClosedForm {
                    reason: NoClosedFormReason::OutsideFragment { .. }
                })
            ),
            "outside[{idx}] ({o:?}): expected OutsideFragment, got {got:?}"
        );
    }
}

#[test]
fn zir_gamma_lift_edge_rejections_fail_closed() -> Res {
    let mut interner = Interner::new();
    let mut arena = SymArena::new();
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_int = EdgeFact::typed(ZirType::Int);

    // 1. (Some(true), Some(true)) Gamma is neither && nor || -> UnsupportedZirNode.
    let mut mb = ModuleBuilder::new();
    let (_, root, ps) = mb.begin_function(
        interner.intern("g_both_true"),
        &[ParamSpec::new(f_bool.clone())],
        true,
        sp(),
    )?;
    let (b0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ct0) = mb.emit_const(b0, ConstVal::Bool(true), f_bool.clone(), sp())?;
    mb.set_region_results(b0, &[ct0])?;
    let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ct1) = mb.emit_const(b1, ConstVal::Bool(true), f_bool.clone(), sp())?;
    mb.set_region_results(b1, &[ct1])?;
    let (_, gout) = mb.emit_gamma(
        root,
        ps[0],
        &[],
        &[b0, b1],
        std::slice::from_ref(&f_bool),
        sp(),
    )?;
    mb.set_region_results(root, &[gout[0]])?;
    assert!(matches!(
        from_zir_region(&mb.finish(), root, &mut arena),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));

    // 2. Non-bool predicate to Gamma -> UnsupportedZirNode.
    let mut mb2 = ModuleBuilder::new();
    let (_, r2, ps2) = mb2.begin_function(
        interner.intern("g_int_pred"),
        &[ParamSpec::new(f_int)],
        true,
        sp(),
    )?;
    let (e2, _) = mb2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cf2) = mb2.emit_const(e2, ConstVal::Bool(false), f_bool.clone(), sp())?;
    mb2.set_region_results(e2, &[cf2])?;
    let (t2, _) = mb2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ct2) = mb2.emit_const(t2, ConstVal::Bool(true), f_bool.clone(), sp())?;
    mb2.set_region_results(t2, &[ct2])?;
    let (_, g2) = mb2.emit_gamma(
        r2,
        ps2[0],
        &[],
        &[e2, t2],
        std::slice::from_ref(&f_bool),
        sp(),
    )?;
    mb2.set_region_results(r2, &[g2[0]])?;
    assert!(matches!(
        from_zir_region(&mb2.finish(), r2, &mut arena),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));

    // 3. 3-branch Gamma -> UnsupportedZirNode; AND valid `||` short-circuit Gamma succeeds!
    let mut mb3 = ModuleBuilder::new();
    let (_, r3, ps3) = mb3.begin_function(
        interner.intern("g_three"),
        &[
            ParamSpec::new(f_bool.clone()),
            ParamSpec::new(f_bool.clone()),
        ],
        true,
        sp(),
    )?;
    let (e3, ep3) =
        mb3.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool.clone())])?;
    mb3.set_region_results(e3, &[ep3[0]])?;
    let (t3, tp3) =
        mb3.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool.clone())])?;
    let (_, nt3) = mb3.emit_prim(t3, PrimOp::Not, &[tp3[0]], f_bool.clone(), sp())?;
    mb3.set_region_results(t3, &[nt3])?;
    let (k3, kp3) =
        mb3.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool.clone())])?;
    mb3.set_region_results(k3, &[kp3[0]])?;
    let (_, g3) = mb3.emit_gamma(
        r3,
        ps3[0],
        &[ps3[1]],
        &[e3, t3, k3],
        std::slice::from_ref(&f_bool),
        sp(),
    )?;
    mb3.set_region_results(r3, &[g3[0]])?;
    assert!(matches!(
        from_zir_region(&mb3.finish(), r3, &mut arena),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));

    // 4. Short-circuit `a || !b` via Gamma with forwarded param (hits else_rid = !b, then_rid = true).
    let mut mb4 = ModuleBuilder::new();
    let (_, r4, ps4) = mb4.begin_function(
        interner.intern("g_or"),
        &[
            ParamSpec::new(f_bool.clone()),
            ParamSpec::new(f_bool.clone()),
        ],
        true,
        sp(),
    )?;
    let (e4, ep4) =
        mb4.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool.clone())])?;
    let (_, ne4) = mb4.emit_prim(e4, PrimOp::Not, &[ep4[0]], f_bool.clone(), sp())?;
    mb4.set_region_results(e4, &[ne4])?;
    let (t4, _) = mb4.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool.clone())])?;
    let (_, ct4) = mb4.emit_const(t4, ConstVal::Bool(true), f_bool.clone(), sp())?;
    mb4.set_region_results(t4, &[ct4])?;
    let (_, g4) = mb4.emit_gamma(
        r4,
        ps4[0],
        &[ps4[1]],
        &[e4, t4],
        std::slice::from_ref(&f_bool),
        sp(),
    )?;
    mb4.set_region_results(r4, &[g4[0]])?;
    let lifted = from_zir_region(&mb4.finish(), r4, &mut arena)?;
    assert_eq!(lifted.result_carrier, SymCarrier::Bool);

    // 5. Direct call to unknown function & Gamma branch with 0 results fail closed.
    let mut mb5 = ModuleBuilder::new();
    let (helper_fid, rh, ph) = mb5.begin_function(
        interner.intern("unknown_fn"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::F64))],
        true,
        sp(),
    )?;
    mb5.set_region_results(rh, &[ph[0]])?;
    let (_, r5, ps5) = mb5.begin_function(
        interner.intern("call_unknown"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::F64))],
        true,
        sp(),
    )?;
    let (_, co) = mb5.emit_apply(
        r5,
        zed_zir::ApplyTarget::Direct(helper_fid),
        &[ps5[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp(),
    )?;
    mb5.set_region_results(r5, &[co[0]])?;
    assert!(matches!(
        from_zir_region(&mb5.finish(), r5, &mut arena),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));

    let mut mb6 = ModuleBuilder::new();
    let (_, r6, ps6) = mb6.begin_function(
        interner.intern("g_empty_branch"),
        &[ParamSpec::new(f_bool.clone())],
        true,
        sp(),
    )?;
    let (e6, _) = mb6.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cf6) = mb6.emit_const(e6, ConstVal::Bool(false), f_bool.clone(), sp())?;
    mb6.set_region_results(e6, &[cf6])?;
    let (t6, _) = mb6.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g6) = mb6.emit_gamma(
        r6,
        ps6[0],
        &[],
        &[e6, t6],
        std::slice::from_ref(&f_bool),
        sp(),
    )?;
    mb6.set_region_results(r6, &[g6[0]])?;
    assert!(matches!(
        from_zir_region(&mb6.finish(), r6, &mut arena),
        Err(SymRefusal::UnsupportedZirRegion { .. })
    ));

    // 6. Math catalog unsupported op (`tan`) and 0-arg `exp()` fail closed;
    //    Gamma branch returning non-bool const (`Int(1)`) fails closed.
    let mut mb7 = ModuleBuilder::new();
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let (tan_fid, rtan, ptan) = mb7.begin_function(
        interner.intern("tan"),
        &[ParamSpec::new(f_f64.clone())],
        true,
        sp(),
    )?;
    mb7.set_region_results(rtan, &[ptan[0]])?;
    let (exp_fid, rexp, pexp) = mb7.begin_function(
        interner.intern("exp"),
        &[ParamSpec::new(f_f64.clone())],
        true,
        sp(),
    )?;
    mb7.set_region_results(rexp, &[pexp[0]])?;
    let (_, r7, ps7) = mb7.begin_function(
        interner.intern("call_tan"),
        &[ParamSpec::new(f_f64.clone())],
        true,
        sp(),
    )?;
    let (_, tan_out) = mb7.emit_apply(
        r7,
        zed_zir::ApplyTarget::Direct(tan_fid),
        &[ps7[0]],
        std::slice::from_ref(&f_f64),
        sp(),
    )?;
    mb7.set_region_results(r7, &[tan_out[0]])?;
    let (_, r8, _) = mb7.begin_function(interner.intern("call_exp0"), &[], true, sp())?;
    let (_, exp0_out) = mb7.emit_apply(
        r8,
        zed_zir::ApplyTarget::Direct(exp_fid),
        &[],
        std::slice::from_ref(&f_f64),
        sp(),
    )?;
    mb7.set_region_results(r8, &[exp0_out[0]])?;
    let m7 = mb7.finish();
    let math = zed_zir::JvpMathCatalog::from_module(&m7, &interner);
    assert!(matches!(
        zed_opt::symbolic::from_zir_region_with_math(&m7, r7, &mut arena, &math),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));
    assert!(matches!(
        zed_opt::symbolic::from_zir_region_with_math(&m7, r8, &mut arena, &math),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));

    let mut mb8 = ModuleBuilder::new();
    let f_int8 = EdgeFact::typed(ZirType::Int);
    let (_, r9, ps9) = mb8.begin_function(
        interner.intern("g_int_const_branch"),
        &[ParamSpec::new(f_bool.clone())],
        true,
        sp(),
    )?;
    let (e9, _) = mb8.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ci9) = mb8.emit_const(e9, ConstVal::Int(Int::one()), f_int8.clone(), sp())?;
    mb8.set_region_results(e9, &[ci9])?;
    let (t9, _) = mb8.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ct9) = mb8.emit_const(t9, ConstVal::Bool(true), f_bool.clone(), sp())?;
    mb8.set_region_results(t9, &[ct9])?;
    let (_, g9) = mb8.emit_gamma(
        r9,
        ps9[0],
        &[],
        &[e9, t9],
        std::slice::from_ref(&f_bool),
        sp(),
    )?;
    mb8.set_region_results(r9, &[g9[0]])?;
    assert!(matches!(
        from_zir_region(&mb8.finish(), r9, &mut arena),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));

    // 7. Indirect Apply node & LoadParam type mismatch & diamond/ArrayMake inside Gamma branch:
    let mut mb9 = ModuleBuilder::new();
    let (_, r_port, ps_p) = mb9.begin_function(
        interner.intern("p_call"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        sp(),
    )?;
    let (_, po) = mb9.emit_apply(
        r_port,
        zed_zir::ApplyTarget::Indirect,
        &[ps_p[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    mb9.set_region_results(r_port, &[po[0]])?;
    assert!(matches!(
        from_zir_region(&mb9.finish(), r_port, &mut arena),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));

    let mut mb10 = ModuleBuilder::new();
    let (_, r_lp, _) = mb10.begin_function(
        interner.intern("lp_mismatch"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        sp(),
    )?;
    let (_, lp_bad) = mb10.emit_load_param(r_lp, 0, EdgeFact::typed(ZirType::Bool), sp())?;
    mb10.set_region_results(r_lp, &[lp_bad])?;
    assert!(matches!(
        from_zir_region(&mb10.finish(), r_lp, &mut arena),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));

    let mut mb11 = ModuleBuilder::new();
    let (_, r11, ps11) = mb11.begin_function(
        interner.intern("g_diamond"),
        &[
            ParamSpec::new(f_bool.clone()),
            ParamSpec::new(f_bool.clone()),
        ],
        true,
        sp(),
    )?;
    let (e11, _) = mb11.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cf11) = mb11.emit_const(e11, ConstVal::Bool(false), f_bool.clone(), sp())?;
    mb11.set_region_results(e11, &[cf11])?;
    let (t11, tp11) =
        mb11.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool.clone())])?;
    let (_, nb11) = mb11.emit_prim(t11, PrimOp::Not, &[tp11[0]], f_bool.clone(), sp())?;
    let (_, xor11) = mb11.emit_prim(t11, PrimOp::Xor, &[nb11, nb11], f_bool.clone(), sp())?;
    mb11.set_region_results(t11, &[xor11])?;
    let (_, g11) = mb11.emit_gamma(
        r11,
        ps11[0],
        &[ps11[1]],
        &[e11, t11],
        std::slice::from_ref(&f_bool),
        sp(),
    )?;
    mb11.set_region_results(r11, &[g11[0]])?;
    let d_res = from_zir_region(&mb11.finish(), r11, &mut arena)?;
    assert_eq!(d_res.result_carrier, SymCarrier::Bool);

    let mut mb12 = ModuleBuilder::new();
    let (_, r12, ps12) = mb12.begin_function(
        interner.intern("g_bad_branch_val"),
        &[ParamSpec::new(f_bool.clone())],
        true,
        sp(),
    )?;
    let (e12, _) = mb12.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cf12) = mb12.emit_const(e12, ConstVal::Bool(false), f_bool.clone(), sp())?;
    mb12.set_region_results(e12, &[cf12])?;
    let (t12, tp12) = mb12.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Bool))],
    )?;
    mb12.set_region_results(t12, &[tp12[0]])?;
    let (_, g12) = mb12.emit_gamma(
        r12,
        ps12[0],
        &[],
        &[e12, t12],
        std::slice::from_ref(&f_bool),
        sp(),
    )?;
    mb12.set_region_results(r12, &[g12[0]])?;
    assert!(matches!(
        from_zir_region(&mb12.finish(), r12, &mut arena),
        Err(SymRefusal::UnsupportedZirRegion { .. })
    ));
    Ok(())
}
