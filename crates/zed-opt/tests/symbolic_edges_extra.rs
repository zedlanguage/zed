//! Additional targeted unit tests exercising Boolean normal form, polynomial,
//! derivative, and simplifier edge branches across `zed_opt::symbolic`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{DomainSummary, IntInterval, validate_module};

use zed_opt::symbolic::{
    AlgebraLaws, BinderAssumptions, BinderSpec, Monomial, Poly, SymArena, SymCarrier, SymId,
    SymRefusal, WorkBudget, anf, cnf, collect, derivative, dnf, domain_proves_nonneg,
    domain_proves_nonzero, expand, nnf, simplify, to_zir_region,
};

type Res = Result<(), Box<dyn Error>>;
const BD: WorkBudget = WorkBudget::DEFAULT;

#[test]
fn cov_bool_and_poly_budget_edges() -> Res {
    let mut a = SymArena::new();
    let safe = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Bool); 16]);
    let (b0, b1, b2, bt, bf) = (
        a.var(0, SymCarrier::Bool),
        a.var(1, SymCarrier::Bool),
        a.var(2, SymCarrier::Bool),
        a.bool(true),
        a.bool(false),
    );
    let (nbt, nbf, nb0, x01) = (a.not(bt), a.not(bf), a.not(b0), a.xor(b0, b1));
    let (nnb0, nx01) = (a.not(nb0), a.not(x01));
    for e in [bt, bf, nbt, nbf, nnb0, nx01] {
        let _ = nnf(&mut a, e, BD)?;
        let _ = dnf(&mut a, e, &safe, BD)?;
        let _ = cnf(&mut a, e, &safe, BD)?;
        let _ = anf(&mut a, e, &safe, BD)?;
    }
    assert_eq!(collect(&mut a, b0, &safe, BD)?.expr, b0);
    let no_pivot = a.or(b0, b1);
    assert_eq!(collect(&mut a, no_pivot, &safe, BD)?.expr, no_pivot);
    let (a01, a02) = (a.and(b0, b1), a.and(b0, b2));
    let o_pair = a.or(a01, a02);
    let residual = a.or(o_pair, bt);
    assert!(collect(&mut a, residual, &safe, BD).is_ok());
    let xf = a.var(0, SymCarrier::F64);
    assert!(matches!(
        nnf(&mut a, xf, BD),
        Err(SymRefusal::CarrierMismatch { .. })
    ));
    assert!(matches!(
        nnf(&mut a, SymId(9_999), BD),
        Err(SymRefusal::InvalidSymId { .. })
    ));

    let mut chain = b0;
    for i in 1..300u32 {
        let vi = a.var(i, SymCarrier::Bool);
        chain = a.or(chain, vi);
    }
    assert!(matches!(
        nnf(&mut a, chain, WorkBudget::new(4)),
        Err(SymRefusal::BudgetExceeded {
            operation: "nnf",
            ..
        })
    ));
    let mut chain20 = b0;
    for i in 1..20u32 {
        let vi = a.var(i, SymCarrier::Bool);
        chain20 = a.or(chain20, vi);
    }
    let safe20 = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Bool); 20]);
    assert!(matches!(
        dnf(&mut a, chain20, &safe20, WorkBudget::new(10)),
        Err(SymRefusal::BudgetExceeded {
            operation: "dnf",
            ..
        })
    ));

    let (f_and_b0, t_or_b0, t_and_t) = (a.and(bf, b0), a.or(bt, b0), a.and(bt, bt));
    let _ = anf(&mut a, f_and_b0, &safe, BD)?;
    let _ = dnf(&mut a, f_and_b0, &safe, BD)?;
    let _ = dnf(&mut a, t_or_b0, &safe, BD)?;
    let _ = dnf(&mut a, t_and_t, &safe, BD)?;
    let _ = cnf(&mut a, t_or_b0, &safe, BD)?;
    let (a12, a20) = (a.and(b1, b2), a.and(b2, b0));
    let tie_or = a.or(a01, a12);
    let _ = collect(&mut a, tie_or, &safe, BD)?;
    let tie3 = a.or(tie_or, a20);
    let _ = collect(&mut a, tie3, &safe, BD)?;
    let absorb = a.or(b0, a01);
    let _ = collect(&mut a, absorb, &safe, BD)?;
    let na01 = a.not(a01);
    let shared_nnf = a.and(a01, na01);
    let _ = nnf(&mut a, shared_nnf, BD)?;

    let mut xchain = b0;
    for i in 1..12u32 {
        let vi = a.var(i, SymCarrier::Bool);
        xchain = a.xor(xchain, vi);
    }
    assert!(matches!(
        anf(&mut a, xchain, &safe, WorkBudget::new(4)),
        Err(SymRefusal::BudgetExceeded {
            operation: "anf",
            ..
        })
    ));
    let mut wide_or1 = b0;
    let mut wide_or2 = a.var(4, SymCarrier::Bool);
    for i in 1..4u32 {
        let v1 = a.var(i, SymCarrier::Bool);
        let v2 = a.var(4 + i, SymCarrier::Bool);
        wide_or1 = a.or(wide_or1, v1);
        wide_or2 = a.or(wide_or2, v2);
    }
    let big_anf_and = a.and(wide_or1, wide_or2);
    assert!(matches!(
        anf(&mut a, big_anf_and, &safe, WorkBudget::new(2)),
        Err(SymRefusal::BudgetExceeded {
            operation: "anf",
            ..
        })
    ));
    let safe300 = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Bool); 300]);
    assert!(matches!(
        collect(&mut a, chain, &safe300, WorkBudget::new(4)),
        Err(SymRefusal::BudgetExceeded {
            operation: "collect",
            ..
        })
    ));
    // Extra anf/dnf/cnf/collect refusal & duplicate-literal branches.
    assert!(matches!(
        anf(&mut a, SymId(9_999), &safe, BD),
        Err(SymRefusal::InvalidSymId { .. })
    ));
    assert!(matches!(
        anf(&mut a, xf, &safe, BD),
        Err(SymRefusal::CarrierMismatch { .. })
    ));
    assert!(matches!(
        anf(&mut a, chain, &safe300, WorkBudget::new(4)),
        Err(SymRefusal::BudgetExceeded {
            operation: "anf",
            ..
        })
    ));
    assert!(matches!(
        collect(&mut a, SymId(9_999), &safe, BD),
        Err(SymRefusal::InvalidSymId { .. })
    ));
    assert!(matches!(
        collect(&mut a, xf, &safe, BD),
        Err(SymRefusal::CarrierMismatch { .. })
    ));
    let dup_and = a.and(b0, b0);
    let dup_or = a.or(dup_and, a01);
    let _ = collect(&mut a, dup_or, &safe, BD)?;
    // anf_mul parity.len() > budget where predicted (3*2=6) <= 2*budget (8) yet 6 > 4.
    let (v3, v4, v5) = (
        a.var(3, SymCarrier::Bool),
        a.var(4, SymCarrier::Bool),
        a.var(5, SymCarrier::Bool),
    );
    let x3a = a.xor(b0, b1);
    let x3 = a.xor(x3a, b2);
    let x2 = a.xor(v4, v5);
    let mul_6 = a.and(x3, x2);
    assert!(matches!(
        anf(&mut a, mul_6, &safe, WorkBudget::new(4)),
        Err(SymRefusal::BudgetExceeded {
            operation: "anf",
            ..
        })
    ));
    assert!(matches!(
        dnf(&mut a, SymId(9_999), &safe, BD),
        Err(SymRefusal::InvalidSymId { .. })
    ));
    assert!(matches!(
        dnf(&mut a, xf, &safe, BD),
        Err(SymRefusal::CarrierMismatch { .. })
    ));
    assert!(matches!(
        dnf(&mut a, chain, &safe300, WorkBudget::new(4)),
        Err(SymRefusal::BudgetExceeded {
            operation: "nnf",
            ..
        })
    ));
    let (xa, xb) = (a.xor(b0, b1), a.xor(b2, v3));
    let xab = a.xor(xa, xb);
    let x_big = a.xor(xab, v4);
    assert!(matches!(
        dnf(&mut a, x_big, &safe, WorkBudget::new(2)),
        Err(SymRefusal::BudgetExceeded {
            operation: "dnf",
            ..
        })
    ));
    assert!(matches!(
        cnf(&mut a, x_big, &safe, WorkBudget::new(2)),
        Err(SymRefusal::BudgetExceeded {
            operation: "cnf",
            ..
        })
    ));
    Ok(())
}

#[test]
fn cov_poly_deriv_simplify_and_hardening_edges() -> Res {
    let mut a = SymArena::new();
    let (px, py) = (Poly::var(SymCarrier::Int, 0), Poly::var(SymCarrier::Int, 1));
    assert_eq!(py.poly_add(&px, BD)?.format_canonical(), "v0 + v1");
    let (mut p_a, mut p_b) = (Poly::zero(SymCarrier::Int), Poly::zero(SymCarrier::Int));
    for i in 0..4u32 {
        p_a = p_a.poly_add(&Poly::var(SymCarrier::Int, i), BD)?;
        p_b = p_b.poly_add(&Poly::var(SymCarrier::Int, 4 + i), BD)?;
    }
    assert!(matches!(
        p_a.poly_mul(&p_b, WorkBudget::new(8)),
        Err(SymRefusal::BudgetExceeded {
            operation: "poly_mul",
            ..
        })
    ));
    let mut p10 = Poly::zero(SymCarrier::Int);
    for i in 0..10u32 {
        p10 = p10.poly_add(&Poly::var(SymCarrier::Int, i), BD)?;
    }
    assert!(matches!(
        p10.poly_pow(1000, WorkBudget::new(64)),
        Err(SymRefusal::BudgetExceeded {
            operation: "poly_pow",
            ..
        })
    ));
    // Single-term poly_pow overflow + Monomial exponent overflow + rat_to_canon_f64 edges.
    assert!(matches!(
        px.poly_sub(&Poly::var(SymCarrier::Rat, 0), BD),
        Err(SymRefusal::CarrierMismatch { .. })
    ));
    assert_eq!(
        px.poly_sub(&Poly::constant(SymCarrier::Int, Rat::one()), BD)?
            .format_canonical(),
        "v0 - 1"
    );
    assert!(matches!(
        p_a.poly_add(&p_b, WorkBudget::new(1)),
        Err(SymRefusal::BudgetExceeded {
            operation: "poly_add",
            ..
        })
    ));
    assert!(matches!(
        p10.poly_pow(u32::MAX, WorkBudget::new(64)),
        Err(SymRefusal::BudgetExceeded {
            operation: "poly_pow",
            ..
        })
    ));
    let p_2x = Poly::constant(SymCarrier::Int, Rat::from_int(Int::from(2))).poly_mul(&px, BD)?;
    assert!(matches!(
        p_2x.poly_pow(2_000_000, BD),
        Err(SymRefusal::NumericOverflow { .. })
    ));
    let big_pow_x = px.poly_pow(u32::MAX / 2 + 1, BD)?;
    assert!(matches!(
        big_pow_x.poly_pow(2, BD),
        Err(SymRefusal::NumericOverflow { .. })
    ));
    assert!(matches!(
        big_pow_x.poly_mul(&big_pow_x, BD),
        Err(SymRefusal::NumericOverflow { .. })
    ));
    let big_mono = big_pow_x.terms()[0].0.clone();
    assert_eq!(big_mono.mul(&big_mono).total_degree(), u64::from(u32::MAX));
    assert!(Monomial::var(0).checked_mul(&Monomial::var(0)).is_some());
    let huge_f64 = Poly::constant(SymCarrier::F64, Rat::from_int(Int::pow2(2000)));
    let neg_huge_f64 = huge_f64.neg();
    let tiny_f64 = Poly::constant(
        SymCarrier::F64,
        Rat::new(Int::one(), Int::pow2(2000)).map_err(|e| e.to_string())?,
    );
    let neg_tiny_f64 = tiny_f64.neg();
    let neg_small_f64 = Poly::constant(
        SymCarrier::F64,
        Rat::new(Int::from(-3), Int::from(2)).map_err(|e| e.to_string())?,
    );
    let subnormal_f64 = Poly::constant(
        SymCarrier::F64,
        Rat::new(Int::one(), Int::pow2(1050)).map_err(|e| e.to_string())?,
    );
    let neg_subnormal_f64 = subnormal_f64.neg();
    for p in [
        &huge_f64,
        &neg_huge_f64,
        &tiny_f64,
        &neg_tiny_f64,
        &neg_small_f64,
        &neg_subnormal_f64,
    ] {
        let _ = p.to_sym_expr(&mut a)?;
    }
    let sub_id = subnormal_f64.to_sym_expr(&mut a)?;
    assert_eq!(
        a.get(sub_id),
        Some(&zed_opt::symbolic::SymNode::ConstF64(CanonF64::new(
            f64::from_bits(1u64 << 24)
        )))
    );
    let nan_f32 = a.f32(CanonF32::new(f32::NAN));
    assert!(matches!(
        expand(&mut a, nan_f32, AlgebraLaws::Reals, BD),
        Err(SymRefusal::NonPolynomialExpr { .. })
    ));
    assert!(matches!(
        expand(&mut a, SymId(9_999), AlgebraLaws::StrictIeee, BD),
        Err(SymRefusal::InvalidSymId { .. })
    ));

    let (xi, neg5) = (a.var(0, SymCarrier::Int), a.i64(-5));
    assert!(
        expand(&mut a, xi, AlgebraLaws::StrictIeee, BD)?
            .1
            .trace
            .steps
            .is_empty()
    );
    assert_eq!(
        expand(&mut a, neg5, AlgebraLaws::StrictIeee, BD)?.1.expr,
        neg5
    );
    let mut chain300 = xi;
    let c1 = a.i64(1);
    for _ in 0..300 {
        chain300 = a.add(chain300, c1);
    }
    assert!(matches!(
        expand(
            &mut a,
            chain300,
            AlgebraLaws::StrictIeee,
            WorkBudget::new(4)
        ),
        Err(SymRefusal::BudgetExceeded {
            operation: "expand",
            ..
        })
    ));
    assert!(matches!(
        simplify(
            &mut a,
            chain300,
            &BinderAssumptions::new(),
            AlgebraLaws::StrictIeee,
            WorkBudget::new(4)
        ),
        Err(SymRefusal::BudgetExceeded {
            operation: "simplify",
            ..
        })
    ));

    // deriv remaining branches (`make_neg` on 0, `make_sub` on `0 - dv`).
    let (c0, r1) = (a.rat(Rat::zero()), a.rat(Rat::one()));
    let xr = a.var(0, SymCarrier::Rat);
    let neg_c = a.neg(r1);
    assert_eq!(
        derivative(&mut a, neg_c, 0, AlgebraLaws::StrictIeee, BD)?.expr,
        c0
    );
    let c_minus_x = a.sub(r1, xr);
    assert!(derivative(&mut a, c_minus_x, 0, AlgebraLaws::StrictIeee, BD).is_ok());

    // simplify & simplify_rules remaining branches + diamond domain_proves_nonzero.
    let assum = BinderAssumptions::new();
    let add_xy = a.add(xi, xi);
    assert!(!domain_proves_nonzero(&a, add_xy, &assum));
    let mut diamond = a.i64(2);
    for _ in 0..40 {
        diamond = a.mul(diamond, diamond);
    }
    assert!(domain_proves_nonzero(&a, diamond, &assum));
    let (xf, yf) = (a.var(0, SymCarrier::F64), a.var(1, SymCarrier::F64));
    let (ex, lx, sx, cx) = (a.exp(xf), a.log(xf), a.sin(xf), a.cos(xf));
    for tr in [ex, lx, sx, cx] {
        let _ = simplify(&mut a, tr, &assum, AlgebraLaws::StrictIeee, BD)?;
    }
    let (rn1, r2, r3, f2, f3) = (
        a.rat(Rat::from_int(Int::from(-1))),
        a.rat(Rat::from_int(Int::from(2))),
        a.rat(Rat::from_int(Int::from(3))),
        a.f64(CanonF64::new(2.0)),
        a.f64(CanonF64::new(3.0)),
    );
    let rm1 = a.mul(rn1, xr);
    let nxr = a.neg(xr);
    assert_eq!(
        simplify(&mut a, rm1, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        nxr
    );
    let xr_a2 = a.add(xr, r2);
    let xr_a23 = a.add(xr_a2, r3);
    let xr_m2 = a.mul(xr, r2);
    let xr_m23 = a.mul(xr_m2, r3);
    let xf_m2 = a.mul(xf, f2);
    let xf_m23 = a.mul(xf_m2, f3);
    let _ = simplify(&mut a, xr_a23, &assum, AlgebraLaws::StrictIeee, BD)?;
    let _ = simplify(&mut a, xr_m23, &assum, AlgebraLaws::StrictIeee, BD)?;
    let _ = simplify(&mut a, xf_m23, &assum, AlgebraLaws::Reals, BD)?;
    let (f_sub_xy, f_div_xy, f_pow_xy) = (a.sub(xf, yf), a.div(xf, yf), a.pow(xf, yf));
    let (f32_2, f32_3) = (a.f32(CanonF32::new(2.0)), a.f32(CanonF32::new(3.0)));
    let (f64_p, f32_p) = (a.pow(f2, f3), a.pow(f32_2, f32_3));
    let xf_plus_2 = a.add(xf, f2);
    let f_div_nonmul = a.div(xf_plus_2, f3);
    let xi_sq = a.mul(xi, xi);
    let (xi_add_nonconst, xi_mul_nonconst) = (a.add(add_xy, xi), a.mul(xi_sq, xi));
    for e in [
        f_sub_xy,
        f_div_xy,
        f_pow_xy,
        f64_p,
        f32_p,
        f_div_nonmul,
        xi_add_nonconst,
        xi_mul_nonconst,
    ] {
        let _ = simplify(&mut a, e, &assum, AlgebraLaws::Reals, BD)?;
    }
    let r_big_e = a.rat(Rat::from_int(Int::from(2_000_000)));
    let r_ovf = a.pow(r2, r_big_e);
    assert!(matches!(
        simplify(&mut a, r_ovf, &assum, AlgebraLaws::StrictIeee, BD),
        Err(SymRefusal::NumericOverflow { .. })
    ));
    let (w0, wz, wm1) = (a.var(0, SymCarrier::Int), a.i64(0), a.i64(-1));
    let (wa0, wom1, wxm1) = (a.and(w0, wz), a.or(w0, wm1), a.xor(w0, wm1));
    assert_eq!(
        simplify(&mut a, wa0, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        wz
    );
    assert_eq!(
        simplify(&mut a, wom1, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        wm1
    );
    let nw0 = a.not(w0);
    assert_eq!(
        simplify(&mut a, wxm1, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        nw0
    );
    // Failure-preserving simplify + remaining simplify/simplify_rules branches.
    assert!(matches!(
        simplify(&mut a, SymId(9_999), &assum, AlgebraLaws::StrictIeee, BD),
        Err(SymRefusal::InvalidSymId { .. })
    ));
    let mixed_add = a.add(xi, xr);
    let mixed_div = a.div(xi, xr);
    assert!(matches!(
        expand(&mut a, mixed_add, AlgebraLaws::StrictIeee, BD),
        Err(SymRefusal::CarrierMismatch { .. })
    ));
    assert!(matches!(
        expand(&mut a, mixed_div, AlgebraLaws::StrictIeee, BD),
        Err(SymRefusal::CarrierMismatch { .. })
    ));
    let half = a.rat(Rat::new(Int::one(), Int::from(2)).map_err(|e| e.to_string())?);
    let half_pow = a.pow(half, half);
    assert_eq!(
        simplify(&mut a, half_pow, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        half_pow
    );
    let f0 = a.f64(CanonF64::new(0.0));
    let f0_mul_x = a.mul(f0, xf);
    assert_eq!(
        simplify(&mut a, f0_mul_x, &assum, AlgebraLaws::Reals, BD)?.expr,
        f0
    );
    let xi_m0 = a.mul(xi, wz);
    assert_eq!(
        simplify(&mut a, xi_m0, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        wz
    );
    let nz_x = BinderAssumptions::from_specs(vec![
        BinderSpec::new(SymCarrier::Int).with_domain(zed_zir::DomainSummary::from_interval(
            zed_zir::IntInterval::at_least(Int::one()),
        )),
        BinderSpec::new(SymCarrier::Int),
    ]);
    let yi = a.var(1, SymCarrier::Int);
    let x_mul_y = a.mul(xi, yi);
    let xy_div_x = a.div(x_mul_y, xi);
    assert_eq!(
        simplify(&mut a, xy_div_x, &nz_x, AlgebraLaws::StrictIeee, BD)?.expr,
        yi
    );
    let i2 = a.i64(2);
    let (xi_p2, w_and, w_or, w_xor) = (a.pow(xi, i2), a.and(w0, yi), a.or(w0, yi), a.xor(w0, yi));
    for e in [xi_p2, w_and, w_or, w_xor] {
        assert_eq!(
            simplify(&mut a, e, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
            e
        );
    }
    let risky_div = a.div(c1, xi);
    let z_mul_risky = a.mul(wz, risky_div);
    let risky_sub_self = a.sub(risky_div, risky_div);
    let z_and_risky = a.and(wz, risky_div);
    let one_pow_risky = a.pow(c1, risky_div);
    let risky_pow_zero = a.pow(risky_div, wz);
    let risky_mod_nz = a.rem(risky_div, c1);
    for e in [
        z_mul_risky,
        risky_sub_self,
        z_and_risky,
        one_pow_risky,
        risky_pow_zero,
        risky_mod_nz,
    ] {
        assert_eq!(
            simplify(&mut a, e, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
            e
        );
    }
    // domain_proves_nonzero false edges + F32 assoc/div-cancel + Not fallthrough.
    let (f64_0, f64_nan, f32_0, f32_nan) = (
        a.f64(CanonF64::new(0.0)),
        a.f64(CanonF64::new(f64::NAN)),
        a.f32(CanonF32::new(0.0)),
        a.f32(CanonF32::new(f32::NAN)),
    );
    let r0 = a.rat(Rat::zero());
    for z in [wz, r0, f64_0, f64_nan, f32_0, f32_nan, SymId(9_999)] {
        assert!(!domain_proves_nonzero(&a, z, &assum));
    }
    let xf32 = a.var(0, SymCarrier::F32);
    let (f32_1, f32_2, f32_3) = (
        a.f32(CanonF32::new(1.0)),
        a.f32(CanonF32::new(2.0)),
        a.f32(CanonF32::new(3.0)),
    );
    let fa1 = a.add(xf32, f32_1);
    let fa12 = a.add(fa1, f32_2);
    let fm2 = a.mul(xf32, f32_2);
    let fm23 = a.mul(fm2, f32_3);
    let _ = simplify(&mut a, fa12, &assum, AlgebraLaws::Reals, BD)?;
    let _ = simplify(&mut a, fm23, &assum, AlgebraLaws::Reals, BD)?;
    let nz_f32 = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::F32).with_domain(
        zed_zir::DomainSummary::from_interval(zed_zir::IntInterval::at_least(Int::one())),
    )]);
    let f32_2_mul_x = a.mul(f32_2, xf32);
    let f32_div_left = a.div(f32_2_mul_x, xf32);
    assert_eq!(
        simplify(&mut a, f32_div_left, &nz_f32, AlgebraLaws::Reals, BD)?.expr,
        f32_2
    );
    let f32_x_mul_2 = a.mul(xf32, f32_2);
    let f32_div_right = a.div(f32_x_mul_2, xf32);
    assert_eq!(
        simplify(&mut a, f32_div_right, &nz_f32, AlgebraLaws::Reals, BD)?.expr,
        f32_2
    );
    let b0 = a.var(0, SymCarrier::Bool);
    let nb0 = a.not(b0);
    assert_eq!(
        simplify(&mut a, nb0, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        nb0
    );
    Ok(())
}

#[test]
fn regressions_euclid_rat_mod_pow_one_diamond_collect_zir_lower_and_mixed_deriv() -> Res {
    let mut a = SymArena::new();
    let assum = BinderAssumptions::new();

    // 1. ConstRat Mod MUST NOT fold via Pow wildcard (5r mod 3r != 125r, 5r mod 0r != 1r).
    let (r5, r3, r0, r1) = (
        a.rat(Rat::from_int(Int::from(5))),
        a.rat(Rat::from_int(Int::from(3))),
        a.rat(Rat::zero()),
        a.rat(Rat::one()),
    );
    let r5_mod_3 = a.rem(r5, r3);
    let r5_mod_0 = a.rem(r5, r0);
    assert_eq!(
        simplify(&mut a, r5_mod_3, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        r5_mod_3
    );
    assert_eq!(
        simplify(&mut a, r5_mod_0, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        r5_mod_0
    );
    // Positive-modulus `mod` safety across Mul / Pow / shared diamond (`expr_proves_positive`).
    let pos_x = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Int).with_domain(
        DomainSummary::from_interval(IntInterval::at_least(Int::one())),
    )]);
    let (xi_p, i0_p, i2_p) = (a.var(0, SymCarrier::Int), a.i64(0), a.i64(2));
    let x_mul_x = a.mul(xi_p, xi_p);
    let x_pow_2 = a.pow(xi_p, i2_p);
    let m_diam = a.rem(i0_p, x_mul_x);
    let m_pow = a.rem(i0_p, x_pow_2);
    assert!(!a.may_fail_expr(m_diam, &pos_x));
    assert!(!a.may_fail_expr(m_pow, &pos_x));
    assert_eq!(
        simplify(&mut a, m_diam, &pos_x, AlgebraLaws::StrictIeee, BD)?.expr,
        i0_p
    );
    assert_eq!(
        simplify(&mut a, m_pow, &pos_x, AlgebraLaws::StrictIeee, BD)?.expr,
        i0_p
    );

    // 2. Failure-safe `1 ^ b`: refuse `1 ^ (-5)` and unbounded `1 ^ x`, fold `1 ^ x` when `x >= 0`.
    let (i1, im5, xi) = (a.i64(1), a.i64(-5), a.var(0, SymCarrier::Int));
    let one_pow_neg5 = a.pow(i1, im5);
    let one_pow_x = a.pow(i1, xi);
    assert_eq!(
        simplify(&mut a, one_pow_neg5, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        one_pow_neg5
    );
    assert_eq!(
        simplify(&mut a, one_pow_x, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        one_pow_x
    );
    let nonneg_iv =
        BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Int).with_domain(
            DomainSummary::from_interval(IntInterval::at_least(Int::zero())),
        )]);
    assert_eq!(
        simplify(&mut a, one_pow_x, &nonneg_iv, AlgebraLaws::StrictIeee, BD)?.expr,
        i1
    );
    let nonneg_set = DomainSummary {
        finite_set: Some(vec![Int::zero(), Int::from(2)]),
        ..DomainSummary::default()
    };
    assert!(domain_proves_nonneg(&nonneg_set));
    assert!(!domain_proves_nonneg(&DomainSummary::bottom()));
    let neg_set = DomainSummary {
        finite_set: Some(vec![Int::from(-1), Int::from(2)]),
        ..DomainSummary::default()
    };
    assert!(!domain_proves_nonneg(&neg_set));
    let nonneg_fset = BinderAssumptions::from_specs(vec![
        BinderSpec::new(SymCarrier::Int).with_domain(nonneg_set),
    ]);
    assert_eq!(
        simplify(&mut a, one_pow_x, &nonneg_fset, AlgebraLaws::StrictIeee, BD)?.expr,
        i1
    );
    // Rat `1r ^ b`: safe on Int const/var or integer Rat const; refused on non-integer Rat or Rat var.
    let (xr, r_half) = (
        a.var(1, SymCarrier::Rat),
        a.rat(Rat::new(Int::one(), Int::from(2)).map_err(|e| e.to_string())?),
    );
    let r1_pow_xi = a.pow(r1, xi);
    let r1_pow_r3 = a.pow(r1, r3);
    let r1_pow_xr = a.pow(r1, xr);
    let r1_pow_half = a.pow(r1, r_half);
    assert_eq!(
        simplify(&mut a, r1_pow_xi, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        r1
    );
    assert_eq!(
        simplify(&mut a, r1_pow_r3, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        r1
    );
    assert_eq!(
        simplify(&mut a, r1_pow_xr, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        r1_pow_xr
    );
    assert_eq!(
        simplify(&mut a, r1_pow_half, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        r1_pow_half
    );

    // 3. `collect` on 35-node shared Or/And diamonds under tight WorkBudget::new(16): O(|DAG|), zero OOM.
    let safe_b = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Bool); 32]);
    let b0 = a.var(0, SymCarrier::Bool);
    let mut or_diam = b0;
    let mut and_diam = b0;
    for _ in 0..35 {
        or_diam = a.or(or_diam, or_diam);
        and_diam = a.and(and_diam, and_diam);
    }
    assert_eq!(
        collect(&mut a, or_diam, &safe_b, WorkBudget::new(16))?.expr,
        b0
    );
    assert_eq!(
        collect(&mut a, and_diam, &safe_b, WorkBudget::new(16))?.expr,
        b0
    );
    // Non-shared wide 20-term Or hits collect's WorkBudget cleanly.
    let mut wide_or = b0;
    for i in 1..20u32 {
        let vi = a.var(i, SymCarrier::Bool);
        wide_or = a.or(wide_or, vi);
    }
    assert!(matches!(
        collect(&mut a, wide_or, &safe_b, WorkBudget::new(10)),
        Err(SymRefusal::BudgetExceeded {
            operation: "collect",
            ..
        })
    ));

    // 4. `to_zir_region` sparse index refusal (`u32::MAX`) + conflicting positional carrier refusal.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let sparse_v = a.var(u32::MAX, SymCarrier::Int);
    assert!(matches!(
        to_zir_region(&a, sparse_v, &assum, interner.intern("sparse"), sp),
        Err(SymRefusal::BudgetExceeded {
            operation: "to_zir_region",
            ..
        })
    ));
    let v0_i = a.var(0, SymCarrier::Int);
    let v0_r = a.var(0, SymCarrier::Rat);
    let bad_conflict = a.add(v0_i, v0_r);
    assert!(matches!(
        to_zir_region(&a, bad_conflict, &assum, interner.intern("conf"), sp),
        Err(SymRefusal::CarrierMismatch {
            expected: SymCarrier::Int,
            found: SymCarrier::Rat
        })
    ));
    let rat_assum = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Rat)]);
    assert!(matches!(
        to_zir_region(&a, v0_i, &rat_assum, interner.intern("conf_a"), sp),
        Err(SymRefusal::CarrierMismatch {
            expected: SymCarrier::Rat,
            found: SymCarrier::Int
        })
    ));

    // 5. Mixed-carrier `Pow(F64|F32|Rat, ConstInt(k))` derivative preserves base carrier everywhere.
    let (xf64, xf32, xrat) = (
        a.var(0, SymCarrier::F64),
        a.var(0, SymCarrier::F32),
        a.var(0, SymCarrier::Rat),
    );
    let (i2, i3) = (a.i64(2), a.i64(3));
    for (base, exp, want_carrier, name) in [
        (xf64, i2, SymCarrier::F64, "df64_2"),
        (xf64, i3, SymCarrier::F64, "df64_3"),
        (xf32, i3, SymCarrier::F32, "df32_3"),
        (xrat, i2, SymCarrier::Rat, "drat_2"),
        (xrat, i3, SymCarrier::Rat, "drat_3"),
    ] {
        let p = a.pow(base, exp);
        let d = derivative(&mut a, p, 0, AlgebraLaws::StrictIeee, BD)?;
        assert_eq!(a.carrier(d.expr), Some(want_carrier));
        let laws_exp = if want_carrier.is_float() {
            AlgebraLaws::Reals
        } else {
            AlgebraLaws::StrictIeee
        };
        let (poly, _) = expand(&mut a, d.expr, laws_exp, BD)?;
        assert_eq!(poly.carrier(), want_carrier);
        let simp = simplify(&mut a, d.expr, &assum, AlgebraLaws::StrictIeee, BD)?;
        assert_eq!(a.carrier(simp.expr), Some(want_carrier));
        validate_module(&to_zir_region(
            &a,
            d.expr,
            &assum,
            interner.intern(name),
            sp,
        )?)?;
    }
    Ok(())
}
