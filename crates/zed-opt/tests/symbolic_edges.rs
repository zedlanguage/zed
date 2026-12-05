//! Integration edge tests exercising carrier, constant-folding, polynomial,
//! derivative, simplifier, and ZIR lift/lower branches of `zed_opt::symbolic`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, validate_module,
};

use zed_opt::symbolic::{
    AlgebraLaws, BinderAssumptions, BinderSpec, Poly, SemanticChange, SymArena, SymCarrier, SymId,
    SymNode, SymRefusal, WorkBudget, derivative, domain_proves_nonzero, expand, from_zir_region,
    simplify, to_zir_region,
};

type Res = Result<(), Box<dyn Error>>;
const BD: WorkBudget = WorkBudget::DEFAULT;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn cov_core_carriers_budget_and_arena_ops() {
    assert_eq!(WorkBudget::default(), WorkBudget::DEFAULT);
    assert_eq!(
        SemanticChange::FloatRealLaws.join(SemanticChange::Exact),
        SemanticChange::FloatRealLaws
    );
    assert_eq!(
        SemanticChange::FloatRealLaws.join(SemanticChange::FloatRealLaws),
        SemanticChange::FloatRealLaws
    );
    for (zt, want) in [
        (ZirType::Int, Some(SymCarrier::Int)),
        (ZirType::Rat, Some(SymCarrier::Rat)),
        (ZirType::F64, Some(SymCarrier::F64)),
        (ZirType::F32, Some(SymCarrier::F32)),
        (ZirType::Bool, Some(SymCarrier::Bool)),
        (ZirType::Str, None),
    ] {
        assert_eq!(SymCarrier::from_zir_type(&zt), want);
        if let Some(c) = want {
            assert_eq!(c.to_zir_type(), zt);
        }
    }
    let mut a = SymArena::new();
    let assum = BinderAssumptions::new();
    let (xi, xf) = (a.var(0, SymCarrier::Int), a.var(1, SymCarrier::F64));
    let r_pos = a.rat(Rat::from_int(Int::from(2)));
    let r_neg = a.rat(Rat::from_int(Int::from(-2)));
    let (div_r, log_r, pow_r) = (a.div(xi, xi), a.log(xf), a.pow(xi, r_neg));
    assert!(a.may_fail_expr(div_r, &assum));
    assert!(a.may_fail_expr(log_r, &assum));
    assert!(a.may_fail_expr(pow_r, &assum));
    assert!(a.may_fail_expr(SymId(9_999), &assum));
    assert!(a.is_const_nonneg_int(r_pos));
    assert!(!a.is_const_nonneg_int(r_neg));
    assert!(!a.is_const_nonneg_int(xi));
    let (bf, bt) = (a.bool(false), a.bool(true));
    let (f32_0, f32_1) = (a.f32(CanonF32::new(0.0)), a.f32(CanonF32::new(1.0)));
    assert_eq!(a.zero_of(SymCarrier::Bool), bf);
    assert_eq!(a.one_of(SymCarrier::Bool), bt);
    assert_eq!(a.zero_of(SymCarrier::F32), f32_0);
    assert_eq!(a.one_of(SymCarrier::F32), f32_1);
}

#[test]
fn cov_poly_and_expand_branches() -> Res {
    let mut a = SymArena::new();
    let p_zero = Poly::constant(SymCarrier::Int, Rat::zero());
    assert!(p_zero.is_zero());
    let (px, py) = (Poly::var(SymCarrier::Int, 0), Poly::var(SymCarrier::Int, 1));
    assert!(px.poly_mul(&p_zero, BD)?.is_zero());
    assert!(p_zero.poly_mul(&px, BD)?.is_zero());
    assert_eq!(
        px.poly_pow(0, BD)?,
        Poly::constant(SymCarrier::Int, Rat::one())
    );
    assert_eq!(px.poly_pow(1, BD)?, px);
    assert!(p_zero.poly_pow(4, BD)?.is_zero());
    assert_eq!(px.neg().format_canonical(), "-v0");
    assert_eq!(py.poly_sub(&px, BD)?.format_canonical(), "-v0 + v1");
    assert_eq!(px.poly_add(&px, BD)?.format_canonical(), "2*v0");
    let half = Rat::new(Int::one(), Int::from(2))?;
    let p_half =
        Poly::constant(SymCarrier::Rat, half).poly_mul(&Poly::var(SymCarrier::Rat, 0), BD)?;
    assert_eq!(p_half.format_canonical(), "1/2r*v0");
    assert_eq!(p_half.as_constant(), None);

    let x2_y = px.poly_mul(&px, BD)?.poly_add(&py, BD)?;
    assert_eq!(x2_y.poly_pow(2, BD)?.terms().len(), 3);
    assert!(matches!(
        x2_y.poly_pow(50, WorkBudget::new(10)),
        Err(SymRefusal::BudgetExceeded {
            operation: "poly_pow",
            ..
        })
    ));

    let (xr, yr) = (a.var(0, SymCarrier::Rat), a.var(1, SymCarrier::Rat));
    let r2 = a.rat(Rat::from_int(Int::from(2)));
    let half_id = a.rat(Rat::new(Int::one(), Int::from(2))?);
    let shared = a.add(xr, yr);
    let neg_sh = a.neg(shared);
    let sub_sh = a.sub(shared, neg_sh);
    let div_sh = a.div(sub_sh, r2);
    let (pd, _) = expand(&mut a, div_sh, AlgebraLaws::StrictIeee, BD)?;
    assert_eq!(pd.format_canonical(), "v0 + v1");
    let bad_rat_pow = a.pow(xr, half_id);
    let bad_div_var = a.div(xr, yr);
    let nan_f = a.f64(CanonF64::new(f64::NAN));
    for bad in [bad_rat_pow, bad_div_var] {
        assert!(matches!(
            expand(&mut a, bad, AlgebraLaws::StrictIeee, BD),
            Err(SymRefusal::NonPolynomialExpr { .. })
        ));
    }
    assert!(matches!(
        expand(&mut a, nan_f, AlgebraLaws::Reals, BD),
        Err(SymRefusal::NonPolynomialExpr { .. })
    ));
    let (zero_f, xf) = (a.f64(CanonF64::new(0.0)), a.var(0, SymCarrier::F64));
    assert_eq!(
        expand(&mut a, zero_f, AlgebraLaws::Reals, BD)?.1.expr,
        zero_f
    );
    let f64_neg = a.neg(xf);
    assert_eq!(
        expand(&mut a, f64_neg, AlgebraLaws::Reals, BD)?
            .0
            .terms()
            .len(),
        1
    );
    let (huge_f, tiny_f) = (a.f64(CanonF64::new(1e30)), a.f64(CanonF64::new(1e-30)));
    let m_big = a.mul(xf, huge_f);
    let e_ht = a.sub(m_big, tiny_f);
    let _ = expand(&mut a, e_ht, AlgebraLaws::Reals, BD)?;

    let mut big_sum = a.var(0, SymCarrier::Int);
    for i in 1..40u32 {
        let v = a.var(i, SymCarrier::Int);
        big_sum = a.add(big_sum, v);
    }
    assert!(matches!(
        expand(&mut a, big_sum, AlgebraLaws::StrictIeee, WorkBudget::new(8)),
        Err(SymRefusal::BudgetExceeded {
            operation: "expand",
            ..
        })
    ));
    Ok(())
}

#[test]
fn cov_deriv_all_carriers_and_budget() -> Res {
    let mut a = SymArena::new();
    let (xi, xf32, xf64) = (
        a.var(0, SymCarrier::Int),
        a.var(0, SymCarrier::F32),
        a.var(0, SymCarrier::F64),
    );
    let (i1, i2) = (a.i64(1), a.i64(2));
    let (f32_0, f32_1, f32_2) = (
        a.f32(CanonF32::new(0.0)),
        a.f32(CanonF32::new(1.0)),
        a.f32(CanonF32::new(2.0)),
    );
    let (f64_0, f64_2, f64_3) = (
        a.f64(CanonF64::new(0.0)),
        a.f64(CanonF64::new(2.0)),
        a.f64(CanonF64::new(3.0)),
    );
    let p_i1 = a.pow(xi, i1);
    assert_eq!(
        derivative(&mut a, p_i1, 0, AlgebraLaws::StrictIeee, BD)?.expr,
        i1
    );
    let p_i2 = a.pow(xi, i2);
    assert!(derivative(&mut a, p_i2, 0, AlgebraLaws::StrictIeee, BD).is_ok());
    let p_f32 = a.pow(xf32, f32_2);
    assert!(derivative(&mut a, p_f32, 0, AlgebraLaws::Reals, BD).is_ok());
    let p_f64 = a.pow(xf64, f64_3);
    assert!(derivative(&mut a, p_f64, 0, AlgebraLaws::Reals, BD).is_ok());
    let (sub0, div1, log_c) = (a.sub(f32_0, xf32), a.div(f32_1, xf32), a.log(f64_2));
    assert!(derivative(&mut a, sub0, 0, AlgebraLaws::Reals, BD).is_ok());
    assert!(derivative(&mut a, div1, 0, AlgebraLaws::Reals, BD).is_ok());
    assert_eq!(
        derivative(&mut a, log_c, 0, AlgebraLaws::Reals, BD)?.expr,
        f64_0
    );
    let nxi = a.neg(xi);
    let nnxi = a.neg(nxi);
    assert_eq!(
        derivative(&mut a, nnxi, 0, AlgebraLaws::StrictIeee, BD)?.expr,
        i1
    );
    let d_const_div = a.div(f32_0, xf32);
    assert_eq!(
        derivative(&mut a, d_const_div, 0, AlgebraLaws::Reals, BD)?.expr,
        f32_0
    );
    let mut deep = xi;
    for _ in 0..300 {
        deep = a.add(deep, i1);
    }
    assert!(matches!(
        derivative(
            &mut a,
            deep,
            0,
            AlgebraLaws::StrictIeee,
            WorkBudget::new(10)
        ),
        Err(SymRefusal::BudgetExceeded {
            operation: "derivative",
            ..
        })
    ));
    Ok(())
}

#[test]
fn cov_simplify_all_const_folds_float_and_bool_rules() -> Res {
    let mut a = SymArena::new();
    let assum = BinderAssumptions::from_specs(vec![
        BinderSpec::new(SymCarrier::Int),
        BinderSpec::new(SymCarrier::F32),
    ]);
    let (z0, z1, z2, z3, z5, z6, z7, z8, zn1, zn2) = (
        a.i64(0),
        a.i64(1),
        a.i64(2),
        a.i64(3),
        a.i64(5),
        a.i64(6),
        a.i64(7),
        a.i64(8),
        a.i64(-1),
        a.i64(-2),
    );
    let (r0, r1, r2, r3, r4, rn1, rn2) = (
        a.rat(Rat::zero()),
        a.rat(Rat::one()),
        a.rat(Rat::from_int(Int::from(2))),
        a.rat(Rat::from_int(Int::from(3))),
        a.rat(Rat::from_int(Int::from(4))),
        a.rat(Rat::from_int(Int::from(-1))),
        a.rat(Rat::from_int(Int::from(-2))),
    );
    let (f64_0, f64_1, f64_2, f64_4, f64_n2, f64_nan) = (
        a.f64(CanonF64::new(0.0)),
        a.f64(CanonF64::new(1.0)),
        a.f64(CanonF64::new(2.0)),
        a.f64(CanonF64::new(4.0)),
        a.f64(CanonF64::new(-2.0)),
        a.f64(CanonF64::new(f64::NAN)),
    );
    let (f32_0, f32_1, f32_2, f32_3, f32_6, f32_n2) = (
        a.f32(CanonF32::new(0.0)),
        a.f32(CanonF32::new(1.0)),
        a.f32(CanonF32::new(2.0)),
        a.f32(CanonF32::new(3.0)),
        a.f32(CanonF32::new(6.0)),
        a.f32(CanonF32::new(-2.0)),
    );
    let (bt, bf) = (a.bool(true), a.bool(false));

    assert!(!domain_proves_nonzero(&a, z0, &assum));
    assert!(!domain_proves_nonzero(&a, SymId(9_999), &assum));
    assert!(!domain_proves_nonzero(&a, r0, &assum) && domain_proves_nonzero(&a, r2, &assum));
    assert!(
        !domain_proves_nonzero(&a, f64_0, &assum) && !domain_proves_nonzero(&a, f64_nan, &assum)
    );
    assert!(domain_proves_nonzero(&a, f64_2, &assum));
    assert!(!domain_proves_nonzero(&a, f32_0, &assum) && domain_proves_nonzero(&a, f32_2, &assum));

    let fold_cases = [
        (a.neg(z2), zn2),
        (a.add(z2, z3), z5),
        (a.sub(z3, z2), z1),
        (a.mul(z2, z3), z6),
        (a.div(z7, z2), z3),
        (a.rem(z7, z2), z1),
        (a.pow(z2, z3), z8),
        (a.neg(r2), rn2),
        (a.add(r1, r2), r3),
        (a.sub(r2, r1), r1),
        (a.mul(r2, r2), r4),
        (a.div(r2, r2), r1),
        (a.pow(r2, r2), r4),
        (a.neg(f64_2), f64_n2),
        (a.sub(f64_2, f64_2), f64_0),
        (a.mul(f64_2, f64_2), f64_4),
        (a.div(f64_2, f64_2), f64_1),
        (a.neg(f32_2), f32_n2),
        (a.add(f32_1, f32_2), f32_3),
        (a.sub(f32_3, f32_1), f32_2),
        (a.mul(f32_2, f32_3), f32_6),
        (a.div(f32_2, f32_2), f32_1),
        (a.not(bt), bf),
        (a.and(bt, bf), bf),
        (a.or(bf, bt), bt),
        (a.xor(bt, bt), bf),
    ];
    for (e, want) in fold_cases {
        assert_eq!(
            simplify(&mut a, e, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
            want
        );
    }
    let bad_divs = [a.div(z1, z0), a.rem(z1, z0), a.div(r1, r0), a.pow(r0, rn1)];
    for bad in bad_divs {
        assert!(matches!(
            simplify(&mut a, bad, &assum, AlgebraLaws::StrictIeee, BD),
            Err(SymRefusal::DivisionByZero)
        ));
    }
    let huge_e = a.i64(2_000_000);
    let ovf_i = a.pow(z2, huge_e);
    assert!(matches!(
        simplify(&mut a, ovf_i, &assum, AlgebraLaws::StrictIeee, BD),
        Err(SymRefusal::NumericOverflow { .. })
    ));
    let neg_pow_i = a.pow(z2, zn1);
    assert_eq!(
        simplify(&mut a, neg_pow_i, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        neg_pow_i
    );

    let (x, y32, b0) = (
        a.var(0, SymCarrier::Int),
        a.var(1, SymCarrier::F32),
        a.var(0, SymCarrier::Bool),
    );
    let (nx, nb0) = (a.neg(x), a.not(b0));
    let id_cases = [
        (a.neg(nx), x),
        (a.add(z0, x), x),
        (a.add(x, z0), x),
        (a.add(x, nx), z0),
        (a.sub(x, z0), x),
        (a.sub(x, x), z0),
        (a.mul(z0, x), z0),
        (a.mul(z1, x), x),
        (a.mul(x, z1), x),
        (a.mul(zn1, x), nx),
        (a.div(x, z1), x),
        (a.pow(x, z0), z1),
        (a.pow(x, z1), x),
        (a.pow(z1, z0), z1),
        (a.not(nb0), b0),
        (a.and(bt, b0), b0),
        (a.and(bf, b0), bf),
        (a.and(b0, bt), b0),
        (a.and(b0, b0), b0),
        (a.or(bf, b0), b0),
        (a.or(bt, b0), bt),
        (a.or(b0, bf), b0),
        (a.or(b0, bt), bt),
        (a.or(b0, b0), b0),
        (a.xor(bf, b0), b0),
        (a.xor(b0, bf), b0),
        (a.xor(bt, b0), nb0),
        (a.xor(b0, bt), nb0),
    ];
    for (e, want) in id_cases {
        assert_eq!(
            simplify(&mut a, e, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
            want
        );
    }

    let m1_32 = a.mul(f32_1, y32);
    assert_eq!(
        simplify(&mut a, m1_32, &assum, AlgebraLaws::StrictIeee, BD)?.expr,
        y32
    );
    let (a0_32, s0_32, y32_p1) = (a.add(f32_0, y32), a.sub(y32, f32_0), a.pow(y32, f32_1));
    let y32_m2 = a.mul(y32, f32_2);
    let y32_m23 = a.mul(y32_m2, f32_3);
    let y32_m6 = a.mul(y32, f32_6);
    let y32_a1 = a.add(y32, f32_1);
    let y32_a12 = a.add(y32_a1, f32_2);
    let y32_a3 = a.add(y32, f32_3);
    for (e, want) in [
        (a0_32, y32),
        (s0_32, y32),
        (y32_p1, y32),
        (y32_m23, y32_m6),
        (y32_a12, y32_a3),
    ] {
        assert_eq!(
            simplify(&mut a, e, &assum, AlgebraLaws::Reals, BD)?.expr,
            want
        );
    }
    let f32_nz = BinderAssumptions::from_specs(vec![
        BinderSpec::new(SymCarrier::Int),
        BinderSpec::new(SymCarrier::F32).with_domain(DomainSummary::from_interval(
            IntInterval::at_least(Int::one()),
        )),
    ]);
    let (d_self, d_yx) = (a.div(y32, y32), a.div(y32_m2, y32));
    assert_eq!(
        simplify(&mut a, d_self, &f32_nz, AlgebraLaws::Reals, BD)?.expr,
        f32_1
    );
    assert_eq!(
        simplify(&mut a, d_yx, &f32_nz, AlgebraLaws::Reals, BD)?.expr,
        f32_2
    );
    Ok(())
}

#[test]
fn cov_zir_lift_lower_all_carriers_and_refusals() -> Res {
    let mut a = SymArena::new();
    let mut interner = Interner::new();
    let err_sym = interner.intern("err");
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_int = EdgeFact::typed(ZirType::Int);

    let mut mb = ModuleBuilder::new();
    let (fid, rid, ps) = mb.begin_function(
        interner.intern("all_bool"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Union(vec![
                ZirType::Bool,
                ZirType::Atom(Some(err_sym)),
            ]))),
            ParamSpec::new(f_bool.clone()),
        ],
        true,
        sp(),
    )?;
    mb.set_entry(fid);
    let (_, lp0) = mb.emit_load_param(rid, 0, f_bool.clone(), sp())?;
    let (_, ct) = mb.emit_const(rid, ConstVal::Bool(true), f_bool.clone(), sp())?;
    let (_, o1) = mb.emit_prim(rid, PrimOp::Or, &[lp0, ps[1]], f_bool.clone(), sp())?;
    let (_, x1) = mb.emit_prim(rid, PrimOp::Xor, &[o1, ct], f_bool.clone(), sp())?;
    let (_, a1) = mb.emit_prim(rid, PrimOp::And, &[x1, ps[1]], f_bool.clone(), sp())?;
    let (_, n1) = mb.emit_prim(rid, PrimOp::Not, &[a1], f_bool, sp())?;
    mb.set_region_results(rid, &[n1])?;
    let b_bool = from_zir_region(&mb.finish(), rid, &mut a)?;
    assert!(b_bool.assumptions.may_fail(0));
    validate_module(&to_zir_region(
        &a,
        b_bool.expr,
        &b_bool.assumptions,
        interner.intern("lb"),
        sp(),
    )?)?;

    let mut mb2 = ModuleBuilder::new();
    let f_r = EdgeFact::typed(ZirType::Rat);
    let (_, rid2, ps2) = mb2.begin_function(
        interner.intern("rat_ops"),
        &[ParamSpec::new(f_r.clone())],
        true,
        sp(),
    )?;
    let (_, cr) = mb2.emit_const(rid2, ConstVal::Rat(Rat::one()), f_r.clone(), sp())?;
    let (_, nr) = mb2.emit_prim(rid2, PrimOp::Neg, &[ps2[0]], f_r.clone(), sp())?;
    let (_, sr) = mb2.emit_prim(rid2, PrimOp::Sub, &[nr, cr], f_r, sp())?;
    mb2.set_region_results(rid2, &[sr])?;
    let b_rat = from_zir_region(&mb2.finish(), rid2, &mut a)?;
    validate_module(&to_zir_region(
        &a,
        b_rat.expr,
        &BinderAssumptions::new(),
        interner.intern("lr"),
        sp(),
    )?)?;

    let (v_f64, v_f32) = (a.var(0, SymCarrier::F64), a.var(1, SymCarrier::F32));
    let (c_f64, c_f32) = (a.f64(CanonF64::new(1.0)), a.f32(CanonF32::new(2.0)));
    let (e_f64, e_f32) = (a.add(v_f64, c_f64), a.sub(v_f32, c_f32));
    validate_module(&to_zir_region(
        &a,
        e_f64,
        &BinderAssumptions::new(),
        interner.intern("lf64"),
        sp(),
    )?)?;
    validate_module(&to_zir_region(
        &a,
        e_f32,
        &BinderAssumptions::new(),
        interner.intern("lf32"),
        sp(),
    )?)?;
    let (wi0, wi1) = (a.var(0, SymCarrier::Int), a.var(1, SymCarrier::Int));
    let bor = a.or(wi0, wi1);
    let bxor = a.xor(bor, wi0);
    let e_bits = a.rem(bxor, wi1);
    validate_module(&to_zir_region(
        &a,
        e_bits,
        &BinderAssumptions::new(),
        interner.intern("lbit"),
        sp(),
    )?)?;
    let (e_div, e_band) = (a.div(wi0, wi1), a.and(wi0, wi1));
    validate_module(&to_zir_region(
        &a,
        e_div,
        &BinderAssumptions::new(),
        interner.intern("ldiv"),
        sp(),
    )?)?;
    validate_module(&to_zir_region(
        &a,
        e_band,
        &BinderAssumptions::new(),
        interner.intern("lband"),
        sp(),
    )?)?;

    // Lift Mod + F64/F32 consts directly.
    let mut mb_m = ModuleBuilder::new();
    let (_, rm, psm) = mb_m.begin_function(
        interner.intern("mod_fn"),
        &[ParamSpec::new(f_int.clone()), ParamSpec::new(f_int.clone())],
        true,
        sp(),
    )?;
    let (_, mmod) = mb_m.emit_prim(rm, PrimOp::Mod, &[psm[0], psm[1]], f_int.clone(), sp())?;
    mb_m.set_region_results(rm, &[mmod])?;
    let b_mod = from_zir_region(&mb_m.finish(), rm, &mut a)?;
    validate_module(&to_zir_region(
        &a,
        b_mod.expr,
        &b_mod.assumptions,
        interner.intern("lm"),
        sp(),
    )?)?;
    let mut mb_f = ModuleBuilder::new();
    let (_, rf64, _) = mb_f.begin_function(interner.intern("cf64"), &[], true, sp())?;
    let (_, vf64) = mb_f.emit_const(
        rf64,
        ConstVal::F64(CanonF64::new(1.5)),
        EdgeFact::typed(ZirType::F64),
        sp(),
    )?;
    mb_f.set_region_results(rf64, &[vf64])?;
    let (_, rf32, _) = mb_f.begin_function(interner.intern("cf32"), &[], true, sp())?;
    let (_, vf32) = mb_f.emit_const(
        rf32,
        ConstVal::F32(CanonF32::new(2.5)),
        EdgeFact::typed(ZirType::F32),
        sp(),
    )?;
    mb_f.set_region_results(rf32, &[vf32])?;
    let mf = mb_f.finish();
    let _ = from_zir_region(&mf, rf64, &mut a)?;
    let _ = from_zir_region(&mf, rf32, &mut a)?;

    // ZIR refusal paths: empty results, non-scalar param, unsupported prim/const, bad SymId, Union([Int, Bool]), Gamma, outer-region capture.
    let mut mb_bad = ModuleBuilder::new();
    let (r0, _) = mb_bad.create_region(RegionKind::Function, &[])?;
    assert!(matches!(
        from_zir_region(&mb_bad.finish(), r0, &mut a),
        Err(SymRefusal::UnsupportedZirRegion { .. })
    ));
    let mut mb_str = ModuleBuilder::new();
    let (_, rs, ps_s) = mb_str.begin_function(
        interner.intern("bs"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Str))],
        true,
        sp(),
    )?;
    mb_str.set_region_results(rs, &[ps_s[0]])?;
    assert!(matches!(
        from_zir_region(&mb_str.finish(), rs, &mut a),
        Err(SymRefusal::UnsupportedZirRegion { .. })
    ));
    let mut mb_prim = ModuleBuilder::new();
    let (_, rp, _) = mb_prim.begin_function(interner.intern("bp"), &[], true, sp())?;
    let (_, arr) = mb_prim.emit_prim(
        rp,
        PrimOp::ArrayMake,
        &[],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
        sp(),
    )?;
    mb_prim.set_region_results(rp, &[arr])?;
    assert!(matches!(
        from_zir_region(&mb_prim.finish(), rp, &mut a),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));
    let mut mb_cstr = ModuleBuilder::new();
    let (_, rc, _) = mb_cstr.begin_function(interner.intern("bc"), &[], true, sp())?;
    let (_, cs) = mb_cstr.emit_const(
        rc,
        ConstVal::Str("hi".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp(),
    )?;
    mb_cstr.set_region_results(rc, &[cs])?;
    assert!(matches!(
        from_zir_region(&mb_cstr.finish(), rc, &mut a),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));
    assert!(matches!(
        to_zir_region(
            &a,
            SymId(9_999),
            &BinderAssumptions::new(),
            interner.intern("bi"),
            sp()
        ),
        Err(SymRefusal::InvalidSymId { .. })
    ));
    let mut mb_u = ModuleBuilder::new();
    let (_, ru, psu) = mb_u.begin_function(
        interner.intern("bad_u"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Bool,
        ])))],
        true,
        sp(),
    )?;
    mb_u.set_region_results(ru, &[psu[0]])?;
    assert!(matches!(
        from_zir_region(&mb_u.finish(), ru, &mut a),
        Err(SymRefusal::UnsupportedZirRegion { .. })
    ));
    let mut mb_g = ModuleBuilder::new();
    let (_, rg, psg) = mb_g.begin_function(
        interner.intern("bad_g"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
            ParamSpec::new(f_int.clone()),
        ],
        true,
        sp(),
    )?;
    let (br0, bps0) =
        mb_g.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int.clone())])?;
    mb_g.set_region_results(br0, &[bps0[0]])?;
    let (br1, bps1) =
        mb_g.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int.clone())])?;
    mb_g.set_region_results(br1, &[bps1[0]])?;
    let (_, gout) = mb_g.emit_gamma(
        rg,
        psg[0],
        &[psg[1]],
        &[br0, br1],
        std::slice::from_ref(&f_int),
        sp(),
    )?;
    mb_g.set_region_results(rg, &[gout[0]])?;
    assert!(matches!(
        from_zir_region(&mb_g.finish(), rg, &mut a),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));
    let mut mb_cap = ModuleBuilder::new();
    let (_, r_out, p_out) = mb_cap.begin_function(
        interner.intern("cap"),
        &[ParamSpec::new(f_int.clone())],
        true,
        sp(),
    )?;
    let (_, c_out) = mb_cap.emit_const(r_out, ConstVal::Int(Int::one()), f_int, sp())?;
    let (r_in1, _) = mb_cap.create_region(RegionKind::Lambda, &[])?;
    mb_cap.set_region_results(r_in1, &[p_out[0]])?;
    let (r_in2, _) = mb_cap.create_region(RegionKind::Lambda, &[])?;
    mb_cap.set_region_results(r_in2, &[c_out])?;
    let m_cap = mb_cap.finish();
    assert!(matches!(
        from_zir_region(&m_cap, r_in1, &mut a),
        Err(SymRefusal::UnsupportedZirRegion { .. })
    ));
    assert!(matches!(
        from_zir_region(&m_cap, r_in2, &mut a),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));
    // Union([Str]) refusal + LoadParam with unsupported Str carrier refusal.
    let mut mb_us = ModuleBuilder::new();
    let (_, rus, psus) = mb_us.begin_function(
        interner.intern("bad_us"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Union(vec![
            ZirType::Str,
        ])))],
        true,
        sp(),
    )?;
    mb_us.set_region_results(rus, &[psus[0]])?;
    assert!(matches!(
        from_zir_region(&mb_us.finish(), rus, &mut a),
        Err(SymRefusal::UnsupportedZirRegion { .. })
    ));
    let mut mb_lp = ModuleBuilder::new();
    let (_, rlp, _) = mb_lp.begin_function(
        interner.intern("bad_lp"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        sp(),
    )?;
    let (_, bad_lp) = mb_lp.emit_load_param(rlp, 0, EdgeFact::typed(ZirType::Str), sp())?;
    mb_lp.set_region_results(rlp, &[bad_lp])?;
    assert!(matches!(
        from_zir_region(&mb_lp.finish(), rlp, &mut a),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));
    let v1_only = a.var(1, SymCarrier::Int);
    validate_module(&to_zir_region(
        &a,
        v1_only,
        &BinderAssumptions::new(),
        interner.intern("lv1"),
        sp(),
    )?)?;
    assert!(a.lookup(&SymNode::ConstBool(true)).is_some());
    Ok(())
}
