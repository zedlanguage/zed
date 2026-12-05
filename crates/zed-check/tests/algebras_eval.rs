//! Elementary functions (real-vs-complex separation), exact integer domain
//! interval checks, and exact Cayley–Dickson (`CdInt`/`CdRat`) Hurwitz
//! identity & algebraic law tests for `R6-02a/div-alg` (`design/04-05 §8.1`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::algebras::{
    AlgebraType, CdInt, CdRat, DivisionAlgebraKind, E_ALG_INT_DOMAIN, E_ALG_INVALID_OP,
    E_ALG_REAL_DOMAIN_NO_COMPLEX, E_ALG_UNIT_MISMATCH, ElementaryFn, ExactIntOp, ScalarCarrier,
    check_elementary_call, check_exact_int_domain_call, exact_ilog, exact_ilog2, exact_iroot,
    exact_isqrt, is_alternative_pair_int, is_alternative_pair_rat, is_associative_triple_int,
    is_associative_triple_rat, is_commutative_pair_int, is_commutative_pair_rat,
    is_power_associative_int, is_power_associative_rat, verify_hurwitz_int, verify_hurwitz_rat,
};
use zed_check::unit_check::UnitCheckEnv;
use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;

type TestRes = Result<(), Box<dyn Error>>;

fn mk_env() -> Result<(UnitCheckEnv, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let env = UnitCheckEnv::with_prelude(&mut interner)?;
    Ok((env, interner))
}

fn rat(n: i64, d: i64) -> Rat {
    Rat::new(Int::from(n), Int::from(d)).unwrap_or_else(|_| Rat::zero())
}

#[test]
fn elementary_functions_real_vs_complex_and_exact_int_domain_checks() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();
    let u_m = env
        .resolve_unit_text("m", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_m2 = env
        .resolve_unit_text("m^2", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_s = env
        .resolve_unit_text("s", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_rad = env
        .resolve_unit_text("rad", &mut int, sp)
        .map_err(|d| d.headline)?;

    let rf = AlgebraType::real(ScalarCarrier::F64);
    let cf = AlgebraType::complex(ScalarCarrier::F64);
    let qf = AlgebraType::quat(ScalarCarrier::F64);
    let ri = AlgebraType::real(ScalarCarrier::Int);

    // Every name parses and round-trips cleanly.
    for name in [
        "sqrt", "exp", "log", "pow", "sin", "cos", "tan", "asin", "acos", "atan", "log1p", "expm1",
        "hypot", "csqrt", "cexp", "clog", "cpow",
    ] {
        let efn = ElementaryFn::from_name(name).ok_or("missing elem fn")?;
        assert_eq!(efn.name(), name);
    }
    assert_eq!(ElementaryFn::from_name("unknown_fn"), None);

    // Real elementary functions NEVER silently promote to `complex`!
    for (efn, expected_alt) in [
        (ElementaryFn::Sqrt, Some("csqrt")),
        (ElementaryFn::Exp, Some("cexp")),
        (ElementaryFn::Log, Some("clog")),
        (ElementaryFn::Pow, Some("cpow")),
        (ElementaryFn::Sin, None),
    ] {
        let args = if efn.arity() == 2 {
            vec![cf.clone(), rf.clone()]
        } else {
            vec![cf.clone()]
        };
        let err = check_elementary_call(efn, &args, &[], &env, &int, sp)
            .err()
            .ok_or("expected complex rejection on real elementary fn")?;
        assert_eq!(err.code.0, E_ALG_REAL_DOMAIN_NO_COMPLEX);
        assert_eq!(efn.complex_counterpart(), expected_alt);
        if let Some(alt) = expected_alt {
            assert!(err.repairs.iter().any(|r| r.edits[0].replacement == alt));
        }
    }

    // Negative real input to `sqrt`/`log`/`log1p`/`asin` stays `Real` with `may_yield_nan = true`!
    let neg_iv = Some(Interval::singleton(Int::from(-4)));
    let pos_iv = Some(Interval::singleton(Int::from(4)));
    let unit_iv = Some(Interval::from_i64(-1, 1));
    let r_sqrt_neg = check_elementary_call(
        ElementaryFn::Sqrt,
        std::slice::from_ref(&rf),
        std::slice::from_ref(&neg_iv),
        &env,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(r_sqrt_neg.ty.kind, DivisionAlgebraKind::Real);
    assert!(r_sqrt_neg.may_yield_nan);
    let r_sqrt_pos = check_elementary_call(
        ElementaryFn::Sqrt,
        &[rf.clone().with_unit(Some(u_m2.clone()))],
        &[pos_iv],
        &env,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(!r_sqrt_pos.may_yield_nan);
    assert_eq!(r_sqrt_pos.ty.unit.as_ref().map(|u| &u.vec), Some(&u_m.vec));
    assert!(
        check_elementary_call(
            ElementaryFn::Log,
            std::slice::from_ref(&rf),
            std::slice::from_ref(&neg_iv),
            &env,
            &int,
            sp
        )
        .map_err(|d| d.headline)?
        .may_yield_nan
    );
    assert!(
        check_elementary_call(
            ElementaryFn::Log1p,
            std::slice::from_ref(&rf),
            &[neg_iv],
            &env,
            &int,
            sp
        )
        .map_err(|d| d.headline)?
        .may_yield_nan
    );
    assert!(
        !check_elementary_call(
            ElementaryFn::Asin,
            std::slice::from_ref(&rf),
            &[unit_iv],
            &env,
            &int,
            sp
        )
        .map_err(|d| d.headline)?
        .may_yield_nan
    );
    // Inverse trig returns `rad` when `rad` axis is registered; trig accepts `1` or unkinded `rad`.
    for inv_t in [ElementaryFn::Asin, ElementaryFn::Acos, ElementaryFn::Atan] {
        let out = check_elementary_call(inv_t, std::slice::from_ref(&rf), &[], &env, &int, sp)
            .map_err(|d| d.headline)?;
        assert_eq!(out.ty.unit, Some(u_rad.clone()));
    }
    let rf_rad = rf.clone().with_unit(Some(u_rad));
    for trig_fn in [ElementaryFn::Sin, ElementaryFn::Cos, ElementaryFn::Tan] {
        let out_1 = check_elementary_call(trig_fn, std::slice::from_ref(&rf), &[], &env, &int, sp)
            .map_err(|d| d.headline)?;
        assert_eq!(out_1.ty.unit, None);
        let out_rad =
            check_elementary_call(trig_fn, std::slice::from_ref(&rf_rad), &[], &env, &int, sp)
                .map_err(|d| d.headline)?;
        assert_eq!(out_rad.ty.unit, None);
    }
    assert_eq!(
        check_elementary_call(
            ElementaryFn::Sin,
            &[rf.clone().with_unit(Some(u_m.clone()))],
            &[],
            &env,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_UNIT_MISMATCH)
    );
    // Real `pow` reports `may_yield_nan = true` unless base lower bound is statically `>= 0`.
    assert!(
        check_elementary_call(
            ElementaryFn::Pow,
            &[rf.clone(), rf.clone()],
            &[Some(Interval::singleton(Int::from(-2))), None],
            &env,
            &int,
            sp
        )
        .map_err(|d| d.headline)?
        .may_yield_nan
    );
    assert!(
        check_elementary_call(
            ElementaryFn::Pow,
            &[rf.clone(), rf.clone()],
            &[],
            &env,
            &int,
            sp
        )
        .map_err(|d| d.headline)?
        .may_yield_nan
    );
    assert!(
        !check_elementary_call(
            ElementaryFn::Pow,
            &[rf.clone(), rf.clone()],
            &[Some(Interval::singleton(Int::from(4))), None],
            &env,
            &int,
            sp
        )
        .map_err(|d| d.headline)?
        .may_yield_nan
    );
    assert!(
        !check_elementary_call(
            ElementaryFn::Expm1,
            std::slice::from_ref(&rf),
            &[],
            &env,
            &int,
            sp
        )
        .map_err(|d| d.headline)?
        .may_yield_nan
    );

    // `hypot` preserves equal units and rejects mismatched units; transcendentals require dimensionless.
    let rf_m = rf.clone().with_unit(Some(u_m.clone()));
    let rf_s = rf.clone().with_unit(Some(u_s));
    let hyp_ok = check_elementary_call(
        ElementaryFn::Hypot,
        &[rf_m.clone(), rf_m.clone()],
        &[],
        &env,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(hyp_ok.ty.unit, Some(u_m.clone()));
    assert_eq!(
        check_elementary_call(
            ElementaryFn::Hypot,
            &[rf_m.clone(), rf_s],
            &[],
            &env,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_UNIT_MISMATCH)
    );
    assert_eq!(
        check_elementary_call(
            ElementaryFn::Exp,
            std::slice::from_ref(&rf_m),
            &[],
            &env,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_UNIT_MISMATCH)
    );
    assert_eq!(
        check_elementary_call(
            ElementaryFn::Pow,
            &[rf.clone(), rf_m.clone()],
            &[],
            &env,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_UNIT_MISMATCH)
    );
    assert_eq!(
        check_elementary_call(
            ElementaryFn::Sqrt,
            std::slice::from_ref(&ri),
            &[],
            &env,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );
    assert_eq!(
        check_elementary_call(ElementaryFn::Sqrt, &[], &[], &env, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );

    // C99 complex functions always return `Complex`, accept `Real | Complex` float, reject `Quat`/`Int`/units.
    let csqrt_res = check_elementary_call(
        ElementaryFn::Csqrt,
        &[rf.clone().with_unit(Some(u_m2))],
        &[],
        &env,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(csqrt_res.ty.kind, DivisionAlgebraKind::Complex);
    assert_eq!(csqrt_res.ty.unit.as_ref().map(|u| &u.vec), Some(&u_m.vec));
    let cpow_res =
        check_elementary_call(ElementaryFn::Cpow, &[cf.clone(), rf], &[], &env, &int, sp)
            .map_err(|d| d.headline)?;
    assert_eq!(cpow_res.ty, cf);
    assert_eq!(
        check_elementary_call(ElementaryFn::Cexp, &[qf], &[], &env, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );
    assert_eq!(
        check_elementary_call(ElementaryFn::Clog, &[ri], &[], &env, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );
    assert_eq!(
        check_elementary_call(ElementaryFn::Cexp, &[rf_m], &[], &env, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_UNIT_MISMATCH)
    );
    assert_eq!(
        check_elementary_call(
            ElementaryFn::Cpow,
            &[cf.clone(), cf.with_unit(Some(u_m))],
            &[],
            &env,
            &int,
            sp,
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_UNIT_MISMATCH)
    );

    // Exact integer domain checks (`isqrt`, `iroot`, `ilog2`, `ilog`).
    for (name, op) in [
        ("isqrt", ExactIntOp::Isqrt),
        ("iroot", ExactIntOp::Iroot),
        ("ilog2", ExactIntOp::Ilog2),
        ("ilog", ExactIntOp::Ilog),
    ] {
        assert_eq!(ExactIntOp::from_name(name), Some(op));
    }
    assert_eq!(ExactIntOp::from_name("sqrt"), None);

    assert_eq!(
        check_exact_int_domain_call(ExactIntOp::Isqrt, &[Interval::from_i64(9, 100)], sp)
            .map_err(|d| d.headline)?,
        Interval::from_i64(3, 10)
    );
    assert_eq!(
        check_exact_int_domain_call(ExactIntOp::Isqrt, &[Interval::at_least(Int::zero())], sp)
            .map_err(|d| d.headline)?,
        Interval::at_least(Int::zero())
    );
    assert_eq!(
        check_exact_int_domain_call(
            ExactIntOp::Iroot,
            &[
                Interval::singleton(Int::from(3)),
                Interval::from_i64(8, 1000)
            ],
            sp
        )
        .map_err(|d| d.headline)?,
        Interval::from_i64(2, 10)
    );
    assert_eq!(
        check_exact_int_domain_call(
            ExactIntOp::Iroot,
            &[
                Interval::at_least(Int::one()),
                Interval::at_least(Int::one())
            ],
            sp
        )
        .map_err(|d| d.headline)?,
        Interval::at_least(Int::one())
    );
    assert_eq!(
        check_exact_int_domain_call(
            ExactIntOp::Iroot,
            &[
                Interval::at_least(Int::one()),
                Interval::at_least(Int::zero())
            ],
            sp
        )
        .map_err(|d| d.headline)?,
        Interval::at_least(Int::zero())
    );
    assert_eq!(
        check_exact_int_domain_call(ExactIntOp::Ilog2, &[Interval::from_i64(8, 31)], sp)
            .map_err(|d| d.headline)?,
        Interval::from_i64(3, 4)
    );
    assert_eq!(
        check_exact_int_domain_call(ExactIntOp::Ilog2, &[Interval::at_least(Int::one())], sp)
            .map_err(|d| d.headline)?,
        Interval::at_least(Int::zero())
    );
    assert_eq!(
        check_exact_int_domain_call(
            ExactIntOp::Ilog,
            &[Interval::from_i64(2, 10), Interval::from_i64(100, 1024)],
            sp
        )
        .map_err(|d| d.headline)?,
        Interval::from_i64(2, 10)
    );
    assert_eq!(
        check_exact_int_domain_call(
            ExactIntOp::Ilog,
            &[
                Interval::at_least(Int::from(2)),
                Interval::at_least(Int::one())
            ],
            sp
        )
        .map_err(|d| d.headline)?,
        Interval::at_least(Int::zero())
    );
    // Out-of-domain rejections (`E_ALG_INT_DOMAIN`) and wrong arity (`E_ALG_INVALID_OP`):
    assert_eq!(
        check_exact_int_domain_call(ExactIntOp::Isqrt, &[Interval::top()], sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_INT_DOMAIN)
    );
    assert_eq!(
        check_exact_int_domain_call(
            ExactIntOp::Iroot,
            &[
                Interval::singleton(Int::zero()),
                Interval::singleton(Int::from(8))
            ],
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_INT_DOMAIN)
    );
    assert_eq!(
        check_exact_int_domain_call(ExactIntOp::Ilog2, &[Interval::singleton(Int::zero())], sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_INT_DOMAIN)
    );
    assert_eq!(
        check_exact_int_domain_call(
            ExactIntOp::Ilog,
            &[
                Interval::singleton(Int::one()),
                Interval::singleton(Int::from(8))
            ],
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_ALG_INT_DOMAIN)
    );
    assert_eq!(
        check_exact_int_domain_call(ExactIntOp::Isqrt, &[], sp)
            .err()
            .map(|d| d.code.0),
        Some(E_ALG_INVALID_OP)
    );
    assert_eq!(
        check_exact_int_domain_call(
            ExactIntOp::Ilog2,
            &[Interval::closed(
                Bound::Finite(Int::from(16)),
                Bound::PosInf
            )],
            sp
        )
        .map_err(|d| d.headline)?,
        Interval::at_least(Int::from(4))
    );
    Ok(())
}

#[test]
fn hurwitz_identities_cayley_dickson_laws_and_exact_int_ops() -> TestRes {
    // Exact integer roots/logs verification.
    assert_eq!(exact_isqrt(&Int::zero()), Int::zero());
    assert_eq!(exact_isqrt(&Int::one()), Int::one());
    assert_eq!(exact_isqrt(&Int::from(999_999)), Int::from(999));
    assert_eq!(exact_isqrt(&Int::from(1_000_000)), Int::from(1000));
    assert_eq!(exact_iroot(3, &Int::zero()), Int::zero());
    assert_eq!(exact_iroot(1, &Int::from(42)), Int::from(42));
    assert_eq!(exact_iroot(3, &Int::from(999)), Int::from(9));
    assert_eq!(exact_iroot(3, &Int::from(1000)), Int::from(10));
    assert_eq!(exact_iroot(5, &Int::from(243)), Int::from(3));
    assert_eq!(exact_iroot(5, &Int::from(242)), Int::from(2));
    assert_eq!(exact_ilog2(&Int::one()), 0);
    assert_eq!(exact_ilog2(&Int::from(1023)), 9);
    assert_eq!(exact_ilog2(&Int::from(1024)), 10);
    assert_eq!(exact_ilog(&Int::one(), &Int::from(10)), 0);
    assert_eq!(exact_ilog(&Int::from(10), &Int::from(999)), 2);
    assert_eq!(exact_ilog(&Int::from(10), &Int::from(1000)), 3);

    // Exact Int Cayley-Dickson across all 4 Hurwitz algebras.
    let r1 = CdInt::Real(Int::from(3));
    let r2 = CdInt::Real(Int::from(-5));
    let c1 = CdInt::Complex([Int::from(2), Int::from(-3)]);
    let c2 = CdInt::Complex([Int::from(-4), Int::from(5)]);
    let q1 = CdInt::Quat([Int::from(1), Int::from(2), Int::from(-3), Int::from(4)]);
    let q2 = CdInt::Quat([Int::from(-2), Int::from(5), Int::from(1), Int::from(-3)]);
    let q3 = CdInt::Quat([Int::from(3), Int::from(-1), Int::from(2), Int::from(6)]);
    let o1 = CdInt::Oct([
        Int::from(1),
        Int::from(2),
        Int::from(-1),
        Int::from(3),
        Int::from(-2),
        Int::from(1),
        Int::from(4),
        Int::from(-3),
    ]);
    let o2 = CdInt::Oct([
        Int::from(-1),
        Int::from(3),
        Int::from(2),
        Int::from(-2),
        Int::from(1),
        Int::from(-4),
        Int::from(2),
        Int::from(5),
    ]);
    let o3 = CdInt::Oct([
        Int::from(2),
        Int::from(-1),
        Int::from(4),
        Int::from(1),
        Int::from(-3),
        Int::from(2),
        Int::from(-1),
        Int::from(2),
    ]);

    for (x, y) in [
        (&r1, &r2),
        (&c1, &c2),
        (&q1, &q2),
        (&o1, &o2),
        (&r1, &o1),
        (&c1, &q1),
    ] {
        let h = verify_hurwitz_int(x, y);
        assert!(
            h.conj_anti_homomorphism,
            "Hurwitz conj failed for {:?}",
            x.kind()
        );
        assert!(
            h.norm_multiplicative,
            "Hurwitz norm failed for {:?}",
            x.kind()
        );
    }
    assert_eq!(c1.add(&c2).sub(&c2), c1);
    assert_eq!(q1.add(&q2).sub(&q2), q1);
    assert_eq!(o1.add(&o2).sub(&o2), o1);
    assert!(is_commutative_pair_int(&r1, &r2));
    assert!(is_commutative_pair_int(&c1, &c2));
    assert!(!is_commutative_pair_int(&q1, &q2));
    assert!(!is_commutative_pair_int(&o1, &o2));
    assert!(is_associative_triple_int(
        &c1,
        &c2,
        &CdInt::Complex([Int::from(7), Int::from(1)])
    ));
    assert!(is_associative_triple_int(&q1, &q2, &q3));
    assert!(!is_associative_triple_int(&o1, &o2, &o3));
    assert!(is_alternative_pair_int(&o1, &o2));
    assert!(is_power_associative_int(&o1));
    assert_eq!(o1.pow_u32(0), CdInt::one(DivisionAlgebraKind::Oct));
    assert_eq!(
        CdInt::one(DivisionAlgebraKind::Real),
        CdInt::Real(Int::one())
    );
    assert_eq!(
        CdInt::one(DivisionAlgebraKind::Complex),
        CdInt::Complex([Int::one(), Int::zero()])
    );
    assert_eq!(o1.pow_u32(3), o1.mul(&o1).mul(&o1));
    assert_eq!(q1.pow_u32(4), q1.mul(&q1).mul(&q1.mul(&q1)));

    // Exact Rat Cayley-Dickson: inverses, division, Hurwitz, associativity/commutativity/alternativity.
    let rr1 = CdRat::Real(rat(3, 2));
    let rr2 = CdRat::Real(rat(-5, 7));
    let rc1 = CdRat::Complex([rat(1, 2), rat(-3, 4)]);
    let rc2 = CdRat::Complex([rat(2, 3), rat(5, 6)]);
    let rq1 = CdRat::Quat([rat(1, 2), rat(1, 3), rat(-1, 4), rat(2, 5)]);
    let rq2 = CdRat::Quat([rat(-1, 3), rat(2, 3), rat(1, 5), rat(-1, 2)]);
    let rq3 = CdRat::Quat([rat(2, 5), rat(-1, 2), rat(3, 4), rat(1, 3)]);
    let ro1 = CdRat::Oct([
        rat(1, 2),
        rat(1, 3),
        rat(-1, 2),
        rat(1, 4),
        rat(-1, 3),
        rat(1, 5),
        rat(2, 3),
        rat(-1, 4),
    ]);
    let ro2 = CdRat::Oct([
        rat(-1, 4),
        rat(2, 3),
        rat(1, 2),
        rat(-1, 3),
        rat(1, 4),
        rat(-1, 2),
        rat(1, 3),
        rat(1, 5),
    ]);
    let ro3 = CdRat::Oct([
        rat(1, 3),
        rat(-1, 4),
        rat(1, 2),
        rat(1, 5),
        rat(-1, 2),
        rat(1, 3),
        rat(-1, 4),
        rat(2, 3),
    ]);

    for (x, y) in [(&rr1, &rr2), (&rc1, &rc2), (&rq1, &rq2), (&ro1, &ro2)] {
        let h = verify_hurwitz_rat(x, y);
        assert!(h.conj_anti_homomorphism && h.norm_multiplicative);
        let ix = x.inv().ok_or("nonzero rat algebra must be invertible")?;
        let one = CdRat::one(x.kind());
        assert_eq!(x.mul(&ix), one);
        assert_eq!(ix.mul(x), one);
    }
    assert!(CdRat::Real(Rat::zero()).inv().is_none());
    let q_div = rc1.div(&rc2).ok_or("complex rat div must succeed")?;
    assert_eq!(q_div.mul(&rc2), rc1);
    assert!(rr1.div(&rr2).is_some());
    assert!(rq1.div(&rq2).is_none());
    assert!(ro1.div(&ro2).is_none());
    assert!(is_commutative_pair_rat(&rc1, &rc2));
    assert!(!is_commutative_pair_rat(&rq1, &rq2));
    assert!(!is_commutative_pair_rat(&ro1, &ro2));
    assert!(is_associative_triple_rat(&rq1, &rq2, &rq3));
    assert!(!is_associative_triple_rat(&ro1, &ro2, &ro3));
    assert!(is_alternative_pair_rat(&ro1, &ro2));
    assert!(is_power_associative_rat(&ro1));
    assert_eq!(ro1.pow_i32(0), Some(CdRat::one(DivisionAlgebraKind::Oct)));
    assert_eq!(
        ro1.pow_i32(-2).and_then(|v| Some(v.mul(&ro1.pow_i32(2)?))),
        Some(CdRat::one(DivisionAlgebraKind::Oct))
    );
    Ok(())
}
