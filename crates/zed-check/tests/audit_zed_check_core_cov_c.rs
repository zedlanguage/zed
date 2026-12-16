//! Coverage tests (part C) for `unit_check/poly_call.rs`
//! (disjoint `zed-check` core soundness audit).

#![forbid(unsafe_code)]

use zed_check::unit_check::{
    LogBase, PolyParamSpec, PolyUnitScheme, PolyUnitType, QuantityType, Unit, UnitCheckEnv,
    UnitOrigin, instantiate_poly_call,
};
use zed_domains::ConstNumericVal;
use zed_domains::units::{GradedUnit, UnitTerm, UnitVarId};
use zed_domains::units_affine::NumericKind;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::{BytePos, FileId, Span};

fn dummy_span() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(1))
}

fn qty(num: NumericKind, unit: Option<GradedUnit>, c: Option<ConstNumericVal>) -> QuantityType {
    QuantityType {
        numeric: num,
        unit,
        origin: UnitOrigin::Written,
        written: None,
        const_val: c,
        int_bounds: None,
    }
}

#[test]
fn cov_unit_check_poly_call_all_branches() {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).unwrap();
    let sp = dummy_span();
    let fn_sym = interner.intern("f");
    let px = interner.intern("x");
    let py = interner.intern("y");

    let m = env.resolve_unit_text("m", &mut interner, sp).unwrap();
    let km = env.resolve_unit_text("km", &mut interner, sp).unwrap();
    let s = env.resolve_unit_text("s", &mut interner, sp).unwrap();
    let deg_c = env.resolve_unit_text("degC", &mut interner, sp).unwrap();
    let deg_f = Unit::point(
        deg_c.vec.entries()[0].0,
        Rat::from_int(Int::from(100i64)),
        deg_c.kind,
    );
    let db = Unit::log(LogBase::Natural, m.vec.clone());
    let rad_base = env.resolve_unit_text("rad", &mut interner, sp).unwrap();
    let kind_angle = interner.intern("angle");
    let rad = Unit::linear(rad_base.vec, Some(kind_angle));

    let (u0, u1) = (UnitVarId(0), UnitVarId(1));
    let t_u0 = UnitTerm::var(u0);
    let t_u0_sq = UnitTerm {
        known: m.vec.pow(&Rat::zero()),
        vars: vec![(u0, Rat::from_int(Int::from(2i64)))],
    };

    let q_m = qty(NumericKind::F64, Some(GradedUnit::strict(m.clone())), None);
    let q_km = qty(NumericKind::F64, Some(GradedUnit::strict(km)), None);
    let q_s = qty(NumericKind::F64, Some(GradedUnit::strict(s.clone())), None);
    let q_int_m = qty(NumericKind::Int, Some(GradedUnit::strict(m.clone())), None);
    let q_deg_c = qty(
        NumericKind::F64,
        Some(GradedUnit::strict(deg_c.clone())),
        None,
    );
    let q_deg_f = qty(NumericKind::F64, Some(GradedUnit::strict(deg_f)), None);
    let q_db = qty(NumericKind::F64, Some(GradedUnit::strict(db)), None);
    let q_rad = qty(NumericKind::F64, Some(GradedUnit::strict(rad)), None);

    let mk_param = |name, unit| PolyParamSpec {
        name,
        numeric: NumericKind::F64,
        unit,
        assumed: false,
    };

    let same = PolyUnitScheme {
        name: fn_sym,
        quantified_vars: vec![u0],
        product_vars: FastHashSet::default(),
        params: vec![
            mk_param(
                px,
                PolyUnitType::Term {
                    term: t_u0.clone(),
                    kind: None,
                },
            ),
            mk_param(
                py,
                PolyUnitType::Term {
                    term: t_u0.clone(),
                    kind: None,
                },
            ),
        ],
        ret_numeric: NumericKind::F64,
        ret_unit: PolyUnitType::Term {
            term: t_u0.clone(),
            kind: None,
        },
        ret_assumed: false,
    };

    assert!(instantiate_poly_call(&env, &same, std::slice::from_ref(&q_m), &interner, sp).is_err());
    assert!(instantiate_poly_call(&env, &same, &[q_int_m, q_m.clone()], &interner, sp).is_err());
    assert_eq!(
        instantiate_poly_call(&env, &same, &[q_m.clone(), q_m.clone()], &interner, sp)
            .unwrap()
            .result
            .unit
            .unwrap()
            .unit,
        m
    );
    assert_eq!(
        instantiate_poly_call(
            &env,
            &same,
            &[q_deg_c.clone(), q_deg_c.clone()],
            &interner,
            sp
        )
        .unwrap()
        .result
        .unit
        .unwrap()
        .unit,
        deg_c
    );
    assert!(instantiate_poly_call(&env, &same, &[q_db.clone(), q_db], &interner, sp).is_err());
    assert!(
        instantiate_poly_call(&env, &same, &[q_deg_c.clone(), q_m.clone()], &interner, sp).is_err()
    );
    assert!(
        instantiate_poly_call(&env, &same, &[q_m.clone(), q_deg_c.clone()], &interner, sp).is_err()
    );
    assert!(
        instantiate_poly_call(&env, &same, &[q_deg_c.clone(), q_deg_f], &interner, sp).is_err()
    );
    assert!(
        instantiate_poly_call(&env, &same, &[q_rad.clone(), q_m.clone()], &interner, sp).is_err()
    );
    assert!(
        !instantiate_poly_call(&env, &same, &[q_m.clone(), q_km.clone()], &interner, sp)
            .unwrap_err()
            .repairs
            .is_empty()
    );
    assert!(
        instantiate_poly_call(&env, &same, &[q_m.clone(), q_s.clone()], &interner, sp).is_err()
    );

    let concrete = PolyUnitScheme {
        name: fn_sym,
        quantified_vars: vec![],
        product_vars: FastHashSet::default(),
        params: vec![
            mk_param(px, PolyUnitType::Concrete(m.clone())),
            mk_param(
                py,
                PolyUnitType::Term {
                    term: UnitTerm::known(s.vec),
                    kind: None,
                },
            ),
        ],
        ret_numeric: NumericKind::F64,
        ret_unit: PolyUnitType::Concrete(m),
        ret_assumed: false,
    };
    assert_eq!(
        instantiate_poly_call(&env, &concrete, &[q_km, q_s], &interner, sp)
            .unwrap()
            .arg_rescales
            .len(),
        2
    );

    let mut prod_vars = FastHashSet::default();
    prod_vars.insert(u0);
    let prod = PolyUnitScheme {
        name: fn_sym,
        quantified_vars: vec![u0],
        product_vars: prod_vars,
        params: vec![mk_param(
            px,
            PolyUnitType::Term {
                term: t_u0_sq,
                kind: None,
            },
        )],
        ret_numeric: NumericKind::F64,
        ret_unit: PolyUnitType::Term {
            term: t_u0.clone(),
            kind: None,
        },
        ret_assumed: false,
    };
    assert!(
        instantiate_poly_call(&env, &prod, std::slice::from_ref(&q_deg_c), &interner, sp).is_err()
    );
    assert!(
        instantiate_poly_call(&env, &prod, std::slice::from_ref(&q_rad), &interner, sp).is_err()
    );

    let fixed_kind = PolyUnitScheme {
        name: fn_sym,
        quantified_vars: vec![u0],
        product_vars: FastHashSet::default(),
        params: vec![mk_param(
            px,
            PolyUnitType::Term {
                term: t_u0.clone(),
                kind: Some(kind_angle),
            },
        )],
        ret_numeric: NumericKind::F64,
        ret_unit: PolyUnitType::Term {
            term: t_u0.clone(),
            kind: Some(kind_angle),
        },
        ret_assumed: false,
    };
    assert!(
        instantiate_poly_call(
            &env,
            &fixed_kind,
            std::slice::from_ref(&q_rad),
            &interner,
            sp
        )
        .is_ok()
    );
    assert!(
        instantiate_poly_call(&env, &fixed_kind, std::slice::from_ref(&q_m), &interner, sp)
            .is_err()
    );

    let unres = PolyUnitScheme {
        name: fn_sym,
        quantified_vars: vec![u0],
        product_vars: FastHashSet::default(),
        params: vec![mk_param(
            px,
            PolyUnitType::Term {
                term: t_u0,
                kind: None,
            },
        )],
        ret_numeric: NumericKind::F64,
        ret_unit: PolyUnitType::Term {
            term: UnitTerm::var(u1),
            kind: None,
        },
        ret_assumed: false,
    };
    assert!(
        instantiate_poly_call(&env, &unres, std::slice::from_ref(&q_m), &interner, sp).is_err()
    );
}
