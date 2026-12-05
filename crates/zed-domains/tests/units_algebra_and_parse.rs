//! Exhaustive unit tests for `UnitVec`, `§4.1`/`§4.8` operator transfer rules,
//! and the normative `§4.2` `UnitText` parser + closed repair suggestions.

use std::collections::BTreeSet;
use std::error::Error;

use zed_domains::units::{
    GradedUnit, LogBase, ParsedUnitText, Unit, UnitAxisId, UnitError, UnitForm, UnitOp,
    UnitOpContext, UnitVec, build_prelude_registry, check_unit_cmp, check_unit_op,
    fold_unit_lookalikes, is_valid_unit_name, parse_unit_text,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};

type TestRes = Result<(), Box<dyn Error>>;

fn rat(n: i64, d: i64) -> Rat {
    Rat::new(Int::from(n), Int::from(d)).unwrap_or_else(|_| Rat::zero())
}

#[test]
fn unit_vec_exact_rational_vector_space_laws() {
    let m = UnitAxisId(0);
    let s = UnitAxisId(1);
    let kg = UnitAxisId(2);

    let one = UnitVec::one();
    assert!(one.is_one());
    assert!(one.is_empty());
    assert_eq!(one.len(), 0);
    assert_eq!(one.exponent(m), Rat::zero());
    assert_eq!(one.as_single_axis(), None);
    assert_eq!(one.inv(), one);
    assert_eq!(one.sqrt(), one);

    let um = UnitVec::from_axis(m);
    let us = UnitVec::from_axis(s);
    let ukg = UnitVec::from_axis(kg);
    assert_eq!(um.as_single_axis(), Some((m, &Rat::one())));

    // Cancellation and duplicate merging in from_entries.
    let raw = UnitVec::from_entries(vec![
        (s, rat(-2, 1)),
        (m, rat(1, 2)),
        (kg, Rat::zero()),
        (m, rat(1, 2)),
        (s, rat(2, 1)),
    ]);
    assert_eq!(raw, um);

    // m^(3/2) via sqrt(m^3) and pow(3/2).
    let m3 = um.pow(&rat(3, 1));
    assert_eq!(m3.sqrt(), um.pow(&rat(3, 2)));
    assert_eq!(m3.sqrt().exponent(m), rat(3, 2));
    assert_eq!(um.pow(&Rat::zero()), one);
    assert_eq!(um.pow(&Rat::one()), um);

    // Newton = kg m / s^2, Joule = N * m = kg m^2 / s^2.
    let newton = ukg.mul(&um).div(&us.pow(&rat(2, 1)));
    let joule = newton.mul(&um);
    assert_eq!(
        joule.entries(),
        &[(m, rat(2, 1)), (s, rat(-2, 1)), (kg, rat(1, 1))]
    );
    assert_eq!(joule.div(&joule), one);
    assert_eq!(joule.mul(&joule.inv()), one);
    assert_eq!(one.add_scaled(&um, &rat(2, 1)), um.pow(&rat(2, 1)));
    assert_eq!(um.add_scaled(&us, &Rat::zero()), um);

    // Deterministic Ord + Hash across canonical vectors.
    let mut set = BTreeSet::new();
    set.insert(joule.clone());
    set.insert(newton.clone());
    set.insert(one.clone());
    assert_eq!(set.len(), 3);

    // GradedUnit constructors.
    let gu_s = GradedUnit::strict(Unit::axis(m, None));
    let gu_a = GradedUnit::assumed(Unit::axis(m, None));
    assert!(!gu_s.assumed);
    assert!(gu_a.assumed);
    assert_eq!(gu_s.unit, gu_a.unit);
}

#[test]
fn parse_unit_text_accepts_every_normative_positive_example() -> TestRes {
    let positives = [
        "m^2 s^-1",
        "kg m/s^2",
        "J/(kg K)",
        "m^(3/2)",
        "1/s",
        "",
        "1",
        "μm",
        "µm",
        "Å",
        "kΩ",
        "%",
        "°C",
        "℃",
        "°K",
        "°",
        "′",
        "″",
        "'",
        "\"",
        "ℓ",
        "N m #torque",
        "#ratio",
        "1 #ratio",
        "1/s #activity",
        "J/kg #absorbedDose",
        "log(m)",
        "log10(mol/L)",
        "log2(1/s)",
        "log(1)",
        "char16",
        "m*s",
        "m·s",
        "m^(-3/2)",
        "m^0",
        "V/Hz^(1/2)",
        "m^12345678901234567890",
    ];
    for text in positives {
        let parsed = parse_unit_text(text)?;
        if text.is_empty() {
            assert_eq!(parsed, ParsedUnitText::Empty);
        }
        if text == "#ratio" {
            assert_eq!(
                parsed,
                ParsedUnitText::KindOnly {
                    kind: "ratio".to_owned()
                }
            );
        }
    }
    assert!(is_valid_unit_name("m"));
    assert!(is_valid_unit_name("char16"));
    assert!(is_valid_unit_name("°C"));
    assert!(is_valid_unit_name("°"));
    assert!(is_valid_unit_name("%"));
    assert!(is_valid_unit_name("℃"));
    assert!(!is_valid_unit_name(""));
    assert!(!is_valid_unit_name("1m"));
    assert!(!is_valid_unit_name("\u{039A}"));
    assert!(!is_valid_unit_name("m s"));

    // Lookalike folding rules (§4.4 rule 3).
    assert_eq!(fold_unit_lookalikes("\u{00B5}m"), "\u{03BC}m");
    assert_eq!(fold_unit_lookalikes("\u{212B}"), "\u{00C5}");
    assert_eq!(fold_unit_lookalikes("k\u{2126}"), "k\u{03A9}");
    assert_eq!(fold_unit_lookalikes("\u{2103}"), "°C");
    assert_eq!(fold_unit_lookalikes("\u{212A}"), "K");
    assert_eq!(fold_unit_lookalikes("\u{039A}"), "K");
    Ok(())
}

#[test]
fn parse_unit_text_rejects_every_normative_negative_with_repairs() {
    let cases: &[(&str, Option<&str>)] = &[
        ("J/kg K", Some("J/(kg K)")),
        ("J/kg K #energy", Some("J/(kg K) #energy")),
        ("m^1.5", Some("m^(3/2)")),
        ("m^-0.25", Some("m^(-1/4)")),
        ("m^2.0", Some("m^2")),
        ("m / s", Some("m/s")),
        ("m/ s", Some("m/s")),
        ("m^(3/0)", None),
        ("m^(3/00)", None),
        ("m #", None),
        ("m #1bad", None),
        ("#", None),
        ("#ratio extra", None),
        ("N m #torque #energy", None),
        ("log(m) s", None),
        ("log(N m #torque)", None),
        ("log(m", None),
        ("ln(m)", Some("log(m)")),
        ("\u{039A}", Some("K")),
        ("J/(kg \u{039A})", Some("J/(kg K)")),
        ("m  s", None),
        ("m^", None),
        ("m^1.", None),
        ("m^(3)", None),
        ("m^(a/2)", None),
        ("m^(3/)", None),
        ("m^(3/2", None),
        ("m/(s K", None),
        ("1^2", None),
        ("1/1", None),
        ("m/s/s", None),
        (" m", None),
    ];
    for &(input, expected_repair) in cases {
        let err = parse_unit_text(input);
        assert!(err.is_err(), "expected parse failure for `{input}`");
        assert!(
            matches!(err, Err(UnitError::ParseError { .. })),
            "expected ParseError for `{input}`, got {err:?}"
        );
        if let Err(UnitError::ParseError { repairs, .. }) = err
            && let Some(want) = expected_repair
        {
            assert!(
                repairs.iter().any(|r| r == want),
                "for `{input}` expected repair `{want}`, got {repairs:?}"
            );
        }
    }
}

#[test]
fn linear_ops_and_angle_kind_transfer_rules() -> TestRes {
    let mut int = Interner::new();
    let (mut reg, ids) = build_prelude_registry(&mut int)?;
    let ctx = reg.op_context();
    let empty_ctx = UnitOpContext::empty();

    let u1 = Unit::one();
    let um = reg.resolve_text("m", &mut int)?;
    let ukm = reg.resolve_text("km", &mut int)?;
    let us = reg.resolve_text("s", &mut int)?;
    let ukg = reg.resolve_text("kg", &mut int)?;
    let urad = reg.resolve_text("rad", &mut int)?;
    let udeg = reg.resolve_text("°", &mut int)?;
    let ucel = reg.resolve_text("°C", &mut int)?;
    let ukel = reg.resolve_text("K", &mut int)?;
    let ujoule = reg.resolve_text("J", &mut int)?;
    let utorque = reg.resolve_text("N m #torque", &mut int)?;
    let ugy = reg.resolve_text("Gy", &mut int)?;
    let usv = reg.resolve_text("Sv", &mut int)?;
    let uratio = reg.resolve_text("#ratio", &mut int)?;
    let ulogm = reg.resolve_text("log(m)", &mut int)?;
    let ulog2m = reg.resolve_text("log2(m)", &mut int)?;

    // Mul / Div / IntDiv and §4.8 Rule 2 kind preservation.
    let vel = check_unit_op(&UnitOp::Div, &[&um, &us], ctx)?;
    assert_eq!(vel, reg.resolve_text("m/s", &mut int)?);
    assert_eq!(check_unit_op(&UnitOp::IntDiv, &[&um, &us], ctx)?, vel);
    assert_eq!(check_unit_op(&UnitOp::Mul, &[&u1, &ugy], ctx)?, ugy);
    assert_eq!(check_unit_op(&UnitOp::Div, &[&ugy, &u1], ctx)?, ugy);
    assert_eq!(check_unit_op(&UnitOp::Mul, &[&uratio, &ugy], ctx)?, ugy);
    assert_eq!(check_unit_op(&UnitOp::Mul, &[&ugy, &uratio], ctx)?, ugy);
    let dropped = check_unit_op(&UnitOp::Mul, &[&utorque, &us], ctx)?;
    assert_eq!(dropped.kind, None);
    assert!(check_unit_op(&UnitOp::Mul, &[&ucel, &um], ctx).is_err());

    // Pow / Sqrt.
    assert_eq!(
        check_unit_op(
            &UnitOp::Pow {
                const_exp: Some(rat(3, 2))
            },
            &[&um, &u1],
            ctx
        )?,
        reg.resolve_text("m^(3/2)", &mut int)?
    );
    assert_eq!(
        check_unit_op(
            &UnitOp::Pow {
                const_exp: Some(rat(2, 1))
            },
            &[&utorque, &u1],
            ctx
        )?
        .kind,
        None
    );
    assert_eq!(
        check_unit_op(&UnitOp::Pow { const_exp: None }, &[&u1, &u1], ctx)?,
        u1
    );
    assert!(check_unit_op(&UnitOp::Pow { const_exp: None }, &[&um, &u1], ctx).is_err());
    assert!(
        check_unit_op(
            &UnitOp::Pow {
                const_exp: Some(rat(2, 1))
            },
            &[&um, &us],
            ctx
        )
        .is_err()
    );
    assert_eq!(
        check_unit_op(&UnitOp::Sqrt, &[&reg.resolve_text("m^3", &mut int)?], ctx)?,
        reg.resolve_text("m^(3/2)", &mut int)?
    );
    assert_eq!(check_unit_op(&UnitOp::Sqrt, &[&ugy], ctx)?.kind, None);

    // Add / Sub / MinMax / Fma / Cmp (strict linear + kind).
    assert_eq!(check_unit_op(&UnitOp::Add, &[&um, &um], ctx)?, um);
    assert_eq!(check_unit_op(&UnitOp::Sub, &[&ugy, &ugy], ctx)?, ugy);
    assert_eq!(check_unit_op(&UnitOp::MinMax, &[&um, &um, &um], ctx)?, um);
    assert_eq!(check_unit_op(&UnitOp::Cmp, &[&um, &um], ctx)?, u1);
    assert!(check_unit_op(&UnitOp::Add, &[&um, &ukm], ctx).is_err());
    assert!(check_unit_op(&UnitOp::Add, &[&ujoule, &utorque], ctx).is_err());
    assert!(check_unit_op(&UnitOp::Sub, &[&ugy, &usv], ctx).is_err());
    assert!(check_unit_op(&UnitOp::Add, &[], ctx).is_err());
    assert_eq!(
        check_unit_op(
            &UnitOp::Fma,
            &[
                &ukg,
                &reg.resolve_text("m/s^2", &mut int)?,
                &reg.resolve_text("N", &mut int)?
            ],
            ctx
        )?,
        reg.resolve_text("N", &mut int)?
    );

    // Neg / RoundOrCast / Shift / Bitwise.
    assert_eq!(check_unit_op(&UnitOp::Neg, &[&utorque], ctx)?, utorque);
    assert!(check_unit_op(&UnitOp::Neg, &[&ucel], ctx).is_err());
    assert_eq!(check_unit_op(&UnitOp::RoundOrCast, &[&ulogm], ctx)?, ulogm);
    assert!(check_unit_op(&UnitOp::RoundOrCast, &[&ucel], ctx).is_err());
    assert_eq!(check_unit_op(&UnitOp::Shift, &[&um, &u1], ctx)?, um);
    assert!(check_unit_op(&UnitOp::Shift, &[&um, &us], ctx).is_err());
    assert_eq!(check_unit_op(&UnitOp::Bitwise, &[&u1, &u1], ctx)?, u1);
    assert!(check_unit_op(&UnitOp::Bitwise, &[], ctx).is_err());
    assert!(check_unit_op(&UnitOp::Bitwise, &[&um], ctx).is_err());

    // Trig / InvTrig / Atan2 / Exp / Hyperbolic / Log (§4.1, §4.8).
    assert_eq!(check_unit_op(&UnitOp::Trig, &[&u1], ctx)?, u1);
    assert_eq!(check_unit_op(&UnitOp::Trig, &[&urad], ctx)?, u1);
    assert!(check_unit_op(&UnitOp::Trig, &[&udeg], ctx).is_err());
    assert!(
        check_unit_op(
            &UnitOp::Trig,
            &[&Unit::axis(ids.radian, Some(ids.kind_ratio))],
            ctx
        )
        .is_err()
    );
    assert_eq!(check_unit_op(&UnitOp::InvTrig, &[&u1], ctx)?, urad);
    assert!(check_unit_op(&UnitOp::InvTrig, &[&um], ctx).is_err());
    assert!(check_unit_op(&UnitOp::InvTrig, &[&u1], empty_ctx).is_err());
    assert_eq!(check_unit_op(&UnitOp::Atan2, &[&um, &um], ctx)?, urad);
    assert!(check_unit_op(&UnitOp::Atan2, &[&um, &us], ctx).is_err());
    assert!(check_unit_op(&UnitOp::Atan2, &[&um, &um], empty_ctx).is_err());

    assert_eq!(check_unit_op(&UnitOp::Exp, &[&u1], ctx)?, u1);
    assert_eq!(check_unit_op(&UnitOp::Exp, &[&ulogm], ctx)?, um);
    assert!(check_unit_op(&UnitOp::Exp, &[&ulog2m], ctx).is_err());
    assert_eq!(check_unit_op(&UnitOp::Hyperbolic, &[&u1], ctx)?, u1);
    assert!(check_unit_op(&UnitOp::Hyperbolic, &[&uratio], ctx).is_err());
    assert_eq!(
        check_unit_op(&UnitOp::Log(LogBase::Natural), &[&u1], ctx)?,
        u1
    );
    assert_eq!(
        check_unit_op(&UnitOp::Log(LogBase::Natural), &[&um], ctx)?,
        ulogm
    );
    assert_eq!(
        check_unit_op(&UnitOp::Log(LogBase::Base2), &[&um], ctx)?,
        ulog2m
    );
    assert!(check_unit_op(&UnitOp::Log(LogBase::Natural), &[&ugy], ctx).is_err());
    assert!(check_unit_op(&UnitOp::Log(LogBase::Natural), &[&ucel], ctx).is_err());
    assert!(ulogm.is_log() && ucel.is_point() && !um.is_log() && !um.is_point());

    // Reductions: SumReduce & ProdReduce.
    assert_eq!(check_unit_op(&UnitOp::SumReduce, &[&um], ctx)?, um);
    assert_eq!(
        check_unit_op(
            &UnitOp::ProdReduce {
                const_len: Some(Int::zero())
            },
            &[&um],
            ctx
        )?,
        u1
    );
    assert_eq!(
        check_unit_op(
            &UnitOp::ProdReduce {
                const_len: Some(Int::one())
            },
            &[&ugy],
            ctx
        )?,
        ugy
    );
    assert_eq!(
        check_unit_op(
            &UnitOp::ProdReduce {
                const_len: Some(Int::from(3))
            },
            &[&um],
            ctx
        )?,
        reg.resolve_text("m^3", &mut int)?
    );
    assert_eq!(
        check_unit_op(
            &UnitOp::ProdReduce {
                const_len: Some(Int::from(3))
            },
            &[&uratio],
            ctx
        )?,
        uratio
    );
    assert_eq!(
        check_unit_op(&UnitOp::ProdReduce { const_len: None }, &[&u1], ctx)?,
        u1
    );
    assert!(check_unit_op(&UnitOp::ProdReduce { const_len: None }, &[&um], ctx).is_err());
    assert!(
        check_unit_op(
            &UnitOp::ProdReduce {
                const_len: Some(Int::from(-1))
            },
            &[&um],
            ctx
        )
        .is_err()
    );
    assert!(check_unit_op(&UnitOp::Mul, &[&um], ctx).is_err());

    // Exact cross-unit comparison (§4.11 via check_unit_cmp).
    let ubit = reg.resolve_text("bit", &mut int)?;
    let ubyte = reg.resolve_text("B", &mut int)?;
    let uturn = reg.resolve_text("turn", &mut int)?;
    let upc = reg.resolve_text("pc", &mut int)?;
    assert_eq!(check_unit_cmp(&ukm, &um, &reg)?, u1);
    assert_eq!(check_unit_cmp(&ubit, &ubyte, &reg)?, u1);
    assert_eq!(check_unit_cmp(&uturn, &udeg, &reg)?, u1);
    assert_eq!(check_unit_cmp(&ucel, &ucel, &reg)?, u1);
    assert_eq!(check_unit_cmp(&ulogm, &ulogm, &reg)?, u1);
    assert!(check_unit_cmp(&udeg, &urad, &reg).is_err());
    assert!(check_unit_cmp(&upc, &um, &reg).is_err());
    assert!(check_unit_cmp(&um, &us, &reg).is_err());
    assert!(check_unit_cmp(&ujoule, &utorque, &reg).is_err());
    assert!(check_unit_cmp(&ucel, &ukel, &reg).is_err());
    assert!(check_unit_cmp(&ulogm, &ulog2m, &reg).is_err());
    assert!(check_unit_cmp(&ulogm, &u1, &reg).is_err());
    assert!(matches!(ucel.form, UnitForm::Point { .. }));

    // Incompatible point units in check_unit_cmp (`°C` vs custom point unit on `m` & unknown axis).
    let mut pt_m = zed_domains::units::UnitDef::derived("pm_pt", "m");
    pt_m.offset = rat(5, 1);
    let _ = reg.register_def(pt_m)?;
    let upm = reg.resolve_text("pm_pt", &mut int)?;
    assert!(check_unit_cmp(&ucel, &upm, &reg).is_err());
    assert!(check_unit_cmp(&ucel, &Unit::point(UnitAxisId(9999), rat(1, 1), None), &reg).is_err());

    // Exhaustive arity & non-linear rejections across all UnitOp transfer rules.
    let bad_ops: &[(UnitOp, Vec<&Unit>)] = &[
        (UnitOp::Cmp, vec![&um, &us]),
        (UnitOp::Mul, vec![&um, &ucel]),
        (UnitOp::Pow { const_exp: None }, vec![&um]),
        (UnitOp::Pow { const_exp: None }, vec![&ucel, &u1]),
        (UnitOp::Pow { const_exp: None }, vec![&um, &ucel]),
        (UnitOp::Sqrt, vec![]),
        (UnitOp::Sqrt, vec![&ucel]),
        (UnitOp::Add, vec![&ucel, &ucel]),
        (UnitOp::Add, vec![&um, &ucel]),
        (UnitOp::Fma, vec![&um, &um]),
        (UnitOp::Fma, vec![&ucel, &um, &um]),
        (UnitOp::Neg, vec![]),
        (UnitOp::RoundOrCast, vec![]),
        (UnitOp::Shift, vec![&um]),
        (UnitOp::Shift, vec![&ucel, &u1]),
        (UnitOp::Trig, vec![]),
        (UnitOp::Trig, vec![&ucel]),
        (UnitOp::InvTrig, vec![]),
        (UnitOp::Atan2, vec![&um]),
        (UnitOp::Exp, vec![]),
        (UnitOp::Hyperbolic, vec![]),
        (UnitOp::Log(LogBase::Natural), vec![]),
        (UnitOp::ProdReduce { const_len: None }, vec![]),
        (UnitOp::ProdReduce { const_len: None }, vec![&ucel]),
    ];
    for (op, args) in bad_ops {
        assert!(
            check_unit_op(op, args, ctx).is_err(),
            "expected InvalidOp for {op:?} with {} args",
            args.len()
        );
    }
    Ok(())
}
