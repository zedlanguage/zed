//! Exhaustive tests for `R6-01a/affine-log` (`§4.7, §4.9–§4.13`).

use std::cmp::Ordering;
use std::error::Error;

use zed_domains::units::{
    LogBase, Unit, UnitAxisId, UnitDef, UnitRegistry, build_prelude_registry,
};
use zed_domains::units_affine::{
    AffinePointOp, AffineTransform, CmpKind, CmpStrategy, ConstNumericVal, ConversionPlan,
    ConversionTransform, CrossUnitCmpPlan, LogTransform, LogUnitOp, NumericKind, RescalePlan,
    ShortestUnitIndex, UnitsAffineError, apply_conversion as app, check_log_op as lop,
    check_point_op, check_point_shift, cmp_float_affine_f32, cmp_float_affine_f64,
    cmp_float_scaled_f32 as cf32s, cmp_float_scaled_f64 as cf64s, eval_cross_unit_cmp as ev,
    eval_expansion_factor_f32, eval_expansion_factor_f64, format_diagnostic_bytes,
    format_diagnostic_unit, format_interpolated_unit, plan_cross_unit_cmp,
    plan_explicit_conversion, plan_implicit_rescale, print_canonical_base_form,
    rat_to_f32_exact as rf32, rat_to_f64_exact as rf64,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};

type TestRes = Result<(), Box<dyn Error>>;

struct Env {
    reg: UnitRegistry,
    int: Interner,
}

impl Env {
    fn new() -> Result<Self, Box<dyn Error>> {
        let mut int = Interner::new();
        let (reg, _) = build_prelude_registry(&mut int)?;
        Ok(Self { reg, int })
    }
    fn u(&mut self, s: &str) -> Result<Unit, Box<dyn Error>> {
        Ok(self.reg.resolve_text(s, &mut self.int)?)
    }
    fn deg_f(&mut self) -> Result<Unit, Box<dyn Error>> {
        let mut f = UnitDef::derived("°F", "K");
        f.factor = rat(5, 9);
        f.offset = rat(45_967, 180);
        let _ = self.reg.register_def(f)?;
        self.u("°F")
    }
    fn to(&self, s: &Unit, d: &Unit, k: NumericKind) -> Result<ConversionPlan, UnitsAffineError> {
        plan_explicit_conversion(&self.reg, &self.int, s, d, k)
    }
    fn resc(
        &self,
        s: &Unit,
        d: &Unit,
        k: NumericKind,
        v: Option<&ConstNumericVal>,
        ass: bool,
        var: bool,
    ) -> Result<RescalePlan, UnitsAffineError> {
        plan_implicit_rescale(&self.reg, &self.int, s, d, k, v, ass, var)
    }
    fn cmp(
        &self,
        l: &Unit,
        r: &Unit,
        lk: NumericKind,
        rk: NumericKind,
        op: CmpKind,
    ) -> Result<CrossUnitCmpPlan, UnitsAffineError> {
        plan_cross_unit_cmp(&self.reg, &self.int, l, r, lk, rk, None, op)
    }
    fn pt(&self, op: AffinePointOp, a: &Unit, b: Option<&Unit>) -> Result<Unit, UnitsAffineError> {
        check_point_op(&self.reg, &self.int, op, a, b).map(|o| o.result_unit)
    }
    fn base(&self, u: &Unit) -> String {
        print_canonical_base_form(u, &self.reg, &self.int)
    }
    fn base_s(&mut self, s: &str) -> Result<String, Box<dyn Error>> {
        let unit = self.u(s)?;
        Ok(self.base(&unit))
    }
    fn short_s(
        &mut self,
        idx: &ShortestUnitIndex,
        s: &str,
    ) -> Result<Option<String>, Box<dyn Error>> {
        let unit = self.u(s)?;
        Ok(idx
            .query_shortest(&unit, &self.reg, &self.int)
            .map(|r| r.rendered))
    }
}

fn rat(n: i64, d: i64) -> Rat {
    Rat::new(Int::from(n), Int::from(d)).unwrap_or(Rat::zero())
}
fn ci(n: i64) -> ConstNumericVal {
    ConstNumericVal::Int(Int::from(n))
}
fn cr(n: i64, d: i64) -> ConstNumericVal {
    ConstNumericVal::Rat(rat(n, d))
}
fn cf64(x: f64) -> ConstNumericVal {
    ConstNumericVal::from_f64(x)
}
fn cf32(x: f32) -> ConstNumericVal {
    ConstNumericVal::from_f32(x)
}

#[test]
fn section_4_7_lossless_implicit_rescaling() -> TestRes {
    let mut e = Env::new()?;
    let (u1, ubit, ugbit, ubyte) = (Unit::one(), e.u("bit")?, e.u("Gbit")?, e.u("B")?);
    let (um, ukm, ucel, ukel) = (e.u("m")?, e.u("km")?, e.u("°C")?, e.u("K")?);
    let (uj, utorq, udeg, urad) = (e.u("J")?, e.u("N m #torque")?, e.u("°")?, e.u("rad")?);
    let (ki, kr, kf) = (NumericKind::Int, NumericKind::Rat, NumericKind::F64);

    let p16 = e.resc(&ubit, &ubyte, ki, Some(&ci(16)), true, false)?;
    assert!(p16.is_zero_cost() && p16.folded_const == Some(ci(2)));
    let pg = e.resc(&ugbit, &ubyte, ki, Some(&ci(1)), true, false)?;
    assert!(pg.is_zero_cost() && pg.folded_const == Some(ci(125_000_000)));
    let pgrt = e.resc(&ugbit, &ubyte, ki, None, true, false)?;
    assert!(!pgrt.is_zero_cost());
    assert_eq!(app(&pgrt.conversion, &ci(2))?, ci(250_000_000));

    let e3 = e.resc(&ubit, &ubyte, ki, Some(&ci(3)), true, false);
    assert!(matches!(
        e3,
        Err(UnitsAffineError::LossyImplicitRescale { ref repairs, .. })
            if repairs.iter().any(|s| s == "(3 with units(\"bit\")).to(\"B\")")
    ));
    assert!(matches!(
        e.resc(&ubit, &ubyte, ki, None, true, false),
        Err(UnitsAffineError::LossyImplicitRescale { .. })
    ));
    assert!(matches!(
        e.resc(&um, &ukm, ki, None, false, false),
        Err(UnitsAffineError::LossyImplicitRescale { .. })
    ));
    assert!(
        matches!(e.resc(&uj, &utorq, kf, None, false, false), Err(UnitsAffineError::ImplicitKindChange { ref repairs, .. }) if repairs[0].contains(".to("))
    );
    assert!(
        matches!(e.resc(&ukel, &ucel, kf, None, false, false), Err(UnitsAffineError::ImplicitIntoPointUnit { ref repairs, .. }) if repairs[0] == ".to(\"°C\")")
    );
    let pcel = e.resc(&ucel, &ukel, kf, Some(&cf64(20.0)), false, false)?;
    assert!(pcel.is_zero_cost() && pcel.folded_const == Some(cf64(293.15)));
    assert!(
        matches!(e.resc(&u1, &ubyte, ki, None, false, false), Err(UnitsAffineError::UnitlessToStrictUnits { ref repairs, .. }) if repairs.len() == 2 && repairs[0] == "assumedUnits(\"B\")")
    );
    let pa = e.resc(&u1, &ubyte, ki, Some(&ci(7)), true, false)?;
    assert!(pa.is_zero_cost() && pa.folded_const == Some(ci(7)));
    assert!(matches!(
        e.resc(&ukm, &um, kf, None, false, true),
        Err(UnitsAffineError::UnitVariableRescaleForbidden)
    ));
    assert!(e.resc(&um, &um, kf, None, false, true)?.is_zero_cost());
    assert!(e.resc(&um, &um, kf, None, false, false)?.is_zero_cost());
    assert!(matches!(
        e.resc(&udeg, &urad, ki, Some(&ci(90)), false, false),
        Err(UnitsAffineError::IrrationalConversion { .. })
    ));
    assert!(matches!(
        e.resc(&um, &ubyte, kr, None, false, false),
        Err(UnitsAffineError::IncompatibleDimensions { .. })
    ));
    Ok(())
}

#[test]
fn section_4_9_explicit_conversions_and_single_rounded_floats() -> TestRes {
    let mut e = Env::new()?;
    let udeg_f = e.deg_f()?;
    let (u1, ubit, ubyte) = (Unit::one(), e.u("bit")?, e.u("B")?);
    let (um, ukm, urad, udeg, upc) = (e.u("m")?, e.u("km")?, e.u("rad")?, e.u("°")?, e.u("pc")?);
    let (uj, utorq, upct, ucel, ukel) = (
        e.u("J")?,
        e.u("N m #torque")?,
        e.u("%")?,
        e.u("°C")?,
        e.u("K")?,
    );
    let (uha_s, ukm_s, um_s) = (e.u("ha^(1/2)")?, e.u("km^(1/2)")?, e.u("m^(1/2)")?);
    let (ki, kr, kf64, kf32) = (
        NumericKind::Int,
        NumericKind::Rat,
        NumericKind::F64,
        NumericKind::F32,
    );

    assert_eq!(
        e.to(&uj, &utorq, kf64)?.transform,
        ConversionTransform::Identity
    );
    assert_eq!(app(&e.to(&upct, &u1, kr)?, &cr(50, 1))?, cr(1, 2));
    assert!(matches!(
        e.to(&urad, &u1, kf64),
        Err(UnitsAffineError::IncompatibleDimensions { .. })
    ));

    let pbb = e.to(&ubit, &ubyte, ki)?;
    assert_eq!(
        pbb.transform,
        ConversionTransform::Linear(AffineTransform::BitToByteCeil)
    );
    for (n, w) in [(0, 0), (7, 1), (8, 1), (9, 2)] {
        assert_eq!(app(&pbb, &ci(n))?, ci(w));
    }
    let pkm = e.to(&ukm, &um, ki)?;
    assert_eq!(app(&pkm, &ci(3))?, ci(3_000));
    assert!(
        matches!(e.to(&um, &ukm, ki), Err(UnitsAffineError::NonIntegerConversion { ref repairs, .. }) if repairs[0].contains("rat"))
    );

    assert_eq!(app(&e.to(&uha_s, &um, kr)?, &cr(3, 1))?, cr(300, 1));
    assert!(
        matches!(e.to(&upc, &um, kr), Err(UnitsAffineError::IrrationalConversion { ref factor_desc, .. }) if factor_desc.contains("pi"))
    );
    assert!(
        matches!(e.to(&ukm_s, &um_s, kr), Err(UnitsAffineError::IrrationalConversion { ref factor_desc, .. }) if factor_desc.contains("1000"))
    );

    let pcf = e.to(&ucel, &udeg_f, kr)?;
    for (c, f) in [(0, 32), (100, 212), (-40, -40)] {
        assert_eq!(app(&pcf, &cr(c, 1))?, cr(f, 1));
    }
    assert_eq!(
        app(&e.to(&ukel, &ucel, kf32)?, &cf32(273.15_f32))?,
        cf32(0.0_f32)
    );

    if let ConstNumericVal::F64(r180) = app(&e.to(&udeg, &urad, kf64)?, &cf64(180.0))? {
        assert!((r180.get() - std::f64::consts::PI).abs() <= 1e-15);
    }
    if let ConstNumericVal::F32(s1000) = app(&e.to(&ukm_s, &um_s, kf32)?, &cf32(1.0))? {
        assert_eq!(s1000.get(), (1000.0_f64.sqrt()) as f32);
    }
    let pc_exp = e.reg.resolve_text_full("pc", &mut e.int)?.base_expansion;
    let exp_pc = 648_000.0_f64 * 149_597_870_700.0_f64 / std::f64::consts::PI;
    assert!((eval_expansion_factor_f64(&pc_exp) - exp_pc).abs() / exp_pc < 1e-15);
    assert!((f64::from(eval_expansion_factor_f32(&pc_exp)) - exp_pc).abs() / exp_pc < 1e-7);

    // Exact RNTE `rat_to_f64_exact` & `rat_to_f32_exact`.
    assert_eq!((rf64(&Rat::zero()), rf32(&Rat::zero())), (0.0, 0.0_f32));
    assert_eq!((rf64(&rat(-3, 2)), rf32(&rat(-3, 2))), (-1.5, -1.5_f32));
    assert_eq!(
        rf64(&Rat::from_int(Int::from((1i64 << 53) + 1))),
        (1u64 << 53) as f64
    );
    assert_eq!(
        rf64(&Rat::from_int(Int::from((1i64 << 53) + 3))),
        ((1u64 << 53) + 4) as f64
    );
    assert_eq!(
        rf64(&Rat::new(Int::one(), Int::pow2(1074)).unwrap_or(Rat::zero())),
        f64::from_bits(1)
    );
    assert_eq!(
        rf64(&Rat::new(Int::one(), Int::pow2(1080)).unwrap_or(Rat::zero())),
        0.0
    );
    assert!(rf64(&Rat::from_int(Int::pow2(1024))).is_infinite());
    assert!(matches!(
        app(&pkm, &cf64(1.0)),
        Err(UnitsAffineError::NumericTypeMismatch { .. })
    ));

    let mut pt_deg = UnitDef::derived("ptDeg", "°");
    pt_deg.offset = rat(90, 1);
    let _ = e.reg.register_def(pt_deg)?;
    let upt = e.u("ptDeg")?;
    if let ConstNumericVal::F64(hp) = app(&e.to(&upt, &urad, kf64)?, &cf64(0.0))? {
        assert!((hp.get() - std::f64::consts::FRAC_PI_2).abs() < 1e-15);
    }
    if let ConstNumericVal::F64(zp) = app(
        &e.to(&urad, &upt, kf64)?,
        &cf64(std::f64::consts::FRAC_PI_2),
    )? {
        assert!(zp.get().abs() < 1e-12);
    }
    Ok(())
}

#[test]
fn section_4_10_and_4_11_affine_points_and_exact_cross_unit_comparisons() -> TestRes {
    let mut e = Env::new()?;
    let udeg_f = e.deg_f()?;
    let (ucel, ukel, udeg_k, umk) = (e.u("°C")?, e.u("K")?, e.u("degK")?, e.u("mK")?);
    let (ubit, ubyte, ukm, um) = (e.u("bit")?, e.u("B")?, e.u("km")?, e.u("m")?);
    let (ugib, ugb, udeg, urad, uj, utorq) = (
        e.u("GiB")?,
        e.u("GB")?,
        e.u("°")?,
        e.u("rad")?,
        e.u("J")?,
        e.u("N m #torque")?,
    );
    let (ki, kr, kf64, kf32) = (
        NumericKind::Int,
        NumericKind::Rat,
        NumericKind::F64,
        NumericKind::F32,
    );

    assert_eq!(e.pt(AffinePointOp::Sub, &ucel, Some(&ucel))?, ukel);
    assert_eq!(e.pt(AffinePointOp::Add, &ucel, Some(&ukel))?, ucel);
    assert_eq!(e.pt(AffinePointOp::Add, &udeg_k, Some(&ucel))?, ucel);
    assert_eq!(e.pt(AffinePointOp::Sub, &ucel, Some(&ukel))?, ucel);
    assert_eq!(e.pt(AffinePointOp::MinMax, &ucel, Some(&ucel))?, ucel);
    assert_eq!(
        e.pt(AffinePointOp::Cmp(CmpKind::Eq), &ucel, Some(&udeg_f))?,
        Unit::one()
    );
    assert_eq!(
        check_point_shift(&e.reg, &e.int, &udeg_f, &ukel)?,
        (udeg_f.clone(), rat(9, 5))
    );
    assert!(e.pt(AffinePointOp::Add, &ucel, Some(&umk)).is_err());
    for (op, rhs) in [
        (AffinePointOp::Add, Some(&ucel)),
        (AffinePointOp::Sub, Some(&udeg_f)),
        (AffinePointOp::MinMax, Some(&udeg_f)),
        (AffinePointOp::Neg, None),
        (AffinePointOp::Abs, None),
        (AffinePointOp::Mul, Some(&um)),
        (AffinePointOp::Div, Some(&um)),
        (AffinePointOp::Pow, None),
        (AffinePointOp::Sqrt, None),
        (AffinePointOp::InstantiateVarInProduct, None),
    ] {
        assert!(
            matches!(e.pt(op, &ucel, rhs), Err(UnitsAffineError::PointUnitError { ref repairs, .. }) if repairs[0] == "t.to(\"K\")")
        );
    }
    assert!(e.pt(AffinePointOp::Sub, &ukel, Some(&ucel)).is_err());
    assert!(e.pt(AffinePointOp::Mul, &um, Some(&ucel)).is_err());

    assert!(
        matches!(e.cmp(&ucel, &ukel, kf64, kf64, CmpKind::Gt), Err(UnitsAffineError::CrossUnitCmpError { ref repairs, .. }) if repairs == &vec!["t.to(\"K\") > x".to_owned(), "t > x.to(\"°C\")".to_owned()])
    );
    assert!(
        matches!(e.cmp(&ukel, &ucel, kf64, kf64, CmpKind::Lt), Err(UnitsAffineError::CrossUnitCmpError { ref repairs, .. }) if repairs == &vec!["x < t.to(\"K\")".to_owned(), "x.to(\"°C\") < t".to_owned()])
    );

    let p64 = e.cmp(&ucel, &udeg_f, kf64, kf64, CmpKind::Eq)?;
    assert!(ev(&p64, &cf64(0.0), &cf64(32.0), CmpKind::Eq)?);
    assert!(ev(&p64, &cf64(100.0), &cf64(212.0), CmpKind::Eq)?);
    assert!(!ev(&p64, &cf64(f64::NAN), &cf64(32.0), CmpKind::Eq)?);
    assert!(ev(&p64, &cf64(f64::NAN), &cf64(32.0), CmpKind::Ne)?);
    assert!(ev(
        &e.cmp(&ucel, &udeg_f, kr, kr, CmpKind::Eq)?,
        &cr(-40, 1),
        &cr(-40, 1),
        CmpKind::Eq
    )?);
    assert!(ev(
        &e.cmp(&ucel, &udeg_f, ki, ki, CmpKind::Eq)?,
        &ci(0),
        &ci(32),
        CmpKind::Eq
    )?);
    assert!(ev(
        &e.cmp(&ucel, &udeg_f, kf32, kf32, CmpKind::Eq)?,
        &cf32(0.0_f32),
        &cf32(32.0_f32),
        CmpKind::Eq
    )?);

    let pbb = e.cmp(&ubit, &ubyte, ki, ki, CmpKind::Lt)?;
    assert_eq!(pbb.strategy, CmpStrategy::ScaleRhsByInt(Int::from(8)));
    assert!(ev(&pbb, &ci(7), &ci(1), CmpKind::Lt)?);
    let pkm = e.cmp(&ukm, &um, kr, kr, CmpKind::Ge)?;
    assert_eq!(pkm.strategy, CmpStrategy::ScaleLhsByInt(Int::from(1_000)));
    assert!(ev(&pkm, &cr(1, 2), &cr(500, 1), CmpKind::Ge)?);
    let pgb = e.cmp(&ugib, &ugb, kf64, kf64, CmpKind::Gt)?;
    assert!(matches!(pgb.strategy, CmpStrategy::ScaleBoth { .. }));
    assert!(ev(&pgb, &cf64(1.0), &cf64(1.0), CmpKind::Gt)?);
    assert!(ev(
        &e.cmp(&um, &um, ki, ki, CmpKind::Le)?,
        &ci(4),
        &ci(5),
        CmpKind::Le
    )?);

    let (p3, q1) = (Int::from(3), Int::one());
    let x64 = f64::from_bits(1.0_f64.to_bits() + 1);
    assert_eq!(cf64s(x64, &p3, x64 * 3.0, &q1), Some(Ordering::Less));
    assert_eq!(
        cf64s(f64::MAX, &Int::from(1_000), f64::MAX, &Int::from(999)),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cf64s(
            f64::from_bits(1),
            &Int::from(3),
            f64::from_bits(1),
            &Int::from(2)
        ),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cf64s(
            1.0,
            &Int::from((1i64 << 54) + 1),
            1.0,
            &Int::from(1i64 << 54)
        ),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cf64s(-1.0, &Int::from(2), -1.0, &Int::from(3)),
        Some(Ordering::Greater)
    );
    assert_eq!(cf64s(f64::NAN, &p3, 1.0, &q1), None);
    assert_eq!(cf64s(f64::INFINITY, &p3, 1.0, &q1), Some(Ordering::Greater));
    assert_eq!(cf64s(-1.0, &p3, 1.0, &q1), Some(Ordering::Less));
    assert_eq!(cf64s(0.0, &p3, -0.0, &q1), Some(Ordering::Equal));
    let x32 = f32::from_bits(1.0_f32.to_bits() + 1);
    assert_eq!(cf32s(x32, &p3, x32 * 3.0_f32, &q1), Some(Ordering::Less));
    assert_eq!(
        cf32s(f32::MAX, &Int::from(1_000), f32::MAX, &Int::from(999)),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cf32s(
            f32::from_bits(1),
            &Int::from(3),
            f32::from_bits(1),
            &Int::from(2)
        ),
        Some(Ordering::Greater)
    );
    assert_eq!(cf32s(f32::NAN, &p3, 1.0_f32, &q1), None);
    assert_eq!(
        cf32s(f32::INFINITY, &p3, 1.0_f32, &q1),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cmp_float_affine_f64(
            f64::INFINITY,
            &Rat::one(),
            &Rat::zero(),
            0.0,
            &rat(5, 9),
            &rat(1, 1)
        ),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cmp_float_affine_f32(
            f32::NAN,
            &Rat::one(),
            &Rat::zero(),
            0.0_f32,
            &Rat::one(),
            &Rat::zero()
        ),
        None
    );
    assert_eq!(
        cmp_float_affine_f32(
            5.0_f32,
            &Rat::one(),
            &Rat::zero(),
            5.0_f32,
            &Rat::one(),
            &Rat::zero()
        ),
        Some(Ordering::Equal)
    );

    assert!(
        matches!(e.cmp(&udeg, &urad, kf64, kf64, CmpKind::Lt), Err(UnitsAffineError::IrrationalConversion { ref repairs, .. }) if repairs.len() == 2)
    );
    assert!(matches!(
        e.cmp(&uj, &utorq, kf64, kf64, CmpKind::Eq),
        Err(UnitsAffineError::CrossUnitCmpError { .. })
    ));
    let (lo, hi_ok, hi_big) = (
        Int::from(-(1i64 << 53)),
        Int::from(1i64 << 53),
        Int::from((1i64 << 53) + 1),
    );
    assert!(
        matches!(plan_cross_unit_cmp(&e.reg, &e.int, &um, &um, ki, kf64, Some((&lo, &hi_ok)), CmpKind::Lt), Err(UnitsAffineError::NumericTypeMismatch { ref repairs, .. }) if repairs[0] == "f64(x)")
    );
    assert!(
        matches!(plan_cross_unit_cmp(&e.reg, &e.int, &um, &um, ki, kf64, Some((&lo, &hi_big)), CmpKind::Lt), Err(UnitsAffineError::NumericTypeMismatch { ref repairs, .. }) if repairs == &vec!["compare in `rat`".to_owned()])
    );
    assert!(matches!(
        e.cmp(&um, &um, kr, kf64, CmpKind::Eq),
        Err(UnitsAffineError::NumericTypeMismatch { .. })
    ));
    Ok(())
}

#[test]
fn section_4_12_logarithmic_unit_algebra_and_conversions() -> TestRes {
    let mut e = Env::new()?;
    let (u1, um) = (Unit::one(), e.u("m")?);
    let (ulm, uls, ulms, ulm_s, ulinv) = (
        e.u("log(m)")?,
        e.u("log(s)")?,
        e.u("log(m s)")?,
        e.u("log(m/s)")?,
        e.u("log(1/m)")?,
    );
    let (ul2m, ul10m, ul10km, ul10kmh, ul10mh) = (
        e.u("log2(m)")?,
        e.u("log10(m)")?,
        e.u("log10(km)")?,
        e.u("log10(km^(1/2))")?,
        e.u("log10(m^(1/2))")?,
    );
    let (ul2kib, ul2b, ul10b) = (e.u("log2(KiB)")?, e.u("log2(B)")?, e.u("log10(B)")?);
    let (ki, kr, kf64, kf32) = (
        NumericKind::Int,
        NumericKind::Rat,
        NumericKind::F64,
        NumericKind::F32,
    );

    assert_eq!(lop(&LogUnitOp::Add, &ulm, Some(&uls))?, ulms);
    assert_eq!(lop(&LogUnitOp::Sub, &ulm, Some(&uls))?, ulm_s);
    assert_eq!(lop(&LogUnitOp::Sub, &ulm, Some(&ulm))?, u1);
    assert_eq!(lop(&LogUnitOp::Add, &ulm, Some(&u1))?, ulm);
    assert_eq!(lop(&LogUnitOp::Add, &u1, Some(&ulm))?, ulm);
    assert_eq!(lop(&LogUnitOp::Sub, &ulm, Some(&u1))?, ulm);
    assert_eq!(lop(&LogUnitOp::Sub, &u1, Some(&ulm))?, ulinv);
    assert_eq!(lop(&LogUnitOp::Neg, &ulm, None)?, ulinv);
    assert!(lop(&LogUnitOp::Add, &ulm, Some(&ul2m)).is_err());
    assert_eq!(
        lop(
            &LogUnitOp::ScaleMul {
                const_scalar: Some(rat(2, 1))
            },
            &ulm,
            None
        )?,
        e.u("log(m^2)")?
    );
    assert_eq!(
        lop(
            &LogUnitOp::ScaleMul {
                const_scalar: Some(Rat::zero())
            },
            &ulm,
            None
        )?,
        u1
    );
    assert_eq!(
        lop(
            &LogUnitOp::ScaleDiv {
                const_scalar: Some(rat(2, 1))
            },
            &ulm,
            None
        )?,
        e.u("log(m^(1/2))")?
    );
    assert!(lop(&LogUnitOp::ScaleMul { const_scalar: None }, &ulm, None).is_err());
    assert!(lop(&LogUnitOp::ScaleDiv { const_scalar: None }, &ulm, None).is_err());
    assert!(
        lop(
            &LogUnitOp::ScaleDiv {
                const_scalar: Some(Rat::zero())
            },
            &ulm,
            None
        )
        .is_err()
    );

    assert_eq!(lop(&LogUnitOp::Cmp(CmpKind::Gt), &ulm, Some(&ulm))?, u1);
    assert_eq!(lop(&LogUnitOp::MinMax, &ulm, Some(&ulm))?, ulm);
    assert_eq!(lop(&LogUnitOp::RoundOrCast, &ulm, None)?, ulm);
    assert!(lop(&LogUnitOp::Cmp(CmpKind::Gt), &ulm, Some(&u1)).is_err());
    assert!(
        matches!(e.cmp(&ulm, &u1, kf64, kf64, CmpKind::Gt), Err(UnitsAffineError::LogUnitError { ref repairs, .. }) if repairs[0] == "y > log(1.0 with units(\"m\"))")
    );
    assert!(
        matches!(e.cmp(&u1, &ul2m, kf64, kf64, CmpKind::Lt), Err(UnitsAffineError::LogUnitError { ref repairs, .. }) if repairs[0] == "log2(1.0 with units(\"m\")) < y")
    );
    assert_eq!(
        lop(&LogUnitOp::InverseExp(LogBase::Natural), &ulm, None)?,
        um
    );
    assert_eq!(
        lop(&LogUnitOp::InverseExp(LogBase::Base2), &ul2m, None)?,
        um
    );
    assert_eq!(
        lop(&LogUnitOp::InverseExp(LogBase::Base10), &ul10m, None)?,
        um
    );
    assert_eq!(
        lop(&LogUnitOp::InverseExp(LogBase::Natural), &u1, None)?,
        u1
    );
    assert!(
        matches!(lop(&LogUnitOp::InverseExp(LogBase::Natural), &ul2m, None), Err(UnitsAffineError::LogUnitError { ref repairs, .. }) if repairs[0] == "2.0^y")
    );
    for op in [
        LogUnitOp::MulLog,
        LogUnitOp::DivLog,
        LogUnitOp::Pow,
        LogUnitOp::Abs,
        LogUnitOp::Sqrt,
        LogUnitOp::NestedLog,
        LogUnitOp::InstantiateVar,
    ] {
        assert!(lop(&op, &ulm, Some(&uls)).is_err());
    }

    let pl10i = e.to(&ul10km, &ul10m, ki)?;
    assert_eq!(
        pl10i.transform,
        ConversionTransform::Log(LogTransform::ExactInt {
            shift: Int::from(3)
        })
    );
    assert_eq!(app(&pl10i, &ci(2))?, ci(5));
    assert_eq!(app(&e.to(&ul10kmh, &ul10mh, kr)?, &cr(1, 2))?, cr(2, 1));
    assert!(matches!(
        e.to(&ul10kmh, &ul10mh, ki),
        Err(UnitsAffineError::NonIntegerConversion { .. })
    ));
    assert_eq!(app(&e.to(&ul2kib, &ul2b, kr)?, &cr(1, 1))?, cr(11, 1));
    assert!(matches!(
        e.to(&ul2kib, &ul10b, kr),
        Err(UnitsAffineError::IrrationalConversion { .. })
    ));
    if let ConstNumericVal::F64(v) = app(&e.to(&ul2kib, &ul10b, kf64)?, &cf64(1.0))? {
        assert!((v.get() - 2048.0_f64.log10()).abs() < 1e-14);
    }
    if let ConstNumericVal::F32(v) = app(&e.to(&ul2kib, &ul10b, kf32)?, &cf32(1.0_f32))? {
        assert!((v.get() - (2048.0_f64.log10() as f32)).abs() <= 1e-6);
    }
    assert!(e.to(&ulm, &um, kf64).is_err() && e.to(&ulm, &uls, kf64).is_err());
    Ok(())
}

#[test]
fn section_4_13_canonical_printing_shortest_index_bytes_and_interpolation() -> TestRes {
    let mut e = Env::new()?;
    let _ = e
        .reg
        .register_def(UnitDef::derived("ZetaWork", "kg m^2/s^2"))?;
    let _ = e
        .reg
        .register_def(UnitDef::derived("AlphaCustom", "kg m^2/s^4"))?;
    let _ = e
        .reg
        .register_def(UnitDef::derived("BetaCustom", "kg m^2/s^4"))?;
    e.reg.ensure_expanded(&mut e.int)?;
    let idx = ShortestUnitIndex::build(&e.reg);
    assert!(idx.alias_count() >= 19);

    for (expr, want) in [
        ("J", "kg m^2/s^2 (J)"),
        ("N m^2", "kg m^3/s^2 (N m^2)"),
        ("J s", "kg m^2/s (J s)"),
        ("J/K", "kg m^2/(K s^2) (J/K)"),
        ("Wb s^2", "kg m^2/A (V s^3)"),
        ("kg m^2/s^4", "kg m^2/s^4 (AlphaCustom)"),
        ("m/s", "m/s"),
        ("1/s", "1/s"),
        ("N m #torque", "kg m^2/s^2 #torque"),
        ("Gy", "m^2/s^2 #absorbedDose (Gy)"),
    ] {
        let unit = e.u(expr)?;
        assert_eq!(
            format_diagnostic_unit(&unit, &idx, &e.reg, &e.int),
            want,
            "for `{expr}`"
        );
    }
    assert_eq!(e.base_s("%")?, "%");
    assert_eq!(e.base_s("kBq")?, "kBq");
    for expr in [
        "J",
        "N m^2",
        "J s",
        "J/K",
        "Wb s^2",
        "1/J",
        "Gy",
        "kg m^2/s^4",
    ] {
        let unit = e.u(expr)?;
        let short = idx
            .query_shortest(&unit, &e.reg, &e.int)
            .ok_or("expected shortest")?;
        assert_eq!(e.u(&short.rendered)?, unit);
    }
    for (n, want) in [
        (8_388_608, "8388608 B (8 MiB)"),
        (125_000_000, "125000000 B (125 MB)"),
        (1_536, "1536 B"),
        (1_024_000, "1024000 B (1000 KiB)"),
        (0, "0 B"),
        (-8_388_608, "-8388608 B (-8 MiB)"),
    ] {
        assert_eq!(format_diagnostic_bytes(&Int::from(n)), want);
    }
    for (num, expr, want) in [
        ("3", "m", "3 m"),
        ("25", "%", "25 %"),
        ("23", "B", "23 B"),
        ("90", "°", "90°"),
        ("30", "′", "30′"),
        ("15", "″", "15″"),
        ("20", "°C", "20 °C"),
    ] {
        let unit = e.u(expr)?;
        assert_eq!(format_interpolated_unit(num, &unit, &e.reg, &e.int), want);
    }
    assert_eq!(
        format_interpolated_unit("42", &Unit::one(), &e.reg, &e.int),
        "42"
    );
    assert_eq!(e.base_s("log10(m^(3/2))")?, "log10(m^(3/2))");
    assert_eq!(e.base(&Unit::axis(UnitAxisId(9999), None)), "u9999");
    Ok(())
}

#[test]
fn edge_cases_across_all_affine_log_modules() -> TestRes {
    let mut e = Env::new()?;
    let (ki, kr, kf64, kf32) = (
        NumericKind::Int,
        NumericKind::Rat,
        NumericKind::F64,
        NumericKind::F32,
    );
    assert_eq!(
        (ki.name(), kr.name(), kf64.name(), kf32.name()),
        ("int", "rat", "f64", "f32")
    );
    for (op, s) in [
        (CmpKind::Eq, "=="),
        (CmpKind::Ne, "!="),
        (CmpKind::Lt, "<"),
        (CmpKind::Le, "<="),
        (CmpKind::Gt, ">"),
        (CmpKind::Ge, ">="),
    ] {
        assert_eq!(op.symbol(), s);
    }
    assert!(
        CmpKind::Ne.apply_ord(Some(Ordering::Less))
            && !CmpKind::Lt.apply_ord(Some(Ordering::Greater))
    );

    let km_exp = e.reg.resolve_text_full("km", &mut e.int)?.base_expansion;
    assert_eq!(
        (
            eval_expansion_factor_f64(&km_exp),
            eval_expansion_factor_f32(&km_exp)
        ),
        (1000.0, 1000.0_f32)
    );
    assert_eq!(
        rf64(&Rat::new(Int::pow2(55).sub(&Int::one()), Int::pow2(55)).unwrap_or(Rat::one())),
        1.0
    );
    assert_eq!(
        rf64(&Rat::new(Int::pow2(54).sub(&Int::one()), Int::pow2(1076)).unwrap_or(Rat::zero())),
        f64::MIN_POSITIVE
    );
    assert!(
        rf64(
            &Rat::new(Int::pow2(54).sub(&Int::one()), Int::pow2(53))
                .unwrap_or(Rat::one())
                .mul(&Rat::from_int(Int::pow2(1023)))
        )
        .is_infinite()
    );
    let (big64, big64b, big32) = (
        Int::from((1i64 << 55) + 1),
        Int::from((1i64 << 55) + 3),
        Int::from((1i64 << 25) + 1),
    );
    assert_eq!(cf64s(-2.0, &big64, -0.5, &big64b), Some(Ordering::Less));
    assert_eq!(cf64s(0.5, &big64, 2.0, &big64), Some(Ordering::Less));
    assert_eq!(cf64s(2.0, &big64, 4.0, &big64b), Some(Ordering::Less));
    assert_eq!(
        cf32s(-0.5_f32, &big32, -2.0_f32, &big32),
        Some(Ordering::Greater)
    );
    assert_eq!(
        cf32s(1.0_f32, &Int::zero(), 1.0_f32, &big32),
        Some(Ordering::Less)
    );
    assert_eq!(cf64s(1.0, &Int::zero(), 1.0, &big64), Some(Ordering::Less));

    let (ud2, ur2) = (e.u("°^2")?, e.u("rad^2")?);
    let _ = e.to(&ud2, &ur2, kf64)?;
    let (ulm, ulkm, ul2m, ul10m, ul10km) = (
        e.u("log(m)")?,
        e.u("log(km)")?,
        e.u("log2(m)")?,
        e.u("log10(m)")?,
        e.u("log10(km)")?,
    );
    let (ul2km, ul2deg, ul2rad, ul10mib, ul10b) = (
        e.u("log2(km)")?,
        e.u("log2(°)")?,
        e.u("log2(rad)")?,
        e.u("log10(MiB)")?,
        e.u("log10(B)")?,
    );
    assert_eq!(app(&e.to(&ul10m, &ul10m, kr)?, &cr(2, 1))?, cr(2, 1));
    let _ = (
        e.to(&ul10km, &ul10m, kf64)?,
        e.to(&ulkm, &ulm, kf64)?,
        e.to(&ulm, &ul2m, kf64)?,
        e.to(&ul10m, &ul10km, kr)?,
    );
    assert!(
        e.to(&ulkm, &ulm, kr).is_err()
            && e.to(&ul2km, &ul2m, kr).is_err()
            && e.to(&ul2deg, &ul2rad, kr).is_err()
            && e.to(&ul10mib, &ul10b, kr).is_err()
    );

    let (ucel, ukel, um, ukm, us) = (e.u("°C")?, e.u("K")?, e.u("m")?, e.u("km")?, e.u("s")?);
    let unreg_pt = Unit::point(UnitAxisId(8888), rat(1, 1), None);
    for op in [
        AffinePointOp::Add,
        AffinePointOp::Sub,
        AffinePointOp::MinMax,
        AffinePointOp::Cmp(CmpKind::Eq),
    ] {
        assert!(e.pt(op, &ucel, None).is_err());
    }
    assert!(
        check_point_shift(&e.reg, &e.int, &um, &um).is_err()
            && check_point_shift(&e.reg, &e.int, &unreg_pt, &um).is_err()
    );
    assert!(
        e.pt(AffinePointOp::Sub, &unreg_pt, Some(&unreg_pt))
            .is_err()
            && e.pt(AffinePointOp::Neg, &um, None).is_err()
    );
    assert!(
        e.pt(AffinePointOp::Cmp(CmpKind::Gt), &ucel, Some(&ukel))
            .is_err()
            && e.pt(AffinePointOp::Cmp(CmpKind::Lt), &ukel, Some(&ucel))
                .is_err()
    );
    for op in [
        LogUnitOp::Add,
        LogUnitOp::Sub,
        LogUnitOp::Cmp(CmpKind::Eq),
        LogUnitOp::MinMax,
    ] {
        assert!(lop(&op, &ulm, None).is_err());
    }
    assert!(
        lop(&LogUnitOp::Neg, &um, None).is_err()
            && lop(
                &LogUnitOp::ScaleMul {
                    const_scalar: Some(rat(2, 1))
                },
                &um,
                None
            )
            .is_err()
    );
    assert!(
        lop(&LogUnitOp::MinMax, &ulm, Some(&ul2m)).is_err()
            && lop(&LogUnitOp::RoundOrCast, &um, None).is_err()
    );
    assert!(
        lop(&LogUnitOp::InverseExp(LogBase::Natural), &um, None).is_err()
            && lop(&LogUnitOp::InverseExp(LogBase::Base2), &ulm, None).is_err()
    );
    assert!(
        lop(&LogUnitOp::InverseExp(LogBase::Natural), &ul10m, None).is_err()
            && lop(&LogUnitOp::Add, &ulm, Some(&um)).is_err()
    );

    for (n, t) in [("ptM", "m"), ("ptDeg2", "°"), ("ptRad2", "rad")] {
        let mut d = UnitDef::derived(n, t);
        d.offset = rat(1, 1);
        let _ = e.reg.register_def(d)?;
    }
    let (upt_m, upt_d, upt_r) = (e.u("ptM")?, e.u("ptDeg2")?, e.u("ptRad2")?);
    assert!(
        e.cmp(&ulm, &ulm, kf64, kf64, CmpKind::Eq).is_ok()
            && e.cmp(&ulm, &ul2m, kf64, kf64, CmpKind::Eq).is_err()
    );
    assert!(
        e.cmp(&ul10m, &Unit::one(), kf64, kf64, CmpKind::Gt)
            .is_err()
            && e.cmp(&ucel, &ucel, kf64, kf64, CmpKind::Eq).is_ok()
    );
    assert!(
        e.cmp(&ucel, &upt_m, kf64, kf64, CmpKind::Eq).is_err()
            && e.cmp(&upt_d, &upt_r, kf64, kf64, CmpKind::Eq).is_err()
    );
    assert!(e.cmp(&um, &us, kf64, kf64, CmpKind::Eq).is_err());
    assert!(
        plan_cross_unit_cmp(
            &e.reg,
            &e.int,
            &um,
            &um,
            ki,
            kf32,
            Some((&Int::zero(), &Int::from(10))),
            CmpKind::Lt
        )
        .is_err()
    );
    assert!(ev(
        &e.cmp(&um, &um, kr, kr, CmpKind::Eq)?,
        &cr(1, 1),
        &cr(1, 1),
        CmpKind::Eq
    )?);
    assert!(ev(
        &e.cmp(&um, &um, kf64, kf64, CmpKind::Eq)?,
        &cf64(1.0),
        &cf64(1.0),
        CmpKind::Eq
    )?);
    assert!(ev(
        &e.cmp(&um, &um, kf32, kf32, CmpKind::Eq)?,
        &cf32(1.0),
        &cf32(1.0),
        CmpKind::Eq
    )?);
    assert!(ev(
        &e.cmp(&ukm, &um, kf32, kf32, CmpKind::Eq)?,
        &cf32(1.0),
        &cf32(1000.0),
        CmpKind::Eq
    )?);
    assert!(
        ev(
            &e.cmp(&um, &um, ki, ki, CmpKind::Eq)?,
            &cf64(1.0),
            &ci(1),
            CmpKind::Eq
        )
        .is_err()
    );

    let _ = e.reg.register_def(UnitDef::derived(
        "TwelveAxis",
        "m kg s A K mol cd rad sr B codepoint char16",
    ))?;
    let _ = e
        .reg
        .register_def(UnitDef::derived("BestTieA", "m kg s A"))?;
    let _ = e
        .reg
        .register_def(UnitDef::derived("WorseTieB", "m kg s K"))?;
    let _ = e
        .reg
        .register_def(UnitDef::derived("BigExpAl", "m^100000000000000000000 kg s"))?;
    e.reg.ensure_expanded(&mut e.int)?;
    let idx = ShortestUnitIndex::build(&e.reg);
    assert_eq!(idx.query_shortest(&ucel, &e.reg, &e.int), None);
    assert!(e.short_s(&idx, "1/(J s)")?.is_some());
    assert_eq!(
        e.short_s(&idx, "m kg s A K")?,
        Some("BestTieA K".to_owned())
    );
    assert!(
        e.short_s(&idx, "m^2 kg s A K mol cd rad sr B codepoint char16")?
            .is_some()
    );
    assert_eq!(
        e.short_s(&idx, "m^100000000000000000000 kg s")?,
        Some("BigExpAl".to_owned())
    );
    Ok(())
}
