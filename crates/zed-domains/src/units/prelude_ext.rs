//! Declarative table of non-SI time, angle, common, astronomical, atomic, CGS,
//! and pressure prelude units (`§4.5`).

use zed_num::{Int, Rat};

use crate::units::prefix::rat_pow_base;
use crate::units::registry::UnitDef;

pub(crate) enum ScaleSpec {
    Ratio(i64, i64),
    Pow10(i32),
    Sci(i64, i32),
    Debye,
}

impl ScaleSpec {
    fn to_rat(&self) -> Rat {
        match *self {
            Self::Ratio(n, d) => rat_i(n, d),
            Self::Pow10(p) => rat_pow10(p),
            Self::Sci(m, p) => Rat::from_int(Int::from(m)).mul(&rat_pow10(p)),
            Self::Debye => rat_pow10(-21).mul(&rat_i(1, 299_792_458)),
        }
    }
}

pub(crate) struct ScaledRow {
    pub(crate) name: &'static str,
    pub(crate) unit: &'static str,
    pub(crate) scale: ScaleSpec,
    pub(crate) pi_power: i32,
    pub(crate) value_name: &'static str,
    pub(crate) ascii: Option<&'static str>,
    pub(crate) symbols: &'static [&'static str],
    pub(crate) words: &'static [&'static str],
    pub(crate) prefixes: &'static [&'static str],
}

macro_rules! srow {
    ($name:expr, $unit:expr, $scale:expr, $vname:expr, $words:expr, $prefixes:expr $(,)?) => {
        ScaledRow {
            name: $name,
            unit: $unit,
            scale: $scale,
            pi_power: 0,
            value_name: $vname,
            ascii: None,
            symbols: &[],
            words: $words,
            prefixes: $prefixes,
        }
    };
}

macro_rules! frow {
    (
        $name:expr,
        $unit:expr,
        $scale:expr,
        $pi:expr,
        $vname:expr,
        $ascii:expr,
        $syms:expr,
        $words:expr,
        $prefixes:expr $(,)?
    ) => {
        ScaledRow {
            name: $name,
            unit: $unit,
            scale: $scale,
            pi_power: $pi,
            value_name: $vname,
            ascii: $ascii,
            symbols: $syms,
            words: $words,
            prefixes: $prefixes,
        }
    };
}

const ANGSTROM_WORDS: &[&str] = &[
    "angstrom",
    "Angstrom",
    "angström",
    "Angström",
    "ångstrom",
    "Ångstrom",
    "ångström",
    "Ångström",
];
const KM_G: &[&str] = &["k", "M", "G"];
const U_M: &[&str] = &["μ", "m"];
const P_TO_K: &[&str] = &["p", "n", "μ", "m", "k"];
const A_TO_M: &[&str] = &["a", "f", "p", "n", "μ", "m"];
const EV_P: &[&str] = &["μ", "m", "k", "M", "G", "T", "P", "E"];
const L_P: &[&str] = &["n", "μ", "m", "c", "d"];

pub(crate) const EXTRA_SCALED_ROWS: &[ScaledRow] = &[
    srow!(
        "g",
        "kg",
        ScaleSpec::Ratio(1, 1_000),
        "gramUnit",
        &["gram"],
        &["p", "n", "μ", "m"],
    ),
    srow!(
        "min",
        "s",
        ScaleSpec::Ratio(60, 1),
        "minuteUnit",
        &["minute"],
        &[],
    ),
    srow!(
        "h",
        "s",
        ScaleSpec::Ratio(3_600, 1),
        "hourUnit",
        &["hour"],
        &[],
    ),
    srow!(
        "d",
        "s",
        ScaleSpec::Ratio(86_400, 1),
        "dayUnit",
        &["day"],
        &[],
    ),
    frow!(
        "a",
        "s",
        ScaleSpec::Ratio(31_557_600, 1),
        0,
        "yearUnit",
        None,
        &["yr"],
        &["annum", "year"],
        KM_G,
    ),
    frow!(
        "°",
        "rad",
        ScaleSpec::Ratio(1, 180),
        1,
        "degreeUnit",
        Some("deg"),
        &[],
        &["degree"],
        &[],
    ),
    frow!(
        "′",
        "°",
        ScaleSpec::Ratio(1, 60),
        0,
        "arcminuteUnit",
        Some("arcmin"),
        &["'"],
        &["arcminute"],
        &[],
    ),
    frow!(
        "″",
        "′",
        ScaleSpec::Ratio(1, 60),
        0,
        "arcsecondUnit",
        Some("arcsec"),
        &["\""],
        &["arcsecond"],
        &[],
    ),
    srow!(
        "mas",
        "″",
        ScaleSpec::Ratio(1, 1_000),
        "milliarcsecondUnit",
        &["milliarcsecond", "milliArcsecond"],
        &[],
    ),
    frow!(
        "μas",
        "″",
        ScaleSpec::Ratio(1, 1_000_000),
        0,
        "microarcsecondUnit",
        Some("uas"),
        &["µas"],
        &["microarcsecond", "microArcsecond"],
        &[],
    ),
    srow!("turn", "°", ScaleSpec::Ratio(360, 1), "turnUnit", &[], &[]),
    srow!(
        "%",
        "#ratio",
        ScaleSpec::Ratio(1, 100),
        "percentUnit",
        &["percent"],
        &[],
    ),
    srow!(
        "ha",
        "m^2",
        ScaleSpec::Pow10(4),
        "hectareUnit",
        &["hectare"],
        &[],
    ),
    frow!(
        "L",
        "m^3",
        ScaleSpec::Ratio(1, 1_000),
        0,
        "literUnit",
        None,
        &["l", "ℓ"],
        &["litre", "liter"],
        L_P,
    ),
    srow!(
        "t",
        "kg",
        ScaleSpec::Ratio(1_000, 1),
        "tonneUnit",
        &["tonne"],
        KM_G,
    ),
    srow!(
        "eV",
        "J",
        ScaleSpec::Sci(1_602_176_634, -28),
        "electronvoltUnit",
        &["electronvolt"],
        EV_P,
    ),
    srow!(
        "au",
        "m",
        ScaleSpec::Ratio(149_597_870_700, 1),
        "astronomicalUnitUnit",
        &["astronomicalUnit"],
        &[],
    ),
    srow!(
        "ly",
        "m",
        ScaleSpec::Ratio(9_460_730_472_580_800, 1),
        "lightyearUnit",
        &["lightyear"],
        KM_G,
    ),
    frow!(
        "pc",
        "au",
        ScaleSpec::Ratio(648_000, 1),
        -1,
        "parsecUnit",
        None,
        &[],
        &["parsec"],
        KM_G,
    ),
    frow!(
        "Å",
        "m",
        ScaleSpec::Pow10(-10),
        0,
        "angstromUnit",
        Some("Ang"),
        &[],
        ANGSTROM_WORDS,
        &[],
    ),
    srow!(
        "b",
        "m^2",
        ScaleSpec::Pow10(-28),
        "barnUnit",
        &["barn"],
        A_TO_M,
    ),
    srow!(
        "Ci",
        "Bq",
        ScaleSpec::Sci(37, 9),
        "curieUnit",
        &["curie", "Curie"],
        P_TO_K,
    ),
    srow!(
        "R",
        "C/kg",
        ScaleSpec::Sci(258, -6),
        "roentgenUnit",
        &["roentgen", "Roentgen", "röntgen", "Röntgen"],
        U_M,
    ),
    srow!(
        "radiationRad",
        "Gy",
        ScaleSpec::Ratio(1, 100),
        "radiationRadUnit",
        &[],
        &[],
    ),
    srow!(
        "rem",
        "Sv",
        ScaleSpec::Ratio(1, 100),
        "remUnit",
        &["rem"],
        &["m"],
    ),
    srow!(
        "D",
        "C m",
        ScaleSpec::Debye,
        "debyeUnit",
        &["debye", "Debye"],
        &[],
    ),
    srow!(
        "Jy",
        "W/(m^2 Hz)",
        ScaleSpec::Pow10(-26),
        "janskyUnit",
        &["jansky", "Jansky"],
        &["n", "μ", "m"],
    ),
    srow!("erg", "J", ScaleSpec::Pow10(-7), "ergUnit", &[], &[]),
    srow!("dyn", "N", ScaleSpec::Pow10(-5), "dyneUnit", &["dyne"], &[]),
    srow!(
        "P",
        "Pa s",
        ScaleSpec::Ratio(1, 10),
        "poiseUnit",
        &["poise", "Poise"],
        &["c"],
    ),
    srow!(
        "St",
        "m^2/s",
        ScaleSpec::Pow10(-4),
        "stokesUnit",
        &["stokes", "Stokes"],
        &["c"],
    ),
    srow!(
        "Gal",
        "m/s^2",
        ScaleSpec::Ratio(1, 100),
        "galileoUnit",
        &["galileo", "Galileo"],
        U_M,
    ),
    srow!(
        "G",
        "T",
        ScaleSpec::Pow10(-4),
        "gaussUnit",
        &["gauss", "Gauss"],
        &["μ", "m", "k"],
    ),
    srow!(
        "Mx",
        "Wb",
        ScaleSpec::Pow10(-8),
        "maxwellUnit",
        &["maxwell", "Maxwell"],
        &[],
    ),
    frow!(
        "Oe",
        "A/m",
        ScaleSpec::Ratio(250, 1),
        -1,
        "oerstedUnit",
        None,
        &[],
        &["oersted", "Oersted", "ørsted", "Ørsted"],
        &["k"],
    ),
    srow!(
        "bar",
        "Pa",
        ScaleSpec::Pow10(5),
        "barUnit",
        &["bar"],
        &["m", "k", "M"],
    ),
    srow!(
        "atm",
        "Pa",
        ScaleSpec::Ratio(101_325, 1),
        "atmosphereUnit",
        &["atmosphere"],
        &[],
    ),
    srow!(
        "Torr",
        "Pa",
        ScaleSpec::Ratio(101_325, 760),
        "torrUnit",
        &["torr"],
        U_M,
    ),
    srow!(
        "mmHg",
        "Pa",
        ScaleSpec::Sci(133_322_387_415, -9),
        "millimeterOfMercuryUnit",
        &[],
        &[],
    ),
    frow!(
        "darcy",
        "m^2",
        ScaleSpec::Sci(9_869_233, -19),
        0,
        "darcyUnit",
        None,
        &["Darcy"],
        &[],
        &[],
    ),
    frow!(
        "svedberg",
        "s",
        ScaleSpec::Pow10(-13),
        0,
        "svedbergUnit",
        None,
        &["Svedberg"],
        &[],
        &[],
    ),
    srow!(
        "bit",
        "B",
        ScaleSpec::Ratio(1, 8),
        "bitUnit",
        &["bit"],
        &["k", "M", "G", "T", "Ki", "Mi", "Gi", "Ti"],
    ),
];

impl ScaledRow {
    pub(crate) fn to_unit_def(&self) -> UnitDef {
        let mut def = UnitDef::derived(self.name, self.unit);
        def.factor = self.scale.to_rat();
        def.pi_power = self.pi_power;
        def.value_name = Some(self.value_name.to_owned());
        def.ascii = self.ascii.map(str::to_owned);
        def.symbols = self.symbols.iter().map(|&s| s.to_owned()).collect();
        def.words = self.words.iter().map(|&w| w.to_owned()).collect();
        def.prefixes = self.prefixes.iter().map(|&p| p.to_owned()).collect();
        def
    }
}

pub(crate) fn rat_i(n: i64, d: i64) -> Rat {
    Rat::new(Int::from(n), Int::from(d)).unwrap_or(Rat::one())
}

fn rat_pow10(exp: i32) -> Rat {
    rat_pow_base(10, exp)
}
