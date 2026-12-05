//! Complete normative prelude units table (`§4.5`–`§4.6`): **948 collision-free
//! entries** (`877` physical + `71` information/text), verified collision-free
//! after Unicode lookalike folding in `O(t log t)`.

use zed_intern::{Interner, SymId};

use crate::units::prelude_ext::{EXTRA_SCALED_ROWS, rat_i};
use crate::units::registry::{UnitDef, UnitRegistry, UnitSpelling, UnitSpellingTarget};
use crate::units::{UnitAxisId, UnitError};

/// Normative count of physical unit spellings in the prelude (`§4.4` rule 3).
pub const PRELUDE_PHYSICAL_SPELLING_COUNT: usize = 877;
/// Normative count of information and text unit spellings in the prelude (`§4.4` rule 3).
pub const PRELUDE_INFO_SPELLING_COUNT: usize = 71;
/// Normative total collision-free spellings in the prelude (`877 + 71 = 948`, `§4.4` rule 3).
pub const PRELUDE_TOTAL_SPELLING_COUNT: usize =
    PRELUDE_PHYSICAL_SPELLING_COUNT + PRELUDE_INFO_SPELLING_COUNT;

/// Key prelude base-axis and kind handles for convenient O(1) checker access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PreludeIds {
    /// `m` (meter) base axis.
    pub meter: UnitAxisId,
    /// `kg` (kilogram) base axis.
    pub kilogram: UnitAxisId,
    /// `s` (second) base axis.
    pub second: UnitAxisId,
    /// `A` (ampere) base axis.
    pub ampere: UnitAxisId,
    /// `K` (kelvin) base axis.
    pub kelvin: UnitAxisId,
    /// `mol` (mole) base axis.
    pub mole: UnitAxisId,
    /// `cd` (candela) base axis.
    pub candela: UnitAxisId,
    /// `rad` (radian) base axis.
    pub radian: UnitAxisId,
    /// `sr` (steradian) base axis.
    pub steradian: UnitAxisId,
    /// `B` (byte) base axis.
    pub byte: UnitAxisId,
    /// `codepoint` (Unicode scalar value) base axis.
    pub codepoint: UnitAxisId,
    /// `char16` (UTF-16 code unit) base axis.
    pub char16: UnitAxisId,
    /// `#activity` kind atom (`Bq`).
    pub kind_activity: SymId,
    /// `#absorbedDose` kind atom (`Gy`).
    pub kind_absorbed_dose: SymId,
    /// `#doseEquivalent` kind atom (`Sv`).
    pub kind_dose_equivalent: SymId,
    /// `#ratio` kind atom (`%`).
    pub kind_ratio: SymId,
}

struct BaseRow {
    name: &'static str,
    value_name: &'static str,
    words: &'static [&'static str],
    prefixes: &'static [&'static str],
}

macro_rules! base_row {
    ($name:expr, $vname:expr, $words:expr, $prefixes:expr $(,)?) => {
        BaseRow {
            name: $name,
            value_name: $vname,
            words: $words,
            prefixes: $prefixes,
        }
    };
}

const PRELUDE_BASE_ROWS: &[BaseRow] = &[
    base_row!(
        "m",
        "meterUnit",
        &["metre", "meter"],
        &["f", "p", "n", "μ", "m", "c", "d", "k"],
    ),
    base_row!("kg", "kilogramUnit", &["kilogram", "kiloGram"], &[]),
    base_row!(
        "s",
        "secondUnit",
        &["second"],
        &["a", "f", "p", "n", "μ", "m"]
    ),
    base_row!(
        "A",
        "ampereUnit",
        &["ampere", "Ampere", "ampère", "Ampère"],
        &["f", "p", "n", "μ", "m", "k", "M"],
    ),
    base_row!("K", "kelvinUnit", &["kelvin", "Kelvin"], &["n", "μ", "m"]),
    base_row!(
        "mol",
        "moleUnit",
        &["mole"],
        &["f", "p", "n", "μ", "m", "k"]
    ),
    base_row!("cd", "candelaUnit", &["candela"], &["m"]),
    base_row!("rad", "radianUnit", &["radian"], &["n", "μ", "m"]),
    base_row!("sr", "steradianUnit", &["steradian"], &["μ", "m"]),
    base_row!(
        "B",
        "byteUnit",
        &["byte"],
        &[
            "k", "M", "G", "T", "P", "E", "Z", "Y", "Ki", "Mi", "Gi", "Ti", "Pi", "Ei",
        ],
    ),
    base_row!("codepoint", "codepointUnit", &[], &[]),
    base_row!("char16", "char16Unit", &[], &[]),
];

struct AliasRow {
    name: &'static str,
    unit: &'static str,
    value_name: &'static str,
    ascii: Option<&'static str>,
    words: &'static [&'static str],
    prefixes: &'static [&'static str],
}

macro_rules! alias {
    ($name:expr, $unit:expr, $vname:expr, $ascii:expr, $words:expr, $prefixes:expr $(,)?) => {
        AliasRow {
            name: $name,
            unit: $unit,
            value_name: $vname,
            ascii: $ascii,
            words: $words,
            prefixes: $prefixes,
        }
    };
}

const SI_DERIVED_ALIASES: &[AliasRow] = &[
    alias!(
        "Hz",
        "1/s",
        "hertzUnit",
        None,
        &["hertz", "Hertz"],
        &["μ", "m", "k", "M", "G", "T"],
    ),
    alias!(
        "N",
        "kg m/s^2",
        "newtonUnit",
        None,
        &["newton", "Newton"],
        &["p", "n", "μ", "m", "k", "M"],
    ),
    alias!(
        "Pa",
        "N/m^2",
        "pascalUnit",
        None,
        &["pascal", "Pascal"],
        &["μ", "m", "k", "M", "G"],
    ),
    alias!(
        "J",
        "N m",
        "jouleUnit",
        None,
        &["joule", "Joule"],
        &["n", "μ", "m", "k", "M", "G", "T", "P", "E"],
    ),
    alias!(
        "W",
        "J/s",
        "wattUnit",
        None,
        &["watt", "Watt"],
        &["p", "n", "μ", "m", "k", "M", "G", "T"],
    ),
    alias!(
        "C",
        "A s",
        "coulombUnit",
        None,
        &["coulomb", "Coulomb"],
        &["p", "n", "μ", "m"],
    ),
    alias!(
        "V",
        "W/A",
        "voltUnit",
        None,
        &["volt", "Volt"],
        &["n", "μ", "m", "k", "M"],
    ),
    alias!(
        "F",
        "C/V",
        "faradUnit",
        None,
        &["farad", "Farad"],
        &["f", "p", "n", "μ", "m"],
    ),
    alias!(
        "Ω",
        "V/A",
        "ohmUnit",
        Some("Ohm"),
        &["ohm"],
        &["μ", "m", "k", "M", "G"],
    ),
    alias!(
        "S",
        "A/V",
        "siemensUnit",
        None,
        &["siemens", "Siemens"],
        &["p", "n", "μ", "m"],
    ),
    alias!(
        "Wb",
        "V s",
        "weberUnit",
        None,
        &["weber", "Weber"],
        &["n", "μ", "m"],
    ),
    alias!(
        "T",
        "Wb/m^2",
        "teslaUnit",
        None,
        &["tesla", "Tesla"],
        &["f", "p", "n", "μ", "m"],
    ),
    alias!(
        "H",
        "Wb/A",
        "henryUnit",
        None,
        &["henry", "Henry"],
        &["p", "n", "μ", "m"],
    ),
    alias!(
        "Bq",
        "1/s #activity",
        "becquerelUnit",
        None,
        &["becquerel", "Becquerel"],
        &["m", "k", "M", "G", "T", "P"],
    ),
    alias!(
        "Gy",
        "J/kg #absorbedDose",
        "grayUnit",
        None,
        &["gray", "Gray"],
        &["μ", "m"],
    ),
    alias!(
        "Sv",
        "J/kg #doseEquivalent",
        "sievertUnit",
        None,
        &["sievert", "Sievert"],
        &["n", "μ", "m"],
    ),
    alias!(
        "kat",
        "mol/s",
        "katalUnit",
        None,
        &["katal"],
        &["p", "n", "μ", "m"],
    ),
];

const PRELUDE_SPELLINGS: &[(&str, &str)] = &[
    ("°K", "K"),
    ("degK", "K"),
    ("micron", "μm"),
    ("fermi", "fm"),
    ("Fermi", "fm"),
    ("kilohm", "kΩ"),
    ("megohm", "MΩ"),
];

/// Builds the complete normative `§4.5`–`§4.6` prelude [`UnitRegistry`] (`948`
/// collision-free spellings = `877` physical + `71` information/text), runs full
/// memoized expansion, and verifies `O(t log t)` lookalike collision-freedom.
pub fn build_prelude_registry(
    interner: &mut Interner,
) -> Result<(UnitRegistry, PreludeIds), UnitError> {
    let mut reg = UnitRegistry::new();
    let ids = register_prelude_into(&mut reg, interner)?;
    Ok((reg, ids))
}

/// Registers the complete normative `§4.5`–`§4.6` prelude declarations and
/// spellings into an existing [`UnitRegistry`], expands all aliases, and
/// verifies lookalike collision-freedom.
pub fn register_prelude_into(
    reg: &mut UnitRegistry,
    interner: &mut Interner,
) -> Result<PreludeIds, UnitError> {
    for def in build_prelude_defs() {
        let _ = reg.register_def(def)?;
    }
    for &(spelling, means) in PRELUDE_SPELLINGS {
        let _ = reg.register_spelling(UnitSpelling {
            spelling: spelling.to_owned(),
            means: means.to_owned(),
        })?;
    }
    reg.ensure_expanded(interner)?;
    reg.verify_lookalike_collision_free(interner)?;
    Ok(collect_prelude_ids(reg, interner))
}

fn build_prelude_defs() -> Vec<UnitDef> {
    let mut defs = Vec::with_capacity(
        PRELUDE_BASE_ROWS.len() + SI_DERIVED_ALIASES.len() + EXTRA_SCALED_ROWS.len() + 1,
    );
    for r in PRELUDE_BASE_ROWS {
        let mut def = UnitDef::base(r.name);
        def.value_name = Some(r.value_name.to_owned());
        def.words = r.words.iter().map(|&w| w.to_owned()).collect();
        def.prefixes = r.prefixes.iter().map(|&p| p.to_owned()).collect();
        defs.push(def);
    }
    for r in SI_DERIVED_ALIASES {
        let mut def = UnitDef::derived(r.name, r.unit);
        def.value_name = Some(r.value_name.to_owned());
        def.ascii = r.ascii.map(str::to_owned);
        def.words = r.words.iter().map(|&w| w.to_owned()).collect();
        def.prefixes = r.prefixes.iter().map(|&p| p.to_owned()).collect();
        defs.push(def);
    }
    let mut celsius = UnitDef::derived("°C", "K");
    celsius.offset = rat_i(27_315, 100);
    celsius.ascii = Some("degC".to_owned());
    celsius.symbols = vec!["℃".to_owned()];
    celsius.words = vec!["celsius".to_owned(), "Celsius".to_owned()];
    celsius.value_name = Some("celsiusUnit".to_owned());
    defs.push(celsius);
    for r in EXTRA_SCALED_ROWS {
        defs.push(r.to_unit_def());
    }
    defs
}

fn collect_prelude_ids(reg: &UnitRegistry, interner: &mut Interner) -> PreludeIds {
    let ax = |name: &str| -> UnitAxisId {
        match reg.lookup_name(name) {
            Some(UnitSpellingTarget::Decl(id)) => reg.axis_of(id).unwrap_or(UnitAxisId(0)),
            _ => UnitAxisId(0),
        }
    };
    PreludeIds {
        meter: ax("m"),
        kilogram: ax("kg"),
        second: ax("s"),
        ampere: ax("A"),
        kelvin: ax("K"),
        mole: ax("mol"),
        candela: ax("cd"),
        radian: ax("rad"),
        steradian: ax("sr"),
        byte: ax("B"),
        codepoint: ax("codepoint"),
        char16: ax("char16"),
        kind_activity: interner.intern("activity"),
        kind_absorbed_dose: interner.intern("absorbedDose"),
        kind_dose_equivalent: interner.intern("doseEquivalent"),
        kind_ratio: interner.intern("ratio"),
    }
}
