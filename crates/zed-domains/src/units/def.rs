//! `UnitDef`, `UnitSpelling`, and resolved unit declaration records (`§4.3`).

use zed_num::Rat;

use crate::units::expand::BaseExpansion;
use crate::units::parse::is_valid_unit_name;
use crate::units::prefix::lookup_prefix;
use crate::units::{Unit, UnitAxisId, UnitDeclId, UnitError};

/// Target of a `UnitDef` declaration (`#base` or a defining `UnitText`, `§4.3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitDefTarget {
    /// Declares a new `#base` coordinate axis in `Q^n`.
    Base,
    /// Declares an alias, scaled unit, or point unit in terms of another `UnitText`.
    Expr(String),
}

/// Normative 4-way classification of a `UnitDef` (`§4.3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnitDeclKind {
    /// `unit == #base`: independent coordinate axis.
    Base,
    /// `factor == 1 && pi_power == 0 && offset == 0` with `UnitText`: expanded away.
    Alias,
    /// `offset != 0`: affine point unit (`§4.10`).
    Point,
    /// Non-unit scale or `pi_power != 0` with `offset == 0`: own scaled coordinate.
    Scaled,
}

/// Compile-time unit declaration matching `struct UnitDef` (`§4.3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitDef {
    /// Primary canonical symbol (`UnitName`).
    pub name: String,
    /// `#base` or defining `UnitText`.
    pub unit: UnitDefTarget,
    /// Exact rational scale factor (`law positive: factor > 0r`).
    pub factor: Rat,
    /// Integer power of `pi` (`piPower: int = 0`).
    pub pi_power: i32,
    /// Exact additive offset (`offset: rat = 0r`; non-zero => point unit).
    pub offset: Rat,
    /// Optional ASCII spelling (`ascii: UnitName | #none`).
    pub ascii: Option<String>,
    /// Additional symbol spellings (`symbols: [UnitName]`).
    pub symbols: Vec<String>,
    /// English/eponymous word spellings (`words: [UnitName]`).
    pub words: Vec<String>,
    /// Explicitly permitted SI/IEC prefix symbols (`prefixes: [UnitName]`).
    pub prefixes: Vec<String>,
    /// Optional prelude/program binding name (`meterUnit`, `char16Unit`, ...).
    pub value_name: Option<String>,
}

impl UnitDef {
    /// Constructs a `#base` `UnitDef` with unit scale (`factor = 1, pi_power = 0, offset = 0`).
    #[must_use]
    pub fn base(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            unit: UnitDefTarget::Base,
            factor: Rat::one(),
            pi_power: 0,
            offset: Rat::zero(),
            ascii: None,
            symbols: Vec::new(),
            words: Vec::new(),
            prefixes: Vec::new(),
            value_name: None,
        }
    }

    /// Constructs a derived `UnitDef` referencing `unit_text` with default unit scale.
    #[must_use]
    pub fn derived(name: impl Into<String>, unit_text: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            unit: UnitDefTarget::Expr(unit_text.into()),
            factor: Rat::one(),
            pi_power: 0,
            offset: Rat::zero(),
            ascii: None,
            symbols: Vec::new(),
            words: Vec::new(),
            prefixes: Vec::new(),
            value_name: None,
        }
    }

    /// Classifies this declaration into `Base`, `Alias`, `Point`, or `Scaled` (`§4.3`).
    #[must_use]
    pub fn classify(&self) -> UnitDeclKind {
        match self.unit {
            UnitDefTarget::Base => UnitDeclKind::Base,
            UnitDefTarget::Expr(_) => {
                if !self.offset.is_zero() {
                    UnitDeclKind::Point
                } else if self.factor == Rat::one() && self.pi_power == 0 {
                    UnitDeclKind::Alias
                } else {
                    UnitDeclKind::Scaled
                }
            }
        }
    }

    /// Validates all three normative `UnitDef` laws plus `UnitName` & prefix validity (`§4.3`–`§4.4`).
    pub fn validate_laws(&self) -> Result<(), UnitError> {
        if !self.factor.is_positive() {
            return Err(UnitError::NonPositiveFactor {
                name: self.name.clone(),
                factor: self.factor.clone(),
            });
        }
        if self.unit == UnitDefTarget::Base
            && (self.factor != Rat::one() || self.pi_power != 0 || !self.offset.is_zero())
        {
            return Err(UnitError::BaseNotUnitScale {
                name: self.name.clone(),
            });
        }
        if !self.offset.is_zero() && !self.prefixes.is_empty() {
            return Err(UnitError::PointUnitHasPrefixes {
                name: self.name.clone(),
            });
        }
        if !is_valid_unit_name(&self.name) {
            return Err(UnitError::InvalidUnitName {
                decl: self.name.clone(),
                name: self.name.clone(),
            });
        }
        if let Some(ref asc) = self.ascii
            && !is_valid_unit_name(asc)
        {
            return Err(UnitError::InvalidUnitName {
                decl: self.name.clone(),
                name: asc.clone(),
            });
        }
        for s in self.symbols.iter().chain(self.words.iter()) {
            if !is_valid_unit_name(s) {
                return Err(UnitError::InvalidUnitName {
                    decl: self.name.clone(),
                    name: s.clone(),
                });
            }
        }
        for p in &self.prefixes {
            if lookup_prefix(p).is_none() {
                return Err(UnitError::UnknownPrefix {
                    name: self.name.clone(),
                    prefix: p.clone(),
                });
            }
        }
        Ok(())
    }

    pub(crate) fn base_symbols(&self) -> Vec<String> {
        let mut out = vec![self.name.clone()];
        for s in &self.symbols {
            if !out.iter().any(|x| x == s) {
                out.push(s.clone());
            }
        }
        if let Some(ref asc) = self.ascii
            && !out.iter().any(|x| x == asc)
        {
            out.push(asc.clone());
        }
        out
    }
}

/// Alternative spelling declaration matching `struct UnitSpelling` (`§4.3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitSpelling {
    /// Whole spelling key (`UnitName`).
    pub spelling: String,
    /// Defining `UnitText` (e.g. `"μm"`, `"kΩ"`, `"K"`).
    pub means: String,
}

/// Target stored in the prebuilt whole-name spelling lookup table (`§4.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnitSpellingTarget {
    /// Resolves to a registered `UnitDef` (base, alias, point, or scaled/prefixed).
    Decl(UnitDeclId),
    /// Resolves to a registered `UnitSpelling` expression (`spelling_exprs[idx]`).
    SpellingExpr(usize),
}

/// Memoized expansion result for one [`UnitDeclId`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedUnitDef {
    /// Originating declaration identifier.
    pub decl_id: UnitDeclId,
    /// Declaration classification (`Base`, `Alias`, `Point`, `Scaled`).
    pub kind: UnitDeclKind,
    /// Coordinate axis assigned to `Base`/`Scaled`/`Point`, or `None` for `Alias`.
    pub axis: Option<UnitAxisId>,
    /// Canonical [`Unit`] value when referencing this declaration directly.
    pub unit: Unit,
    /// Underlying linear [`Unit`] (for `Point` units, e.g. `K`; for `Scaled`, its defining target).
    pub underlying_linear: Unit,
    /// Full base-expanded dimension and exact symbolic scale factor.
    pub base_expansion: BaseExpansion,
}
