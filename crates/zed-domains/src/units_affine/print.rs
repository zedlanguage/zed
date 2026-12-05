//! Canonical base-form printing, diagnostic byte printing, and SI Brochure
//! §5.4.3 string interpolation formatting (`§4.13`).

use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};

use crate::units::{LogBase, Unit, UnitAxisId, UnitForm, UnitRegistry, UnitVec};
use crate::units_affine::shortest::ShortestUnitIndex;

/// Formats `unit` in its canonical base form (`§4.13`):
/// - Aliases expanded, scaled names and kind preserved.
/// - Positive-exponent names in Unicode code-point order (or `1`), then `/` and
///   negative-exponent names (parenthesized if `> 1`).
/// - Bare integer powers, parenthesized rational powers, trailing `#kind`.
/// - Single scaled names carrying their own declaration's kind print bare (`%`, `kBq`).
#[must_use]
pub fn print_canonical_base_form(
    unit: &Unit,
    registry: &UnitRegistry,
    interner: &Interner,
) -> String {
    match unit.form {
        UnitForm::Point { axis, .. } => {
            let name = axis_display_name(registry, axis);
            let own_kind = registry.resolved_by_axis(axis).and_then(|r| r.unit.kind);
            if unit.kind != own_kind {
                append_kind(name, unit.kind, interner)
            } else {
                name
            }
        }
        UnitForm::Log { base } => {
            let fn_name = match base {
                LogBase::Natural => "log",
                LogBase::Base2 => "log2",
                LogBase::Base10 => "log10",
            };
            let inner = format_linear_vec(&unit.vec, registry);
            format!("{fn_name}({inner})")
        }
        UnitForm::Linear => {
            if let Some((axis, exp)) = unit.vec.as_single_axis()
                && *exp == Rat::one()
                && unit.kind.is_some()
                && registry.resolved_by_axis(axis).and_then(|r| r.unit.kind) == unit.kind
            {
                return axis_display_name(registry, axis);
            }
            let body = format_linear_vec(&unit.vec, registry);
            append_kind(body, unit.kind, interner)
        }
    }
}

/// Formats `unit` for diagnostics: canonical base form followed in parentheses
/// by its `$O(d \log d)$` single-alias shortest form when distinct (`kg m^2/s^2 (J)`, `§4.13`).
#[must_use]
pub fn format_diagnostic_unit(
    unit: &Unit,
    index: &ShortestUnitIndex,
    registry: &UnitRegistry,
    interner: &Interner,
) -> String {
    let base = print_canonical_base_form(unit, registry, interner);
    if let Some(short) = index.query_shortest(unit, registry, interner)
        && short.rendered != base
    {
        return format!("{base} ({})", short.rendered);
    }
    base
}

/// Diagnostic byte printing (`§4.13`): prints `{bytes} B`, followed in
/// parentheses by the unique decimal (`kB`..`YB`) or binary (`KiB`..`EiB`)
/// prefixed byte unit yielding the smallest exact integer `>= 1` when exact:
/// `8388608 B (8 MiB)`, `125000000 B (125 MB)`, `1536 B`.
///
/// No tie is possible because `1000^a != 1024^b` for all `a, b >= 1`.
#[must_use]
pub fn format_diagnostic_bytes(bytes: &Int) -> String {
    if bytes.is_zero() {
        return "0 B".to_owned();
    }
    let abs_b = bytes.abs();
    let mut best: Option<(Int, &'static str)> = None;

    const DEC_UNITS: &[(&str, u32)] = &[
        ("kB", 1),
        ("MB", 2),
        ("GB", 3),
        ("TB", 4),
        ("PB", 5),
        ("EB", 6),
        ("ZB", 7),
        ("YB", 8),
    ];
    const BIN_UNITS: &[(&str, u32)] = &[
        ("KiB", 1),
        ("MiB", 2),
        ("GiB", 3),
        ("TiB", 4),
        ("PiB", 5),
        ("EiB", 6),
    ];

    let thousand = Int::from(1_000);
    let mut div = Int::one();
    for &(label, _) in DEC_UNITS {
        div = div.mul(&thousand);
        try_byte_divisor(&abs_b, &div, label, &mut best);
    }
    let kibi = Int::from(1_024);
    let mut bdiv = Int::one();
    for &(label, _) in BIN_UNITS {
        bdiv = bdiv.mul(&kibi);
        try_byte_divisor(&abs_b, &bdiv, label, &mut best);
    }

    if let Some((q_abs, label)) = best {
        let q = if bytes.is_negative() {
            q_abs.neg()
        } else {
            q_abs
        };
        format!("{bytes} B ({q} {label})")
    } else {
        format!("{bytes} B")
    }
}

fn try_byte_divisor(
    abs_b: &Int,
    div: &Int,
    label: &'static str,
    best: &mut Option<(Int, &'static str)>,
) {
    if abs_b < div {
        return;
    }
    let Ok(rem) = abs_b.rem_euclid(div) else {
        return;
    };
    if !rem.is_zero() {
        return;
    }
    let Ok(q) = abs_b.div_euclid(div) else {
        return;
    };
    let better = match best {
        None => true,
        Some((prev_q, _)) => q < *prev_q,
    };
    if better {
        *best = Some((q, label));
    }
}

/// String interpolation formatting (`"${x}"`, `§4.13`):
/// formats `num_text`, one space, and its canonical unit (`"3 m"`, `"25 %"`,
/// `"23 B"`), omitting the space before angular `°`, `′`, and `″` per SI
/// Brochure §5.4.3 (`"90°"`, `"30′"`, `"15″"`), and printing unitless `1`
/// (with no kind) bare.
#[must_use]
pub fn format_interpolated_unit(
    num_text: &str,
    unit: &Unit,
    registry: &UnitRegistry,
    interner: &Interner,
) -> String {
    if unit.is_dimensionless_unkinded() {
        return num_text.to_owned();
    }
    let unit_str = print_canonical_base_form(unit, registry, interner);
    if matches!(unit_str.as_str(), "°" | "′" | "″") {
        format!("{num_text}{unit_str}")
    } else {
        format!("{num_text} {unit_str}")
    }
}

pub(crate) fn format_linear_vec(vec: &UnitVec, registry: &UnitRegistry) -> String {
    if vec.is_one() {
        return "1".to_owned();
    }
    let mut pos: Vec<(String, Rat)> = Vec::new();
    let mut neg: Vec<(String, Rat)> = Vec::new();
    for (axis, exp) in vec.entries() {
        let name = axis_display_name(registry, *axis);
        if exp.is_positive() {
            pos.push((name, exp.clone()));
        } else {
            neg.push((name, exp.abs()));
        }
    }
    format_pos_neg_terms(&mut pos, &mut neg)
}

pub(crate) fn format_pos_neg_terms(pos: &mut [(String, Rat)], neg: &mut [(String, Rat)]) -> String {
    pos.sort_by(|a, b| a.0.cmp(&b.0));
    neg.sort_by(|a, b| a.0.cmp(&b.0));
    let num_str = if pos.is_empty() {
        "1".to_owned()
    } else {
        pos.iter()
            .map(|(n, e)| format_factor(n, e))
            .collect::<Vec<_>>()
            .join(" ")
    };
    if neg.is_empty() {
        return num_str;
    }
    let den_parts: Vec<String> = neg.iter().map(|(n, e)| format_factor(n, e)).collect();
    if den_parts.len() == 1 {
        format!("{num_str}/{}", den_parts[0])
    } else {
        format!("{num_str}/({})", den_parts.join(" "))
    }
}

pub(crate) fn format_factor(name: &str, exp: &Rat) -> String {
    if *exp == Rat::one() {
        name.to_owned()
    } else if exp.is_integer() {
        format!("{name}^{}", exp.num_ref())
    } else {
        format!("{name}^({}/{})", exp.num_ref(), exp.den_ref())
    }
}

pub(crate) fn append_kind(body: String, kind: Option<SymId>, interner: &Interner) -> String {
    match kind {
        Some(k) => format!("{body} #{}", interner.resolve(k).unwrap_or("kind")),
        None => body,
    }
}

pub(crate) fn axis_display_name(registry: &UnitRegistry, axis: UnitAxisId) -> String {
    registry
        .axis_name(axis)
        .map_or_else(|| format!("u{}", axis.0), str::to_owned)
}
