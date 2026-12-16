//! Explicit binary wire-layout verification (`endian`, `bitorder`,
//! `length(f)`, `tagged(f, ...)`, byte-alignment) (`design/06-01 §1.7.2–§1.7.3`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;

use super::error::GrammarVerifyError;
use super::ir::{
    GExpr, GExprId, GrammarFacet, GrammarMode, RelationalConstraint, RepeatKind, RuleKind,
    ScalarType, UserGrammarSpec,
};
use super::verify::RuleIndex;
pub(super) use super::verify_binary_width::check_invertibility;
use super::verify_binary_width::{compute_fixed_bit_widths, fixed_expr_bit_width};

/// Validates explicit binary wire layout (`endian`, `bitorder`, `length(f)`,
/// `tagged(f, ...)`, byte-alignment) and derives per-rule fixed bit widths & constraints.
pub(super) fn analyze_binary_layouts(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    mode: GrammarMode,
) -> Result<(Vec<Option<u64>>, Vec<RelationalConstraint>), GrammarVerifyError> {
    if mode == GrammarMode::Text {
        return Ok((vec![None; spec.rules.len()], Vec::new()));
    }
    let fixed_widths = compute_fixed_bit_widths(spec, index);
    let mut constraints = Vec::new();
    for rule in &spec.rules {
        if rule.kind == RuleKind::Union {
            continue;
        }
        let rname = spec.sym_str(rule.name);
        validate_binary_seq(
            spec,
            index,
            rname,
            rule.body,
            &fixed_widths,
            &mut constraints,
        )?;
    }
    Ok((fixed_widths, constraints))
}

#[derive(Clone, Copy, Default)]
struct ItemFacetFlags<'a> {
    bits_opt: Option<u16>,
    has_endian: bool,
    has_bitorder: bool,
    length_field: Option<SymId>,
    tagged_spec: Option<(SymId, &'a [i64])>,
    has_at: bool,
    has_terminated: bool,
}

fn collect_facet_flags(facets: &[GrammarFacet]) -> ItemFacetFlags<'_> {
    let mut flags = ItemFacetFlags::default();
    for facet in facets {
        match facet {
            GrammarFacet::Bits(b) => flags.bits_opt = Some(*b),
            GrammarFacet::Endian(_) => flags.has_endian = true,
            GrammarFacet::BitOrder(_) => flags.has_bitorder = true,
            GrammarFacet::Length(f) => flags.length_field = Some(*f),
            GrammarFacet::Tagged { tag_field, tags } => {
                flags.tagged_spec = Some((*tag_field, tags));
            }
            GrammarFacet::At(_) => flags.has_at = true,
            GrammarFacet::Terminated(_) => flags.has_terminated = true,
            GrammarFacet::HintAlt(_) => {}
        }
    }
    flags
}

fn validate_binary_seq(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    rname: &str,
    seq_id: GExprId,
    fixed_widths: &[Option<u64>],
    constraints: &mut Vec<RelationalConstraint>,
) -> Result<(), GrammarVerifyError> {
    let items: &[GExprId] = match &spec.exprs[seq_id.0 as usize] {
        GExpr::Seq { start, len } => spec.child_slice(*start, *len),
        _ => std::slice::from_ref(&seq_id),
    };
    let mut prior_fields: BTreeMap<SymId, bool> = BTreeMap::new();
    let mut bit_mod8: Option<u8> = Some(0);
    let mut static_bits: u64 = 0;

    for &item_id in items {
        let GExpr::Item {
            capture,
            primary,
            repeat,
            facets_start,
            facets_len,
            ..
        } = &spec.exprs[item_id.0 as usize]
        else {
            return Err(GrammarVerifyError::InvalidFacet {
                rule: rname.to_owned(),
                reason: "binary struct choice or bare expression must use `with tagged(field, ...)`",
            });
        };
        let facets = spec.item_facets(*facets_start, *facets_len);
        validate_binary_item(
            spec,
            index,
            rname,
            *capture,
            *primary,
            *repeat,
            facets,
            &prior_fields,
            fixed_widths,
            &mut bit_mod8,
            &mut static_bits,
            constraints,
        )?;
        if let Some(fname) = capture {
            let is_int = matches!(
                spec.exprs[primary.0 as usize],
                GExpr::Scalar(sc) if sc.is_integer()
            ) && *repeat == RepeatKind::One;
            prior_fields.insert(*fname, is_int);
        }
    }
    require_byte_aligned(rname, bit_mod8, static_bits)
}

#[expect(
    clippy::too_many_arguments,
    reason = "binary item validator enforces facets, relational constraints, and running bit alignment"
)]
fn validate_binary_item(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    rname: &str,
    capture: Option<SymId>,
    primary: GExprId,
    repeat: RepeatKind,
    facets: &[GrammarFacet],
    prior_fields: &BTreeMap<SymId, bool>,
    fixed_widths: &[Option<u64>],
    bit_mod8: &mut Option<u8>,
    static_bits: &mut u64,
    constraints: &mut Vec<RelationalConstraint>,
) -> Result<(), GrammarVerifyError> {
    let flags = collect_facet_flags(facets);
    if flags.has_at {
        require_byte_aligned(rname, *bit_mod8, *static_bits)?;
    }
    if flags.has_terminated {
        return require_byte_aligned(rname, *bit_mod8, *static_bits);
    }
    if let Some(count_sym) = flags.length_field {
        let elem_bits = validate_length_facet(
            spec,
            index,
            rname,
            capture,
            primary,
            repeat,
            count_sym,
            prior_fields,
            fixed_widths,
            facets,
            constraints,
        )?;
        let (needs_align, _) = validate_binary_leaf(spec, rname, primary, flags)?;
        if needs_align {
            require_byte_aligned(rname, *bit_mod8, *static_bits)?;
        }
        if !elem_bits.is_multiple_of(8) {
            *bit_mod8 = None;
        }
        return Ok(());
    }
    if let Some((tag_sym, tags)) = flags.tagged_spec {
        let delta = validate_tagged_facet(
            spec,
            rname,
            capture,
            primary,
            tag_sym,
            tags,
            flags,
            prior_fields,
            *bit_mod8,
            *static_bits,
            constraints,
        )?;
        advance_alignment(bit_mod8, static_bits, delta.map(u64::from));
        return Ok(());
    }
    if repeat != RepeatKind::One {
        return Err(GrammarVerifyError::InvalidFacet {
            rule: rname.to_owned(),
            reason: "binary repetition requires `with length(f)` or `with terminated(byte)`",
        });
    }
    let (needs_align, leaf_bits) = validate_binary_leaf(spec, rname, primary, flags)?;
    if needs_align {
        require_byte_aligned(rname, *bit_mod8, *static_bits)?;
    }
    advance_alignment(bit_mod8, static_bits, leaf_bits);
    Ok(())
}

fn require_byte_aligned(
    rname: &str,
    bit_mod8: Option<u8>,
    static_bits: u64,
) -> Result<(), GrammarVerifyError> {
    if bit_mod8 != Some(0) {
        return Err(GrammarVerifyError::UnalignedBitWidth {
            rule: rname.to_owned(),
            total_bits: static_bits.max(1),
        });
    }
    Ok(())
}

fn advance_alignment(bit_mod8: &mut Option<u8>, static_bits: &mut u64, delta_bits: Option<u64>) {
    match (*bit_mod8, delta_bits) {
        (Some(cur), Some(bits)) => {
            *bit_mod8 = Some(((u64::from(cur) + bits) % 8) as u8);
            *static_bits = static_bits.saturating_add(bits);
        }
        _ => *bit_mod8 = None,
    }
}

fn unwrap_leaf_facets<'a>(
    spec: &UserGrammarSpec,
    rname: &str,
    mut id: GExprId,
    mut flags: ItemFacetFlags<'a>,
) -> Result<(GExprId, ItemFacetFlags<'a>), GrammarVerifyError> {
    while let GExpr::Item {
        primary,
        repeat,
        facets_start,
        facets_len,
        ..
    } = spec.exprs[id.0 as usize]
    {
        if repeat != RepeatKind::One {
            return Err(GrammarVerifyError::InvalidFacet {
                rule: rname.to_owned(),
                reason: "nested repetition is not permitted inside a binary leaf",
            });
        }
        for f in spec.item_facets(facets_start, facets_len) {
            match f {
                GrammarFacet::Bits(b) => flags.bits_opt = Some(*b),
                GrammarFacet::Endian(_) => flags.has_endian = true,
                GrammarFacet::BitOrder(_) => flags.has_bitorder = true,
                GrammarFacet::Length(_)
                | GrammarFacet::Tagged { .. }
                | GrammarFacet::Terminated(_) => {
                    return Err(GrammarVerifyError::InvalidFacet {
                        rule: rname.to_owned(),
                        reason: "nested relational facet is not permitted inside a binary leaf",
                    });
                }
                GrammarFacet::At(_) | GrammarFacet::HintAlt(_) => {}
            }
        }
        id = primary;
    }
    Ok((id, flags))
}

/// Validates a single binary leaf (`Scalar`, `RuleRef`, `BytesLit`) after unwrapping
/// any inner `GExpr::Item` facet wrappers. Returns `(requires_byte_alignment, bit_width_opt)`.
fn validate_binary_leaf(
    spec: &UserGrammarSpec,
    rname: &str,
    id: GExprId,
    flags: ItemFacetFlags<'_>,
) -> Result<(bool, Option<u64>), GrammarVerifyError> {
    let (leaf_id, flags) = unwrap_leaf_facets(spec, rname, id, flags)?;
    match &spec.exprs[leaf_id.0 as usize] {
        GExpr::Scalar(sc) => {
            let Some(bits) = flags.bits_opt.or_else(|| sc.binary_bit_width()) else {
                return Err(GrammarVerifyError::InvalidFacet {
                    rule: rname.to_owned(),
                    reason: "binary `int` scalar requires explicit `with bits(n)`",
                });
            };
            if let Some(native_bits) = sc.binary_bit_width() {
                if matches!(sc, ScalarType::F32 | ScalarType::F64) && bits != native_bits {
                    return Err(GrammarVerifyError::InvalidFacet {
                        rule: rname.to_owned(),
                        reason: "floating-point binary scalar `with bits(n)` must match its native bit width",
                    });
                }
                if bits > native_bits {
                    return Err(GrammarVerifyError::InvalidFacet {
                        rule: rname.to_owned(),
                        reason: "`with bits(n)` exceeds the scalar type's native bit width",
                    });
                }
            }
            if bits > 8 && !flags.has_endian {
                return Err(GrammarVerifyError::MissingEndianness {
                    rule: rname.to_owned(),
                    scalar: sc.as_str().to_owned(),
                });
            }
            if !bits.is_multiple_of(8) && !flags.has_bitorder {
                return Err(GrammarVerifyError::MissingBitOrder {
                    rule: rname.to_owned(),
                    bits,
                });
            }
            let needs_align = bits >= 8 && !flags.has_bitorder;
            Ok((needs_align, Some(u64::from(bits))))
        }
        GExpr::BytesLit(b) => Ok((true, Some((b.len() as u64).saturating_mul(8)))),
        GExpr::RuleRef(_) => {
            if let Some(bits) = flags.bits_opt
                && bits < 8
                && !flags.has_bitorder
            {
                return Err(GrammarVerifyError::MissingBitOrder {
                    rule: rname.to_owned(),
                    bits,
                });
            }
            Ok((true, Some(0)))
        }
        _ => Err(GrammarVerifyError::InvalidFacet {
            rule: rname.to_owned(),
            reason: "binary item must be a scalar, bytes literal, or rule reference",
        }),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "length facet check needs item context, prior field map, fixed widths, and constraint sink"
)]
fn validate_length_facet(
    spec: &UserGrammarSpec,
    index: &RuleIndex,
    rname: &str,
    capture: Option<SymId>,
    primary: GExprId,
    repeat: RepeatKind,
    count_sym: SymId,
    prior_fields: &BTreeMap<SymId, bool>,
    fixed_widths: &[Option<u64>],
    facets: &[GrammarFacet],
    constraints: &mut Vec<RelationalConstraint>,
) -> Result<u64, GrammarVerifyError> {
    if !matches!(repeat, RepeatKind::ZeroOrMore | RepeatKind::OneOrMore) {
        return Err(GrammarVerifyError::InvalidFacet {
            rule: rname.to_owned(),
            reason: "`length(f)` requires a repeated `*` or `+` item",
        });
    }
    let Some(&is_int) = prior_fields.get(&count_sym) else {
        return Err(GrammarVerifyError::UnknownLengthField {
            rule: rname.to_owned(),
            field: spec.sym_str(count_sym).to_owned(),
        });
    };
    if !is_int {
        return Err(GrammarVerifyError::NonIntegerLengthField {
            rule: rname.to_owned(),
            field: spec.sym_str(count_sym).to_owned(),
        });
    }
    let elem_bits =
        fixed_expr_bit_width(spec, index, primary, facets, fixed_widths).filter(|&b| b > 0);
    let Some(elem_bit_width) = elem_bits else {
        return Err(GrammarVerifyError::VariableWidthLengthElement {
            rule: rname.to_owned(),
            field: spec.sym_str(count_sym).to_owned(),
        });
    };
    let list_field = capture
        .map(|s| spec.sym_str(s).to_owned())
        .unwrap_or_default();
    constraints.push(RelationalConstraint::FieldCount {
        rule: rname.to_owned(),
        list_field,
        count_field: spec.sym_str(count_sym).to_owned(),
        elem_bit_width,
    });
    Ok(elem_bit_width)
}

#[expect(
    clippy::too_many_arguments,
    reason = "tagged union validation checks tag field, every arm leaf layout, alignment, and uniqueness"
)]
fn validate_tagged_facet(
    spec: &UserGrammarSpec,
    rname: &str,
    capture: Option<SymId>,
    primary: GExprId,
    tag_sym: SymId,
    tags: &[i64],
    outer_flags: ItemFacetFlags<'_>,
    prior_fields: &BTreeMap<SymId, bool>,
    bit_mod8: Option<u8>,
    static_bits: u64,
    constraints: &mut Vec<RelationalConstraint>,
) -> Result<Option<u8>, GrammarVerifyError> {
    if !prior_fields.get(&tag_sym).copied().unwrap_or(false) {
        return Err(GrammarVerifyError::UnknownTagField {
            rule: rname.to_owned(),
            field: spec.sym_str(tag_sym).to_owned(),
        });
    }
    let alts: &[GExprId] = match &spec.exprs[primary.0 as usize] {
        GExpr::Choice { start, len } => spec.child_slice(*start, *len),
        _ => std::slice::from_ref(&primary),
    };
    if tags.len() != alts.len() {
        return Err(GrammarVerifyError::TagCountMismatch {
            rule: rname.to_owned(),
            tags: tags.len(),
            alts: alts.len(),
        });
    }
    let mut common_delta: Option<Option<u8>> = None;
    for &arm in alts {
        let (needs_align, arm_bits) = validate_binary_leaf(spec, rname, arm, outer_flags)?;
        if needs_align {
            require_byte_aligned(rname, bit_mod8, static_bits)?;
        }
        let d = arm_bits.map(|b| (b % 8) as u8);
        common_delta = match common_delta {
            None => Some(d),
            Some(prev) if prev == d => Some(prev),
            Some(_) => Some(None),
        };
    }
    let sorted_tags = sort_unique_tags(rname, tags)?;
    constraints.push(RelationalConstraint::TaggedUnion {
        rule: rname.to_owned(),
        branch_field: capture
            .map(|s| spec.sym_str(s).to_owned())
            .unwrap_or_default(),
        tag_field: spec.sym_str(tag_sym).to_owned(),
        sorted_tags,
    });
    Ok(common_delta.flatten())
}

fn sort_unique_tags(rname: &str, tags: &[i64]) -> Result<Vec<(i64, u32)>, GrammarVerifyError> {
    let mut pairs: Vec<(i64, u32)> = tags
        .iter()
        .enumerate()
        .map(|(i, &t)| (t, u32::try_from(i).unwrap_or(u32::MAX)))
        .collect();
    pairs.sort_unstable_by_key(|&(t, _)| t);
    for w in pairs.windows(2) {
        if w[0].0 == w[1].0 {
            return Err(GrammarVerifyError::DuplicateUnionTag {
                rule: rname.to_owned(),
                tag: w[0].0,
            });
        }
    }
    Ok(pairs)
}
