//! Explicit-index Einstein-summation (`einsum`) contraction parser and
//! `O((V + E) log V)` shape/unit checker (`R6-02a/linalg-ops`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::{ShapeAxis, ShapeUnifier, TensorShape};
use zed_domains::units::Unit;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::Span;

use crate::tensor::units::{LevelUnitMap, TensorType, check_uniform_single_map, unit_mul};
use crate::unit_check::UnitCheckEnv;

use super::contraction::{CheckedLinalgResult, check_same_carrier, map_shape, unify_axis_pair};
use super::dispatch::{LinalgOpKind, plan_dispatch};
use super::structure::StructuredMatrixKind;
use super::{E_LINALG_CONTRACT_INDEX, E_LINALG_SHAPE_MISMATCH};

/// Parsed explicit-index contraction specification (e.g. `"bij,bjk->bik"`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EinsumSpec {
    /// Index label list for each input operand (`input_labels[k].len() == rank(op_k)`).
    pub input_labels: Vec<Vec<u8>>,
    /// Index labels retained on the output tensor in output axis order.
    pub output_labels: Vec<u8>,
}

impl EinsumSpec {
    /// Parses explicit Einstein-summation notation `"lhs0,lhs1,...->out"` (ASCII letters).
    pub fn parse(notation: &str, span: Span) -> Result<Self, Box<DiagDoc>> {
        let Some((lhs_part, rhs_part)) = notation.split_once("->") else {
            return Err(Box::new(DiagDoc::error(
                E_LINALG_CONTRACT_INDEX,
                span,
                format!(
                    "einsum specification `{notation}` must contain explicit `->` output arrow"
                ),
            )));
        };
        if rhs_part.contains("->") || lhs_part.is_empty() {
            return Err(Box::new(DiagDoc::error(
                E_LINALG_CONTRACT_INDEX,
                span,
                format!("malformed einsum specification `{notation}`"),
            )));
        }
        let (input_labels, seen_in) = parse_input_labels(lhs_part, notation, span)?;
        let output_labels = parse_output_labels(rhs_part, &seen_in, notation, span)?;
        Ok(Self {
            input_labels,
            output_labels,
        })
    }
}

type ParsedInputLabels = (Vec<Vec<u8>>, [bool; 128]);
type EinsumOutputAxes = (Vec<ShapeAxis>, Vec<Option<LevelUnitMap>>);

fn parse_input_labels(
    lhs_part: &str,
    notation: &str,
    span: Span,
) -> Result<ParsedInputLabels, Box<DiagDoc>> {
    let mut input_labels = Vec::new();
    let mut seen_in = [false; 128];
    for part in lhs_part.split(',') {
        let trimmed = part.trim();
        let mut labels = Vec::with_capacity(trimmed.len());
        for b in trimmed.bytes() {
            if !b.is_ascii_alphabetic() {
                return Err(Box::new(DiagDoc::error(
                    E_LINALG_CONTRACT_INDEX,
                    span,
                    format!("invalid einsum index label `{}` in `{notation}`", b as char),
                )));
            }
            seen_in[usize::from(b)] = true;
            labels.push(b);
        }
        input_labels.push(labels);
    }
    Ok((input_labels, seen_in))
}

fn parse_output_labels(
    rhs_part: &str,
    seen_in: &[bool; 128],
    notation: &str,
    span: Span,
) -> Result<Vec<u8>, Box<DiagDoc>> {
    let mut output_labels = Vec::with_capacity(rhs_part.len());
    let mut seen_out = [false; 128];
    for b in rhs_part.trim().bytes() {
        if !b.is_ascii_alphabetic() {
            return Err(Box::new(DiagDoc::error(
                E_LINALG_CONTRACT_INDEX,
                span,
                format!(
                    "invalid einsum output label `{}` in `{notation}`",
                    b as char
                ),
            )));
        }
        if !seen_in[usize::from(b)] {
            return Err(Box::new(DiagDoc::error(
                E_LINALG_CONTRACT_INDEX,
                span,
                format!(
                    "einsum output label `{}` does not appear in any input",
                    b as char
                ),
            )));
        }
        if seen_out[usize::from(b)] {
            return Err(Box::new(DiagDoc::error(
                E_LINALG_CONTRACT_INDEX,
                span,
                format!(
                    "duplicate einsum output label `{}` in `{notation}`",
                    b as char
                ),
            )));
        }
        seen_out[usize::from(b)] = true;
        output_labels.push(b);
    }
    Ok(output_labels)
}

struct EinsumState {
    leaf_unit: Unit,
    label_axis: FastHashMap<u8, ShapeAxis>,
    label_units: FastHashMap<u8, Vec<LevelUnitMap>>,
}

/// Checks an explicit-index `einsum` contraction in `O((V + E) log V)` time,
/// unifying shared axes and propagating leaf + contracted per-level physical units.
pub fn check_einsum(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    spec: &EinsumSpec,
    operands: &[TensorType],
    interner: &Interner,
    span: Span,
) -> Result<CheckedLinalgResult, Box<DiagDoc>> {
    if operands.is_empty() || operands.len() != spec.input_labels.len() {
        return Err(Box::new(DiagDoc::error(
            E_LINALG_CONTRACT_INDEX,
            span,
            format!(
                "`einsum` expects {} operand(s), found {}",
                spec.input_labels.len(),
                operands.len(),
            ),
        )));
    }
    let carrier = operands[0].carrier;
    let mut state = collect_einsum_operands(unifier, env, spec, operands, span)?;
    apply_contracted_units(env, spec, &mut state, interner, span)?;
    let (out_axes, out_level_units) = build_einsum_output(env, spec, &state, span)?;
    let shape = map_shape(TensorShape::new(out_axes), span)?;
    let dispatch = plan_dispatch(
        LinalgOpKind::Einsum,
        StructuredMatrixKind::Dense,
        None,
        true,
    );
    Ok(CheckedLinalgResult {
        tensor: TensorType {
            carrier,
            shape,
            leaf_unit: state.leaf_unit,
            level_units: out_level_units,
        },
        dispatch,
    })
}

fn collect_einsum_operands(
    unifier: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    spec: &EinsumSpec,
    operands: &[TensorType],
    span: Span,
) -> Result<EinsumState, Box<DiagDoc>> {
    let carrier = operands[0].carrier;
    let mut leaf_unit = Unit::one();
    let mut label_axis: FastHashMap<u8, ShapeAxis> = FastHashMap::default();
    let mut label_units: FastHashMap<u8, Vec<LevelUnitMap>> = FastHashMap::default();
    for (idx, (op, labels)) in operands.iter().zip(&spec.input_labels).enumerate() {
        check_same_carrier(carrier, op.carrier, "einsum", span)?;
        map_shape(op.shape.validate_static_nonneg(), span)?;
        op.validate_level_units(span)?;
        if op.shape.rank() != labels.len() {
            return Err(Box::new(DiagDoc::error(
                E_LINALG_SHAPE_MISMATCH,
                span,
                format!(
                    "`einsum` operand {idx} has rank `{}`, but specification lists `{}` index labels",
                    op.shape.rank(),
                    labels.len(),
                ),
            )));
        }
        leaf_unit = unit_mul(env, &leaf_unit, &op.leaf_unit, span)?;
        for (axis_i, &lbl) in labels.iter().enumerate() {
            let cur_axis = &op.shape.axes[axis_i];
            if let Some(prev) = label_axis.get(&lbl) {
                let unified = unify_axis_pair(unifier, axis_i, prev, cur_axis, span)?;
                label_axis.insert(lbl, unified);
            } else {
                label_axis.insert(lbl, cur_axis.clone());
            }
            if let Some(map) = &op.level_units[axis_i] {
                label_units.entry(lbl).or_default().push(map.clone());
            }
        }
    }
    Ok(EinsumState {
        leaf_unit,
        label_axis,
        label_units,
    })
}

fn apply_contracted_units(
    env: &UnitCheckEnv,
    spec: &EinsumSpec,
    state: &mut EinsumState,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let mut is_output = [false; 128];
    for &b in &spec.output_labels {
        is_output[usize::from(b)] = true;
    }
    let mut contracted: Vec<u8> = state
        .label_axis
        .keys()
        .copied()
        .filter(|&b| !is_output[usize::from(b)])
        .collect();
    contracted.sort_unstable();
    for lbl in contracted {
        if let Some(maps) = state.label_units.get(&lbl) {
            let combined = multiply_level_map_list(env, maps, span)?;
            let factor = check_uniform_single_map(env, &combined, "einsum", interner, span)?;
            state.leaf_unit = unit_mul(env, &state.leaf_unit, &factor, span)?;
        }
    }
    Ok(())
}

fn build_einsum_output(
    env: &UnitCheckEnv,
    spec: &EinsumSpec,
    state: &EinsumState,
    span: Span,
) -> Result<EinsumOutputAxes, Box<DiagDoc>> {
    let mut out_axes = Vec::with_capacity(spec.output_labels.len());
    let mut out_level_units = Vec::with_capacity(spec.output_labels.len());
    for &lbl in &spec.output_labels {
        if let Some(axis) = state.label_axis.get(&lbl) {
            out_axes.push(axis.clone());
        }
        let map = match state.label_units.get(&lbl) {
            Some(maps) if !maps.is_empty() => Some(multiply_level_map_list(env, maps, span)?),
            _ => None,
        };
        out_level_units.push(map);
    }
    Ok((out_axes, out_level_units))
}

fn multiply_level_map_list(
    env: &UnitCheckEnv,
    maps: &[LevelUnitMap],
    span: Span,
) -> Result<LevelUnitMap, Box<DiagDoc>> {
    let mut acc = maps[0].clone();
    for next in &maps[1..] {
        for (dst, src) in acc.key_units.iter_mut().zip(&next.key_units) {
            *dst = unit_mul(env, dst, src, span)?;
        }
    }
    Ok(acc)
}
