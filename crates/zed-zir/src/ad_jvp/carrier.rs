//! Iterative differentiable carrier classification and tangent-type projection
//! for forward-mode JVP.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use crate::contify::ZirTypeRef;
use crate::facts::ZirType;
use crate::ir::{ConstVal, ValueId};

/// Continuous scalar leaf carrier supporting dual-number arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ScalarCarrier {
    F64,
    F32,
    Rat,
}

impl ScalarCarrier {
    #[must_use]
    pub(crate) const fn to_zir_type(self) -> ZirType {
        match self {
            Self::F64 => ZirType::F64,
            Self::F32 => ZirType::F32,
            Self::Rat => ZirType::Rat,
        }
    }

    #[must_use]
    pub(crate) const fn is_float(self) -> bool {
        matches!(self, Self::F64 | Self::F32)
    }

    #[must_use]
    pub(crate) fn zero_const(self) -> ConstVal {
        match self {
            Self::F64 => ConstVal::F64(CanonF64::new(0.0)),
            Self::F32 => ConstVal::F32(CanonF32::new(0.0)),
            Self::Rat => ConstVal::Rat(Rat::zero()),
        }
    }

    #[must_use]
    pub(crate) fn one_const(self) -> ConstVal {
        match self {
            Self::F64 => ConstVal::F64(CanonF64::new(1.0)),
            Self::F32 => ConstVal::F32(CanonF32::new(1.0)),
            Self::Rat => ConstVal::Rat(Rat::one()),
        }
    }

    #[must_use]
    pub(crate) fn two_const(self) -> ConstVal {
        match self {
            Self::F64 => ConstVal::F64(CanonF64::new(2.0)),
            Self::F32 => ConstVal::F32(CanonF32::new(2.0)),
            Self::Rat => ConstVal::Rat(Rat::from_int(Int::from(2))),
        }
    }

    #[must_use]
    pub(crate) fn int_const(self, n: &Int) -> Option<ConstVal> {
        match self {
            Self::Rat => Some(ConstVal::Rat(Rat::from_int(n.clone()))),
            Self::F64 => n.to_i64().map(|k| ConstVal::F64(CanonF64::new(k as f64))),
            Self::F32 => n.to_i64().map(|k| ConstVal::F32(CanonF32::new(k as f32))),
        }
    }
}

/// Representation of a value's tangent during forward-mode JVP emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TangentVal {
    /// Statically known scalar/aggregate additive zero tangent.
    Zero,
    /// Discrete (non-differentiable) value whose tangent is unit `()`.
    Unit,
    /// Materialized SSA tangent value in the output module.
    Val(ValueId),
}

/// Returns `true` iff `ty` contains at least one differentiable continuous leaf
/// (`F64`, `F32`, or `Rat`) reachable through tuples, records, arrays, unions,
/// or function signatures (strictly iterative, zero native recursion).
#[must_use]
pub fn is_differentiable_zir_type(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::F64 | ZirType::F32 | ZirType::Rat => return true,
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            ZirType::Array(elem) => stack.push(elem),
            ZirType::Function { params, results } => {
                stack.extend(params.iter());
                stack.extend(results.iter());
            }
            ZirType::Unknown
            | ZirType::Unit
            | ZirType::Bool
            | ZirType::Int
            | ZirType::Str
            | ZirType::Bytes
            | ZirType::Atom(_)
            | ZirType::State(_)
            | ZirType::Map(_, _)
            | ZirType::Set(_)
            | ZirType::Range(_) => {}
        }
    }
    false
}

enum TanFrame<'a> {
    Enter(&'a ZirType),
    BuildTuple(usize),
    BuildRecord(Vec<SymId>),
    BuildArray,
    BuildUnion(usize),
}

/// Computes the canonical tangent [`ZirType`] corresponding to primal type `ty`
/// using an explicit iterative stack (zero native recursion).
#[must_use]
pub fn tangent_zir_type(ty: &ZirType) -> ZirType {
    let mut frames = vec![TanFrame::Enter(ty)];
    let mut vals: Vec<ZirType> = Vec::new();
    while let Some(frame) = frames.pop() {
        step_tangent_zir_type(frame, &mut frames, &mut vals);
    }
    vals.pop().unwrap_or(ZirType::Unit)
}

fn step_tangent_zir_type<'a>(
    frame: TanFrame<'a>,
    frames: &mut Vec<TanFrame<'a>>,
    vals: &mut Vec<ZirType>,
) {
    match frame {
        TanFrame::Enter(cur) => match cur {
            ZirType::F64 => vals.push(ZirType::F64),
            ZirType::F32 => vals.push(ZirType::F32),
            ZirType::Rat => vals.push(ZirType::Rat),
            ZirType::Tuple(elems) => {
                frames.push(TanFrame::BuildTuple(elems.len()));
                for e in elems.iter().rev() {
                    frames.push(TanFrame::Enter(e));
                }
            }
            ZirType::Record(fields) => {
                let names: Vec<SymId> = fields.iter().map(|(n, _)| *n).collect();
                frames.push(TanFrame::BuildRecord(names));
                for (_, fty) in fields.iter().rev() {
                    frames.push(TanFrame::Enter(fty));
                }
            }
            ZirType::Array(elem) => {
                frames.push(TanFrame::BuildArray);
                frames.push(TanFrame::Enter(elem));
            }
            ZirType::Union(arms) => {
                frames.push(TanFrame::BuildUnion(arms.len()));
                for a in arms.iter().rev() {
                    frames.push(TanFrame::Enter(a));
                }
            }
            ZirType::Unknown => vals.push(ZirType::Unknown),
            _ => vals.push(ZirType::Unit),
        },
        TanFrame::BuildTuple(len) => {
            let start = vals.len().saturating_sub(len);
            let elems = vals.split_off(start);
            vals.push(ZirType::Tuple(elems));
        }
        TanFrame::BuildRecord(names) => {
            let start = vals.len().saturating_sub(names.len());
            let field_tys = vals.split_off(start);
            vals.push(ZirType::Record(names.into_iter().zip(field_tys).collect()));
        }
        TanFrame::BuildArray => {
            let elem = vals.pop().unwrap_or(ZirType::Unit);
            vals.push(ZirType::Array(Box::new(elem)));
        }
        TanFrame::BuildUnion(len) => {
            let start = vals.len().saturating_sub(len);
            let raw = vals.split_off(start);
            vals.push(collapse_union_types(raw));
        }
    }
}

pub(crate) use super::carrier_kink::{
    attach_not_diff_atom, dualize_primal_zir_type, join_tangent_types, type_has_atom_union,
};

/// Computes the dual-closure `ZirType::Function` for a `Lambda` or function value.
#[must_use]
pub(crate) fn dual_function_zir_type(
    orig_params: &[ZirType],
    orig_results: &[ZirType],
    may_kink: bool,
    not_diff_atom: Option<SymId>,
) -> ZirType {
    let mut params = Vec::with_capacity(orig_params.len() * 2);
    params.extend(orig_params.iter().cloned());
    for pty in orig_params {
        let mut dt = tangent_zir_type(pty);
        if may_kink {
            dt = attach_not_diff_atom(dt, not_diff_atom);
        }
        params.push(dt);
    }
    let results = dual_result_types(orig_results, may_kink, not_diff_atom);
    ZirType::Function { params, results }
}

/// Computes top-level / closure return types (`[Tuple([R, dR])]` for 1 result,
/// `[R_0.., dR_0..]` for multi-result, `[]` for 0 results).
#[must_use]
pub(crate) fn dual_result_types(
    orig_results: &[ZirType],
    may_kink: bool,
    not_diff_atom: Option<SymId>,
) -> Vec<ZirType> {
    match orig_results {
        [] => Vec::new(),
        [single] => {
            let mut dt = tangent_zir_type(single);
            if may_kink {
                dt = attach_not_diff_atom(dt, not_diff_atom);
            }
            vec![ZirType::Tuple(vec![single.clone(), dt])]
        }
        many => {
            let mut out = Vec::with_capacity(many.len() * 2);
            out.extend(many.iter().cloned());
            for r in many {
                let mut dt = tangent_zir_type(r);
                if may_kink {
                    dt = attach_not_diff_atom(dt, not_diff_atom);
                }
                out.push(dt);
            }
            out
        }
    }
}

/// Extracts the underlying [`ScalarCarrier`] from `ty` (including unions with failure atoms).
#[must_use]
pub(crate) fn scalar_carrier_of(ty: &ZirType) -> Option<ScalarCarrier> {
    match ty {
        ZirType::F64 => Some(ScalarCarrier::F64),
        ZirType::F32 => Some(ScalarCarrier::F32),
        ZirType::Rat => Some(ScalarCarrier::Rat),
        ZirType::Union(arms) => {
            let mut found: Option<ScalarCarrier> = None;
            for arm in arms {
                let c = match arm {
                    ZirType::F64 => Some(ScalarCarrier::F64),
                    ZirType::F32 => Some(ScalarCarrier::F32),
                    ZirType::Rat => Some(ScalarCarrier::Rat),
                    ZirType::Atom(_) => continue,
                    _ => return None,
                };
                if found.is_some() && found != c {
                    return None;
                }
                found = c;
            }
            found
        }
        _ => None,
    }
}

/// Merges the tangent types of two scalar tangent operands so any kink atom union propagates.
#[must_use]
pub(crate) fn join_scalar_tangent_ty(
    carrier: ScalarCarrier,
    a: Option<&ZirType>,
    b: Option<&ZirType>,
    not_diff_atom: Option<SymId>,
) -> ZirType {
    let has_atom = a.is_some_and(type_has_atom_union) || b.is_some_and(type_has_atom_union);
    let base = carrier.to_zir_type();
    if has_atom {
        attach_not_diff_atom(base, not_diff_atom)
    } else {
        base
    }
}

fn collapse_union_types(raw: Vec<ZirType>) -> ZirType {
    let mut flat: Vec<&ZirType> = Vec::with_capacity(raw.len());
    let mut stack: Vec<&ZirType> = raw.iter().rev().collect();
    let mut seen: FastHashSet<ZirTypeRef<'_>> =
        FastHashSet::with_capacity_and_hasher(raw.len(), Default::default());
    while let Some(ty) = stack.pop() {
        if let ZirType::Union(inner) = ty {
            stack.extend(inner.iter().rev());
        } else if seen.insert(ZirTypeRef(ty)) {
            flat.push(ty);
        }
    }
    let mut dedup: Vec<ZirType> = flat.into_iter().cloned().collect();
    match dedup.len() {
        0 => ZirType::Unit,
        1 => dedup.pop().unwrap_or(ZirType::Unit),
        _ => ZirType::Union(dedup),
    }
}
