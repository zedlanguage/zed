//! Iterative zero-tangent materialization and constant inspection helpers for JVP.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;

use crate::facts::ZirType;
use crate::ir::{ConstVal, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::carrier::{TangentVal, scalar_carrier_of};
use super::emit::JvpBuilder;

enum ZeroStep<'a> {
    Enter(&'a ZirType),
    MakeTuple(usize, ZirType),
    MakeRecord(Vec<SymId>, ZirType),
}

/// Emits a zero tangent value matching `tan_ty` into `region` (iterative, zero native recursion).
pub(crate) fn emit_zero_for_type(
    builder: &mut JvpBuilder,
    region: RegionId,
    tan_ty: &ZirType,
    span: Span,
) -> ValueId {
    let mut steps = vec![ZeroStep::Enter(tan_ty)];
    let mut built: Vec<ValueId> = Vec::new();
    while let Some(step) = steps.pop() {
        run_zero_step(builder, region, step, &mut steps, &mut built, span);
    }
    built.pop().unwrap_or(ValueId(0))
}

fn run_zero_step<'a>(
    builder: &mut JvpBuilder,
    region: RegionId,
    step: ZeroStep<'a>,
    steps: &mut Vec<ZeroStep<'a>>,
    built: &mut Vec<ValueId>,
    span: Span,
) {
    match step {
        ZeroStep::Enter(cur) => enter_zero_type(builder, region, cur, steps, built, span),
        ZeroStep::MakeTuple(len, ty) => {
            let start = built.len().saturating_sub(len);
            let args = built.split_off(start);
            let vid = builder.emit_prim_ty(region, PrimOp::TupleMake, &args, ty, span);
            built.push(vid);
        }
        ZeroStep::MakeRecord(names, ty) => {
            let start = built.len().saturating_sub(names.len());
            let vals = built.split_off(start);
            let mut args = Vec::with_capacity(names.len() * 2);
            for (name, val) in names.into_iter().zip(vals) {
                let key_vid = builder.emit_const_ty(
                    region,
                    ConstVal::Atom(name),
                    ZirType::Atom(Some(name)),
                    span,
                );
                args.push(key_vid);
                args.push(val);
            }
            let vid = builder.emit_prim_ty(region, PrimOp::RecordMake, &args, ty, span);
            built.push(vid);
        }
    }
}

fn enter_zero_type<'a>(
    builder: &mut JvpBuilder,
    region: RegionId,
    cur: &'a ZirType,
    steps: &mut Vec<ZeroStep<'a>>,
    built: &mut Vec<ValueId>,
    span: Span,
) {
    if let Some(carrier) = scalar_carrier_of(cur) {
        let vid = builder.emit_const_ty(region, carrier.zero_const(), cur.clone(), span);
        built.push(vid);
        return;
    }
    match cur {
        ZirType::Tuple(elems) => {
            steps.push(ZeroStep::MakeTuple(elems.len(), cur.clone()));
            for e in elems.iter().rev() {
                steps.push(ZeroStep::Enter(e));
            }
        }
        ZirType::Record(fields) => {
            let names: Vec<SymId> = fields.iter().map(|(n, _)| *n).collect();
            steps.push(ZeroStep::MakeRecord(names, cur.clone()));
            for (_, fty) in fields.iter().rev() {
                steps.push(ZeroStep::Enter(fty));
            }
        }
        ZirType::Array(_) => {
            let vid = builder.emit_prim_ty(region, PrimOp::ArrayMake, &[], cur.clone(), span);
            built.push(vid);
        }
        _ => {
            let vid = builder.emit_const_ty(region, ConstVal::Unit, ZirType::Unit, span);
            built.push(vid);
        }
    }
}

/// Materializes `tan` into a concrete [`ValueId`] of type `tan_ty`.
pub(crate) fn materialize_tangent(
    builder: &mut JvpBuilder,
    region: RegionId,
    tan: TangentVal,
    tan_ty: &ZirType,
    span: Span,
) -> ValueId {
    match tan {
        TangentVal::Val(v) => v,
        TangentVal::Unit => builder.emit_const_ty(region, ConstVal::Unit, ZirType::Unit, span),
        TangentVal::Zero => emit_zero_for_type(builder, region, tan_ty, span),
    }
}

/// Returns the [`ConstVal`] if `vid` in `module` is defined directly by `NodeKind::Const`.
#[must_use]
pub(crate) fn lookup_const_val(module: &ZirModule, vid: ValueId) -> Option<&ConstVal> {
    let def = module.values.get(vid)?;
    let ValueOrigin::NodeOutput { node, .. } = def.origin else {
        return None;
    };
    let n = module.nodes.get(node)?;
    let NodeKind::Const(cid) = n.kind else {
        return None;
    };
    module.const_val(cid)
}

/// Returns `true` iff `vid` in `src` is a statically known finite scalar constant.
#[must_use]
pub(crate) fn is_finite_scalar_const(src: &ZirModule, vid: ValueId) -> bool {
    match lookup_const_val(src, vid) {
        Some(ConstVal::F64(f)) => f.get().is_finite(),
        Some(ConstVal::F32(f)) => f.get().is_finite(),
        Some(ConstVal::Rat(_) | ConstVal::Int(_)) => true,
        _ => false,
    }
}

/// Returns `true` iff `vid` in `src` is a statically known strictly positive finite constant.
#[must_use]
pub(crate) fn is_positive_finite_const(src: &ZirModule, vid: ValueId) -> bool {
    match lookup_const_val(src, vid) {
        Some(ConstVal::F64(f)) => f.get().is_finite() && f.get() > 0.0,
        Some(ConstVal::F32(f)) => f.get().is_finite() && f.get() > 0.0,
        Some(ConstVal::Rat(r)) => r.is_positive(),
        _ => false,
    }
}
