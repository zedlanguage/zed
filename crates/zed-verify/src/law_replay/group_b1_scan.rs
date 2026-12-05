//! Law 8 (`SingletonFold`) scan step simplification helpers for `zed-verify`.

use zed_zir::{ConstVal, EdgeFact, NodeKind, PrimOp, ValueId, ZirModule, ZirType};

use super::guards::{is_float_type, lambda_arity, lambda_body_of, region_cannot_fail};
use super::index::{EmitSite, ReplayBatch, ReplayIndex};
use super::monoid::{classify_scan_monoid, init_is_identity};

pub(super) const SCAN_FLAG_EXCLUSIVE: i64 = 1;

pub(super) struct StepSimplify {
    pub(super) step_fn: ValueId,
    pub(super) flags: i64,
    pub(super) init_opt: Option<ValueId>,
    pub(super) elem: ValueId,
    pub(super) elem_ty: ZirType,
    pub(super) out_fact: EdgeFact,
    pub(super) forbid_float: bool,
}

const fn is_concrete_non_atom_type(ty: &ZirType) -> bool {
    matches!(
        ty,
        ZirType::Unit
            | ZirType::Bool
            | ZirType::Int
            | ZirType::Rat
            | ZirType::F64
            | ZirType::F32
            | ZirType::Str
            | ZirType::Bytes
            | ZirType::Array(_)
            | ZirType::Map(_, _)
            | ZirType::Set(_)
            | ZirType::Range(_)
            | ZirType::Tuple(_)
            | ZirType::Record(_)
            | ZirType::Function { .. }
    )
}

const fn fast_scan_prim(fast_op: i64) -> Option<(PrimOp, ZirType, bool)> {
    match fast_op {
        1 => Some((PrimOp::Add, ZirType::Int, true)),
        2 => Some((PrimOp::Mul, ZirType::Int, true)),
        5 => Some((PrimOp::BitAnd, ZirType::Int, true)),
        6 => Some((PrimOp::BitOr, ZirType::Int, true)),
        7 => Some((PrimOp::BitXor, ZirType::Int, true)),
        8 => Some((PrimOp::And, ZirType::Bool, true)),
        9 => Some((PrimOp::Or, ZirType::Bool, true)),
        10 => Some((PrimOp::Xor, ZirType::Bool, true)),
        11 => Some((PrimOp::Add, ZirType::F64, false)),
        12 => Some((PrimOp::Mul, ZirType::F64, false)),
        _ => None,
    }
}

pub(super) fn singleton_step_fact(out_fact: &EdgeFact, elem_fact: &EdgeFact) -> Option<EdgeFact> {
    if !is_concrete_non_atom_type(&elem_fact.ty) {
        return None;
    }
    match &out_fact.ty {
        ZirType::Array(inner) if is_concrete_non_atom_type(inner) => {
            Some(if elem_fact.ty == **inner {
                elem_fact.clone()
            } else {
                EdgeFact::typed((**inner).clone())
            })
        }
        ZirType::Array(inner) if matches!(inner.as_ref(), ZirType::Unknown) => {
            Some(elem_fact.clone())
        }
        _ => None,
    }
}

pub(super) fn simplify_step(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    site: EmitSite,
    s: StepSimplify,
) -> Option<ValueId> {
    if ((s.flags >> 5) & 0x1F) != 0 {
        simplify_fast_step(module, idx, batch, site, s)
    } else {
        simplify_closure_step(module, idx, batch, site, s)
    }
}

fn simplify_fast_step(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    site: EmitSite,
    s: StepSimplify,
) -> Option<ValueId> {
    let (prim_op, carrier_ty, is_exact) = fast_scan_prim((s.flags >> 5) & 0x1F)?;
    let step_ok = matches!(idx.const_of(module, s.step_fn), Some(ConstVal::Unit))
        || idx
            .producer(s.step_fn)
            .and_then(|p| module.nodes.get(p))
            .is_some_and(|n| matches!(n.kind, NodeKind::Lambda { .. }));
    if !step_ok || s.out_fact.ty != carrier_ty || s.elem_ty != carrier_ty {
        return None;
    }
    let Some(init_v) = s.init_opt else {
        return Some(s.elem);
    };
    if !module.edge_fact(init_v).is_some_and(|f| f.ty == carrier_ty) {
        return None;
    }
    if (s.flags & 3) == SCAN_FLAG_EXCLUSIVE {
        return Some(batch.resolve(init_v));
    }
    if is_exact
        && !s.forbid_float
        && let Some((spec, _)) =
            classify_scan_monoid(module, idx, s.step_fn, s.flags, &s.out_fact.ty)
        && spec.props.exact
        && init_is_identity(module, idx, init_v, spec.identity)
    {
        return Some(s.elem);
    }
    Some(
        batch
            .emit_prim(
                module,
                site,
                prim_op,
                &[batch.resolve(init_v), s.elem],
                s.out_fact,
            )
            .1,
    )
}

fn simplify_closure_step(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    site: EmitSite,
    s: StepSimplify,
) -> Option<ValueId> {
    let callable = idx.const_of(module, s.step_fn).is_none()
        && (lambda_arity(module, idx, s.step_fn) == Some((2, 1))
            || matches!(
                module.edge_fact(s.step_fn).map(|f| &f.ty),
                Some(ZirType::Function { params, results }) if params.len() == 2 && results.len() == 1
            ));
    if !callable {
        return None;
    }
    let Some(init_v) = s.init_opt else {
        return Some(s.elem);
    };
    if (s.flags & 3) == SCAN_FLAG_EXCLUSIVE {
        let init_ok = module
            .edge_fact(init_v)
            .is_some_and(|f| is_concrete_non_atom_type(&f.ty));
        let step_no_fail = lambda_body_of(module, idx, s.step_fn)
            .is_some_and(|b| region_cannot_fail(module, idx, b));
        return (step_no_fail && init_ok).then(|| batch.resolve(init_v));
    }
    let step_no_atom = match lambda_body_of(module, idx, s.step_fn) {
        Some(b) => region_cannot_fail(module, idx, b),
        None => matches!(
            module.edge_fact(s.step_fn).map(|f| &f.ty),
            Some(ZirType::Function { results, .. })
                if results.len() == 1 && is_concrete_non_atom_type(&results[0])
        ),
    };
    if !step_no_atom {
        return None;
    }
    if !s.forbid_float
        && !is_float_type(&s.out_fact.ty)
        && let Some((spec, _)) =
            classify_scan_monoid(module, idx, s.step_fn, s.flags, &s.out_fact.ty)
        && spec.props.exact
        && init_is_identity(module, idx, init_v, spec.identity)
    {
        return Some(s.elem);
    }
    Some(
        batch
            .emit_apply_indirect(
                module,
                site,
                &[batch.resolve(s.step_fn), batch.resolve(init_v), s.elem],
                s.out_fact,
            )
            .1,
    )
}
