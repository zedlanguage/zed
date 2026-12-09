//! Mandatory side-condition analyzers: purity/totality (exhaustive `PrimOp`
//! classification), iterative IEEE-754 & atom guards, ALL 10 hard failure-bubbling
//! boundaries (`design/03-02 §2.6`), `--debug` location-preservation filter
//! (`design/05-03 §8`), and value-sound port commutation barriers.

use zed_ds::Id;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ApplyTarget, ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType,
};

use super::index::ModuleIndex;
use super::purity_cache::node_pure_total_with_table;
use super::{LawConfig, OptLevel};

/// Iteratively returns `true` iff `ty` contains or is an IEEE float (`f64`/`f32`).
pub(crate) fn is_float_type(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::F64 | ZirType::F32 => return true,
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            _ => {}
        }
    }
    false
}

/// Iteratively returns `true` iff `ty` may hold a bare or payloaded failure atom.
pub(crate) fn type_admits_atom(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Unknown | ZirType::Atom(_) => return true,
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
    false
}

/// Returns the static atom symbol if `vid` is produced by `Const(Atom)` or `AtomWrap`.
pub(crate) fn static_failure_atom(
    module: &ZirModule,
    idx: &ModuleIndex,
    vid: ValueId,
) -> Option<SymId> {
    let prod = idx.producer(vid)?;
    match module.nodes.get(prod)?.kind {
        NodeKind::Const(cid) => match module.const_val(cid)? {
            ConstVal::Atom(sym) => Some(*sym),
            _ => None,
        },
        NodeKind::Prim(PrimOp::AtomWrap(sym)) => Some(sym),
        _ => None,
    }
}

/// Returns a nonzero integer witness if `vid` is a nonzero constant,
/// non-empty literal collection length, or sound interval excluding `0`.
pub(crate) fn proved_nonzero_int(
    module: &ZirModule,
    _idx: &ModuleIndex,
    vid: ValueId,
) -> Option<Int> {
    zed_verify::proved_nonzero_int_value(module, vid)
}

/// Returns `true` iff `v` is pure, total, and provably cannot carry a failure atom.
pub(crate) fn value_non_atom_pure(module: &ZirModule, idx: &ModuleIndex, v: ValueId) -> bool {
    static_failure_atom(module, idx, v).is_none()
        && module
            .edge_fact(v)
            .is_some_and(|f| !type_admits_atom(&f.ty))
        && idx
            .producer(v)
            .is_none_or(|p| is_pure_total_node(module, idx, p))
}

/// Returns the body region of `val` when `val` is produced by a `Lambda` node.
pub(crate) fn lambda_body_of(
    module: &ZirModule,
    idx: &ModuleIndex,
    val: ValueId,
) -> Option<RegionId> {
    match module.nodes.get(idx.producer(val)?)?.kind {
        NodeKind::Lambda { body, .. } => Some(body),
        _ => None,
    }
}

/// Returns `(param_count, result_count)` when `val` is produced by a `Lambda` node.
pub(crate) fn lambda_arity(
    module: &ZirModule,
    idx: &ModuleIndex,
    val: ValueId,
) -> Option<(usize, usize)> {
    match module.nodes.get(idx.producer(val)?)?.kind {
        NodeKind::Lambda {
            param_count,
            result_count,
            ..
        } => Some((param_count as usize, result_count as usize)),
        _ => None,
    }
}

/// Returns `true` iff `nid` is pure and guaranteed not to fail or touch ports (`O(deg(nid))`).
pub(crate) fn is_pure_total_node(module: &ZirModule, idx: &ModuleIndex, nid: NodeId) -> bool {
    node_pure_total_with_table(module, idx, nid, &idx.purity.region_pure_total)
}

/// Returns `true` iff every node in `root` (and nested regions) is pure and total (`O(1)`).
pub(crate) fn is_pure_total_region(_module: &ZirModule, idx: &ModuleIndex, root: RegionId) -> bool {
    idx.purity
        .region_pure_total
        .get(root.index())
        .copied()
        .unwrap_or(false)
}

/// Returns `true` iff `val` is a `Lambda` whose body is strictly pure and total (`O(1)`).
pub(crate) fn is_pure_total_lambda_val(
    module: &ZirModule,
    idx: &ModuleIndex,
    val: ValueId,
) -> bool {
    lambda_body_of(module, idx, val).is_some_and(|body| is_pure_total_region(module, idx, body))
}

/// Returns `true` iff `root` is pure total and none of its result types admit atoms (`O(1)`).
pub(crate) fn region_cannot_fail(_module: &ZirModule, idx: &ModuleIndex, root: RegionId) -> bool {
    idx.purity
        .region_cannot_fail
        .get(root.index())
        .copied()
        .unwrap_or(false)
}

/// Returns `true` iff `val` is a pure, total, atom-free `Lambda` whose single
/// body result edge fact is strictly `ZirType::Bool` (rejecting `#boundary` and
/// arbitrary atom-returning discard selectors).
pub(crate) fn is_bool_selector_lambda(module: &ZirModule, idx: &ModuleIndex, val: ValueId) -> bool {
    let Some(body) = lambda_body_of(module, idx, val) else {
        return false;
    };
    if !region_cannot_fail(module, idx, body) {
        return false;
    }
    let Some(reg) = module.regions.get(body) else {
        return false;
    };
    reg.results.len() == 1
        && static_failure_atom(module, idx, reg.results[0]).is_none()
        && module
            .edge_fact(reg.results[0])
            .is_some_and(|f| matches!(f.ty, ZirType::Bool))
}

/// Enforces the hard failure-bubbling boundaries of `design/03-02 §2.6` (Law 16).
///
/// A failure atom bubbles only through an `Apply` whose parameter rejects
/// atoms or through a scalar primitive the kernel evaluates strictly in every
/// operand ([`prim_strict_in_atoms`]); every other node is a boundary, since
/// collection primitives accept atoms as keys and elements.
pub(crate) fn is_hard_bubbling_boundary(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    input_idx: usize,
) -> bool {
    module.nodes.get(nid).is_none_or(|node| match node.kind {
        NodeKind::Apply { target } => apply_param_admits_atom(module, idx, nid, target, input_idx),
        NodeKind::Prim(op) => !prim_strict_in_atoms(op),
        _ => true,
    })
}

/// Scalar primitives that return an atom operand unchanged in every operand
/// position (the kernel's unary and binary scalar evaluators).
const fn prim_strict_in_atoms(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Mod
            | PrimOp::Pow
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Not
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::TupleGet(_)
            | PrimOp::StrLen
    )
}

fn apply_param_admits_atom(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    target: ApplyTarget,
    input_idx: usize,
) -> bool {
    match target {
        ApplyTarget::Direct(fid) => module
            .funcs
            .get(fid)
            .and_then(|f| module.regions.get(f.body))
            .and_then(|r| r.params.get(input_idx))
            .and_then(|&p| module.edge_fact(p))
            .is_none_or(|f| type_admits_atom(&f.ty)),
        ApplyTarget::Indirect => {
            if input_idx == 0 {
                return false;
            }
            let arg_idx = input_idx - 1;
            module
                .node_inputs(nid)
                .and_then(|ins| ins.first().copied())
                .is_none_or(|callee| {
                    if let Some(body) = lambda_body_of(module, idx, callee) {
                        return module
                            .regions
                            .get(body)
                            .and_then(|r| r.params.get(arg_idx))
                            .and_then(|&p| module.edge_fact(p))
                            .is_none_or(|f| type_admits_atom(&f.ty));
                    }
                    module
                        .edge_fact(callee)
                        .and_then(|f| match &f.ty {
                            ZirType::Function { params, .. } => params.get(arg_idx),
                            _ => None,
                        })
                        .is_none_or(type_admits_atom)
                })
        }
    }
}

/// `PrimOp::Reindex` always produces a `Map` (`PMap`) representation at runtime.
/// Eliding `reindex(src, k -> k)` is sound only when `src` is already proven
/// to have `Map` representation with identical key and value types.
pub(crate) fn reindex_identity_preserves_repr(
    module: &ZirModule,
    idx: &ModuleIndex,
    src: ValueId,
    out: ValueId,
) -> bool {
    let prod_kind = idx
        .producer(src)
        .and_then(|p| module.nodes.get(p))
        .map(|n| n.kind);
    match (
        module.edge_fact(src).map(|f| &f.ty),
        module.edge_fact(out).map(|f| &f.ty),
    ) {
        (Some(ZirType::Map(k1, v1)), Some(ZirType::Map(k2, v2))) if k1 == k2 && v1 == v2 => {
            !matches!(
                prod_kind,
                Some(NodeKind::Prim(
                    PrimOp::ArrayMake
                        | PrimOp::ArrayPush
                        | PrimOp::ArraySet
                        | PrimOp::ArrayConcat
                        | PrimOp::ArraySlice
                        | PrimOp::SeqMake
                        | PrimOp::SeqConcat
                        | PrimOp::SeqSlice
                        | PrimOp::SeqSliceByKey
                        | PrimOp::SeqSort
                        | PrimOp::SeqChunkBy
                        | PrimOp::SeqOrderedValues
                        | PrimOp::SetMake
                        | PrimOp::SetInsert
                        | PrimOp::SetRemove
                        | PrimOp::SetUnion
                        | PrimOp::SetInter
                        | PrimOp::SetDiff
                        | PrimOp::RangeMake { .. }
                        | PrimOp::RangeMakeOpen
                        | PrimOp::RangeSlice
                ))
            )
        }
        _ => false,
    }
}

/// Implements the `--debug` location-preservation filter (`design/05-03 §8`).
pub(crate) fn debug_filter_allows(law: AlgebraLawId, spans: &[Span], config: &LawConfig) -> bool {
    if config.opt_level != OptLevel::Fast {
        return true;
    }
    match law {
        AlgebraLawId::PortCommutationBarrier => false,
        AlgebraLawId::DeadPruning => {
            !config.preserve_debug_bindings || spans.iter().all(|s| s.is_empty())
        }
        AlgebraLawId::ElseRecovery | AlgebraLawId::EmptyFold | AlgebraLawId::EmptySingletonFam => {
            true
        }
        _ => {
            let mut first: Option<Span> = None;
            for &sp in spans {
                if sp.is_empty() {
                    continue;
                }
                if let Some(prev) = first {
                    if prev != sp {
                        return false;
                    }
                } else {
                    first = Some(sp);
                }
            }
            true
        }
    }
}
