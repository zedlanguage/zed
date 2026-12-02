//! Mandatory side-condition analyzers: purity/totality (exhaustive `PrimOp`
//! classification), iterative IEEE-754 & atom guards, ALL 10 hard failure-bubbling
//! boundaries (`design/03-02 §2.6`), `--debug` location-preservation filter
//! (`design/05-03 §8`), and value-sound port commutation barriers.

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ApplyTarget, ConstVal, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ZirModule, ZirType,
};

use super::index::ModuleIndex;
use super::linear::{POLICY_ASSERT_EMPTY, decode_join3_flags};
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

/// Returns a nonzero integer witness if `vid` is a nonzero constant or interval excluding `0`.
pub(crate) fn proved_nonzero_int(
    module: &ZirModule,
    idx: &ModuleIndex,
    vid: ValueId,
) -> Option<Int> {
    if let Some(ConstVal::Int(n)) = idx.const_of(module, vid)
        && !n.is_zero()
    {
        return Some(n.clone());
    }
    let iv = module.edge_fact(vid)?.domain.as_ref()?.interval.as_ref()?;
    if let Some(lo) = &iv.lo
        && lo.is_positive()
    {
        return Some(lo.clone());
    }
    if let Some(hi) = &iv.hi
        && hi.is_negative()
    {
        return Some(hi.clone());
    }
    None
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

/// Returns `true` iff `nid` is pure and guaranteed not to fail or touch ports.
pub(crate) fn is_pure_total_node(module: &ZirModule, idx: &ModuleIndex, nid: NodeId) -> bool {
    let mut regions = Vec::new();
    check_node_purity(module, idx, nid, &mut regions)
        && drain_pure_regions(module, idx, &mut regions)
}

/// Iteratively checks whether every node in `root` (and nested regions) is pure and total.
pub(crate) fn is_pure_total_region(module: &ZirModule, idx: &ModuleIndex, root: RegionId) -> bool {
    let mut regions = vec![root];
    drain_pure_regions(module, idx, &mut regions)
}

fn drain_pure_regions(module: &ZirModule, idx: &ModuleIndex, stack: &mut Vec<RegionId>) -> bool {
    while let Some(rid) = stack.pop() {
        let ok = module.regions.get(rid).is_some_and(|reg| {
            reg.nodes
                .iter()
                .all(|&nid| check_node_purity(module, idx, nid, stack))
        });
        if !ok {
            return false;
        }
    }
    true
}

fn check_node_purity(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    child_regions: &mut Vec<RegionId>,
) -> bool {
    let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    if matches!(kind, NodeKind::Return) {
        return true;
    }
    if !outputs_pure(module, nid) {
        return false;
    }
    match kind {
        NodeKind::Return | NodeKind::Const(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::Lambda { body, .. } => {
            child_regions.push(body);
            true
        }
        NodeKind::Gamma { branches } => {
            child_regions.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
            true
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            child_regions.push(body);
            child_regions.extend(
                module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|a| a.handler),
            );
            child_regions.extend(default_arm);
            true
        }
        NodeKind::Prim(op) => is_pure_total_prim(module, idx, nid, op),
        NodeKind::Apply { .. } | NodeKind::Theta { .. } | NodeKind::PortCall { .. } => false,
    }
}

fn is_pure_total_prim(module: &ZirModule, idx: &ModuleIndex, nid: NodeId, op: PrimOp) -> bool {
    use PrimOp as P;
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    match op {
        P::Add | P::Sub | P::Mul | P::Neg | P::Abs => true,
        P::Eq | P::Ne | P::Lt | P::Le | P::Gt | P::Ge => true,
        P::And | P::Or | P::Not | P::Xor => true,
        P::BitAnd | P::BitOr | P::BitXor | P::BitNot => true,
        P::TupleMake | P::TupleGet(_) | P::RecordMake | P::RecordGet(_) | P::RecordWith(_) => true,
        P::AtomWrap(_) | P::AtomTag | P::AtomPayload | P::AtomIs(_) | P::IsAnyAtom => true,
        P::ArrayMake | P::ArrayLen | P::ArrayPush | P::ArrayConcat => true,
        P::MapMake | P::MapSet | P::MapRemove | P::MapLen | P::MapContains => true,
        P::MapKeys | P::MapValues | P::MapImage => true,
        P::SetMake | P::SetInsert | P::SetRemove | P::SetContains | P::SetLen => true,
        P::SetUnion | P::SetInter | P::SetDiff | P::BytesLen | P::BytesConcat => true,
        P::RangeMake { .. } | P::RangeMakeOpen | P::RangeLen | P::RangeContains => true,
        P::SeqMake | P::SeqConcat | P::SeqOrderedValues => true,
        P::Div | P::Mod => inputs
            .get(1)
            .is_some_and(|&d| proved_nonzero_int(module, idx, d).is_some()),
        P::Reindex | P::Group | P::Discard | P::Classes => {
            idx.remap_of(module, nid)
                .is_some_and(|info| !info.may_collide)
                && inputs
                    .iter()
                    .skip(1)
                    .all(|&f| is_pure_total_lambda_val(module, idx, f))
        }
        P::Join3 => inputs
            .get(2)
            .and_then(|&fv| super::group_b2::const_i64(module, idx, fv))
            .is_some_and(|raw| {
                let f = decode_join3_flags(raw);
                f.lp != POLICY_ASSERT_EMPTY
                    && f.bp != POLICY_ASSERT_EMPTY
                    && f.rp != POLICY_ASSERT_EMPTY
                    && !f.has_handlers
            }),
        P::SeqSort => inputs
            .get(2)
            .is_none_or(|&kf| is_pure_total_lambda_val(module, idx, kf)),
        P::Pow | P::Shl | P::Shr | P::BytesMake | P::BytesGet | P::BytesSlice => false,
        P::ArrayGet | P::ArrayPop | P::ArraySet | P::ArraySlice => false,
        P::MapGet | P::MapInverse | P::RangeGet | P::RangeSlice => false,
        P::SeqSlice | P::SeqSliceByKey | P::SeqChunkBy | P::SeqRangeSummary => false,
        P::PrefixScan | P::JoinDiff | P::JoinNWay => false,
    }
}

/// Returns `true` iff `val` is a `Lambda` whose body is strictly pure and total.
pub(crate) fn is_pure_total_lambda_val(
    module: &ZirModule,
    idx: &ModuleIndex,
    val: ValueId,
) -> bool {
    lambda_body_of(module, idx, val).is_some_and(|body| is_pure_total_region(module, idx, body))
}

fn outputs_pure(module: &ZirModule, nid: NodeId) -> bool {
    module.node_outputs(nid).unwrap_or(&[]).iter().all(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Pure)
    })
}

/// Returns `true` iff `root` is pure total and none of its result types admit atoms.
pub(crate) fn region_cannot_fail(module: &ZirModule, idx: &ModuleIndex, root: RegionId) -> bool {
    is_pure_total_region(module, idx, root)
        && module.regions.get(root).is_some_and(|reg| {
            reg.results.iter().all(|&v| {
                static_failure_atom(module, idx, v).is_none()
                    && module
                        .edge_fact(v)
                        .is_some_and(|f| !type_admits_atom(&f.ty))
            })
        })
}

/// Enforces ALL 10 hard failure-bubbling boundaries of `design/03-02 §2.6` (Law 16).
pub(crate) fn is_hard_bubbling_boundary(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    input_idx: usize,
) -> bool {
    module.nodes.get(nid).is_none_or(|node| match node.kind {
        NodeKind::ElseHandle { .. }
        | NodeKind::Gamma { .. }
        | NodeKind::Lambda { .. }
        | NodeKind::Theta { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::Return
        | NodeKind::Const(_)
        | NodeKind::LoadParam { .. } => true,
        NodeKind::Apply { target } => apply_param_admits_atom(module, idx, nid, target, input_idx),
        NodeKind::Prim(op) => matches!(
            op,
            PrimOp::AtomIs(_)
                | PrimOp::IsAnyAtom
                | PrimOp::AtomTag
                | PrimOp::AtomPayload
                | PrimOp::AtomWrap(_)
                | PrimOp::Eq
                | PrimOp::Ne
                | PrimOp::TupleMake
                | PrimOp::RecordMake
                | PrimOp::RecordWith(_)
                | PrimOp::ArrayMake
                | PrimOp::ArrayPush
                | PrimOp::ArraySet
                | PrimOp::MapMake
                | PrimOp::MapSet
                | PrimOp::SetMake
                | PrimOp::SetInsert
                | PrimOp::SeqMake
                | PrimOp::BytesMake
                | PrimOp::RangeMake { .. }
                | PrimOp::RangeMakeOpen
                | PrimOp::And
                | PrimOp::Or
        ),
    })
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
