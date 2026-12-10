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
    ApplyTarget, ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ValueRepr, ZirModule, ZirType,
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

const REQ_HEAP: u8 = 1;
const REQ_UNBOXED: u8 = 2;

#[inline]
fn val_repr_of(module: &ZirModule, vid: ValueId) -> ValueRepr {
    module
        .edge_fact(vid)
        .map_or(ValueRepr::Mixed, EdgeFact::value_repr)
}

#[inline]
const fn req_bit(repr: ValueRepr) -> u8 {
    match repr {
        ValueRepr::HeapRc => REQ_HEAP,
        ValueRepr::UnboxedScalar => REQ_UNBOXED,
        ValueRepr::Mixed => 0,
    }
}

fn record_constrained(
    reqs: &mut [u8],
    module: &ZirModule,
    targets: &[ValueId],
    partners: &[ValueId],
) {
    for (&t, &p) in targets.iter().zip(partners.iter()) {
        if let Some(s) = reqs.get_mut(t.index()) {
            *s |= req_bit(val_repr_of(module, p));
        }
    }
}

fn record_indirect_apply_reqs(
    reqs: &mut [u8],
    module: &ZirModule,
    inputs: &[ValueId],
    outputs: &[ValueId],
) {
    let Some((&callee, args)) = inputs.split_first() else {
        return;
    };
    if let Some(ZirType::Function { params, .. }) = module.edge_fact(callee).map(|f| &f.ty) {
        for (&v, ty) in args.iter().zip(params) {
            if let Some(s) = reqs.get_mut(v.index()) {
                *s |= req_bit(ty.value_repr(None));
            }
        }
    }
    if let Some(ValueOrigin::NodeOutput { node: lam_nid, .. }) =
        module.values.get(callee).map(|v| v.origin)
        && let Some(NodeKind::Lambda {
            body, param_count, ..
        }) = module.nodes.get(lam_nid).map(|n| n.kind)
        && let Some(r) = module.regions.get(body)
    {
        record_constrained(
            reqs,
            module,
            args,
            r.params.get(..param_count as usize).unwrap_or(&[]),
        );
        record_constrained(reqs, module, &r.results, outputs);
    }
}

fn record_region_io(
    reqs: &mut [u8],
    module: &ZirModule,
    rid: RegionId,
    param_skip: usize,
    inputs: &[ValueId],
    outputs: &[ValueId],
) {
    if let Some(r) = module.regions.get(rid) {
        record_constrained(
            reqs,
            module,
            inputs,
            r.params.get(param_skip..).unwrap_or(&[]),
        );
        record_constrained(reqs, module, &r.results, outputs);
    }
}

fn record_node_boundary_reqs(
    reqs: &mut [u8],
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
) {
    match kind {
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            if let Some(f) = module.funcs.get(fid) {
                record_region_io(reqs, module, f.body, 0, inputs, outputs);
            }
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => {
            record_indirect_apply_reqs(reqs, module, inputs, outputs);
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => {
            record_region_io(reqs, module, body, param_count as usize, inputs, &[]);
        }
        NodeKind::Gamma { branches } => {
            let fwd = inputs.get(1..).unwrap_or(&[]);
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                record_region_io(reqs, module, br, 0, fwd, outputs);
            }
        }
        NodeKind::Theta { body } => {
            if let Some(r) = module.regions.get(body) {
                let carried = r.results.get(1..).unwrap_or(&[]);
                record_constrained(reqs, module, inputs, &r.params);
                record_constrained(reqs, module, carried, &r.params);
                record_constrained(reqs, module, carried, outputs);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            record_region_io(reqs, module, body, 0, inputs, outputs);
            let handlers = module
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .map(|a| a.handler)
                .chain(default_arm);
            for h_rid in handlers {
                record_region_io(reqs, module, h_rid, 1, inputs, outputs);
            }
        }
        NodeKind::ParBool { branches, .. } => {
            for &br in module.par_bool_branches(branches).unwrap_or(&[]) {
                record_region_io(reqs, module, br, 0, inputs, outputs);
            }
        }
        _ => {}
    }
}

/// Precomputes in `O(V + E)` the concrete boundary `ValueRepr` requirements
/// (`REQ_HEAP` / `REQ_UNBOXED`) imposed on every [`ValueId`], preventing
/// non-transitive `HeapRc ~ Mixed ~ UnboxedScalar` substitution mismatches.
pub(crate) fn build_boundary_repr_reqs(module: &ZirModule) -> Vec<u8> {
    let mut reqs = vec![0u8; module.values.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                let inputs = module.node_inputs(nid).unwrap_or(&[]);
                let outputs = module.node_outputs(nid).unwrap_or(&[]);
                record_node_boundary_reqs(&mut reqs, module, node.kind, inputs, outputs);
            }
        }
    }
    reqs
}

/// Returns `true` iff substituting `old_v` with `new_v` preserves all boundary
/// `ValueRepr` compatibility invariants recorded in `idx`.
#[inline]
pub(crate) fn subst_preserves_boundary_repr(
    module: &ZirModule,
    idx: &ModuleIndex,
    old_v: ValueId,
    new_v: ValueId,
) -> bool {
    let reqs = idx.boundary_reqs(old_v);
    match val_repr_of(module, new_v) {
        ValueRepr::Mixed => true,
        ValueRepr::UnboxedScalar => (reqs & REQ_HEAP) == 0,
        ValueRepr::HeapRc => (reqs & REQ_UNBOXED) == 0,
    }
}

/// Checks whether inlining region `rid` with argument slice `args` into `outputs`
/// preserves every boundary `ValueRepr` invariant for `outputs`.
pub(crate) fn region_inline_preserves_boundary_repr(
    module: &ZirModule,
    idx: &ModuleIndex,
    rid: RegionId,
    args: &[ValueId],
    outputs: &[ValueId],
) -> bool {
    let Some(reg) = module.regions.get(rid) else {
        return false;
    };
    outputs.iter().zip(reg.results.iter()).all(|(&ov, &rv)| {
        let actual = match module.values.get(rv).map(|v| v.origin) {
            Some(ValueOrigin::RegionParam { region, index }) if region == rid => {
                args.get(index as usize).copied().unwrap_or(rv)
            }
            _ => rv,
        };
        subst_preserves_boundary_repr(module, idx, ov, actual)
    })
}
