//! `O(V + E)` pre-indexed `O(1)` restitution-preservation guard for direct-call
//! ZIR inliners (`inline_leaf` and `inline_small`, §2.4.1).
//!
//! Preserves `zed_fn_*_rest` direct call boundaries at Shape 1 (`ElseBody` root)
//! and Shape 2 (2-branch `Gamma` `AtomIs(_)` / `IsAnyAtom` tag-guard source)
//! call sites whenever inlining a `Gamma`-branching fallible callee would lift a
//! non-restitutable node to the root and force a COW-destroying Perceus `Dup` on
//! a non-local RC argument, while still permitting thin pass-through wrappers
//! (`Apply(Direct(_))`, `Prim(ArraySet | ArrayPop)`) to inline cleanly.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::inline_small_clone::resolve_subst;

fn unwrap_bool_not(module: &ZirModule, mut vid: ValueId) -> ValueId {
    for _ in 0..16 {
        let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
            module.values.get(vid).map(|d| d.origin)
        else {
            break;
        };
        if module
            .nodes
            .get(node)
            .is_some_and(|n| n.kind == NodeKind::Prim(PrimOp::Not))
            && let Some(&inner) = module.node_inputs(node).and_then(|ins| ins.first())
        {
            vid = inner;
        } else {
            break;
        }
    }
    vid
}

fn extract_gamma_tag_guard_source(
    module: &ZirModule,
    gamma_region: RegionId,
    gamma_nid: NodeId,
    branches: IdSpan,
) -> Option<NodeId> {
    if module.gamma_branches(branches).map_or(0, <[RegionId]>::len) != 2 {
        return None;
    }
    let sel_vid = module.node_inputs(gamma_nid)?.first().copied()?;
    let test_vid = unwrap_bool_not(module, sel_vid);
    let ValueOrigin::NodeOutput {
        node: test_nid,
        index: 0,
    } = module.values.get(test_vid)?.origin
    else {
        return None;
    };
    let test_node = module.nodes.get(test_nid)?;
    if !matches!(
        test_node.kind,
        NodeKind::Prim(PrimOp::AtomIs(_) | PrimOp::IsAnyAtom)
    ) {
        return None;
    }
    let scrutinee = *module.node_inputs(test_nid)?.first()?;
    let scrut_def = module.values.get(scrutinee)?;
    let ValueOrigin::NodeOutput {
        node: source_node,
        index: 0,
    } = scrut_def.origin
    else {
        return None;
    };
    (scrut_def.region == gamma_region
        && module
            .nodes
            .get(source_node)
            .is_some_and(|n| n.region == gamma_region))
    .then_some(source_node)
}

/// Pre-indexes every Shape 2 (2-branch `Gamma` `AtomIs(_)` / `IsAnyAtom`
/// tag-guard) source node owned by `rid` in `O(|nodes|)` time (`0` allocations
/// when `rid` contains no tag-guard `Gamma`).
pub(crate) fn collect_region_gamma_guard_sources(
    module: &ZirModule,
    rid: RegionId,
    nodes: &[NodeId],
) -> FastHashSet<NodeId> {
    let mut out = FastHashSet::default();
    for &nid in nodes {
        if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind)
            && let Some(src_nid) = extract_gamma_tag_guard_source(module, rid, nid, branches)
        {
            out.insert(src_nid);
        }
    }
    out
}

/// Returns `true` iff `call_nid` produces the sole result of an `ElseBody` region.
pub(crate) fn is_shape1_else_body_root(
    module: &ZirModule,
    caller_rid: RegionId,
    call_nid: NodeId,
) -> bool {
    let Some(reg) = module.regions.get(caller_rid) else {
        return false;
    };
    if reg.kind != RegionKind::ElseBody || reg.results.len() != 1 {
        return false;
    }
    module.values.get(reg.results[0]).is_some_and(|def| {
        def.region == caller_rid
            && def.origin
                == ValueOrigin::NodeOutput {
                    node: call_nid,
                    index: 0,
                }
    })
}

/// Returns `true` iff `ty` may dynamically carry an atom value (`Atom(_)`,
/// `Unknown`, or a `Union` containing one).
pub(crate) fn zir_type_may_carry_atom(ty: &ZirType) -> bool {
    match ty {
        ZirType::Atom(_) | ZirType::Unknown => true,
        ZirType::Union(arms) => {
            let mut stack: Vec<&ZirType> = arms.iter().collect();
            while let Some(cur) = stack.pop() {
                match cur {
                    ZirType::Atom(_) | ZirType::Unknown => return true,
                    ZirType::Union(nested) => stack.extend(nested.iter()),
                    _ => {}
                }
            }
            false
        }
        _ => false,
    }
}

/// Returns `true` iff `callee_body` yields output `0` of a local direct `Apply`
/// or restitutable built-in primitive (`ArraySet` | `ArrayPop`).
pub(crate) fn is_restitutable_passthrough_callee(
    module: &ZirModule,
    callee_body: RegionId,
) -> bool {
    let Some(callee_reg) = module.regions.get(callee_body) else {
        return false;
    };
    let [res0] = callee_reg.results.as_slice() else {
        return false;
    };
    let Some(def) = module.values.get(*res0) else {
        return false;
    };
    let ValueOrigin::NodeOutput {
        node: res_nid,
        index: 0,
    } = def.origin
    else {
        return false;
    };
    def.region == callee_body
        && module.nodes.get(res_nid).is_some_and(|n| {
            n.region == callee_body
                && matches!(
                    n.kind,
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(_),
                    } | NodeKind::Prim(PrimOp::ArraySet | PrimOp::ArrayPop)
                )
        })
}

/// Returns `true` iff `call_inputs` contains at least one RC-tracked argument
/// (`EdgeFact::needs_rc`) that is not a local `ValueOrigin::NodeOutput` in `caller_rid`.
pub(crate) fn has_non_local_rc_arg(
    module: &ZirModule,
    caller_rid: RegionId,
    call_inputs: &[ValueId],
) -> bool {
    call_inputs.iter().copied().any(|arg| {
        module.edge_fact(arg).is_some_and(EdgeFact::needs_rc)
            && !module.values.get(arg).is_some_and(|def| {
                def.region == caller_rid && matches!(def.origin, ValueOrigin::NodeOutput { .. })
            })
    })
}

/// Returns `true` iff inlining `call_nid` into `caller_rid` would destroy an
/// eligible Shape 1 (`ElseBody`) or Shape 2 (`Gamma` tag-guard) restitution boundary.
pub(crate) fn breaks_call_restitution(
    module: &ZirModule,
    caller_rid: RegionId,
    call_nid: NodeId,
    callee_body: RegionId,
    call_inputs: &[ValueId],
    call_outputs: &[ValueId],
    gamma_guard_sources: &FastHashSet<NodeId>,
) -> bool {
    if !is_shape1_else_body_root(module, caller_rid, call_nid)
        && !gamma_guard_sources.contains(&call_nid)
    {
        return false;
    }
    if is_restitutable_passthrough_callee(module, callee_body) {
        return false;
    }
    let [out0] = call_outputs else {
        return false;
    };
    if !module
        .edge_fact(*out0)
        .is_some_and(|f| zir_type_may_carry_atom(&f.ty))
    {
        return false;
    }
    has_non_local_rc_arg(module, caller_rid, call_inputs)
}

/// Substitution-aware wrapper around [`breaks_call_restitution`] for `inline_small`.
pub(crate) fn breaks_call_restitution_with_subst(
    module: &ZirModule,
    caller_rid: RegionId,
    call_nid: NodeId,
    callee_fid: FuncId,
    gamma_guard_sources: &FastHashSet<NodeId>,
    subst: &FastHashMap<ValueId, ValueId>,
) -> bool {
    if !is_shape1_else_body_root(module, caller_rid, call_nid)
        && !gamma_guard_sources.contains(&call_nid)
    {
        return false;
    }
    let Some(callee_body) = module.funcs.get(callee_fid).map(|f| f.body) else {
        return false;
    };
    let call_inputs: Vec<ValueId> = module
        .node_inputs(call_nid)
        .unwrap_or(&[])
        .iter()
        .map(|&v| resolve_subst(subst, v))
        .collect();
    let call_outputs = module.node_outputs(call_nid).unwrap_or(&[]);
    breaks_call_restitution(
        module,
        caller_rid,
        call_nid,
        callee_body,
        &call_inputs,
        call_outputs,
        gamma_guard_sources,
    )
}

#[cfg(test)]
#[path = "inline_restitute_guard_tests.rs"]
mod tests;
