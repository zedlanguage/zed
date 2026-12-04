//! Iterative `O(V + E)` state-type queries, callable/SCC indexing, region
//! post-order, and `LoadParam` canonicalization helpers for
//! [`super::validate_port_linearity`].

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, SccResult, tarjan_scc};

use crate::facts::ZirType;
use crate::ir::{ApplyTarget, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};
use crate::validate::for_each_child_region;

/// Returns `true` iff `ty` contains [`ZirType::State`] anywhere inside its
/// type tree (iteratively, covering `Function`, `Union`, `Tuple`, `Record`,
/// `Array`, `Map`, `Set`, and `Range`).
pub(super) fn type_has_state(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::State(_) => return true,
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            ZirType::Function { params, results } => {
                stack.extend(params.iter());
                stack.extend(results.iter());
            }
            ZirType::Unknown
            | ZirType::Unit
            | ZirType::Bool
            | ZirType::Int
            | ZirType::Rat
            | ZirType::F64
            | ZirType::F32
            | ZirType::Str
            | ZirType::Bytes
            | ZirType::Atom(_) => {}
        }
    }
    false
}

/// Returns `true` iff a runtime value of type `ty` is directly a linear state
/// token or a [`ZirType::Union`] containing a linear state token.
pub(super) fn is_state_value_ty(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::State(_) => return true,
            ZirType::Union(elems) => stack.extend(elems.iter()),
            _ => {}
        }
    }
    false
}

/// Returns `true` iff `ty` is a concrete non-state type (neither `Unknown` nor
/// a direct/`Union`-wrapped `State(_)`).
pub(super) fn is_concrete_non_state(ty: &ZirType) -> bool {
    !matches!(ty, ZirType::Unknown) && !is_state_value_ty(ty)
}

/// Returns `true` iff `union_ty` is a [`ZirType::Union`] mixing `State(_)` with
/// concrete non-state members and explicitly containing `member_ty`.
pub(super) fn mixed_state_union_contains(union_ty: &ZirType, member_ty: &ZirType) -> bool {
    if !matches!(union_ty, ZirType::Union(_)) || !is_state_value_ty(union_ty) {
        return false;
    }
    let mut stack = vec![union_ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Union(elems) => stack.extend(elems.iter()),
            other if other == member_ty => return true,
            _ => {}
        }
    }
    false
}

/// Returns `true` when transferring between `a` and `b` is a legal heterogeneous
/// union injection/projection (`T <-> Union([..., T, State(_)])`) that must not
/// poison `T` as a linear state token.
pub(super) fn is_mixed_union_bridge(a: &ZirType, b: &ZirType) -> bool {
    (is_concrete_non_state(a) && mixed_state_union_contains(b, a))
        || (is_concrete_non_state(b) && mixed_state_union_contains(a, b))
}

/// Resolves an indirect callee [`ValueId`] to its statically identifiable
/// [`NodeKind::Lambda`] node, matching `validate_arity::check_apply`.
pub(super) fn resolve_known_lambda(
    m: &ZirModule,
    callee: ValueId,
) -> Option<(NodeId, RegionId, u32, u32)> {
    let vdef = m.values.get(callee)?;
    let ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return None;
    };
    let NodeKind::Lambda {
        body,
        param_count,
        result_count,
    } = m.nodes.get(node)?.kind
    else {
        return None;
    };
    Some((node, body, param_count, result_count))
}

/// Metadata for one callable unit (either a top-level function or a `Lambda`).
#[derive(Clone, Copy)]
pub(super) struct CallableInfo {
    pub(super) body: RegionId,
    pub(super) call_param_count: usize,
    pub(super) result_count: usize,
    pub(super) owner_lambda: Option<NodeId>,
}

/// Module-wide `O(V + E)` callable index and Tarjan SCC call-graph order.
pub(super) struct CallableIndex {
    pub(super) callables: Vec<CallableInfo>,
    pub(super) lambda_callable: Vec<u32>,
    pub(super) region_lambda_cap_off: Vec<Option<usize>>,
    pub(super) callable_regions: Vec<Vec<RegionId>>,
    pub(super) sccs: SccResult,
}

impl CallableIndex {
    /// Builds the callable index, per-callable post-order region lists, and
    /// reverse-topological Tarjan SCCs in strictly `O(V + E)` time.
    pub(super) fn build(m: &ZirModule, roots: &[RegionId]) -> Self {
        let mut callables = Vec::with_capacity(m.funcs.len());
        for f in m.funcs.as_slice() {
            let reg = &m.regions.as_slice()[f.body.index()];
            callables.push(CallableInfo {
                body: f.body,
                call_param_count: reg.params.len(),
                result_count: reg.results.len(),
                owner_lambda: None,
            });
        }
        let mut lambda_callable = vec![u32::MAX; m.nodes.len()];
        let mut region_lambda_cap_off = vec![None; m.regions.len()];
        for (nid, node) in m.nodes.iter_enumerated() {
            if let NodeKind::Lambda {
                body,
                param_count,
                result_count,
            } = node.kind
            {
                let cid = u32::try_from(callables.len()).unwrap_or(u32::MAX);
                lambda_callable[nid.index()] = cid;
                region_lambda_cap_off[body.index()] = Some(param_count as usize);
                callables.push(CallableInfo {
                    body,
                    call_param_count: param_count as usize,
                    result_count: result_count as usize,
                    owner_lambda: Some(nid),
                });
            }
        }
        let mut callable_regions = Vec::with_capacity(callables.len());
        for info in &callables {
            callable_regions.push(collect_callable_regions(m, info.body));
        }
        let _ = roots;
        let sccs = build_callable_sccs(m, &callables, &callable_regions, &lambda_callable);
        Self {
            callables,
            lambda_callable,
            region_lambda_cap_off,
            callable_regions,
            sccs,
        }
    }

    /// Returns `true` strictly for capture parameters (`index >= param_count`)
    /// of a `RegionKind::Lambda` body, and `false` for call parameters
    /// (`index < param_count`) and all non-lambda values.
    pub(super) fn is_lambda_capture_val(&self, m: &ZirModule, vid: ValueId) -> bool {
        let Some(vdef) = m.values.get(vid) else {
            return false;
        };
        let ValueOrigin::RegionParam { region, index } = vdef.origin else {
            return false;
        };
        self.region_lambda_cap_off
            .get(region.index())
            .copied()
            .flatten()
            .is_some_and(|cap_off| (index as usize) >= cap_off)
    }

    /// Resolves `Apply { target }` to its target callable index when statically known.
    pub(super) fn resolve_apply_callable(
        &self,
        m: &ZirModule,
        target: ApplyTarget,
        ins: &[ValueId],
    ) -> Option<usize> {
        match target {
            ApplyTarget::Direct(fid) => Some(fid.index()),
            ApplyTarget::Indirect => {
                let (lam_nid, ..) = resolve_known_lambda(m, *ins.first()?)?;
                let cid = *self.lambda_callable.get(lam_nid.index())?;
                (cid != u32::MAX).then_some(cid as usize)
            }
        }
    }
}

fn collect_callable_regions(m: &ZirModule, body: RegionId) -> Vec<RegionId> {
    let mut post = Vec::new();
    let mut stack = vec![(body, false)];
    while let Some((rid, expanded)) = stack.pop() {
        if expanded {
            post.push(rid);
            continue;
        }
        stack.push((rid, true));
        let start = stack.len();
        for &nid in &m.regions.as_slice()[rid.index()].nodes {
            let kind = m.nodes.as_slice()[nid.index()].kind;
            if matches!(kind, NodeKind::Lambda { .. }) {
                continue;
            }
            let _ = for_each_child_region(m, kind, |child, _| {
                stack.push((child, false));
                Ok(())
            });
        }
        stack[start..].reverse();
    }
    post
}

fn build_callable_sccs(
    m: &ZirModule,
    callables: &[CallableInfo],
    callable_regions: &[Vec<RegionId>],
    lambda_callable: &[u32],
) -> SccResult {
    let mut gb = DiGraphBuilder::new();
    for _ in 0..callables.len() {
        let _ = gb.add_node();
    }
    for (cid, regs) in callable_regions.iter().enumerate() {
        let src = DsNodeId(u32::try_from(cid).unwrap_or(u32::MAX));
        for &rid in regs {
            for &nid in &m.regions.as_slice()[rid.index()].nodes {
                let ins = m.node_inputs(nid).unwrap_or(&[]);
                match m.nodes.as_slice()[nid.index()].kind {
                    NodeKind::Lambda { .. } => {
                        let dst = lambda_callable[nid.index()];
                        if dst != u32::MAX {
                            gb.add_edge(src, DsNodeId(dst));
                        }
                    }
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(fid),
                    } => {
                        gb.add_edge(src, DsNodeId(fid.0));
                    }
                    NodeKind::Apply {
                        target: ApplyTarget::Indirect,
                    } => {
                        if let Some(&callee) = ins.first()
                            && let Some((lam_nid, ..)) = resolve_known_lambda(m, callee)
                        {
                            let dst = lambda_callable[lam_nid.index()];
                            if dst != u32::MAX {
                                gb.add_edge(src, DsNodeId(dst));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    tarjan_scc(&gb.build())
}

pub(super) fn compute_region_postorder(
    module: &ZirModule,
    root_regions: &[RegionId],
) -> Vec<RegionId> {
    let mut post = Vec::with_capacity(module.regions.len());
    let mut stack: Vec<(RegionId, bool)> = root_regions.iter().rev().map(|&r| (r, false)).collect();
    while let Some((rid, expanded)) = stack.pop() {
        if expanded {
            post.push(rid);
            continue;
        }
        stack.push((rid, true));
        let start = stack.len();
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            let kind = module.nodes.as_slice()[nid.index()].kind;
            let _ = for_each_child_region(module, kind, |child, _| {
                stack.push((child, false));
                Ok(())
            });
        }
        stack[start..].reverse();
    }
    post
}

pub(super) fn canon_val(module: &ZirModule, vid: ValueId) -> ValueId {
    if let Some(vdef) = module.values.get(vid)
        && let ValueOrigin::NodeOutput { node, .. } = vdef.origin
        && let Some(n) = module.nodes.get(node)
        && let NodeKind::LoadParam { index } = n.kind
        && let Some(&pv) = module
            .regions
            .get(n.region)
            .and_then(|r| r.params.get(index as usize))
    {
        return pv;
    }
    vid
}
