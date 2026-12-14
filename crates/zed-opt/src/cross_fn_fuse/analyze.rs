//! `O(V + E)` inter-procedural collection role classifier (`CollectionProducer`,
//! `CollectionConsumer`, `CollectionTransformer`) for [`super`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueOrigin, ZirModule};

use crate::inline_small::compute_recursive_funcs;
use crate::inline_small_clone::push_child_regions;
use crate::inline_small_else::build_special_func_mask;
use crate::wave_o8_util::compute_region_preorder_and_crypto;

use super::clone::collect_subtree_regions;
use super::role_scan::{
    is_collection_candidate_param, param_is_exclusively_consumed, value_is_fresh_collection,
};
use super::{CrossFnFuseConfig, CrossFnFuseStats};

/// Inter-procedural collection producer/consumer classification of a pure
/// non-recursive function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CollectionRole {
    /// Function is not a fusible collection producer or consumer.
    None,
    /// Returns a freshly-constructed collection built by a `Theta` `ArrayPush`
    /// stream (including guarded `for` / `loop` and range generators) or High-ZIR
    /// `Reindex` / `Discard` / `Group` / `PrefixScan`.
    CollectionProducer,
    /// Consumes collection parameter `param_idx` via a counted `0..p.len` `Theta`
    /// loop or High-ZIR combinator without returning a fresh fusible collection.
    CollectionConsumer {
        /// Zero-based function parameter index of the consumed collection.
        param_idx: u32,
    },
    /// Both consumes collection parameter `param_idx` and returns a freshly
    /// constructed collection (`Map`, `FilterMap`, `FlatMap`, `Reindex`, `Discard`).
    CollectionTransformer {
        /// Zero-based function parameter index of the consumed collection.
        param_idx: u32,
    },
}

impl CollectionRole {
    /// Returns `true` when this function produces a fresh collection result.
    #[must_use]
    pub const fn is_producer(self) -> bool {
        matches!(
            self,
            Self::CollectionProducer | Self::CollectionTransformer { .. }
        )
    }

    /// Returns `true` when this function consumes a collection parameter.
    #[must_use]
    pub const fn is_consumer(self) -> bool {
        matches!(
            self,
            Self::CollectionConsumer { .. } | Self::CollectionTransformer { .. }
        )
    }

    /// Returns the zero-based consumed collection parameter index, if any.
    #[must_use]
    pub const fn consumed_param(self) -> Option<u32> {
        match self {
            Self::CollectionConsumer { param_idx } | Self::CollectionTransformer { param_idx } => {
                Some(param_idx)
            }
            Self::None | Self::CollectionProducer => None,
        }
    }
}

pub(super) struct FuncAnalysis {
    pub(super) recursive: Vec<bool>,
    pub(super) cryptosafe: Vec<bool>,
    pub(super) cryptosafe_regions: Vec<bool>,
    pub(super) special_callee: Vec<bool>,
    pub(super) special_caller: Vec<bool>,
    pub(super) pure_body: Vec<bool>,
    pub(super) pure_clonable: Vec<bool>,
    pub(super) node_counts: Vec<usize>,
    pub(super) roles: Vec<CollectionRole>,
    pub(super) consumed_params: Vec<Vec<u32>>,
    pub(super) bottom_up_order: Vec<FuncId>,
}

/// Classifies every function in `module` into its [`CollectionRole`] in `O(V + E)`.
#[must_use]
pub fn classify_module_collection_roles(
    module: &ZirModule,
    cfg: &CrossFnFuseConfig,
) -> Vec<CollectionRole> {
    analyze_module_funcs(module, cfg).roles
}

pub(super) fn analyze_module_funcs(module: &ZirModule, cfg: &CrossFnFuseConfig) -> FuncAnalysis {
    let n = module.funcs.len();
    let recursive = compute_recursive_funcs(module);
    let (_, cryptosafe_regions) = compute_region_preorder_and_crypto(module);
    let mut cryptosafe = vec![false; n];
    for &fid in &module.cryptosafe_funcs {
        if fid.index() < n {
            cryptosafe[fid.index()] = true;
        }
    }
    let has_plans = !module.patch_plans.is_empty()
        || !module.splice_plans.is_empty()
        || module.has_par_fork_plans();
    let mut special_callee = build_special_func_mask(module);
    let mut special_caller = vec![has_plans; n];
    if has_plans {
        special_callee.fill(true);
    }
    for &fid in &module.memoized_funcs {
        if fid.index() < n {
            special_caller[fid.index()] = true;
        }
    }
    for imp in &module.foreign_imports {
        if imp.func.index() < n {
            special_caller[imp.func.index()] = true;
        }
    }
    for site in &module.ad_sites {
        if site.func.index() < n {
            special_caller[site.func.index()] = true;
        }
    }

    let bottom_up_order = compute_bottom_up_order(module, &recursive);
    let mut pure_body = vec![false; n];
    let mut pure_clonable = vec![false; n];
    let mut node_counts = vec![0usize; n];
    let mut roles = vec![CollectionRole::None; n];
    let mut consumed_params = vec![Vec::new(); n];

    for &fid in &bottom_up_order {
        let i = fid.index();
        if recursive[i] || cryptosafe[i] || special_callee[i] {
            continue;
        }
        let Some(body) = module.funcs.get(fid).map(|f| f.body) else {
            continue;
        };
        if let Some(nc) = check_pure_clonable_body(module, body, &pure_body) {
            pure_body[i] = true;
            node_counts[i] = nc;
            if nc <= cfg.max_callee_nodes {
                pure_clonable[i] = true;
                let (r, cp) = classify_func_body_role(module, body, &roles);
                roles[i] = r;
                consumed_params[i] = cp;
            }
        }
    }
    FuncAnalysis {
        recursive,
        cryptosafe,
        cryptosafe_regions,
        special_callee,
        special_caller,
        pure_body,
        pure_clonable,
        node_counts,
        roles,
        consumed_params,
        bottom_up_order,
    }
}

pub(super) fn refresh_func_summary(
    module: &ZirModule,
    fid: FuncId,
    cfg: &CrossFnFuseConfig,
    fa: &mut FuncAnalysis,
) {
    let i = fid.index();
    if i >= fa.roles.len() || fa.recursive[i] || fa.cryptosafe[i] || fa.special_callee[i] {
        return;
    }
    let Some(body) = module.funcs.get(fid).map(|f| f.body) else {
        return;
    };
    if let Some(nc) = check_pure_clonable_body(module, body, &fa.pure_body) {
        fa.pure_body[i] = true;
        fa.node_counts[i] = nc;
        fa.pure_clonable[i] = nc <= cfg.max_callee_nodes;
        if fa.pure_clonable[i] {
            let (r, cp) = classify_func_body_role(module, body, &fa.roles);
            fa.roles[i] = r;
            fa.consumed_params[i] = cp;
        } else {
            fa.roles[i] = CollectionRole::None;
            fa.consumed_params[i].clear();
        }
    } else {
        fa.pure_body[i] = false;
        fa.pure_clonable[i] = false;
        fa.roles[i] = CollectionRole::None;
        fa.consumed_params[i].clear();
    }
}

fn compute_bottom_up_order(module: &ZirModule, recursive: &[bool]) -> Vec<FuncId> {
    let n = module.funcs.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut work = Vec::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        let u = fid.index();
        if recursive[u] {
            continue;
        }
        work.clear();
        work.push(fdef.body);
        while let Some(rid) = work.pop() {
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = module.nodes.get(nid) {
                        if let NodeKind::Apply {
                            target: ApplyTarget::Direct(callee),
                        } = node.kind
                            && callee.index() < n
                            && !recursive[callee.index()]
                        {
                            adj[u].push(callee.index());
                        }
                        push_child_regions(module, node.kind, &mut work);
                    }
                }
            }
        }
    }
    let mut state = vec![0u8; n];
    let mut order = Vec::with_capacity(n);
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for start in 0..n {
        if recursive[start] || state[start] != 0 {
            continue;
        }
        state[start] = 1;
        stack.push((start, 0));
        while let Some((u, idx)) = stack.last_mut() {
            let u = *u;
            if *idx < adj[u].len() {
                let v = adj[u][*idx];
                *idx += 1;
                if state[v] == 0 {
                    state[v] = 1;
                    stack.push((v, 0));
                }
            } else {
                state[u] = 2;
                order.push(FuncId(u32::try_from(u).unwrap_or(0)));
                stack.pop();
            }
        }
    }
    order
}

fn is_impure_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::RtCompile
            | PrimOp::StoreOp
            | PrimOp::DbspApply
            | PrimOp::CodecApply
            | PrimOp::GrammarParse
            | PrimOp::GrammarSerialize
            | PrimOp::GrammarParseRecover
    )
}

fn check_pure_clonable_body(
    module: &ZirModule,
    body: RegionId,
    pure_callees: &[bool],
) -> Option<usize> {
    let mut count = 0usize;
    for rid in collect_subtree_regions(module, body) {
        let reg = module.regions.get(rid)?;
        for &nid in &reg.nodes {
            let kind = module.nodes.get(nid)?.kind;
            count += 1;
            match kind {
                NodeKind::Const(_)
                | NodeKind::LoadParam { .. }
                | NodeKind::Gamma { .. }
                | NodeKind::Theta { .. }
                | NodeKind::Lambda { .. }
                | NodeKind::ElseHandle { .. }
                | NodeKind::Return => {}
                NodeKind::Prim(op) if !is_impure_prim(op) => {}
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } if pure_callees.get(callee.index()).copied().unwrap_or(false) => {}
                _ => return None,
            }
        }
    }
    Some(count)
}

fn classify_func_body_role(
    module: &ZirModule,
    body: RegionId,
    callee_roles: &[CollectionRole],
) -> (CollectionRole, Vec<u32>) {
    let Some(reg) = module.regions.get(body) else {
        return (CollectionRole::None, Vec::new());
    };
    let produces = reg
        .results
        .first()
        .copied()
        .filter(|_| reg.results.len() == 1)
        .is_some_and(|ret| value_is_fresh_collection(module, ret, 0));

    let mut consumed = Vec::new();
    let regions = collect_subtree_regions(module, body);
    for (p_idx, &p_vid) in reg.params.iter().enumerate() {
        if is_collection_candidate_param(module, p_vid)
            && param_is_exclusively_consumed(module, body, &regions, p_idx, p_vid, callee_roles)
        {
            consumed.push(u32::try_from(p_idx).unwrap_or(0));
        }
    }
    let role = match (produces, consumed.first().copied()) {
        (true, Some(param_idx)) => CollectionRole::CollectionTransformer { param_idx },
        (true, None) => CollectionRole::CollectionProducer,
        (false, Some(param_idx)) => CollectionRole::CollectionConsumer { param_idx },
        (false, None) => CollectionRole::None,
    };
    (role, consumed)
}

#[expect(
    clippy::too_many_arguments,
    reason = "pulls sibling producer calls feeding other consumed parameter slots of a multi-input consumer"
)]
pub(super) fn pull_sibling_producers(
    module: &ZirModule,
    caller_fid: FuncId,
    rid: RegionId,
    cnid: NodeId,
    c_fid: FuncId,
    claimed: &FastHashSet<NodeId>,
    fa: &FuncAnalysis,
    cfg: &super::CrossFnFuseConfig,
    call_nodes: &mut Vec<NodeId>,
    estimated_growth: &mut usize,
) {
    let ins = module.node_inputs(cnid).unwrap_or(&[]);
    let c_idx = c_fid.index();
    let Some(slots) = fa.consumed_params.get(c_idx) else {
        return;
    };
    if slots.len() < 2 {
        return;
    }
    for &slot_u32 in slots {
        let Some(pnid) = ins
            .get(slot_u32 as usize)
            .and_then(|&v| module.values.get(v))
            .and_then(|d| match d.origin {
                ValueOrigin::NodeOutput { node, index: 0 } => Some(node),
                _ => None,
            })
        else {
            continue;
        };
        if call_nodes.contains(&pnid) || claimed.contains(&pnid) {
            continue;
        }
        let Some(p_fid) = module.nodes.get(pnid).and_then(|pnode| match pnode.kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(p_fid),
            } if pnode.region == rid => Some(p_fid),
            _ => None,
        }) else {
            continue;
        };
        let p_idx = p_fid.index();
        if p_idx >= fa.roles.len()
            || p_fid == caller_fid
            || fa.recursive[p_idx]
            || fa.cryptosafe[p_idx]
            || fa.special_callee[p_idx]
            || !fa.pure_clonable[p_idx]
            || !fa.roles[p_idx].is_producer()
            || fa.node_counts[p_idx] > cfg.max_callee_nodes
        {
            continue;
        }
        call_nodes.push(pnid);
        *estimated_growth += fa.node_counts[p_idx];
    }
}

pub(super) fn count_cryptosafe_caller_skips(
    module: &ZirModule,
    caller_fid: FuncId,
    fa: &FuncAnalysis,
    stats: &mut CrossFnFuseStats,
) {
    let Some(body) = module.funcs.get(caller_fid).map(|f| f.body) else {
        return;
    };
    for rid in collect_subtree_regions(module, body) {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                }) = module.nodes.get(nid).map(|n| n.kind)
                    && callee.index() < fa.roles.len()
                    && (fa.roles[callee.index()].is_producer()
                        || fa.roles[callee.index()].is_consumer()
                        || !fa.cryptosafe[callee.index()])
                {
                    stats.skipped_cryptosafe += 1;
                }
            }
        }
    }
}
