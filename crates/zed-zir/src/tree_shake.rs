//! Post-specialization iterative `O(V + E)` interprocedural IR tree-shaking for
//! [`ZirModule`] (`R9-04b/tree-shake-zir-core`, `design/05-01 §1.11`).
//!
//! Traces all functions transitively reachable from an explicit root set
//! ([`TreeShakeRoots::EntryAndExported`] or [`TreeShakeRoots::Explicit`]) across
//! every nested RVSDG region (`Lambda`, `Gamma`, `Theta`, `ElseHandle`,
//! `ParBool`, `ParFork`, `DagSchedule`) and dynamic-patch `update_lambda`
//! handles, then densely compacts and remaps all arenas, flat pools, parallel
//! tables, and attached plans while preserving [`crate::validate_module`],
//! [`crate::alpha_hash_module`], and Perceus RC balance.

#![forbid(unsafe_code)]

mod meta;
mod rebuild;
mod tables;

use zed_ds::Id;

use crate::error::ZirError;
use crate::ir::{ApplyTarget, FuncId, IdSpan, NodeKind, RegionId, ZirModule};
use crate::patch_dynamic::DynamicPatchSpec;
use crate::rc_insert::{ModuleRcPlan, RcPlanError, plan_module_rc};
use crate::rc_verify::verify_rc_balance;

use self::rebuild::rebuild_shaken_module;

/// Root-set selection policy for post-specialization IR tree-shaking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeShakeRoots {
    /// Retain `module.entry` (when present) and every `FuncDef` with `exported == true`.
    ///
    /// Handles executables (`entry` + optional exports), libraries (`entry == None`,
    /// exported API functions only), and mixed modules uniformly.
    EntryAndExported,
    /// Retain strictly the caller-specified root [`FuncId`] list.
    ///
    /// Fails closed with [`ZirError::FuncOutOfBounds`] if any root handle is out of bounds.
    Explicit(Vec<FuncId>),
}

impl TreeShakeRoots {
    /// Returns the default root policy keeping `module.entry` and all exported functions.
    #[inline]
    #[must_use]
    pub const fn entry_and_exported() -> Self {
        Self::EntryAndExported
    }

    /// Constructs an explicit root policy retaining strictly `roots` and their callees.
    #[inline]
    #[must_use]
    pub const fn explicit(roots: Vec<FuncId>) -> Self {
        Self::Explicit(roots)
    }
}

/// Compaction statistics and dense `FuncId` remapping returned by [`tree_shake_module`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeShakeStats {
    /// Total functions present in the input module before shaking.
    pub funcs_before: usize,
    /// Total live functions retained after shaking.
    pub funcs_after: usize,
    /// Number of unreachable functions eliminated (`funcs_before - funcs_after`).
    pub funcs_removed: usize,
    /// Number of unreachable regions eliminated.
    pub regions_removed: usize,
    /// Number of unreachable RVSDG nodes eliminated.
    pub nodes_removed: usize,
    /// Dense remapping indexed by original `FuncId::index()` (`None` when pruned).
    pub func_remap: Vec<Option<FuncId>>,
}

impl TreeShakeStats {
    /// Returns `true` iff original function `func` survived tree-shaking (`O(1)`, zero-alloc).
    #[inline]
    #[must_use]
    pub fn is_reachable(&self, func: FuncId) -> bool {
        self.func_remap
            .get(func.index())
            .is_some_and(Option::is_some)
    }

    /// Returns the dense remapped [`FuncId`] for original `func`, or `None` if pruned (`O(1)`).
    #[inline]
    #[must_use]
    pub fn remapped_func(&self, func: FuncId) -> Option<FuncId> {
        self.func_remap.get(func.index()).copied().flatten()
    }
}

/// Internal reachability bit-vectors computed in one iterative `O(V + E)` pass.
pub(super) struct Reachability {
    pub(super) funcs: Vec<bool>,
    pub(super) regions: Vec<bool>,
    pub(super) nodes: Vec<bool>,
    pub(super) live_funcs: usize,
    pub(super) live_regions: usize,
    pub(super) live_nodes: usize,
}

/// Computes which functions in `module` are transitively reachable from `roots`
/// using a strictly iterative `O(V + E)` worklist (zero native recursion).
///
/// Traces direct calls (`ApplyTarget::Direct`) inside every reachable function
/// and all nested structured regions (`Lambda`, `Gamma`, `Theta`, `ElseHandle`,
/// `ParBool`, `ParFork`, `DagSchedule`), as well as `update_lambda` handles on
/// reachable dynamic `PatchPlan` / `SplicePlan` descriptors.
pub fn compute_reachable_funcs(
    module: &ZirModule,
    roots: &TreeShakeRoots,
) -> Result<Vec<bool>, ZirError> {
    let reach = compute_reachability(module, roots)?;
    Ok(reach.funcs)
}

/// Eliminates unreachable functions, regions, nodes, values, constants, and
/// dead metadata from `module`, returning a strictly valid densely-remapped
/// [`ZirModule`] together with [`TreeShakeStats`].
///
/// Uses an identity fast path when all functions, regions, and nodes are
/// reachable (`funcs_removed == 0`), avoiding arena reconstruction.
pub fn tree_shake_module(
    module: &ZirModule,
    roots: &TreeShakeRoots,
) -> Result<(ZirModule, TreeShakeStats), ZirError> {
    let reach = compute_reachability(module, roots)?;
    let funcs_before = module.funcs.len();
    if reach.live_funcs == funcs_before
        && reach.live_regions == module.regions.len()
        && reach.live_nodes == module.nodes.len()
    {
        let mut func_remap = Vec::with_capacity(funcs_before);
        for (fid, _) in module.funcs.iter_enumerated() {
            func_remap.push(Some(fid));
        }
        let stats = TreeShakeStats {
            funcs_before,
            funcs_after: funcs_before,
            funcs_removed: 0,
            regions_removed: 0,
            nodes_removed: 0,
            func_remap,
        };
        return Ok((module.clone(), stats));
    }
    rebuild_shaken_module(module, &reach)
}

/// Runs [`tree_shake_module`], re-plans exact Perceus reference counting via
/// [`plan_module_rc`], and independently verifies RC balance via
/// [`verify_rc_balance`] on the compacted module.
pub fn tree_shake_with_rc(
    module: &ZirModule,
    roots: &TreeShakeRoots,
) -> Result<(ZirModule, ModuleRcPlan, TreeShakeStats), ZirError> {
    let (shaken, stats) = tree_shake_module(module, roots)?;
    let rc_plan = plan_module_rc(&shaken).map_err(map_rc_error)?;
    verify_rc_balance(&shaken, &rc_plan).map_err(map_rc_error)?;
    Ok((shaken, rc_plan, stats))
}

fn map_rc_error(err: RcPlanError) -> ZirError {
    match err {
        RcPlanError::InvalidZir(zir_err) => zir_err,
        other => ZirError::InvalidAttachedPlan {
            kind: "rc_plan",
            index: 0,
            detail: other.to_string(),
        },
    }
}

fn compute_reachability(
    module: &ZirModule,
    roots: &TreeShakeRoots,
) -> Result<Reachability, ZirError> {
    check_table_invariants(module)?;
    let f_count = module.funcs.len();
    let r_count = module.regions.len();
    let n_count = module.nodes.len();

    let mut reach = Reachability {
        funcs: vec![false; f_count],
        regions: vec![false; r_count],
        nodes: vec![false; n_count],
        live_funcs: 0,
        live_regions: 0,
        live_nodes: 0,
    };
    let mut func_queue: Vec<FuncId> = Vec::new();
    seed_root_funcs(module, roots, &mut reach, &mut func_queue)?;
    let patch_callees = build_region_patch_callees(module)?;
    let extra_callees = build_extra_callees(module)?;

    let mut region_stack: Vec<RegionId> = Vec::new();
    while let Some(fid) = func_queue.pop() {
        let fdef = module.funcs.get(fid).ok_or(ZirError::FuncOutOfBounds {
            func: fid,
            count: f_count,
        })?;
        if let Some(callees) = extra_callees.get(fid.index()) {
            for &cfid in callees {
                enqueue_func(cfid, f_count, &mut reach, &mut func_queue)?;
            }
        }
        region_stack.push(fdef.body);
        walk_region_worklist(
            module,
            &patch_callees,
            &mut reach,
            &mut region_stack,
            &mut func_queue,
        )?;
    }
    Ok(reach)
}

fn check_table_invariants(module: &ZirModule) -> Result<(), ZirError> {
    if module.edge_facts.len() != module.values.len() {
        return Err(ZirError::EdgeFactTableMismatch {
            values: module.values.len(),
            facts: module.edge_facts.len(),
        });
    }
    if module.node_spans.len() != module.nodes.len() {
        return Err(ZirError::NodeSpanTableMismatch {
            nodes: module.nodes.len(),
            spans: module.node_spans.len(),
        });
    }
    if let Some(entry) = module.entry
        && entry.index() >= module.funcs.len()
    {
        return Err(ZirError::FuncOutOfBounds {
            func: entry,
            count: module.funcs.len(),
        });
    }
    Ok(())
}

fn seed_root_funcs(
    module: &ZirModule,
    roots: &TreeShakeRoots,
    reach: &mut Reachability,
    func_queue: &mut Vec<FuncId>,
) -> Result<(), ZirError> {
    match roots {
        TreeShakeRoots::EntryAndExported => {
            if let Some(entry) = module.entry {
                enqueue_func(entry, module.funcs.len(), reach, func_queue)?;
            }
            for (fid, fdef) in module.funcs.iter_enumerated() {
                if fdef.exported {
                    enqueue_func(fid, module.funcs.len(), reach, func_queue)?;
                }
            }
            for exp in &module.c_exports {
                enqueue_func(exp.func, module.funcs.len(), reach, func_queue)?;
            }
        }
        TreeShakeRoots::Explicit(explicit_roots) => {
            for &fid in explicit_roots {
                enqueue_func(fid, module.funcs.len(), reach, func_queue)?;
            }
        }
    }
    Ok(())
}

fn enqueue_func(
    fid: FuncId,
    func_count: usize,
    reach: &mut Reachability,
    func_queue: &mut Vec<FuncId>,
) -> Result<(), ZirError> {
    let slot = reach
        .funcs
        .get_mut(fid.index())
        .ok_or(ZirError::FuncOutOfBounds {
            func: fid,
            count: func_count,
        })?;
    if !*slot {
        *slot = true;
        reach.live_funcs += 1;
        func_queue.push(fid);
    }
    Ok(())
}

fn build_extra_callees(module: &ZirModule) -> Result<Vec<Vec<FuncId>>, ZirError> {
    let has_pending_ad = module.ad_sites.iter().any(|s| !s.lowered);
    if module.tier_variants.is_empty() && !has_pending_ad {
        return Ok(Vec::new());
    }
    let f_count = module.funcs.len();
    let mut by_base = vec![Vec::new(); f_count];
    for tv in &module.tier_variants {
        if tv.base_func.index() >= f_count {
            return Err(ZirError::FuncOutOfBounds {
                func: tv.base_func,
                count: f_count,
            });
        }
        if tv.variant_func.index() >= f_count {
            return Err(ZirError::FuncOutOfBounds {
                func: tv.variant_func,
                count: f_count,
            });
        }
        by_base[tv.base_func.index()].push(tv.variant_func);
    }
    for site in &module.ad_sites {
        if !site.lowered
            && let Some(slot) = by_base.get_mut(site.func.index())
        {
            slot.push(site.primal_func);
        }
    }
    Ok(by_base)
}

fn build_region_patch_callees(module: &ZirModule) -> Result<Vec<Vec<FuncId>>, ZirError> {
    let mut by_region: Vec<Vec<FuncId>> = Vec::new();
    for plan in &module.patch_plans {
        if let Some(spec) = &plan.dynamic_delta {
            record_dynamic_patch_callee(module, spec, &mut by_region)?;
        }
    }
    for plan in &module.splice_plans {
        if let Some(spec) = &plan.inner.dynamic_delta {
            record_dynamic_patch_callee(module, spec, &mut by_region)?;
        }
    }
    Ok(by_region)
}

fn record_dynamic_patch_callee(
    module: &ZirModule,
    spec: &DynamicPatchSpec,
    by_region: &mut Vec<Vec<FuncId>>,
) -> Result<(), ZirError> {
    let val_count = module.values.len();
    let def = module
        .values
        .get(spec.delta_src)
        .ok_or(ZirError::ValueOutOfBounds {
            value: spec.delta_src,
            count: val_count,
        })?;
    if let Some(base) = spec.base_version_edge
        && base.index() >= val_count
    {
        return Err(ZirError::ValueOutOfBounds {
            value: base,
            count: val_count,
        });
    }
    if let Some(post) = spec.post_version_edge
        && post.index() >= val_count
    {
        return Err(ZirError::ValueOutOfBounds {
            value: post,
            count: val_count,
        });
    }
    if let Some(callee) = spec.update_lambda {
        if callee.index() >= module.funcs.len() {
            return Err(ZirError::FuncOutOfBounds {
                func: callee,
                count: module.funcs.len(),
            });
        }
        let r_idx = def.region.index();
        if r_idx >= module.regions.len() {
            return Err(ZirError::RegionOutOfBounds {
                region: def.region,
                count: module.regions.len(),
            });
        }
        if by_region.is_empty() {
            by_region.resize_with(module.regions.len(), Vec::new);
        }
        by_region[r_idx].push(callee);
    }
    Ok(())
}

fn walk_region_worklist(
    module: &ZirModule,
    patch_callees: &[Vec<FuncId>],
    reach: &mut Reachability,
    region_stack: &mut Vec<RegionId>,
    func_queue: &mut Vec<FuncId>,
) -> Result<(), ZirError> {
    let f_count = module.funcs.len();
    let r_count = module.regions.len();
    let n_count = module.nodes.len();

    while let Some(rid) = region_stack.pop() {
        let reg = module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
            region: rid,
            count: r_count,
        })?;
        if reach.regions[rid.index()] {
            continue;
        }
        reach.regions[rid.index()] = true;
        reach.live_regions += 1;

        if let Some(callees) = patch_callees.get(rid.index()) {
            for &callee in callees {
                enqueue_func(callee, f_count, reach, func_queue)?;
            }
        }

        for &nid in &reg.nodes {
            let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
                node: nid,
                count: n_count,
            })?;
            if !reach.nodes[nid.index()] {
                reach.nodes[nid.index()] = true;
                reach.live_nodes += 1;
            }
            if let NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } = node.kind
            {
                enqueue_func(callee, f_count, reach, func_queue)?;
            }
            push_child_regions(module, node.kind, region_stack)?;
        }
    }
    Ok(())
}

fn push_child_regions(
    module: &ZirModule,
    kind: NodeKind,
    region_stack: &mut Vec<RegionId>,
) -> Result<(), ZirError> {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => region_stack.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            let slice = checked_region_slice(module, branches)?;
            region_stack.extend_from_slice(slice);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            region_stack.push(body);
            let arm_slice = module
                .else_arms(arms)
                .ok_or(ZirError::PoolRangeOutOfBounds {
                    pool: "else_arm_pool",
                    start: arms.start,
                    len: arms.len,
                    pool_len: module.else_arm_pool.len(),
                })?;
            for arm in arm_slice {
                region_stack.push(arm.handler);
            }
            if let Some(def_region) = default_arm {
                region_stack.push(def_region);
            }
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
    Ok(())
}

pub(super) fn checked_region_slice(
    module: &ZirModule,
    span: IdSpan,
) -> Result<&[RegionId], ZirError> {
    module
        .gamma_branches(span)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: span.start,
            len: span.len,
            pool_len: module.region_pool.len(),
        })
}
