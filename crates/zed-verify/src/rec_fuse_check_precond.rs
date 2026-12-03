//! Shared `O(V + E)` structural types, value use-count accounting, metadata masks,
//! and iterative effect classification for `zed-verify::rec_fuse_check`.

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::rc_liveness::ModuleLiveness;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType,
};

use super::emit::collect_kind_children;

/// Shared immutable `O(V + E)` analysis context for independent precondition verification.
#[derive(Clone, Copy)]
pub(crate) struct PrecondCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) liveness: &'a ModuleLiveness,
    pub(crate) use_counts: &'a [u32],
    pub(crate) remap_nodes: &'a [bool],
    pub(crate) keypath_regions: &'a [bool],
    pub(crate) func_impure: &'a [bool],
}

/// Observable effect classification of an RVSDG region subtree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum EffectKind {
    /// Guaranteed total and side-effect-free (cannot trap, emit failure atoms, or do I/O).
    TotalPure,
    /// Pure value-domain computation that may emit failure atoms (e.g. `Div`, `ArrayGet`).
    MayFailPure,
    /// Impure, state-bearing, early-returning, or opaque indirect-call computation.
    Impure,
}

/// Verified structure of a TRMC list-building function (`TupleMake(head, rec)`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct TrmcListFuncInfo {
    pub(crate) body: RegionId,
    pub(crate) gamma_node: NodeId,
    pub(crate) rec_bi: usize,
    pub(crate) base_bi: usize,
    pub(crate) rec_br: RegionId,
    pub(crate) base_br: RegionId,
    pub(crate) call_node: NodeId,
    pub(crate) ctor_node: NodeId,
    pub(crate) nil_tag: SymId,
    pub(crate) effect: EffectKind,
}

/// Verified structure of a tail-recursive list-folding consumer function.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FoldConsumerInfo {
    pub(crate) body: RegionId,
    pub(crate) base_br: RegionId,
    pub(crate) rec_br: RegionId,
    pub(crate) acc_slot: usize,
    pub(crate) base_acc_param: ValueId,
    pub(crate) rec_acc_param: ValueId,
    pub(crate) hd_node: NodeId,
    pub(crate) hd_val: ValueId,
    pub(crate) tl_node: NodeId,
    pub(crate) tail_call: NodeId,
    pub(crate) effect: EffectKind,
}

/// Verified structure of a TRMC stage-2 mapper function (`map_list_2(xs, extra...)`).
#[derive(Clone, Debug)]
pub(crate) struct TrmcStage2Info {
    pub(crate) trmc: TrmcListFuncInfo,
    pub(crate) base_extra_params: Vec<ValueId>,
    pub(crate) rec_extra_params: Vec<ValueId>,
    pub(crate) hd_node: NodeId,
    pub(crate) hd_val: ValueId,
    pub(crate) tl_node: NodeId,
}

/// Verified plan for replaying [`super::RecFuseKind::RecDeforest`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct DeforestPlan {
    pub(crate) caller_func: FuncId,
    pub(crate) caller_region: RegionId,
    pub(crate) prod_call: NodeId,
    pub(crate) cons_call: NodeId,
    pub(crate) prod: TrmcListFuncInfo,
    pub(crate) cons: FoldConsumerInfo,
}

/// Verified plan for replaying [`super::RecFuseKind::TrmcStageFuse`].
#[derive(Clone, Debug)]
pub(crate) struct TrmcStagePlan {
    pub(crate) caller_func: FuncId,
    pub(crate) caller_region: RegionId,
    pub(crate) stage1_call: NodeId,
    pub(crate) stage2_call: NodeId,
    pub(crate) stage1: TrmcListFuncInfo,
    pub(crate) stage2: TrmcStage2Info,
}

/// Counts every reference to each [`ValueId`] across all node inputs, region results,
/// and `module.keypaths` (`O(V + E)`).
pub(crate) fn compute_value_use_counts(module: &ZirModule) -> Vec<u32> {
    let mut counts = vec![0u32; module.values.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for &rv in &reg.results {
            counts[rv.index()] = counts[rv.index()].saturating_add(1);
        }
    }
    for (nid, _) in module.nodes.iter_enumerated() {
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
            counts[iv.index()] = counts[iv.index()].saturating_add(1);
        }
    }
    for kp in &module.keypaths {
        counts[kp.value.index()] = counts[kp.value.index()].saturating_add(1);
        if let Some(src) = kp.source {
            counts[src.index()] = counts[src.index()].saturating_add(1);
        }
        for step in kp.keypath.as_slice() {
            if let Some(dv) = step.dynamic_value() {
                counts[dv.index()] = counts[dv.index()].saturating_add(1);
            }
        }
    }
    counts
}

/// Builds `O(1)` lookup masks for remap-annotated nodes and keypath-bearing regions.
pub(crate) fn compute_metadata_masks(module: &ZirModule) -> (Vec<bool>, Vec<bool>) {
    let mut remap_nodes = vec![false; module.nodes.len()];
    for info in &module.remaps {
        remap_nodes[info.node.index()] = true;
    }
    let mut keypath_regions = vec![false; module.regions.len()];
    for kp in &module.keypaths {
        keypath_regions[module.values.as_slice()[kp.value.index()].region.index()] = true;
    }
    (remap_nodes, keypath_regions)
}

/// Iteratively checks whether `root` contains any `ZirType::State(_)` at any depth.
pub(crate) fn type_contains_state(root: &ZirType) -> bool {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::State(_) => return true,
            ZirType::Tuple(ts) | ZirType::Union(ts) => stack.extend(ts.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Function { params, results } => {
                stack.extend(params.iter());
                stack.extend(results.iter());
            }
            _ => {}
        }
    }
    false
}

/// Precomputes in strictly `O(V + E)` time whether each function directly or
/// transitively performs an impure operation (`State`, `PortCall`, `Return`,
/// or `Apply::Indirect`).
pub(crate) fn compute_func_impure_mask(module: &ZirModule) -> Vec<bool> {
    let fcount = module.funcs.len();
    let mut impure = vec![false; fcount];
    let mut rev_callers: Vec<Vec<usize>> = vec![Vec::new(); fcount];
    let mut stack = Vec::new();
    let mut child_buf = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let fi = fid.index();
        stack.clear();
        stack.push(func.body);
        while let Some(rid) = stack.pop() {
            let reg = &module.regions.as_slice()[rid.index()];
            if reg.params.iter().any(|&pv| {
                module
                    .edge_fact(pv)
                    .is_some_and(|ef| type_contains_state(&ef.ty))
            }) {
                impure[fi] = true;
            }
            for &nid in &reg.nodes {
                let kind = module.nodes.as_slice()[nid.index()].kind;
                match kind {
                    NodeKind::Return
                    | NodeKind::PortCall { .. }
                    | NodeKind::Apply {
                        target: ApplyTarget::Indirect,
                    } => impure[fi] = true,
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(c),
                    } if c != fid => rev_callers[c.index()].push(fi),
                    _ => {}
                }
                child_buf.clear();
                collect_kind_children(module, kind, &mut child_buf);
                stack.extend_from_slice(&child_buf);
            }
        }
    }
    let mut queue: Vec<usize> = (0..fcount).filter(|&i| impure[i]).collect();
    while let Some(callee) = queue.pop() {
        for &caller in &rev_callers[callee] {
            if !impure[caller] {
                impure[caller] = true;
                queue.push(caller);
            }
        }
    }
    impure
}

/// Classifies the direct effect of one node (ignoring self-call `allowed_self`,
/// and exempting specific structural nil-sentinel `ConstVal::Atom` nodes in `exempt_atoms`).
pub(crate) fn classify_node_effect(
    module: &ZirModule,
    func_impure: &[bool],
    nid: NodeId,
    allowed_self: Option<FuncId>,
    exempt_atoms: &[NodeId],
) -> EffectKind {
    match module.nodes.as_slice()[nid.index()].kind {
        NodeKind::Const(cid) => match module.consts.as_slice()[cid.index()] {
            ConstVal::Atom(_) if !exempt_atoms.contains(&nid) => EffectKind::MayFailPure,
            _ => EffectKind::TotalPure,
        },
        NodeKind::LoadParam { .. }
        | NodeKind::Lambda { .. }
        | NodeKind::Gamma { .. }
        | NodeKind::Theta { .. }
        | NodeKind::ElseHandle { .. } => EffectKind::TotalPure,
        NodeKind::Return
        | NodeKind::PortCall { .. }
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => EffectKind::Impure,
        NodeKind::Apply {
            target: ApplyTarget::Direct(c),
        } => {
            if allowed_self == Some(c) {
                EffectKind::TotalPure
            } else if func_impure.get(c.index()).copied().unwrap_or(true) {
                EffectKind::Impure
            } else {
                EffectKind::MayFailPure
            }
        }
        NodeKind::Prim(op) => classify_prim_effect(op),
    }
}

const fn classify_prim_effect(op: PrimOp) -> EffectKind {
    match op {
        PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Mul
        | PrimOp::Neg
        | PrimOp::Abs
        | PrimOp::Eq
        | PrimOp::Ne
        | PrimOp::Lt
        | PrimOp::Le
        | PrimOp::Gt
        | PrimOp::Ge
        | PrimOp::And
        | PrimOp::Or
        | PrimOp::Not
        | PrimOp::Xor
        | PrimOp::BitAnd
        | PrimOp::BitOr
        | PrimOp::BitXor
        | PrimOp::BitNot
        | PrimOp::TupleMake
        | PrimOp::TupleGet(_)
        | PrimOp::ArrayMake
        | PrimOp::ArrayLen
        | PrimOp::ArrayPush
        | PrimOp::AtomTag
        | PrimOp::AtomPayload
        | PrimOp::AtomIs(_)
        | PrimOp::IsAnyAtom
        | PrimOp::RecordMake
        | PrimOp::MapMake
        | PrimOp::MapLen
        | PrimOp::MapContains
        | PrimOp::MapKeys
        | PrimOp::MapValues
        | PrimOp::SetMake
        | PrimOp::SetLen => EffectKind::TotalPure,
        _ => EffectKind::MayFailPure,
    }
}

/// Iteratively classifies the worst-case effect across `root` and all child regions.
pub(crate) fn classify_region_effect(
    module: &ZirModule,
    func_impure: &[bool],
    root: RegionId,
    allowed_self: Option<FuncId>,
    exempt_atoms: &[NodeId],
) -> Result<EffectKind, NodeId> {
    classify_regions_stack(
        module,
        func_impure,
        vec![root],
        allowed_self,
        exempt_atoms,
        EffectKind::TotalPure,
    )
}

/// Iteratively classifies the worst-case effect of `nid` and all its descendant regions.
pub(crate) fn classify_node_subtree_effect(
    module: &ZirModule,
    func_impure: &[bool],
    nid: NodeId,
    allowed_self: Option<FuncId>,
    exempt_atoms: &[NodeId],
) -> Result<EffectKind, NodeId> {
    let eff = classify_node_effect(module, func_impure, nid, allowed_self, exempt_atoms);
    if eff == EffectKind::Impure {
        return Err(nid);
    }
    let mut stack = Vec::new();
    collect_kind_children(
        module,
        module.nodes.as_slice()[nid.index()].kind,
        &mut stack,
    );
    classify_regions_stack(module, func_impure, stack, allowed_self, exempt_atoms, eff)
}

fn classify_regions_stack(
    module: &ZirModule,
    func_impure: &[bool],
    mut stack: Vec<RegionId>,
    allowed_self: Option<FuncId>,
    exempt_atoms: &[NodeId],
    mut worst: EffectKind,
) -> Result<EffectKind, NodeId> {
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        let reg = &module.regions.as_slice()[rid.index()];
        if reg.params.iter().any(|&pv| {
            module
                .edge_fact(pv)
                .is_some_and(|ef| type_contains_state(&ef.ty))
        }) {
            return Err(NodeId(0));
        }
        for &nid in &reg.nodes {
            let eff = classify_node_effect(module, func_impure, nid, allowed_self, exempt_atoms);
            if eff == EffectKind::Impure {
                return Err(nid);
            }
            worst = worst.max(eff);
            child_buf.clear();
            collect_kind_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
    Ok(worst)
}

/// Returns `true` iff any node/region inside `root` carries remap or keypath metadata.
pub(crate) fn region_has_metadata(
    module: &ZirModule,
    root: RegionId,
    remap_nodes: &[bool],
    keypath_regions: &[bool],
) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        if keypath_regions.get(rid.index()).copied().unwrap_or(false) {
            return true;
        }
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            if remap_nodes.get(nid.index()).copied().unwrap_or(false) {
                return true;
            }
            child_buf.clear();
            collect_kind_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
    false
}

/// Returns `true` iff `root` or any descendant references `target` outside `allowed_node`.
pub(crate) fn region_uses_val_except(
    module: &ZirModule,
    root: RegionId,
    target: ValueId,
    allowed_node: Option<NodeId>,
) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        let reg = &module.regions.as_slice()[rid.index()];
        if rid != root && reg.results.contains(&target) {
            return true;
        }
        for &nid in &reg.nodes {
            if allowed_node != Some(nid) && module.node_inputs(nid).unwrap_or(&[]).contains(&target)
            {
                return true;
            }
            child_buf.clear();
            collect_kind_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
    false
}
