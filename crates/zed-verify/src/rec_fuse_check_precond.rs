//! Shared `O(V + E)` structural types, value use-count accounting, `O(1)`
//! metadata indices, iterative effect classification, and backward-slice
//! totality checks for `zed-verify::rec_fuse_check`.

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use super::emit::collect_kind_children;

/// Shared immutable analysis context for independent precondition verification.
#[derive(Clone, Copy)]
pub(crate) struct PrecondCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) region_orders: &'a [Vec<NodeId>],
    pub(crate) use_counts: &'a [u32],
    pub(crate) remap_index: &'a [Option<usize>],
    pub(crate) keypath_regions: &'a [bool],
    pub(crate) func_impure: &'a [bool],
    pub(crate) interner: &'a Interner,
}

/// Observable effect classification of an RVSDG region subtree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum EffectKind {
    /// Guaranteed total and side-effect-free (cannot diverge, emit failure atoms, or do I/O).
    TotalPure,
    /// Pure value-domain computation that may emit failure atoms or diverge (e.g. `Div`, `Theta`).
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

pub(crate) use super::splice::{compute_metadata_indices, compute_value_use_counts};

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
/// and treating verified structural nodes in `exempt_total` — nil-sentinel
/// `ConstVal::Atom`, canonical `0..len` fold `Theta`, and guarded in-bounds
/// `ArrayGet` — as `TotalPure`).
pub(crate) fn classify_node_effect(
    module: &ZirModule,
    func_impure: &[bool],
    nid: NodeId,
    allowed_self: Option<FuncId>,
    exempt_total: &[NodeId],
) -> EffectKind {
    match module.nodes.as_slice()[nid.index()].kind {
        NodeKind::Const(cid) => match module.consts.as_slice()[cid.index()] {
            ConstVal::Atom(_) if !exempt_total.contains(&nid) => EffectKind::MayFailPure,
            _ => EffectKind::TotalPure,
        },
        NodeKind::Theta { .. } => {
            if exempt_total.contains(&nid) {
                EffectKind::TotalPure
            } else {
                EffectKind::MayFailPure
            }
        }
        NodeKind::LoadParam { .. }
        | NodeKind::Lambda { .. }
        | NodeKind::Gamma { .. }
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
        NodeKind::Prim(PrimOp::ArrayGet) => {
            if exempt_total.contains(&nid) {
                EffectKind::TotalPure
            } else {
                EffectKind::MayFailPure
            }
        }
        NodeKind::Prim(PrimOp::Shr | PrimOp::Shl) => {
            if shift_amount_is_safe_const(module, nid) {
                EffectKind::TotalPure
            } else {
                EffectKind::MayFailPure
            }
        }
        NodeKind::Prim(op) => classify_prim_effect(op),
    }
}

fn shift_amount_is_safe_const(module: &ZirModule, nid: NodeId) -> bool {
    let Some(&sh_val) = module.node_inputs(nid).and_then(|ins| ins.get(1)) else {
        return false;
    };
    let ValueOrigin::NodeOutput {
        node: c_nid,
        index: 0,
    } = module.values.as_slice()[sh_val.index()].origin
    else {
        return false;
    };
    let NodeKind::Const(cid) = module.nodes.as_slice()[c_nid.index()].kind else {
        return false;
    };
    matches!(
        &module.consts.as_slice()[cid.index()],
        ConstVal::Int(n) if n.as_small().is_some_and(|s| (0..=63).contains(&s))
    )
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
    exempt_total: &[NodeId],
) -> Result<EffectKind, NodeId> {
    classify_regions_stack(
        module,
        func_impure,
        vec![root],
        allowed_self,
        exempt_total,
        EffectKind::TotalPure,
    )
}

/// Iteratively classifies the worst-case effect of `nid` and all its descendant regions.
pub(crate) fn classify_node_subtree_effect(
    module: &ZirModule,
    func_impure: &[bool],
    nid: NodeId,
    allowed_self: Option<FuncId>,
    exempt_total: &[NodeId],
) -> Result<EffectKind, NodeId> {
    let eff = classify_node_effect(module, func_impure, nid, allowed_self, exempt_total);
    if eff == EffectKind::Impure {
        return Err(nid);
    }
    let mut stack = Vec::new();
    collect_kind_children(
        module,
        module.nodes.as_slice()[nid.index()].kind,
        &mut stack,
    );
    classify_regions_stack(module, func_impure, stack, allowed_self, exempt_total, eff)
}

fn classify_regions_stack(
    module: &ZirModule,
    func_impure: &[bool],
    mut stack: Vec<RegionId>,
    allowed_self: Option<FuncId>,
    exempt_total: &[NodeId],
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
            let eff = classify_node_effect(module, func_impure, nid, allowed_self, exempt_total);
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

/// Returns `true` iff every node in the intra-region backward slice of `roots`
/// inside `region` (including nested child regions) is `EffectKind::TotalPure`.
pub(crate) fn backward_slice_is_total_pure(
    module: &ZirModule,
    func_impure: &[bool],
    region: RegionId,
    roots: &[ValueId],
    allowed_self: Option<FuncId>,
) -> bool {
    let mut seen_nodes = FastHashSet::default();
    let mut work: Vec<ValueId> = roots.to_vec();
    while let Some(vid) = work.pop() {
        let def = module.values.as_slice()[vid.index()];
        if def.region != region {
            continue;
        }
        if let ValueOrigin::NodeOutput { node: nid, .. } = def.origin
            && seen_nodes.insert(nid)
        {
            if classify_node_subtree_effect(module, func_impure, nid, allowed_self, &[])
                != Ok(EffectKind::TotalPure)
            {
                return false;
            }
            work.extend_from_slice(module.node_inputs(nid).unwrap_or(&[]));
        }
    }
    true
}

/// Returns `true` iff any node/region inside `root` carries remap or keypath metadata.
pub(crate) fn region_has_metadata(
    module: &ZirModule,
    root: RegionId,
    remap_index: &[Option<usize>],
    keypath_regions: &[bool],
) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        if keypath_regions.get(rid.index()).copied().unwrap_or(false) {
            return true;
        }
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            if remap_index.get(nid.index()).copied().flatten().is_some() {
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
