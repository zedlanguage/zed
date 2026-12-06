//! Shared `O(V + E)` structural types, value use-count accounting, `O(1)`
//! metadata indices, iterative effect classification, and backward-slice
//! totality checks for `zed-verify::rec_fuse_check`.

use zed_ds::Id;
use zed_hash::{FastHashSet, FxHashMap};
use zed_intern::{Interner, SymId};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use super::emit::collect_kind_children;

/// Precomputed `O(1)` caller-region order and non-`TotalPure` prefix-sum index for batches.
#[derive(Clone, Copy)]
pub(crate) struct CallerOrder<'a> {
    pub(crate) pos: &'a FxHashMap<NodeId, usize>,
    pub(crate) non_total_prefix: &'a [u32],
}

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
    pub(crate) caller_order: Option<CallerOrder<'a>>,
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

pub(crate) use super::replay::type_contains_state;
pub(crate) use super::splice::{compute_metadata_indices, compute_value_use_counts};

fn reg_has_state_param(module: &ZirModule, rid: RegionId) -> bool {
    module.regions.as_slice()[rid.index()]
        .params
        .iter()
        .any(|&pv| {
            module
                .edge_fact(pv)
                .is_some_and(|ef| type_contains_state(&ef.ty))
        })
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
            if reg_has_state_param(module, rid) {
                impure[fi] = true;
            }
            let reg = &module.regions.as_slice()[rid.index()];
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
                    } if c != fid => {
                        rev_callers[c.index()].push(fi);
                    }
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
        NodeKind::Theta { .. } if exempt_total.contains(&nid) => EffectKind::TotalPure,
        NodeKind::Theta { .. } => EffectKind::MayFailPure,
        NodeKind::LoadParam { .. }
        | NodeKind::Lambda { .. }
        | NodeKind::Gamma { .. }
        | NodeKind::ElseHandle { .. } => EffectKind::TotalPure,
        NodeKind::Return
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => EffectKind::Impure,
        NodeKind::Apply {
            target: ApplyTarget::Direct(c),
        } if allowed_self == Some(c) => EffectKind::TotalPure,
        NodeKind::Apply {
            target: ApplyTarget::Direct(c),
        } if func_impure.get(c.index()).copied().unwrap_or(true) => EffectKind::Impure,
        NodeKind::Apply {
            target: ApplyTarget::Direct(_),
        } => EffectKind::MayFailPure,
        NodeKind::Prim(PrimOp::ArrayGet | PrimOp::TupleGet(0 | 1))
            if exempt_total.contains(&nid) =>
        {
            EffectKind::TotalPure
        }
        NodeKind::Prim(PrimOp::Shr | PrimOp::Shl) if shift_amount_is_safe_const(module, nid) => {
            EffectKind::TotalPure
        }
        NodeKind::Prim(PrimOp::Shr | PrimOp::Shl) => EffectKind::MayFailPure,
        NodeKind::Prim(op) => classify_prim_effect(module, nid, op),
    }
}

fn shift_amount_is_safe_const(module: &ZirModule, nid: NodeId) -> bool {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    if ins.len() != 2 || !matches!(module.edge_fact(ins[0]).map(|f| &f.ty), Some(ZirType::Int)) {
        return false;
    }
    let ValueOrigin::NodeOutput {
        node: c_nid,
        index: 0,
    } = module.values.as_slice()[ins[1].index()].origin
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

fn val_is_const_atom(module: &ZirModule, v: ValueId) -> bool {
    matches!(
        module.values.as_slice()[v.index()].origin,
        ValueOrigin::NodeOutput { node, index: 0 }
            if matches!(
                module.nodes.as_slice()[node.index()].kind,
                NodeKind::Const(cid) if matches!(module.consts.as_slice()[cid.index()], ConstVal::Atom(_))
            )
    )
}

fn val_is_const_or_atom(module: &ZirModule, v: ValueId) -> bool {
    matches!(module.edge_fact(v).map(|f| &f.ty), Some(ZirType::Atom(_)))
        || val_is_const_atom(module, v)
}

const fn orderable_scalar_tag(ty: &ZirType) -> Option<u8> {
    match ty {
        ZirType::Int => Some(1),
        ZirType::Bool => Some(2),
        ZirType::Str => Some(3),
        _ => None,
    }
}

fn keys_uniform_orderable(module: &ZirModule, ins: &[ValueId], step: usize) -> bool {
    let mut it = ins.iter().step_by(step);
    let Some(&first) = it.next() else {
        return true;
    };
    let tag = |v: ValueId| {
        module
            .edge_fact(v)
            .and_then(|f| orderable_scalar_tag(&f.ty))
    };
    let Some(k0) = tag(first) else {
        return false;
    };
    it.all(|&v| tag(v) == Some(k0))
}

fn classify_prim_effect(module: &ZirModule, nid: NodeId, op: PrimOp) -> EffectKind {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let ty = |i: usize| ins.get(i).and_then(|&v| module.edge_fact(v)).map(|f| &f.ty);
    let total = match op {
        PrimOp::TupleMake | PrimOp::ArrayMake | PrimOp::AtomIs(_) | PrimOp::IsAnyAtom => true,
        PrimOp::RecordMake => {
            ins.len().is_multiple_of(2)
                && ins.iter().step_by(2).all(|&v| val_is_const_atom(module, v))
        }
        PrimOp::MapMake => ins.len().is_multiple_of(2) && keys_uniform_orderable(module, ins, 2),
        PrimOp::SetMake => keys_uniform_orderable(module, ins, 1),
        PrimOp::Add | PrimOp::Sub | PrimOp::Mul => {
            ins.len() == 2
                && matches!(ty(0), Some(t @ (ZirType::Int | ZirType::F32 | ZirType::F64)) if ty(1) == Some(t))
        }
        PrimOp::Neg | PrimOp::Abs => {
            ins.len() == 1 && matches!(ty(0), Some(ZirType::Int | ZirType::F32 | ZirType::F64))
        }
        PrimOp::Eq | PrimOp::Ne => {
            ins.len() == 2
                && (val_is_const_or_atom(module, ins[0])
                    || val_is_const_or_atom(module, ins[1])
                    || matches!(ty(0), Some(t @ (ZirType::Int | ZirType::Bool | ZirType::F32 | ZirType::F64 | ZirType::Str | ZirType::Unit)) if ty(1) == Some(t)))
        }
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge => {
            ins.len() == 2
                && matches!(ty(0), Some(t @ (ZirType::Int | ZirType::F32 | ZirType::F64 | ZirType::Str)) if ty(1) == Some(t))
        }
        PrimOp::And | PrimOp::Or | PrimOp::Xor => {
            ins.len() == 2 && matches!((ty(0), ty(1)), (Some(ZirType::Bool), Some(ZirType::Bool)))
        }
        PrimOp::Not => ins.len() == 1 && matches!(ty(0), Some(ZirType::Bool)),
        PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor => {
            ins.len() == 2 && matches!((ty(0), ty(1)), (Some(ZirType::Int), Some(ZirType::Int)))
        }
        PrimOp::BitNot => ins.len() == 1 && matches!(ty(0), Some(ZirType::Int)),
        PrimOp::TupleGet(i) => {
            ins.len() == 1 && matches!(ty(0), Some(ZirType::Tuple(es)) if (i as usize) < es.len())
        }
        PrimOp::ArrayLen => ins.len() == 1 && matches!(ty(0), Some(ZirType::Array(_))),
        PrimOp::ArrayPush => ins.len() == 2 && matches!(ty(0), Some(ZirType::Array(_))),
        PrimOp::AtomTag => ins.len() == 1 && matches!(ty(0), Some(ZirType::Atom(_))),
        PrimOp::MapLen | PrimOp::MapKeys | PrimOp::MapValues => {
            ins.len() == 1 && matches!(ty(0), Some(ZirType::Map(_, _)))
        }
        PrimOp::MapContains => {
            ins.len() == 2
                && matches!(
                    ty(0),
                    Some(ZirType::Map(k, _))
                        if orderable_scalar_tag(k).is_some() && ty(1) == Some(k.as_ref())
                )
        }
        PrimOp::SetLen => ins.len() == 1 && matches!(ty(0), Some(ZirType::Set(_))),
        _ => false,
    };
    if total {
        EffectKind::TotalPure
    } else {
        EffectKind::MayFailPure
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

fn push_children(module: &ZirModule, nid: NodeId, out: &mut Vec<RegionId>) {
    collect_kind_children(module, module.nodes.as_slice()[nid.index()].kind, out);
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
    push_children(module, nid, &mut stack);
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
        if reg_has_state_param(module, rid) {
            return Err(NodeId(0));
        }
        let reg = &module.regions.as_slice()[rid.index()];
        for &nid in &reg.nodes {
            let eff = classify_node_effect(module, func_impure, nid, allowed_self, exempt_total);
            if eff == EffectKind::Impure {
                return Err(nid);
            }
            worst = worst.max(eff);
            child_buf.clear();
            push_children(module, nid, &mut child_buf);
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
    exempt_total: &[NodeId],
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
            if classify_node_subtree_effect(module, func_impure, nid, allowed_self, exempt_total)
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
            push_children(module, nid, &mut child_buf);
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
            push_children(module, nid, &mut child_buf);
            stack.extend_from_slice(&child_buf);
        }
    }
    false
}
