//! Exact `Int`/`Bool` constant folding, n-ary AC multiset reduction, and IEEE
//! float-taint propagation helpers for [`super::scheduler::BackoffScheduler`]
//! (`R7-02a/ematch-rules`).

#![forbid(unsafe_code)]

use zed_num::Int;

const MAX_EGRAPH_CONST_INT_BITS: u64 = 4096;

use super::analysis::{ConstLattice, MergeReason, RewriteSafety};
use super::core::EGraph;
use super::ematch::EGraphIndex;
use super::node::{EAcOp, EBinOp, EClassId, EGraphError, ENode, EUnaryOp};
use super::rules::{ProofLawFlag, ProofLawSet};
use super::scheduler::{SaturationError, SaturationReport, SaturationStopReason, SchedulerConfig};

/// Pre-merge flip seeds collected right before `EGraph::union` so upward taint
/// propagation stays strictly `O(V + E)` amortized per iteration.
pub(crate) struct MergeFlipSeeds {
    mark_float: bool,
    mark_wipe: bool,
    float_parents: Vec<EClassId>,
    wipe_parents: Vec<EClassId>,
}

/// Per-iteration monotone float and `Wipe`-barrier taint bitmaps computed in
/// strictly `O(V + E)` time and updated across mid-iteration merges.
pub(crate) struct TaintState {
    float: Vec<bool>,
    wipe: Vec<bool>,
}

impl TaintState {
    pub(crate) fn build(eg: &EGraph) -> Self {
        let raw_nodes = &eg.raw_nodes;
        let float = propagate_upward_taint(eg, |data| {
            matches!(data.const_val, ConstLattice::F64(_) | ConstLattice::F32(_))
                || data.nodes.iter().any(|&nid| {
                    matches!(
                        raw_nodes[nid.0 as usize],
                        ENode::ConstF64(_) | ENode::ConstF32(_)
                    )
                })
        });
        let wipe = propagate_upward_taint(eg, |data| data.has_wipe);
        Self { float, wipe }
    }

    pub(crate) fn is_float(&self, cid: EClassId) -> bool {
        self.float.get(cid.0 as usize).copied().unwrap_or(false)
    }

    pub(crate) fn is_wipe(&self, cid: EClassId) -> bool {
        self.wipe.get(cid.0 as usize).copied().unwrap_or(false)
    }

    pub(crate) fn collect_merge_flip_seeds(
        &self,
        eg: &EGraph,
        a: EClassId,
        b: EClassId,
        extra_float: bool,
        extra_wipe: bool,
    ) -> MergeFlipSeeds {
        let (mark_float, float_parents) =
            collect_bitmap_flip_seeds(eg, &self.float, a, b, extra_float);
        let (mark_wipe, wipe_parents) = collect_bitmap_flip_seeds(eg, &self.wipe, a, b, extra_wipe);
        MergeFlipSeeds {
            mark_float,
            mark_wipe,
            float_parents,
            wipe_parents,
        }
    }

    pub(crate) fn apply_merge_flip_seeds(
        &mut self,
        eg: &EGraph,
        merged: EClassId,
        seeds: MergeFlipSeeds,
    ) {
        if seeds.mark_float {
            apply_bitmap_flip_seeds(eg, &mut self.float, merged, seeds.float_parents);
        }
        if seeds.mark_wipe {
            apply_bitmap_flip_seeds(eg, &mut self.wipe, merged, seeds.wipe_parents);
        }
    }
}

fn collect_bitmap_flip_seeds(
    eg: &EGraph,
    taint: &[bool],
    a: EClassId,
    b: EClassId,
    extra: bool,
) -> (bool, Vec<EClassId>) {
    let uf = eg.uf_ref();
    let ra = EClassId(uf.find_immutable(a.0));
    let rb = EClassId(uf.find_immutable(b.0));
    let ta = taint.get(ra.0 as usize).copied().unwrap_or(false);
    let tb = taint.get(rb.0 as usize).copied().unwrap_or(false);
    let will_taint = extra || ta || tb;
    if !will_taint {
        return (false, Vec::new());
    }
    let classes = eg.classes_ref();
    let mut parents = Vec::new();
    if !ta {
        parents.extend(classes[ra.0 as usize].parents.iter().map(|&(_, p)| p));
    }
    if !tb && rb != ra {
        parents.extend(classes[rb.0 as usize].parents.iter().map(|&(_, p)| p));
    }
    (true, parents)
}

fn apply_bitmap_flip_seeds(
    eg: &EGraph,
    taint: &mut Vec<bool>,
    merged: EClassId,
    seed_parents: Vec<EClassId>,
) {
    let total = eg.total_classes();
    if taint.len() < total {
        taint.resize(total, false);
    }
    let uf = eg.uf_ref();
    let classes = eg.classes_ref();
    let m_root = uf.find_immutable(merged.0) as usize;
    taint[m_root] = true;
    let mut worklist = Vec::new();
    for p_raw in seed_parents {
        let p = uf.find_immutable(p_raw.0) as usize;
        if !taint[p] {
            taint[p] = true;
            worklist.push(p);
        }
    }
    while let Some(cur) = worklist.pop() {
        for &(_, p_class_raw) in &classes[cur].parents {
            let p_root = uf.find_immutable(p_class_raw.0) as usize;
            if !taint[p_root] {
                taint[p_root] = true;
                worklist.push(p_root);
            }
        }
    }
}

fn propagate_upward_taint(
    eg: &EGraph,
    is_seed: impl Fn(&super::analysis::EClassData) -> bool,
) -> Vec<bool> {
    let total = eg.total_classes();
    let uf = eg.uf_ref();
    let classes = eg.classes_ref();
    let mut tainted = vec![false; total];
    let mut worklist = Vec::new();
    for (raw, data) in classes.iter().enumerate() {
        let raw_u32 = u32::try_from(raw).unwrap_or(u32::MAX);
        if uf.find_immutable(raw_u32) == raw_u32 && is_seed(data) {
            tainted[raw] = true;
            worklist.push(raw);
        }
    }
    while let Some(cur) = worklist.pop() {
        for &(_, p_class_raw) in &classes[cur].parents {
            let p_root = uf.find_immutable(p_class_raw.0) as usize;
            if !tainted[p_root] {
                tainted[p_root] = true;
                worklist.push(p_root);
            }
        }
    }
    tainted
}

pub(crate) fn apply_const_folds(
    eg: &mut EGraph,
    index: &EGraphIndex,
    taint: &mut TaintState,
    config: SchedulerConfig,
    report: &mut SaturationReport,
) -> Result<usize, SaturationError> {
    let mut merges = 0usize;
    for &raw_root in index.live_roots() {
        for node in index.nodes_of(raw_root) {
            let root = EClassId(eg.uf_ref().find_immutable(raw_root.0));
            if taint.is_float(root) || taint.is_wipe(root) {
                break;
            }
            let Some(folded) = eval_exact_const_node(eg, node) else {
                continue;
            };
            let target = match eg.add(folded) {
                Ok(c) => c,
                Err(err) => {
                    report.stop_reason = Some(map_limit_stop(err)?);
                    return Ok(merges);
                }
            };
            let seeds = taint.collect_merge_flip_seeds(eg, root, target, false, false);
            let (merged, changed) = eg.union(
                root,
                target,
                MergeReason::ConstantFold {
                    safety: RewriteSafety::SecretSafe,
                },
            )?;
            if changed {
                taint.apply_merge_flip_seeds(eg, merged, seeds);
                merges += 1;
                report.total_merges += 1;
                if report.total_merges >= config.max_total_merges {
                    report.stop_reason = Some(SaturationStopReason::MergeLimit);
                    return Ok(merges);
                }
            }
        }
    }
    Ok(merges)
}

fn eval_exact_const_node(eg: &EGraph, node: &ENode) -> Option<ENode> {
    let int_of = |c: EClassId| -> Option<&Int> {
        let r = eg.uf_ref().find_immutable(c.0) as usize;
        match &eg.classes_ref()[r].const_val {
            ConstLattice::Int(v) => Some(v),
            _ => None,
        }
    };
    let bool_of = |c: EClassId| -> Option<bool> {
        let r = eg.uf_ref().find_immutable(c.0) as usize;
        match eg.classes_ref()[r].const_val {
            ConstLattice::Bool(b) => Some(b),
            _ => None,
        }
    };
    match node {
        ENode::Unary(EUnaryOp::Neg, a) => Some(ENode::ConstInt(int_of(*a)?.neg())),
        ENode::Unary(EUnaryOp::Abs, a) => Some(ENode::ConstInt(int_of(*a)?.abs())),
        ENode::Unary(EUnaryOp::Not, a) => Some(ENode::ConstBool(!bool_of(*a)?)),
        ENode::Binary(EBinOp::Sub, a, b) => {
            let (x, y) = (int_of(*a)?, int_of(*b)?);
            (x.bit_len().max(y.bit_len()) < MAX_EGRAPH_CONST_INT_BITS)
                .then(|| ENode::ConstInt(x.sub(y)))
        }
        ENode::AcMulti(EAcOp::Add, args) if !args.is_empty() => {
            let mut acc = Int::zero();
            for &a in args {
                let v = int_of(a)?;
                if acc.bit_len().max(v.bit_len()) >= MAX_EGRAPH_CONST_INT_BITS {
                    return None;
                }
                acc = acc.add(v);
            }
            Some(ENode::ConstInt(acc))
        }
        ENode::AcMulti(EAcOp::Mul, args) if !args.is_empty() => {
            let mut acc = Int::one();
            for &a in args {
                let v = int_of(a)?;
                if !acc.is_zero()
                    && !v.is_zero()
                    && acc.bit_len().saturating_add(v.bit_len()) > MAX_EGRAPH_CONST_INT_BITS
                {
                    return None;
                }
                acc = acc.mul(v);
            }
            Some(ENode::ConstInt(acc))
        }
        ENode::AcMulti(EAcOp::And, args) if !args.is_empty() => {
            let mut acc = true;
            for &a in args {
                acc &= bool_of(a)?;
            }
            Some(ENode::ConstBool(acc))
        }
        ENode::AcMulti(EAcOp::Or, args) if !args.is_empty() => {
            let mut acc = false;
            for &a in args {
                acc |= bool_of(a)?;
            }
            Some(ENode::ConstBool(acc))
        }
        _ => None,
    }
}

pub(crate) fn apply_nary_ac_reductions(
    eg: &mut EGraph,
    index: &EGraphIndex,
    taint: &mut TaintState,
    config: SchedulerConfig,
    report: &mut SaturationReport,
) -> Result<usize, SaturationError> {
    let mut merges = 0usize;
    for &raw_root in index.live_roots() {
        for node in index.nodes_of(raw_root) {
            let root = EClassId(eg.uf_ref().find_immutable(raw_root.0));
            if taint.is_float(root) {
                break;
            }
            let ENode::AcMulti(op, args) = node else {
                continue;
            };
            if args.len() < 3 {
                continue;
            }
            let is_secret = eg.is_secret_immutable(root)?;
            let has_wipe = taint.is_wipe(root);
            let Some((reduced_node, reason)) = try_reduce_nary_ac(
                eg,
                *op,
                args,
                is_secret,
                has_wipe,
                taint,
                config.active_flags,
            ) else {
                continue;
            };
            let target = match reduced_node {
                AcReduceTarget::Existing(c) => c,
                AcReduceTarget::NewNode(n) => match eg.add(n) {
                    Ok(c) => c,
                    Err(err) => {
                        report.stop_reason = Some(map_limit_stop(err)?);
                        return Ok(merges);
                    }
                },
            };
            let seeds = taint.collect_merge_flip_seeds(eg, root, target, false, false);
            match eg.union(root, target, reason) {
                Ok((merged, true)) => {
                    taint.apply_merge_flip_seeds(eg, merged, seeds);
                    merges += 1;
                    report.total_merges += 1;
                    if report.total_merges >= config.max_total_merges {
                        report.stop_reason = Some(SaturationStopReason::MergeLimit);
                        return Ok(merges);
                    }
                }
                Ok((_, false)) => {}
                Err(EGraphError::SecretInvariantViolation { .. }) => {
                    report.skipped_by_guard += 1;
                }
                Err(other) => return Err(SaturationError::EGraph(other)),
            }
        }
    }
    Ok(merges)
}

enum AcReduceTarget {
    Existing(EClassId),
    NewNode(ENode),
}

fn try_reduce_nary_ac(
    eg: &EGraph,
    op: EAcOp,
    args: &[EClassId],
    is_secret: bool,
    has_wipe: bool,
    taint: &TaintState,
    active_flags: ProofLawSet,
) -> Option<(AcReduceTarget, MergeReason)> {
    let flag_ok = match op {
        EAcOp::Add | EAcOp::Mul => active_flags.contains(ProofLawFlag::ExactInteger),
        EAcOp::And | EAcOp::Or | EAcOp::BitAnd | EAcOp::BitOr => {
            active_flags.contains(ProofLawFlag::ExactBooleanBitwise)
        }
        EAcOp::Min | EAcOp::Max | EAcOp::SetUnion | EAcOp::SetInter => true,
        EAcOp::BitXor => false,
    };
    if !flag_ok {
        return None;
    }
    let uf = eg.uf_ref();
    let const_of = |c: EClassId| &eg.classes_ref()[uf.find_immutable(c.0) as usize].const_val;
    let is_droppable = |c: EClassId| !taint.is_wipe(EClassId(uf.find_immutable(c.0)));
    if !is_secret
        && !has_wipe
        && let Some(hit) = try_annihilate_nary_ac(op, args, const_of)
    {
        return Some(hit);
    }
    match op {
        EAcOp::Add => filter_ac_identity(op, args, |c| {
            is_droppable(c) && matches!(const_of(c), ConstLattice::Int(v) if v.is_zero())
        }),
        EAcOp::Mul => filter_ac_identity(op, args, |c| {
            is_droppable(c) && matches!(const_of(c), ConstLattice::Int(v) if v == &Int::one())
        }),
        EAcOp::And => filter_ac_identity(op, args, |c| {
            is_droppable(c) && matches!(const_of(c), ConstLattice::Bool(true))
        })
        .or_else(|| dedup_idempotent_ac(op, args)),
        EAcOp::Or => filter_ac_identity(op, args, |c| {
            is_droppable(c) && matches!(const_of(c), ConstLattice::Bool(false))
        })
        .or_else(|| dedup_idempotent_ac(op, args)),
        EAcOp::BitAnd
        | EAcOp::BitOr
        | EAcOp::Min
        | EAcOp::Max
        | EAcOp::SetUnion
        | EAcOp::SetInter => dedup_idempotent_ac(op, args),
        EAcOp::BitXor => None,
    }
}

fn try_annihilate_nary_ac<'a>(
    op: EAcOp,
    args: &[EClassId],
    const_of: impl Fn(EClassId) -> &'a ConstLattice,
) -> Option<(AcReduceTarget, MergeReason)> {
    let node = match op {
        EAcOp::Mul
            if args
                .iter()
                .any(|&c| matches!(const_of(c), ConstLattice::Int(v) if v.is_zero())) =>
        {
            ENode::ConstInt(Int::zero())
        }
        EAcOp::And
            if args
                .iter()
                .any(|&c| matches!(const_of(c), ConstLattice::Bool(false))) =>
        {
            ENode::ConstBool(false)
        }
        EAcOp::Or
            if args
                .iter()
                .any(|&c| matches!(const_of(c), ConstLattice::Bool(true))) =>
        {
            ENode::ConstBool(true)
        }
        _ => return None,
    };
    Some((
        AcReduceTarget::NewNode(node),
        MergeReason::ConstantFold {
            safety: RewriteSafety::PublicOnly,
        },
    ))
}

fn filter_ac_identity(
    op: EAcOp,
    args: &[EClassId],
    is_identity: impl Fn(EClassId) -> bool,
) -> Option<(AcReduceTarget, MergeReason)> {
    let kept: Vec<EClassId> = args.iter().copied().filter(|&c| !is_identity(c)).collect();
    if kept.is_empty() && !args.is_empty() {
        return Some((
            AcReduceTarget::Existing(args[0]),
            MergeReason::AcCanonicalize,
        ));
    }
    if kept.len() < args.len() {
        let target = if kept.len() == 1 {
            AcReduceTarget::Existing(kept[0])
        } else {
            AcReduceTarget::NewNode(ENode::AcMulti(op, kept))
        };
        return Some((target, MergeReason::AcCanonicalize));
    }
    None
}

fn dedup_idempotent_ac(op: EAcOp, args: &[EClassId]) -> Option<(AcReduceTarget, MergeReason)> {
    let mut deduped = args.to_vec();
    deduped.dedup();
    if deduped.len() < args.len() {
        let target = if deduped.len() == 1 {
            AcReduceTarget::Existing(deduped[0])
        } else {
            AcReduceTarget::NewNode(ENode::AcMulti(op, deduped))
        };
        return Some((target, MergeReason::AcCanonicalize));
    }
    None
}

pub(crate) fn map_limit_stop(err: EGraphError) -> Result<SaturationStopReason, SaturationError> {
    match err {
        EGraphError::NodeLimitExceeded { .. } => Ok(SaturationStopReason::NodeLimit),
        EGraphError::ClassLimitExceeded { .. } => Ok(SaturationStopReason::ClassLimit),
        EGraphError::RebuildLimitExceeded { .. } => Ok(SaturationStopReason::RebuildLimit),
        EGraphError::AcArityLimitExceeded { .. } => Ok(SaturationStopReason::AcArityLimit),
        other => Err(SaturationError::EGraph(other)),
    }
}
