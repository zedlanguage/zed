//! High-ZIR morphism and scan combinator analyzer (`Reindex`, `Discard`,
//! `Group`, `PrefixScan`) backing [`super::analyze`].

use zed_verify::BuilderKind;
use zed_zir::{
    EdgeFact, NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, ValueId, ZirModule, ZirRemapOp,
    ZirType,
};

use crate::laws::guards::{
    is_pure_total_lambda_val, lambda_arity, lambda_body_of, value_non_atom_pure,
};
use crate::laws::index::ModuleIndex;

use super::FuseConfig;
use super::analyze::{HighNode, HighOp};
use super::analyze_loop::{node_ins, node_outs};
use super::guards::{const_i64_val, fuse_region_cannot_fail, prefix_scan_sound_to_sequentialize};

pub(crate) fn try_analyze_high_node(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &FuseConfig,
    rid: RegionId,
    nid: NodeId,
) -> Option<HighNode> {
    let Some(NodeKind::Prim(op)) = module.nodes.get(nid).map(|n| n.kind) else {
        return None;
    };
    let ins = node_ins(module, nid);
    let outs = node_outs(module, nid);
    let &[out_val] = outs else {
        return None;
    };
    let out_fact = module.edge_fact(out_val).cloned().unwrap_or_default();
    let high_op = match op {
        PrimOp::Reindex => analyze_high_reindex(module, idx, nid, ins)?,
        PrimOp::Discard => analyze_high_discard(module, idx, nid, ins)?,
        PrimOp::Group => analyze_high_group(module, idx, nid, ins)?,
        PrimOp::PrefixScan => analyze_high_scan(module, idx, config, nid, ins, &out_fact)?,
        _ => return None,
    };
    Some(HighNode {
        region: rid,
        node: nid,
        out_val,
        out_fact,
        op: high_op,
    })
}

fn analyze_high_reindex(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    ins: &[ValueId],
) -> Option<HighOp> {
    let info: NodeRemapInfo = idx.remap_of(module, nid)?.clone();
    if !info.is_fusible_logical_op() || ins.len() < 2 || ins.len() > 3 {
        return None;
    }
    if !lambda_pure_non_failing(module, idx, ins[1], 1) {
        return None;
    }
    if let Some(&vf) = ins.get(2)
        && !lambda_pure_non_failing(module, idx, vf, 1)
    {
        return None;
    }
    Some(HighOp::Reindex {
        src: ins[0],
        key_fn: ins[1],
        val_fn: ins.get(2).copied(),
        info,
    })
}

fn analyze_high_discard(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    ins: &[ValueId],
) -> Option<HighOp> {
    let info = idx.remap_of(module, nid)?;
    // Reject `top_down: true` recursive prefix-closed discards; only flat
    // element-wise `Discard { top_down: false }` lowers to a flat filter stage.
    if !info.is_fusible_logical_op()
        || !matches!(info.op, ZirRemapOp::Discard { top_down: false })
        || ins.len() != 2
    {
        return None;
    }
    let (arity, res_c) = lambda_arity(module, idx, ins[1])?;
    let body_is_bool = lambda_body_of(module, idx, ins[1])
        .and_then(|b| module.regions.get(b))
        .and_then(|r| r.results.first().copied())
        .and_then(|v| module.edge_fact(v))
        .is_some_and(|f| matches!(f.ty, ZirType::Bool));
    if res_c != 1
        || !(arity == 1 || arity == 2)
        || !lambda_pure_non_failing(module, idx, ins[1], arity)
        || !body_is_bool
    {
        return None;
    }
    Some(HighOp::Discard {
        src: ins[0],
        pred_fn: ins[1],
        pred_arity: arity,
    })
}

fn analyze_high_group(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    ins: &[ValueId],
) -> Option<HighOp> {
    let info = idx.remap_of(module, nid)?;
    if !info.is_fusible_logical_op() || ins.len() != 2 {
        return None;
    }
    let (arity, res_c) = lambda_arity(module, idx, ins[1])?;
    if res_c != 1
        || !(arity == 1 || arity == 2)
        || !lambda_pure_non_failing(module, idx, ins[1], arity)
    {
        return None;
    }
    Some(HighOp::Group {
        src: ins[0],
        key_fn: ins[1],
        key_arity: arity,
    })
}

fn analyze_high_scan(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &FuseConfig,
    nid: NodeId,
    ins: &[ValueId],
    out_fact: &EdgeFact,
) -> Option<HighOp> {
    // `PrimOp::PrefixScan` ALWAYS produces a sequence (`Array`); never silently
    // lower `Unknown`, `Map`, `Set`, or scalar output facts!
    if ins.len() != 4
        || !matches!(out_fact.ty, ZirType::Array(_))
        || !prefix_scan_sound_to_sequentialize(module, idx, nid, config)
        || !lambda_pure_non_failing(module, idx, ins[2], 2)
        || !value_non_atom_pure(module, idx, ins[3])
    {
        return None;
    }
    let flags = const_i64_val(module, idx, ins[1])?;
    Some(HighOp::PrefixScan {
        src: ins[0],
        step_fn: ins[2],
        init: ins[3],
        exclusive: (flags & 3) == 1,
    })
}

fn lambda_pure_non_failing(
    module: &ZirModule,
    idx: &ModuleIndex,
    lam: ValueId,
    expected_arity: usize,
) -> bool {
    lambda_arity(module, idx, lam) == Some((expected_arity, 1))
        && is_pure_total_lambda_val(module, idx, lam)
        && lambda_body_of(module, idx, lam).is_some_and(|b| fuse_region_cannot_fail(module, idx, b))
}

impl HighOp {
    pub(crate) const fn consumer_builder_kind(&self) -> Option<BuilderKind> {
        match self {
            Self::Reindex { .. } | Self::Discard { .. } => Some(BuilderKind::Appender),
            Self::PrefixScan { .. } => Some(BuilderKind::Merger),
            Self::Group { .. } => Some(BuilderKind::GroupMerger),
        }
    }

    pub(crate) const fn src(&self) -> ValueId {
        match self {
            Self::Reindex { src, .. }
            | Self::Discard { src, .. }
            | Self::Group { src, .. }
            | Self::PrefixScan { src, .. } => *src,
        }
    }
}
