//! High-ZIR morphism and scan combinator analyzer (`Reindex`, `Discard`,
//! `Group`, `PrefixScan`) backing [`super::analyze`].

use zed_zir::{EdgeFact, NodeId, PrimOp, RegionId, ValueId, ZirModule, ZirRemapOp, ZirType};

use super::analyze::{HighNode, HighOp};
use super::guards::{is_pure_total_lambda_val, lambda_arity, lambda_body_of, value_non_atom_pure};
use super::guards_algebra::check_prefix_scan_sound;
use super::index::{VerifyIndex, node_ins, node_outs};
use super::{FuseCheckContext, FuseCheckError};

fn replay_err(step: usize, reason: &'static str) -> FuseCheckError {
    FuseCheckError::ReplayMismatch { step, reason }
}

#[expect(
    clippy::too_many_arguments,
    reason = "High-ZIR node analyzer dispatches Reindex, Discard, Group, and PrefixScan"
)]
pub(crate) fn analyze_high_node(
    module: &ZirModule,
    idx: &VerifyIndex,
    ctx: &FuseCheckContext,
    rid: RegionId,
    nid: NodeId,
    pos: usize,
    op: PrimOp,
    step_idx: usize,
) -> Result<HighNode, FuseCheckError> {
    let ins = node_ins(module, nid);
    let &[out_val] = node_outs(module, nid) else {
        return Err(replay_err(
            step_idx,
            "High-ZIR node must have exactly 1 output",
        ));
    };
    let out_fact = module.edge_fact(out_val).cloned().unwrap_or_default();
    let high_op = match op {
        PrimOp::Reindex => analyze_high_reindex(module, idx, nid, ins, step_idx)?,
        PrimOp::Discard => analyze_high_discard(module, idx, nid, ins, step_idx)?,
        PrimOp::Group => analyze_high_group(module, idx, nid, ins, step_idx)?,
        PrimOp::PrefixScan => analyze_high_scan(module, idx, ctx, nid, ins, &out_fact)?,
        _ => {
            return Err(replay_err(
                step_idx,
                "primitive is not a fusible High-ZIR combinator",
            ));
        }
    };
    Ok(HighNode {
        region: rid,
        node: nid,
        pos_in_region: pos,
        out_val,
        out_fact,
        op: high_op,
    })
}

fn analyze_high_reindex(
    module: &ZirModule,
    idx: &VerifyIndex,
    nid: NodeId,
    ins: &[ValueId],
    step_idx: usize,
) -> Result<HighOp, FuseCheckError> {
    let Some(info) = idx.remap_of(module, nid).cloned() else {
        return Err(replay_err(step_idx, "Reindex missing remap metadata"));
    };
    if !info.is_fusible_logical_op() || ins.len() < 2 || ins.len() > 3 {
        return Err(replay_err(
            step_idx,
            "Reindex is not a fusible logical op or has invalid arity",
        ));
    }
    if !lambda_pure_non_failing(module, idx, ins[1], 1) {
        return Err(replay_err(
            step_idx,
            "Reindex key_fn is not a pure total 1-arg lambda",
        ));
    }
    if let Some(&vf) = ins.get(2)
        && !lambda_pure_non_failing(module, idx, vf, 1)
    {
        return Err(replay_err(
            step_idx,
            "Reindex val_fn is not a pure total 1-arg lambda",
        ));
    }
    Ok(HighOp::Reindex {
        src: ins[0],
        key_fn: ins[1],
        val_fn: ins.get(2).copied(),
        info,
    })
}

fn analyze_high_discard(
    module: &ZirModule,
    idx: &VerifyIndex,
    nid: NodeId,
    ins: &[ValueId],
    step_idx: usize,
) -> Result<HighOp, FuseCheckError> {
    let Some(info) = idx.remap_of(module, nid) else {
        return Err(replay_err(step_idx, "Discard missing remap metadata"));
    };
    if matches!(info.op, ZirRemapOp::Discard { top_down: true }) {
        return Err(FuseCheckError::TopDownDiscardUnsupported { node: nid });
    }
    if !info.is_fusible_logical_op()
        || !matches!(info.op, ZirRemapOp::Discard { top_down: false })
        || ins.len() != 2
    {
        return Err(replay_err(
            step_idx,
            "Discard is not a fusible flat logical discard",
        ));
    }
    let Some((arity, res_c)) = lambda_arity(module, idx, ins[1]) else {
        return Err(replay_err(step_idx, "Discard predicate is not a lambda"));
    };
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
        return Err(replay_err(
            step_idx,
            "Discard predicate is not a pure total bool 1/2-arg lambda",
        ));
    }
    Ok(HighOp::Discard {
        src: ins[0],
        pred_fn: ins[1],
        pred_arity: arity,
    })
}

fn analyze_high_group(
    module: &ZirModule,
    idx: &VerifyIndex,
    nid: NodeId,
    ins: &[ValueId],
    step_idx: usize,
) -> Result<HighOp, FuseCheckError> {
    let Some(info) = idx.remap_of(module, nid) else {
        return Err(replay_err(step_idx, "Group missing remap metadata"));
    };
    if !info.is_fusible_logical_op() || ins.len() != 2 {
        return Err(replay_err(step_idx, "Group is not a fusible logical op"));
    }
    let Some((arity, res_c)) = lambda_arity(module, idx, ins[1]) else {
        return Err(replay_err(step_idx, "Group key_fn is not a lambda"));
    };
    if res_c != 1
        || !(arity == 1 || arity == 2)
        || !lambda_pure_non_failing(module, idx, ins[1], arity)
    {
        return Err(replay_err(
            step_idx,
            "Group key_fn is not a pure total 1/2-arg lambda",
        ));
    }
    Ok(HighOp::Group {
        src: ins[0],
        key_fn: ins[1],
        key_arity: arity,
    })
}

fn analyze_high_scan(
    module: &ZirModule,
    idx: &VerifyIndex,
    ctx: &FuseCheckContext,
    nid: NodeId,
    ins: &[ValueId],
    out_fact: &EdgeFact,
) -> Result<HighOp, FuseCheckError> {
    let exclusive = check_prefix_scan_sound(module, idx, nid, &out_fact.ty, ctx)?;
    if !lambda_pure_non_failing(module, idx, ins[2], 2) {
        return Err(FuseCheckError::UnsoundPrefixScan {
            node: nid,
            reason: "PrefixScan step_fn is not a pure total 2-arg lambda",
        });
    }
    if !value_non_atom_pure(module, idx, ins[3]) {
        return Err(FuseCheckError::UnsoundPrefixScan {
            node: nid,
            reason: "PrefixScan init is not pure and failure-free",
        });
    }
    Ok(HighOp::PrefixScan {
        src: ins[0],
        step_fn: ins[2],
        init: ins[3],
        exclusive,
    })
}

fn lambda_pure_non_failing(
    module: &ZirModule,
    idx: &VerifyIndex,
    lam: ValueId,
    expected_arity: usize,
) -> bool {
    lambda_arity(module, idx, lam) == Some((expected_arity, 1))
        && is_pure_total_lambda_val(module, idx, lam)
}
