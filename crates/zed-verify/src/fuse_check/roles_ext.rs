//! FlatMap shape matcher and Merger order-independence classifier backing [`super::roles`].

use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::analyze::{FlatMapShape, LoopRole};
use super::analyze_loop::{
    acc_used_only_structurally, find_sole_theta_in_region, match_induction_step,
    match_len_positive_guard, match_source_read,
};
use super::guards::{const_i64_val, resolve_region_param_alias, type_admits_atom};
use super::guards_algebra::{MonoidKind, classify_prim_monoid};
use super::index::{VerifyIndex, node_ins, node_outs};
use super::{FuseCheckContext, FuseCheckError};

/// Algebraic summary of `Merger` accumulator slots for order-independence checks.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum MergerOrderKind {
    ExactOrderIndependent,
    FloatRelaxedOnly,
    OrderSensitive,
}

pub(crate) fn match_flat_map_gamma(
    module: &ZirModule,
    idx: &VerifyIndex,
    outer_node: NodeId,
    outer_body: RegionId,
    gamma_nid: NodeId,
    brs: &[RegionId],
    acc_param: ValueId,
) -> Result<Option<FlatMapShape>, FuseCheckError> {
    let Some(cond_nid) = idx.producer(node_ins(module, gamma_nid)[0]) else {
        return Ok(None);
    };
    let Some(inner_len_val) = match_len_positive_guard(module, idx, cond_nid) else {
        return Ok(None);
    };
    let (Some(empty_br), Some(loop_br)) = (module.regions.get(brs[0]), module.regions.get(brs[1]))
    else {
        return Ok(None);
    };
    if empty_br.results.as_slice() != [acc_param] {
        return Ok(None);
    }
    let Some((inner_theta, inner_body)) = find_sole_theta_in_region(module, loop_br) else {
        return Ok(None);
    };
    let (it_in, it_out) = (
        node_ins(module, inner_theta),
        node_outs(module, inner_theta),
    );
    if it_in.len() != 2
        || const_i64_val(module, idx, it_in[0]) != Some(0)
        || it_in[1] != acc_param
        || loop_br.results.as_slice() != [it_out[1]]
    {
        return Ok(None);
    }
    if !acc_used_only_structurally(
        module,
        outer_body,
        acc_param,
        None,
        Some(brs[0]),
        Some(inner_theta),
    ) {
        return Err(FuseCheckError::NonStructuralAccEscape { node: outer_node });
    }
    match_flat_map_inner_body(
        module,
        idx,
        outer_node,
        gamma_nid,
        cond_nid,
        inner_body,
        inner_len_val,
    )
}

fn match_flat_map_inner_body(
    module: &ZirModule,
    idx: &VerifyIndex,
    outer_node: NodeId,
    gamma_nid: NodeId,
    cond_nid: NodeId,
    inner_body: RegionId,
    inner_len_val: ValueId,
) -> Result<Option<FlatMapShape>, FuseCheckError> {
    let Some(ireg) = module.regions.get(inner_body) else {
        return Ok(None);
    };
    if ireg.params.len() != 2 || ireg.results.len() != 3 {
        return Ok(None);
    }
    let Some((next_j, one_j, cont_j, len_v)) =
        match_induction_step(module, idx, inner_body, ireg, ireg.params[0])
    else {
        return Ok(None);
    };
    if len_v != inner_len_val {
        return Ok(None);
    }
    let Some((sub_seq, inner_elem_get, inner_elem_val, sub_is_range, _)) =
        match_source_read(module, idx, inner_body, ireg, ireg.params[0], inner_len_val)
    else {
        return Ok(None);
    };
    let Some(push_nid) = idx.producer(ireg.results[2]) else {
        return Ok(None);
    };
    if !matches!(
        module.nodes.get(push_nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::ArrayPush))
    ) {
        return Ok(None);
    }
    let p_ins = node_ins(module, push_nid);
    if p_ins.len() != 2
        || resolve_region_param_alias(module, idx, inner_body, ireg, p_ins[0]) != ireg.params[1]
    {
        return Ok(None);
    }
    if !acc_used_only_structurally(
        module,
        inner_body,
        ireg.params[1],
        Some(push_nid),
        None,
        None,
    ) {
        return Err(FuseCheckError::NonStructuralAccEscape { node: outer_node });
    }
    let mut inner_skip = vec![inner_elem_get, next_j, cont_j, push_nid];
    inner_skip.extend(one_j);
    Ok(Some(FlatMapShape {
        inner_outer: gamma_nid,
        inner_cond_node: cond_nid,
        inner_len_node: idx.producer(inner_len_val),
        inner_body,
        sub_seq,
        sub_is_range,
        inner_elem_get,
        inner_idx_param: ireg.params[0],
        inner_acc_param: ireg.params[1],
        inner_elem_val,
        inner_yielded: p_ins[1],
        inner_skip_nodes: inner_skip,
    }))
}

pub(crate) fn classify_merger_order(
    module: &ZirModule,
    idx: &VerifyIndex,
    body: RegionId,
    acc_params: &[ValueId],
    acc_inits: &[ValueId],
    acc_nexts: &[ValueId],
) -> MergerOrderKind {
    let Some(reg) = module.regions.get(body) else {
        return MergerOrderKind::OrderSensitive;
    };
    if acc_params.is_empty() {
        return MergerOrderKind::OrderSensitive;
    }
    let mut needs_relaxed_float = false;
    for ((&param, &init), &next) in acc_params.iter().zip(acc_inits).zip(acc_nexts) {
        let Some(prod) = idx.producer(next) else {
            return MergerOrderKind::OrderSensitive;
        };
        let Some(NodeKind::Prim(prim)) = module.nodes.get(prod).map(|n| n.kind) else {
            return MergerOrderKind::OrderSensitive;
        };
        let ins = node_ins(module, prod);
        let other = match ins {
            [a, b]
                if resolve_region_param_alias(module, idx, body, reg, *a) == param
                    && *b != param =>
            {
                *b
            }
            [a, b]
                if resolve_region_param_alias(module, idx, body, reg, *b) == param
                    && *a != param =>
            {
                *a
            }
            _ => return MergerOrderKind::OrderSensitive,
        };
        let Some(ty) = module.edge_fact(param).map(|f| &f.ty) else {
            return MergerOrderKind::OrderSensitive;
        };
        let Some(other_ty) = module.edge_fact(other).map(|f| &f.ty) else {
            return MergerOrderKind::OrderSensitive;
        };
        if type_admits_atom(ty) || type_admits_atom(other_ty) || other_ty != ty {
            return MergerOrderKind::OrderSensitive;
        }
        let Some(init_const) = idx.const_of(module, init) else {
            return MergerOrderKind::OrderSensitive;
        };
        match classify_prim_monoid(prim, ty, Some(init_const)) {
            Some(MonoidKind::ExactCommAssoc) => {}
            Some(MonoidKind::FloatCommNonAssoc) => needs_relaxed_float = true,
            Some(MonoidKind::ExactAssocNonComm) | None => return MergerOrderKind::OrderSensitive,
        }
    }
    if needs_relaxed_float {
        MergerOrderKind::FloatRelaxedOnly
    } else {
        MergerOrderKind::ExactOrderIndependent
    }
}

impl LoopRole {
    /// Checks whether this consumer is order-independent under `ctx`.
    pub(crate) fn check_order_compatible(
        &self,
        producer_node: NodeId,
        consumer_node: NodeId,
        ctx: &FuseCheckContext,
    ) -> Result<(), FuseCheckError> {
        match self {
            Self::Merger {
                order: MergerOrderKind::ExactOrderIndependent,
            } => Ok(()),
            Self::Merger {
                order: MergerOrderKind::FloatRelaxedOnly,
            } => {
                if ctx.determinism_relaxed {
                    Ok(())
                } else {
                    Err(FuseCheckError::StrictFloatDeterminism {
                        node: consumer_node,
                        reason: "reordering producer cannot fuse into IEEE float Merger under strict determinism",
                    })
                }
            }
            _ => Err(FuseCheckError::OrderViolation {
                producer: producer_node,
                consumer: consumer_node,
            }),
        }
    }
}
