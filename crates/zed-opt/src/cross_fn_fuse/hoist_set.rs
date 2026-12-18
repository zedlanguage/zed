//! Algebraic Set cross-function fusion (`Phase UMP-4`: Law M3) and shared
//! projected-stream (`MapKeys`/`MapValues`/`SeqOrderedValues`) reduction fusion
//! for Laws M2a, M2b, M3b, and M3c.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::{CanonF64, Int};
use zed_zir::par_fold_flags::{ParFoldFlags, op as pf_op};
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
    ZirType,
};

use super::clone::const_i64_of;
use super::hoist::CountedStreamConsumer;
use super::hoist_consumer::match_counted_stream_consumer;
use super::hoist_intra::try_fuse_else_wrapped_parfold;
use super::hoist_map::{
    MapFuseOutcome, collect_direct_uses_in_region, match_coll_builder_producer, mid_escapes_region,
    try_fuse_contains, try_fuse_count_len,
};
use super::hoist_map_emit::{
    CollBuilderProducer, CollEmitKind, emit_post_atom_gamma, emit_post_else_gamma,
    finalize_coll_rewrite, rewrite_coll_producer,
};
use super::hoist_parfold_emit::emit_const_in;
use super::map_key_injective::prove_theta_keys_injective;

/// Algebraic classification of a reduction consumer over `MapKeys`/`MapValues`/`Set`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ReductionAlgebra {
    /// Duplicate-invariant and order-invariant (`Min`, `Max`, `And`, `Or`).
    Idempotent,
    /// Associative + commutative integer/bit reduction (requires injectivity).
    AssocCommNonIdempotent,
    /// Order-sensitive or float reduction (rejected).
    Disallowed,
}

/// Attempts to fuse a non-escaping `SetMake` + `Theta` producer at `nid` in `rid`.
pub(super) fn try_hoist_set_producer(
    module: &mut ZirModule,
    root: RegionId,
    regions: &[RegionId],
    uses: &FastHashMap<ValueId, u32>,
    site: (RegionId, NodeId),
    pure_funcs: &[bool],
    empty_sym: Option<SymId>,
) -> Option<MapFuseOutcome> {
    let (rid, nid) = site;
    let prod = match_coll_builder_producer(module, uses, rid, nid, pure_funcs, true)?;
    if mid_escapes_region(module, regions, rid, prod.mid_val) {
        return None;
    }
    let consumers = collect_direct_uses_in_region(module, rid, prod.mid_val).unwrap_or_default();
    if consumers.len() != 1 {
        return None;
    }
    let use_nid = consumers[0];
    match module.nodes.as_slice()[use_nid.0 as usize].kind {
        NodeKind::Prim(PrimOp::SetContains) => {
            try_fuse_contains(module, root, &prod, use_nid).then_some(MapFuseOutcome::PointQuery)
        }
        NodeKind::Prim(PrimOp::SetLen) => try_fuse_count_len(module, root, &prod, use_nid)
            .then_some(MapFuseOutcome::InjectiveStream),
        NodeKind::Prim(PrimOp::SeqOrderedValues | PrimOp::MapKeys) => try_fuse_projected_stream(
            module, root, regions, uses, &prod, use_nid, false, pure_funcs, empty_sym,
        ),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm: None,
        } => try_fuse_else_wrapped_parfold(module, root, &prod, use_nid, body, arms, true),
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "fuses projected MapKeys/MapValues/SeqOrderedValues stream consumers under Laws M2a/M2b/M3"
)]
pub(super) fn try_fuse_projected_stream(
    module: &mut ZirModule,
    root: RegionId,
    regions: &[RegionId],
    uses: &FastHashMap<ValueId, u32>,
    prod: &CollBuilderProducer,
    proj_nid: NodeId,
    use_val: bool,
    pure_funcs: &[bool],
    empty_sym: Option<SymId>,
) -> Option<MapFuseOutcome> {
    if prod.has_remove {
        return None;
    }
    let proj_v = module.node_outputs(proj_nid).unwrap_or(&[])[0];
    if mid_escapes_region(module, regions, prod.region, proj_v) {
        return None;
    }
    let proj_uses = collect_direct_uses_in_region(module, prod.region, proj_v).unwrap_or_default();
    let injective = prove_theta_keys_injective(
        module,
        prod.prod_body,
        &prod.insert_keys,
        prod.max_inserts_per_iter,
    )
    .is_proven();

    if proj_uses.len() == 1
        && let NodeKind::ElseHandle {
            body,
            arms,
            default_arm: None,
        } = module.nodes.as_slice()[proj_uses[0].0 as usize].kind
        && let Some((op_flag, handler_reg, out_v, elem_fact)) =
            match_else_parfold_on(module, proj_uses[0], body, arms, proj_v)
    {
        return fuse_projected_parfold(
            module,
            root,
            prod,
            proj_nid,
            proj_uses[0],
            op_flag,
            handler_reg,
            out_v,
            elem_fact,
            use_val,
            injective,
        );
    }

    if proj_uses.len() == 1
        && module.nodes.get(proj_uses[0]).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::ParFold))
        && let Some(ins) = module.node_inputs(proj_uses[0])
        && ins.len() == 2
        && ins[0] == proj_v
        && let Some(op_flag) = decode_parfold_op(module, ins[1])
        && let Some(esym) = empty_sym
        && let Some(&out_v) = module.node_outputs(proj_uses[0]).and_then(|o| o.first())
    {
        let elem_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
        return fuse_projected_bare_parfold(
            module,
            root,
            prod,
            proj_nid,
            proj_uses[0],
            op_flag,
            esym,
            out_v,
            elem_fact,
            use_val,
            injective,
        );
    }

    let loop_nid = proj_uses.iter().copied().find(|&u| {
        matches!(
            module.nodes.get(u).map(|n| n.kind),
            Some(NodeKind::Gamma { .. })
        )
    })?;
    if !proj_uses.iter().all(|&u| {
        u == loop_nid
            || matches!(
                module.nodes.get(u).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::ArrayLen))
            )
    }) {
        return None;
    }
    let cons =
        match_counted_stream_consumer(module, uses, prod.region, proj_v, loop_nid, pure_funcs)?;
    if cons.uses_idx || cons.acc_slots.len() != 1 {
        return None;
    }
    let alg = classify_stream_consumer_algebra(module, &cons);
    let outcome = check_law_eligibility(alg, use_val, injective)?;
    let slot = &cons.acc_slots[0];
    let caller_out = slot.caller_out?;
    let final_outs = rewrite_coll_producer(
        module,
        prod,
        &CollEmitKind::StreamFold {
            consumer: &cons,
            use_val,
        },
        &[slot.init_val],
        std::slice::from_ref(&slot.fact),
    )?;
    let mut dead: FastHashSet<NodeId> = [
        prod.init_make_node,
        proj_nid,
        cons.outer_node,
        cons.pre_len_node,
        cons.pre_cmp_node,
    ]
    .into_iter()
    .collect();
    dead.extend(proj_uses.iter().copied().filter(|&u| {
        matches!(
            module.nodes.get(u).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayLen))
        )
    }));
    let subst: FastHashMap<ValueId, ValueId> = [(caller_out, final_outs[0])].into_iter().collect();
    finalize_coll_rewrite(
        module,
        (root, prod.region),
        prod.outer_node,
        &[],
        &[],
        &dead,
        &subst,
    );
    Some(outcome)
}

#[expect(
    clippy::too_many_arguments,
    reason = "splices ParFold accumulator and ElseHandle empty fallback for projected Map/Set stream"
)]
pub(super) fn fuse_projected_parfold(
    module: &mut ZirModule,
    root: RegionId,
    prod: &CollBuilderProducer,
    proj_nid: NodeId,
    else_nid: NodeId,
    op_flag: u8,
    handler_reg: RegionId,
    out_v: ValueId,
    elem_fact: EdgeFact,
    use_val: bool,
    injective: bool,
) -> Option<MapFuseOutcome> {
    let alg = classify_pf_op_algebra(op_flag, &elem_fact.ty);
    let outcome = check_law_eligibility(alg, use_val, injective)?;
    let (zv_n, zv_v) = emit_scalar_zero_const(module, prod.region, &elem_fact.ty)?;
    let (f_n, f_v) = emit_const_in(module, prod.region, ConstVal::Bool(false), ZirType::Bool);
    let final_outs = rewrite_coll_producer(
        module,
        prod,
        &CollEmitKind::ParFold {
            op_flag,
            use_val,
            elem_fact: elem_fact.clone(),
        },
        &[f_v, zv_v],
        &[EdgeFact::typed(ZirType::Bool), elem_fact.clone()],
    )?;
    let (post_g, post_v) = emit_post_else_gamma(
        module,
        prod.region,
        final_outs[0],
        final_outs[1],
        handler_reg,
        elem_fact,
    )?;
    let dead: FastHashSet<NodeId> = [prod.init_make_node, proj_nid, else_nid]
        .into_iter()
        .collect();
    let subst: FastHashMap<ValueId, ValueId> = [(out_v, post_v)].into_iter().collect();
    finalize_coll_rewrite(
        module,
        (root, prod.region),
        prod.outer_node,
        &[f_n, zv_n],
        &[post_g],
        &dead,
        &subst,
    );
    Some(outcome)
}

fn check_law_eligibility(
    alg: ReductionAlgebra,
    use_val: bool,
    injective: bool,
) -> Option<MapFuseOutcome> {
    match alg {
        ReductionAlgebra::Idempotent if !use_val => Some(MapFuseOutcome::IdempotentFold),
        ReductionAlgebra::Idempotent if injective => Some(MapFuseOutcome::InjectiveStream),
        ReductionAlgebra::AssocCommNonIdempotent if injective => {
            Some(MapFuseOutcome::InjectiveStream)
        }
        _ => None,
    }
}

fn match_else_parfold_on(
    module: &ZirModule,
    else_nid: NodeId,
    body: RegionId,
    arms: zed_zir::IdSpan,
    proj_v: ValueId,
) -> Option<(u8, RegionId, ValueId, EdgeFact)> {
    let arm_slice = module.else_arms(arms).unwrap_or(&[]);
    if arm_slice.len() != 1 {
        return None;
    }
    let breg = &module.regions.as_slice()[body.0 as usize];
    let &[res_v] = breg.results.as_slice() else {
        return None;
    };
    let ValueOrigin::NodeOutput {
        node: pf_nid,
        index: 0,
    } = module.values.as_slice()[res_v.0 as usize].origin
    else {
        return None;
    };
    if module.nodes.as_slice()[pf_nid.0 as usize].kind != NodeKind::Prim(PrimOp::ParFold) {
        return None;
    }
    let ins = module.node_inputs(pf_nid).unwrap_or(&[]);
    if ins.len() != 2 || ins[0] != proj_v {
        return None;
    }
    let op_flag = decode_parfold_op(module, ins[1])?;
    let out_v = module.node_outputs(else_nid).unwrap_or(&[])[0];
    let elem_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
    Some((op_flag, arm_slice[0].handler, out_v, elem_fact))
}

fn classify_pf_op_algebra(op_flag: u8, ty: &ZirType) -> ReductionAlgebra {
    match op_flag {
        pf_op::MIN | pf_op::MAX | pf_op::AND | pf_op::OR => ReductionAlgebra::Idempotent,
        pf_op::ADD | pf_op::MUL | pf_op::BIT_AND | pf_op::BIT_OR | pf_op::BIT_XOR
            if matches!(
                unwrap_fallible_scalar_ty(ty),
                ZirType::Int | ZirType::Unknown
            ) =>
        {
            ReductionAlgebra::AssocCommNonIdempotent
        }
        _ => ReductionAlgebra::Disallowed,
    }
}

fn classify_prim_algebra(op: PrimOp, ty: &ZirType) -> ReductionAlgebra {
    match op {
        PrimOp::And | PrimOp::Or => ReductionAlgebra::Idempotent,
        PrimOp::Add | PrimOp::Mul | PrimOp::BitAnd | PrimOp::BitOr | PrimOp::BitXor
            if matches!(
                unwrap_fallible_scalar_ty(ty),
                ZirType::Int | ZirType::Unknown
            ) =>
        {
            ReductionAlgebra::AssocCommNonIdempotent
        }
        _ => ReductionAlgebra::Disallowed,
    }
}

fn classify_stream_consumer_algebra(
    module: &ZirModule,
    cons: &CountedStreamConsumer,
) -> ReductionAlgebra {
    let slot = &cons.acc_slots[0];
    let acc_ty = &slot.fact.ty;
    let Some(ValueOrigin::NodeOutput { node, .. }) =
        module.values.get(slot.body_next).map(|v| v.origin)
    else {
        return ReductionAlgebra::Disallowed;
    };
    match module.nodes.get(node).map(|n| n.kind) {
        Some(NodeKind::Prim(op)) => classify_prim_algebra(op, acc_ty),
        Some(NodeKind::Gamma { .. }) if matches!(acc_ty, ZirType::Bool | ZirType::Int) => {
            if matches!(acc_ty, ZirType::Bool) {
                ReductionAlgebra::Idempotent
            } else {
                ReductionAlgebra::AssocCommNonIdempotent
            }
        }
        _ => ReductionAlgebra::Disallowed,
    }
}

pub(super) fn theta_owns_builder_op(module: &ZirModule, theta_body: RegionId) -> bool {
    let mut work = vec![theta_body];
    while let Some(rid) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            if matches!(
                kind,
                NodeKind::Prim(PrimOp::ArrayPush | PrimOp::MapSet | PrimOp::SetInsert)
            ) {
                return true;
            }
            if !matches!(kind, NodeKind::Theta { .. } | NodeKind::Lambda { .. }) {
                crate::inline_small_clone::push_child_regions(module, kind, &mut work);
            }
        }
    }
    false
}

#[expect(
    clippy::too_many_arguments,
    reason = "splices bare/ElseBody ParFold accumulator"
)]
fn fuse_projected_bare_parfold(
    module: &mut ZirModule,
    root: RegionId,
    prod: &CollBuilderProducer,
    proj_nid: NodeId,
    pf_nid: NodeId,
    op_flag: u8,
    empty_sym: SymId,
    out_v: ValueId,
    elem_fact: EdgeFact,
    use_val: bool,
    injective: bool,
) -> Option<MapFuseOutcome> {
    let alg = classify_pf_op_algebra(op_flag, &elem_fact.ty);
    let outcome = check_law_eligibility(alg, use_val, injective)?;
    let (zv_n, zv_v) = emit_scalar_zero_const(module, prod.region, &elem_fact.ty)?;
    let (f_n, f_v) = emit_const_in(module, prod.region, ConstVal::Bool(false), ZirType::Bool);
    let final_outs = rewrite_coll_producer(
        module,
        prod,
        &CollEmitKind::ParFold {
            op_flag,
            use_val,
            elem_fact: elem_fact.clone(),
        },
        &[f_v, zv_v],
        &[EdgeFact::typed(ZirType::Bool), elem_fact.clone()],
    )?;
    let (post_g, post_v) = emit_post_atom_gamma(
        module,
        prod.region,
        final_outs[0],
        final_outs[1],
        empty_sym,
        elem_fact,
    );
    let dead: FastHashSet<NodeId> = [prod.init_make_node, proj_nid, pf_nid]
        .into_iter()
        .collect();
    let subst: FastHashMap<ValueId, ValueId> = [(out_v, post_v)].into_iter().collect();
    finalize_coll_rewrite(
        module,
        (root, prod.region),
        prod.outer_node,
        &[f_n, zv_n],
        &[post_g],
        &dead,
        &subst,
    );
    Some(outcome)
}

pub(super) fn decode_parfold_op(module: &ZirModule, v: ValueId) -> Option<u8> {
    let raw = const_i64_of(module, v)?;
    ParFoldFlags::decode(raw)
        .map(|f| f.op)
        .or_else(|| u8::try_from(raw).ok())
}

/// Unwraps `Union([T, Atom(_)...])` to the sole non-atom scalar type `T`.
pub(super) fn unwrap_fallible_scalar_ty(ty: &ZirType) -> &ZirType {
    if let ZirType::Union(ms) = ty {
        let mut non_atom = ms.iter().filter(|m| !matches!(m, ZirType::Atom(_)));
        if let (Some(first), None) = (non_atom.next(), non_atom.next()) {
            return first;
        }
    }
    ty
}

/// Emits a typed zero constant in `rid` for scalar types (`Int`, `F64`, `Bool`).
pub(super) fn emit_scalar_zero_const(
    module: &mut ZirModule,
    rid: RegionId,
    ty: &ZirType,
) -> Option<(NodeId, ValueId)> {
    let (cv, ct) = match unwrap_fallible_scalar_ty(ty) {
        ZirType::Int | ZirType::Unknown => (ConstVal::Int(Int::from(0)), ZirType::Int),
        ZirType::F64 => (ConstVal::F64(CanonF64::new(0.0)), ZirType::F64),
        ZirType::Bool => (ConstVal::Bool(false), ZirType::Bool),
        _ => return None,
    };
    Some(emit_const_in(module, rid, cv, ct))
}
