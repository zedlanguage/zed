//! Type soundness, canonical idempotence detection, and strict side-node
//! safety verification for [`crate::converge`].

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType,
};

use super::analyze::{
    ArgSlot, ConvergeTarget, FixpointMatch, ModuleSummary, def_of, gamma_brs, node_ins, node_kind,
    node_outs, peel_load_param, push_all_child_regions, region_nodes, single_result,
};
use super::analyze_lens::{array_idx_in_bounds, collect_known_array_lens};
use super::analyze_loop::match_atom_const;
use super::analyze_parent::{GUARD_NOT_FOUND, else_handle_guard_mask};
use super::cert::ConvergeKind;

fn is_exact_eq_type(ty: &ZirType) -> bool {
    matches!(
        ty,
        ZirType::Int | ZirType::Bool | ZirType::Str | ZirType::Unit
    )
}

/// Verifies non-float exact-equality `cur_ty`, exact parameter/result `EdgeFact`
/// agreement between the caller and `step_callee`, and container type consistency.
pub(crate) fn verify_match_types(module: &ZirModule, fbody: RegionId, m: &FixpointMatch) -> bool {
    if !is_exact_eq_type(&m.cur_ty) {
        return false;
    }
    let Some(freg) = module.regions.get(fbody).filter(|r| r.results.len() == 1) else {
        return false;
    };
    let Some(sreg) = module
        .funcs
        .get(m.step_callee)
        .and_then(|f| module.regions.get(f.body))
        .filter(|r| r.results.len() == 1 && r.params.len() == m.call_arg_map.len())
    else {
        return false;
    };
    let val_ty = |v: ValueId| module.edge_facts.get(v.index()).map(|f| &f.ty);
    let base_ok = val_ty(freg.results[0]) == Some(&m.cur_ty)
        && freg.params.get(m.cur_param_idx).and_then(|&p| val_ty(p)) == Some(&m.cur_ty)
        && val_ty(sreg.results[0]) == Some(&m.cur_ty)
        && sreg
            .params
            .iter()
            .zip(m.call_arg_map.iter())
            .all(|(&sp, &slot)| match slot {
                ArgSlot::CurState => val_ty(sp) == Some(&m.cur_ty),
                ArgSlot::OuterParam(idx) => freg
                    .params
                    .get(idx)
                    .is_some_and(|&fp| val_ty(sp) == val_ty(fp)),
            });
    let bound_ok = match m.target {
        ConvergeTarget::Unbounded => true,
        ConvergeTarget::BoundedLen {
            bound_par_idx,
            len_op,
        } => freg
            .params
            .get(bound_par_idx)
            .and_then(|&p| val_ty(p))
            .is_some_and(|ty| match len_op {
                PrimOp::ArrayLen => matches!(ty, ZirType::Array(_)),
                PrimOp::MapLen => matches!(ty, ZirType::Map(_, _)),
                _ => false,
            }),
    };
    base_ok && bound_ok
}

pub(crate) fn is_already_canonical(
    module: &ZirModule,
    summary: &ModuleSummary,
    fbody: RegionId,
) -> bool {
    module.regions.get(fbody).is_some_and(|reg| {
        reg.results.len() == 1
            && def_of(&summary.def_node, reg.results[0]).is_some_and(|nid| {
                match node_kind(module, nid) {
                    Some(NodeKind::Theta { body: tbody }) if reg.nodes.len() <= 2 => {
                        is_canonical_unbounded_body(module, summary, tbody)
                    }
                    Some(NodeKind::Gamma { branches }) if reg.nodes.len() <= 5 => {
                        let brs = gamma_brs(module, branches);
                        brs.len() == 2
                            && single_result(module, brs[1])
                                .and_then(|r| def_of(&summary.def_node, r))
                                .and_then(|tn| match node_kind(module, tn) {
                                    Some(NodeKind::Theta { body }) => Some(body),
                                    _ => None,
                                })
                                .is_some_and(|tbody| {
                                    is_canonical_bounded_body(module, summary, tbody)
                                })
                    }
                    _ => false,
                }
            })
    })
}

fn is_canonical_unbounded_body(
    module: &ZirModule,
    summary: &ModuleSummary,
    tbody: RegionId,
) -> bool {
    module.regions.get(tbody).is_some_and(|treg| {
        treg.params.len() == 1
            && treg.results.len() == 2
            && treg.nodes.len() <= 3
            && def_of(&summary.def_node, treg.results[0]).is_some_and(|ne_nid| {
                node_kind(module, ne_nid) == Some(NodeKind::Prim(PrimOp::Ne))
                    && node_ins(module, ne_nid) == [treg.results[1], treg.params[0]]
            })
            && def_of(&summary.def_node, treg.results[1]).is_some_and(|app_nid| {
                matches!(
                    node_kind(module, app_nid),
                    Some(NodeKind::Apply {
                        target: ApplyTarget::Direct(_)
                    })
                )
            })
    })
}

fn is_canonical_bounded_body(module: &ZirModule, summary: &ModuleSummary, tbody: RegionId) -> bool {
    module.regions.get(tbody).is_some_and(|treg| {
        treg.params.len() == 2
            && treg.results.len() == 3
            && treg.nodes.len() <= 7
            && def_of(&summary.def_node, treg.results[0]).is_some_and(|and_nid| {
                node_kind(module, and_nid) == Some(NodeKind::Prim(PrimOp::And))
            })
            && def_of(&summary.def_node, treg.results[2]).is_some_and(|app_nid| {
                matches!(
                    node_kind(module, app_nid),
                    Some(NodeKind::Apply {
                        target: ApplyTarget::Direct(_)
                    })
                )
            })
    })
}

struct SafeCheckCtx<'a> {
    self_fid: FuncId,
    step_callee: FuncId,
    matched_theta: Option<NodeId>,
    matched_rec_apply: Option<NodeId>,
    is_loop: bool,
    is_indexed: bool,
    gmask: u8,
    allowed_map_get: Option<NodeId>,
    known_lens: &'a FastHashMap<ValueId, usize>,
}

/// Ensures no fallible, effectful, divergent, or observable side node exists
/// anywhere in `fbody` outside the verified matched subgraph.
pub(crate) fn region_is_converge_safe_for_kind(
    module: &ZirModule,
    summary: &ModuleSummary,
    fbody: RegionId,
    m: &FixpointMatch,
) -> bool {
    let is_loop = matches!(
        m.kind,
        ConvergeKind::LoopUntilFixpoint
            | ConvergeKind::LoopBreakFixpoint
            | ConvergeKind::BoundedAncestorLoop
    );
    let is_indexed = m.kind == ConvergeKind::BoundedAncestorIndexed;
    let mut atom_consts: FastHashSet<ValueId> = FastHashSet::default();
    let known_lens = collect_known_array_lens(module, &summary.def_node, fbody);
    let mut stack = vec![(fbody, 0u8)];
    while let Some((rid, gmask)) = stack.pop() {
        for &nid in region_nodes(module, rid) {
            let Some(kind) = node_kind(module, nid) else {
                continue;
            };
            if let NodeKind::Const(cid) = kind
                && matches!(module.const_val(cid), Some(ConstVal::Atom(_)))
            {
                if !is_loop {
                    return false;
                }
                atom_consts.extend(node_outs(module, nid).iter().copied());
                continue;
            }
            let ctx = SafeCheckCtx {
                self_fid: m.fid,
                step_callee: m.step_callee,
                matched_theta: m.matched_theta,
                matched_rec_apply: m.matched_rec_apply,
                is_loop,
                is_indexed,
                gmask,
                allowed_map_get: m.allowed_map_get,
                known_lens: &known_lens,
            };
            if !check_converge_node_safe(module, summary, &ctx, (nid, kind), &mut stack) {
                return false;
            }
        }
    }
    atom_consts.is_empty() || atom_consts_only_in_record_or_buf(module, fbody, &atom_consts)
}

fn check_converge_node_safe(
    module: &ZirModule,
    summary: &ModuleSummary,
    ctx: &SafeCheckCtx<'_>,
    item: (NodeId, NodeKind),
    stack: &mut Vec<(RegionId, u8)>,
) -> bool {
    let (nid, kind) = item;
    match kind {
        NodeKind::Return | NodeKind::LoadParam { .. } => true,
        NodeKind::Apply {
            target: ApplyTarget::Direct(c),
        } => c == ctx.step_callee || (c == ctx.self_fid && ctx.matched_rec_apply == Some(nid)),
        NodeKind::Const(cid) => matches!(
            module.const_val(cid),
            Some(ConstVal::Int(_) | ConstVal::Bool(_) | ConstVal::Unit | ConstVal::Str(_))
        ),
        NodeKind::Gamma { branches } => {
            for &br in gamma_brs(module, branches) {
                stack.push((br, ctx.gmask));
            }
            true
        }
        NodeKind::Theta { body } if ctx.matched_theta == Some(nid) => {
            stack.push((body, ctx.gmask));
            true
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } if ctx.is_indexed => {
            let added = else_handle_guard_mask(
                module,
                arms,
                default_arm,
                summary.oob_sym,
                summary.not_found_sym,
            );
            stack.push((body, ctx.gmask | added));
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                stack.push((arm.handler, ctx.gmask));
            }
            if let Some(dr) = default_arm {
                stack.push((dr, ctx.gmask));
            }
            true
        }
        NodeKind::Prim(op) => check_converge_prim_safe(module, &summary.def_node, ctx, (nid, op)),
        _ => false,
    }
}

fn check_converge_prim_safe(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    ctx: &SafeCheckCtx<'_>,
    item: (NodeId, PrimOp),
) -> bool {
    let (nid, op) = item;
    let ins = node_ins(module, nid);
    match op {
        PrimOp::Eq
        | PrimOp::Ne
        | PrimOp::Lt
        | PrimOp::Le
        | PrimOp::Gt
        | PrimOp::Ge
        | PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Not
        | PrimOp::And
        | PrimOp::Or
        | PrimOp::ArrayLen
        | PrimOp::MapLen
        | PrimOp::ArrayMake
        | PrimOp::MapMake
        | PrimOp::MapSet
        | PrimOp::RecordMake => true,
        PrimOp::RecordGet(field_sym) => {
            ctx.is_loop
                && ins.len() == 1
                && def_of(def_node, peel_load_param(module, def_node, ins[0])).is_some_and(|rn| {
                    let rins = node_ins(module, rn);
                    node_kind(module, rn) == Some(NodeKind::Prim(PrimOp::RecordMake))
                        && rins.len().is_multiple_of(2)
                        && rins
                            .as_chunks::<2>()
                            .0
                            .iter()
                            .any(|p| match_atom_const(module, def_node, p[0]) == Some(field_sym))
                })
        }
        PrimOp::ArrayGet => {
            ctx.is_loop
                && ins.len() == 2
                && array_idx_in_bounds(module, def_node, ctx.known_lens, ins[0], ins[1])
        }
        PrimOp::ArraySet => {
            ctx.is_loop
                && ins.len() == 3
                && array_idx_in_bounds(module, def_node, ctx.known_lens, ins[0], ins[1])
        }
        PrimOp::MapGet => {
            ctx.is_indexed
                && ins.len() == 2
                && ((ctx.gmask & GUARD_NOT_FOUND) != 0 || ctx.allowed_map_get == Some(nid))
        }
        _ => false,
    }
}

fn atom_consts_only_in_record_or_buf(
    module: &ZirModule,
    root: RegionId,
    atom_consts: &FastHashSet<ValueId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for &nid in region_nodes(module, rid) {
            let Some(kind) = node_kind(module, nid) else {
                continue;
            };
            let ok_user = matches!(
                kind,
                NodeKind::Prim(PrimOp::RecordMake | PrimOp::ArrayMake | PrimOp::ArraySet)
            );
            if !ok_user
                && node_ins(module, nid)
                    .iter()
                    .any(|v| atom_consts.contains(v))
            {
                return false;
            }
            push_all_child_regions(module, kind, &mut stack);
        }
    }
    true
}
