//! Structural replay helpers for [`super`] (`map_fuse_check`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_zir::{
    ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

use super::{KeyInjectivityCert, MapFuseCert, MapFuseCertError};

/// Maximum expression/region nesting depth for structural injectivity checks.
const MAX_KEY_EXPR_DEPTH: usize = 8;

pub(super) fn check_isolation_boundaries(
    module: &ZirModule,
    func: FuncId,
    regions: &[RegionId],
) -> Result<(), MapFuseCertError> {
    let err = |reason| Err(MapFuseCertError::ForbiddenIsolationBoundary { func, reason });
    if module.is_cryptosafe_func(func) {
        return err("@cryptosafe function");
    }
    if module.memoized_funcs.contains(&func) {
        return err("@memoized function");
    }
    if module.par_fork_plans.iter().any(|p| {
        module
            .nodes
            .get(p.node)
            .is_some_and(|n| regions.contains(&n.region))
    }) {
        return err("par_fork plan present");
    }
    for &rid in regions {
        if module.regions.get(rid).is_some_and(|r| {
            r.nodes.iter().any(|&n| {
                matches!(
                    module.nodes.get(n).map(|x| x.kind),
                    Some(NodeKind::ParFork { .. } | NodeKind::ParBool { .. })
                )
            })
        }) {
            return err("ParFork/ParBool node in function");
        }
    }
    Ok(())
}

pub(super) fn collect_regions(module: &ZirModule, root: RegionId) -> Vec<RegionId> {
    let (mut out, mut work) = (Vec::new(), vec![root]);
    while let Some(rid) = work.pop() {
        out.push(rid);
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            match module.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Theta { body } | NodeKind::Lambda { body, .. }) => work.push(body),
                Some(NodeKind::Gamma { branches }) => {
                    work.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                Some(NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                }) => {
                    work.push(body);
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        work.push(a.handler);
                    }
                    work.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    out
}

pub(super) fn count_make_ops(module: &ZirModule, regions: &[RegionId], op: PrimOp) -> usize {
    regions
        .iter()
        .map(|&rid| {
            module.regions.get(rid).map_or(0, |r| {
                r.nodes
                    .iter()
                    .filter(|&&n| module.nodes.get(n).map(|x| x.kind) == Some(NodeKind::Prim(op)))
                    .count()
            })
        })
        .sum()
}

pub(super) fn verify_make_non_escaping(
    module: &ZirModule,
    func_body: RegionId,
    regions: &[RegionId],
    make_node: NodeId,
    expected_make: PrimOp,
) -> Result<(), MapFuseCertError> {
    let Some(mnode) = module.nodes.get(make_node) else {
        return Err(MapFuseCertError::InvalidMakeNode(make_node));
    };
    let Some(&init_v) = module.node_outputs(make_node).and_then(|o| o.first()) else {
        return Err(MapFuseCertError::InvalidMakeNode(make_node));
    };
    if mnode.kind != NodeKind::Prim(expected_make) || !regions.contains(&mnode.region) {
        return Err(MapFuseCertError::InvalidMakeNode(make_node));
    }
    let aliases = collect_collection_aliases(module, regions, init_v);
    if module
        .regions
        .get(func_body)
        .is_some_and(|r| r.results.iter().any(|v| aliases.contains(v)))
    {
        return Err(MapFuseCertError::EscapingCollection { make_node });
    }
    for &rid in regions {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            if matches!(kind, NodeKind::Return) {
                continue;
            }
            for (slot, &iv) in module.node_inputs(nid).unwrap_or(&[]).iter().enumerate() {
                if !aliases.contains(&iv) {
                    continue;
                }
                let ok = matches!((kind, slot), (NodeKind::Gamma { .. }, s) if s >= 1)
                    || matches!(kind, NodeKind::Theta { .. })
                    || (slot == 0
                        && matches!(
                            kind,
                            NodeKind::Prim(
                                PrimOp::MapSet
                                    | PrimOp::MapRemove
                                    | PrimOp::MapGet
                                    | PrimOp::MapContains
                                    | PrimOp::MapLen
                                    | PrimOp::MapKeys
                                    | PrimOp::MapValues
                                    | PrimOp::SetInsert
                                    | PrimOp::SetRemove
                                    | PrimOp::SetContains
                                    | PrimOp::SetLen
                            )
                        ));
                if !ok {
                    return Err(MapFuseCertError::EscapingCollection { make_node });
                }
            }
        }
    }
    Ok(())
}

fn collect_collection_aliases(
    module: &ZirModule,
    regions: &[RegionId],
    seed: ValueId,
) -> FastHashSet<ValueId> {
    let mut aliases: FastHashSet<ValueId> = [seed].into_iter().collect();
    let mut changed = true;
    while changed {
        changed = false;
        for &rid in regions {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                changed |= propagate_node_aliases(module, nid, &mut aliases);
            }
        }
    }
    aliases
}

fn propagate_node_aliases(
    module: &ZirModule,
    nid: NodeId,
    aliases: &mut FastHashSet<ValueId>,
) -> bool {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    let mut changed = false;
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Prim(
            PrimOp::MapSet | PrimOp::MapRemove | PrimOp::SetInsert | PrimOp::SetRemove,
        )) if ins.first().is_some_and(|v| aliases.contains(v)) => {
            for &o in outs {
                changed |= aliases.insert(o);
            }
        }
        Some(NodeKind::Theta { body }) => {
            for (slot, &iv) in ins.iter().enumerate() {
                if aliases.contains(&iv) {
                    if let Some(&p) = module.regions.get(body).and_then(|r| r.params.get(slot)) {
                        changed |= aliases.insert(p);
                    }
                    if let Some(&o) = outs.get(slot) {
                        changed |= aliases.insert(o);
                    }
                }
            }
        }
        Some(NodeKind::Gamma { branches }) => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                let Some(breg) = module.regions.get(br) else {
                    continue;
                };
                for (fi, &iv) in ins.iter().skip(1).enumerate() {
                    if aliases.contains(&iv)
                        && let Some(&p) = breg.params.get(fi)
                    {
                        changed |= aliases.insert(p);
                    }
                }
                for (ri, &rv) in breg.results.iter().enumerate() {
                    if aliases.contains(&rv)
                        && let Some(&o) = outs.get(ri)
                    {
                        changed |= aliases.insert(o);
                    }
                }
            }
        }
        _ => {}
    }
    changed
}

pub(super) fn verify_producer_and_injectivity(
    module: &ZirModule,
    func_regions: &[RegionId],
    cert: &MapFuseCert,
) -> Result<(), MapFuseCertError> {
    let err = |reason| Err(MapFuseCertError::InvalidKeyInjectivity { reason });
    let Some(tnode) = module.nodes.get(cert.producer_theta) else {
        return err("producer_theta out of bounds");
    };
    if !func_regions.contains(&tnode.region) {
        return err("producer_theta not in function");
    }
    let NodeKind::Theta { body } = tnode.kind else {
        return err("producer_theta is not a Theta node");
    };
    let sub_regs = collect_regions(module, body);
    let remove_op = if cert.law.is_set_law() {
        PrimOp::SetRemove
    } else {
        PrimOp::MapRemove
    };
    if cert.law.forbids_remove()
        && sub_regs
            .iter()
            .any(|&r| region_has_op(module, r, remove_op))
    {
        return err("remove op forbidden by law");
    }
    if !cert.law.requires_injectivity() {
        return Ok(());
    }
    let (theta_node, iv_slot, iv_stride, tuple_idx, scale, offset) = match cert.key_injectivity {
        KeyInjectivityCert::NotRequired => return err("law requires key injectivity proof"),
        KeyInjectivityCert::DirectInductionVar {
            theta_node,
            iv_slot,
            stride,
        } => (theta_node, iv_slot, stride, None, 1, 0),
        KeyInjectivityCert::AffineInductionVar {
            theta_node,
            iv_slot,
            iv_stride,
            scale,
            offset,
        } => (theta_node, iv_slot, iv_stride, None, scale, offset),
        KeyInjectivityCert::TupleComponent {
            theta_node,
            iv_slot,
            iv_stride,
            tuple_index,
            scale,
            offset,
        } => (
            theta_node,
            iv_slot,
            iv_stride,
            Some(tuple_index),
            scale,
            offset,
        ),
    };
    if theta_node != cert.producer_theta || iv_stride == 0 || scale == 0 {
        return err("zero stride/scale or mismatched theta_node");
    }
    let Some(breg) = module.regions.get(body) else {
        return err("missing theta body region");
    };
    let Some((&iv_param, &iv_next)) = breg
        .params
        .get(iv_slot as usize)
        .zip(breg.results.get(1 + iv_slot as usize))
    else {
        return err("iv_slot out of bounds");
    };
    if !verify_const_step(module, iv_param, iv_next, iv_stride, 0) {
        return err("induction variable does not have proven constant stride");
    }
    let insert_op = if cert.law.is_set_law() {
        PrimOp::SetInsert
    } else {
        PrimOp::MapSet
    };
    verify_insert_keys_match(
        module, &sub_regs, insert_op, iv_param, tuple_idx, scale, offset,
    )
}

fn verify_insert_keys_match(
    module: &ZirModule,
    sub_regs: &[RegionId],
    insert_op: PrimOp,
    iv_param: ValueId,
    tuple_idx: Option<u32>,
    scale: i64,
    offset: i64,
) -> Result<(), MapFuseCertError> {
    let mut keys_checked = 0usize;
    for &rid in sub_regs {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if module.nodes.get(nid).map(|n| n.kind) != Some(NodeKind::Prim(insert_op)) {
                continue;
            }
            let Some(&key_v) = module.node_inputs(nid).and_then(|i| i.get(1)) else {
                return Err(MapFuseCertError::InvalidKeyInjectivity {
                    reason: "insert node missing key operand",
                });
            };
            let ok = match tuple_idx {
                Some(ti) => matches_tuple_affine(module, key_v, iv_param, ti, scale, offset),
                None => eval_affine_of_iv(module, key_v, iv_param, 0) == Some((scale, offset)),
            };
            if !ok {
                return Err(MapFuseCertError::InvalidKeyInjectivity {
                    reason: "key expression does not match injectivity witness",
                });
            }
            keys_checked += 1;
        }
    }
    if keys_checked == 0 {
        return Err(MapFuseCertError::InvalidKeyInjectivity {
            reason: "no MapSet/SetInsert found in producer_theta",
        });
    }
    Ok(())
}

fn region_has_op(module: &ZirModule, rid: RegionId, op: PrimOp) -> bool {
    module.regions.get(rid).is_some_and(|r| {
        r.nodes
            .iter()
            .any(|&n| module.nodes.get(n).map(|x| x.kind) == Some(NodeKind::Prim(op)))
    })
}

fn const_i64(module: &ZirModule, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.const_val(cid)? {
        ConstVal::Int(i) => i.to_i64(),
        _ => None,
    }
}

fn verify_const_step(
    module: &ZirModule,
    iv_param: ValueId,
    iv_next: ValueId,
    stride: i64,
    depth: usize,
) -> bool {
    if depth >= MAX_KEY_EXPR_DEPTH {
        return false;
    }
    let Some(ValueOrigin::NodeOutput { node, index }) =
        module.values.get(iv_next).map(|v| v.origin)
    else {
        return false;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    match module.nodes.get(node).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::Add)) if index == 0 && ins.len() == 2 => {
            (ins[0] == iv_param && const_i64(module, ins[1]) == Some(stride))
                || (ins[1] == iv_param && const_i64(module, ins[0]) == Some(stride))
        }
        Some(NodeKind::Prim(PrimOp::Sub)) if index == 0 && ins.len() == 2 => {
            ins[0] == iv_param
                && const_i64(module, ins[1]).and_then(i64::checked_neg) == Some(stride)
        }
        Some(NodeKind::Gamma { branches }) => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            let fwd_iv = ins
                .get(1..)
                .and_then(|f| f.iter().position(|&v| v == iv_param));
            !brs.is_empty()
                && brs.iter().all(|&br| {
                    module.regions.get(br).is_some_and(|r| {
                        let sub_iv = fwd_iv
                            .and_then(|fi| r.params.get(fi).copied())
                            .unwrap_or(iv_param);
                        r.results.get(index as usize).is_some_and(|&rv| {
                            verify_const_step(module, sub_iv, rv, stride, depth + 1)
                        })
                    })
                })
        }
        _ => false,
    }
}

fn matches_tuple_affine(
    module: &ZirModule,
    vid: ValueId,
    iv_param: ValueId,
    tuple_idx: u32,
    scale: i64,
    offset: i64,
) -> bool {
    let Some(ValueOrigin::NodeOutput { node, index: 0 }) = module.values.get(vid).map(|v| v.origin)
    else {
        return false;
    };
    module.nodes.get(node).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::TupleMake))
        && module
            .node_inputs(node)
            .and_then(|ins| ins.get(tuple_idx as usize).copied())
            .is_some_and(|comp| {
                eval_affine_of_iv(module, comp, iv_param, 0) == Some((scale, offset))
            })
}

fn eval_affine_of_iv(
    module: &ZirModule,
    vid: ValueId,
    iv_param: ValueId,
    depth: usize,
) -> Option<(i64, i64)> {
    if depth >= MAX_KEY_EXPR_DEPTH {
        return None;
    }
    if vid == iv_param {
        return Some((1, 0));
    }
    if let Some(c) = const_i64(module, vid) {
        return Some((0, c));
    }
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(vid)?.origin else {
        return None;
    };
    let ins = module.node_inputs(node)?;
    match module.nodes.get(node)?.kind {
        NodeKind::Prim(PrimOp::RangeGet) if ins.len() == 2 && ins[1] == iv_param => Some((1, 0)),
        NodeKind::Prim(PrimOp::Add) if ins.len() == 2 => {
            let (a1, b1) = eval_affine_of_iv(module, ins[0], iv_param, depth + 1)?;
            let (a2, b2) = eval_affine_of_iv(module, ins[1], iv_param, depth + 1)?;
            Some((a1.checked_add(a2)?, b1.checked_add(b2)?))
        }
        NodeKind::Prim(PrimOp::Sub) if ins.len() == 2 => {
            let (a1, b1) = eval_affine_of_iv(module, ins[0], iv_param, depth + 1)?;
            let (a2, b2) = eval_affine_of_iv(module, ins[1], iv_param, depth + 1)?;
            Some((a1.checked_sub(a2)?, b1.checked_sub(b2)?))
        }
        NodeKind::Prim(PrimOp::Mul) if ins.len() == 2 => {
            let (a1, b1) = eval_affine_of_iv(module, ins[0], iv_param, depth + 1)?;
            let (a2, b2) = eval_affine_of_iv(module, ins[1], iv_param, depth + 1)?;
            if a1 == 0 {
                Some((b1.checked_mul(a2)?, b1.checked_mul(b2)?))
            } else if a2 == 0 {
                Some((a1.checked_mul(b2)?, b1.checked_mul(b2)?))
            } else {
                None
            }
        }
        _ => None,
    }
}
