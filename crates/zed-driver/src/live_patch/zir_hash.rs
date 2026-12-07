//! Iterative indirect-slot-local α-invariant BLAKE3 ZIR hasher (`design/05-08 §2.2`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Digest, Hasher};
use zed_intern::Interner;
use zed_zir::hash::{hash_const, hash_prim_op, hash_region_kind, hash_type};
use zed_zir::{ApplyTarget, IdSpan, Node, NodeKind, RegionId, ValueId, ZirModule};

use crate::live_patch::types::LivePatchError;

/// Computes an iterative, α-invariant, indirect-slot-local BLAKE3 digest for one
/// ZIR function body (`design/05-08 §2.2`).
///
/// Direct calls (`ApplyTarget::Direct`) mix only the callee's canonical name and
/// signature hash (never its body digest), so body-only edits to a callee cut off
/// strictly at Checkpoint 2 without invalidating callers.
pub fn compute_local_func_alpha_hash(
    module: &ZirModule,
    interner: &Interner,
    body: RegionId,
    func_names: &[String],
    func_sig_hashes: &[Digest],
) -> Result<Digest, LivePatchError> {
    let mut h = Hasher::with_domain("zed.live_patch.local_alpha.v1");
    let mut ranks: BTreeMap<ValueId, u32> = BTreeMap::new();
    let mut next_rank: u32 = 0;
    let mut work = vec![body];
    while let Some(rid) = work.pop() {
        let reg = module
            .regions
            .get(rid)
            .ok_or_else(|| LivePatchError::InvalidZir {
                name: format!("{rid}"),
                reason: "missing region in local alpha hash".to_owned(),
            })?;
        hash_region_kind(&mut h, reg.kind);
        h.write_u64(reg.params.len() as u64);
        for &pv in &reg.params {
            let rank = next_rank;
            next_rank = next_rank.saturating_add(1);
            ranks.insert(pv, rank);
            h.write_u32(rank);
            if let Some(fact) = module.edge_facts.get(pv.0 as usize) {
                hash_type(&mut h, &fact.ty, interner);
            }
        }
        h.write_u64(reg.nodes.len() as u64);
        for &nid in &reg.nodes {
            let node = module
                .nodes
                .get(nid)
                .ok_or_else(|| LivePatchError::InvalidZir {
                    name: format!("{nid}"),
                    reason: "missing node in local alpha hash".to_owned(),
                })?;
            hash_local_node_kind(
                &mut h,
                module,
                interner,
                node.kind,
                func_names,
                func_sig_hashes,
                &mut work,
            )?;
            hash_node_io(&mut h, module, interner, *node, &mut ranks, &mut next_rank);
        }
        h.write_u64(reg.results.len() as u64);
        for &rv in &reg.results {
            h.write_u32(ranks.get(&rv).copied().unwrap_or(u32::MAX));
        }
    }
    Ok(h.finish())
}

fn hash_node_io(
    h: &mut Hasher,
    module: &ZirModule,
    interner: &Interner,
    node: Node,
    ranks: &mut BTreeMap<ValueId, u32>,
    next_rank: &mut u32,
) {
    if let Some(r) = node.inputs.checked_range(module.value_pool.len()) {
        h.write_u64(r.len() as u64);
        for &iv in &module.value_pool[r] {
            h.write_u32(ranks.get(&iv).copied().unwrap_or(u32::MAX));
        }
    }
    if let Some(r) = node.outputs.checked_range(module.value_pool.len()) {
        h.write_u64(r.len() as u64);
        for &ov in &module.value_pool[r] {
            let rank = *next_rank;
            *next_rank = next_rank.saturating_add(1);
            ranks.insert(ov, rank);
            h.write_u32(rank);
            if let Some(fact) = module.edge_facts.get(ov.0 as usize) {
                hash_type(h, &fact.ty, interner);
            }
        }
    }
}

fn hash_local_node_kind(
    h: &mut Hasher,
    module: &ZirModule,
    interner: &Interner,
    kind: NodeKind,
    func_names: &[String],
    func_sig_hashes: &[Digest],
    work: &mut Vec<RegionId>,
) -> Result<(), LivePatchError> {
    match kind {
        NodeKind::Const(cid) => hash_const_node(h, module, interner, cid)?,
        NodeKind::Prim(op) => h.write_variant(1, |h| hash_prim_op(h, op, interner)),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => hash_direct_call(h, fid, func_names, func_sig_hashes),
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => h.write_tag(3),
        NodeKind::LoadParam { index } => h.write_variant(4, |h| h.write_u32(index)),
        NodeKind::Return => h.write_tag(5),
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => hash_lambda_node(h, body, param_count, result_count, work),
        NodeKind::Theta { body } => {
            h.write_tag(7);
            work.push(body);
        }
        NodeKind::Gamma { branches } => {
            h.write_tag(8);
            push_region_pool(h, module, branches, work);
        }
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => hash_par_bool_node(h, module, op as u8, full_scan, branches, work),
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => hash_par_fork_node(
            h,
            module,
            (join_mode as u8, fork_mode as u8, spec_arm_mask),
            branches,
            work,
        ),
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => hash_dag_schedule_node(h, module, fork_mode as u8, schedule_idx, chunks, work),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => hash_else_handle_node(h, module, interner, body, arms, default_arm, work),
        NodeKind::PortCall { port, op } => h.write_variant(13, |h| {
            h.write_str(interner.resolve_or_empty(port));
            h.write_u8(op as u8);
        }),
    }
    Ok(())
}

fn hash_const_node(
    h: &mut Hasher,
    module: &ZirModule,
    interner: &Interner,
    cid: zed_zir::ConstId,
) -> Result<(), LivePatchError> {
    let c = module
        .consts
        .get(cid)
        .ok_or_else(|| LivePatchError::InvalidZir {
            name: format!("{cid}"),
            reason: "missing constant in local alpha hash".to_owned(),
        })?;
    h.write_variant(0, |h| hash_const(h, c, interner));
    Ok(())
}

fn hash_lambda_node(
    h: &mut Hasher,
    body: RegionId,
    param_count: u32,
    result_count: u32,
    work: &mut Vec<RegionId>,
) {
    h.write_variant(6, |h| {
        h.write_u32(param_count);
        h.write_u32(result_count);
    });
    work.push(body);
}

fn hash_par_bool_node(
    h: &mut Hasher,
    module: &ZirModule,
    op: u8,
    full_scan: bool,
    branches: IdSpan,
    work: &mut Vec<RegionId>,
) {
    h.write_variant(9, |h| {
        h.write_u8(op);
        h.write_bool(full_scan);
    });
    push_region_pool(h, module, branches, work);
}

fn hash_direct_call(
    h: &mut Hasher,
    fid: zed_zir::FuncId,
    func_names: &[String],
    func_sig_hashes: &[Digest],
) {
    let idx = fid.0 as usize;
    let callee_name = func_names.get(idx).map_or("<unknown>", String::as_str);
    let callee_sig = func_sig_hashes.get(idx).copied().unwrap_or(Digest::ZERO);
    h.write_variant(2, |h| {
        h.write_str(callee_name);
        h.write_digest(callee_sig);
    });
}

fn hash_par_fork_node(
    h: &mut Hasher,
    module: &ZirModule,
    meta: (u8, u8, u32),
    branches: IdSpan,
    work: &mut Vec<RegionId>,
) {
    h.write_variant(10, |h| {
        h.write_u8(meta.0);
        h.write_u8(meta.1);
        h.write_u32(meta.2);
    });
    push_region_pool(h, module, branches, work);
}

fn hash_dag_schedule_node(
    h: &mut Hasher,
    module: &ZirModule,
    fork_mode: u8,
    schedule_idx: u32,
    chunks: IdSpan,
    work: &mut Vec<RegionId>,
) {
    h.write_variant(11, |h| {
        h.write_u8(fork_mode);
        h.write_u32(schedule_idx);
    });
    push_region_pool(h, module, chunks, work);
}

fn push_region_pool(h: &mut Hasher, module: &ZirModule, span: IdSpan, work: &mut Vec<RegionId>) {
    if let Some(r) = span.checked_range(module.region_pool.len()) {
        h.write_u64(r.len() as u64);
        for &cr in module.region_pool[r].iter().rev() {
            work.push(cr);
        }
    }
}

fn hash_else_handle_node(
    h: &mut Hasher,
    module: &ZirModule,
    interner: &Interner,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    work: &mut Vec<RegionId>,
) {
    h.write_tag(12);
    work.push(body);
    if let Some(r) = arms.checked_range(module.else_arm_pool.len()) {
        h.write_u64(r.len() as u64);
        for arm in &module.else_arm_pool[r] {
            h.write_str(interner.resolve_or_empty(arm.atom));
            work.push(arm.handler);
        }
    }
    if let Some(d) = default_arm {
        h.write_bool(true);
        work.push(d);
    }
}
