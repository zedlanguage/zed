//! Framed BLAKE3-256 canonical α-invariant hashing and call-graph acyclicity
//! verification for [`super::EulerTourPlan`] and [`super::EulerLoweredIr`]
//! (`Domain::Zir`, `R4-02a/fold-map-rec`).

use zed_ds::Id;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::hash_facts::hash_type;
use crate::ir::{ApplyTarget, FuncId, NodeKind, RegionId, ZirModule};
use crate::validate::for_each_child_region;

use super::{EulerSlotKind, EulerTourPlan};

/// Framed BLAKE3 domain-separation tag for [`EulerTourPlan`] digests.
pub const REC_PLAN_HASH_TAG: &str = "zed.zir.rec.euler.plan.v1";
/// Framed BLAKE3 domain-separation tag for [`super::EulerLoweredIr`] digests.
pub const REC_LOWER_HASH_TAG: &str = "zed.zir.rec.euler.lower.v1";

/// Computes the canonical α-invariant framed BLAKE3-256 digest for `plan`
/// under `Domain::Zir`, hashing resolved UTF-8 symbol text (never raw `SymId`)
/// and canonical [`crate::ZirType`] encodings.
#[must_use]
pub fn compute_euler_plan_digest(plan: &EulerTourPlan, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(REC_PLAN_HASH_TAG);
    h.write_u8(plan.op_kind.tag());
    h.write_u32(plan.root_member);
    h.write_u8(u8::from(plan.parallel_independent_children));
    h.write_u32(plan.stack_bound.work_frame_arity);
    h.write_u32(plan.stack_bound.max_native_call_depth);
    h.write_u64(plan.mapped_params.len() as u64);
    for &p in &plan.mapped_params {
        h.write_str(interner.resolve_or_empty(p));
    }
    h.write_u64(plan.members.len() as u64);
    for m in &plan.members {
        h.write_str(interner.resolve_or_empty(m.name));
        hash_type(&mut h, &m.result_ty, interner);
        h.write_u64(m.variants.len() as u64);
        for v in &m.variants {
            h.write_str(interner.resolve_or_empty(v.tag));
            h.write_u64(v.slots.len() as u64);
            for slot in &v.slots {
                match slot {
                    EulerSlotKind::ScalarPayload(ty) => {
                        h.write_u8(1);
                        hash_type(&mut h, ty, interner);
                    }
                    EulerSlotKind::MappedParam {
                        param,
                        src_ty,
                        dst_ty,
                    } => {
                        h.write_u8(2);
                        h.write_str(interner.resolve_or_empty(*param));
                        hash_type(&mut h, src_ty, interner);
                        hash_type(&mut h, dst_ty, interner);
                    }
                    EulerSlotKind::RecursiveChild { member_idx } => {
                        h.write_u8(3);
                        h.write_u32(*member_idx);
                    }
                }
            }
        }
    }
    h.finish()
}

/// Computes the canonical framed BLAKE3-256 digest for a lowered Euler-tour module.
#[must_use]
pub fn compute_euler_lowered_digest(
    plan_digest: Digest,
    funcs: [FuncId; 3],
    module_alpha_hash: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(REC_LOWER_HASH_TAG);
    h.write_bytes(plan_digest.as_bytes());
    for fid in funcs {
        h.write_u32(u32::try_from(fid.index()).unwrap_or(u32::MAX));
    }
    h.write_bytes(module_alpha_hash.as_bytes());
    h.finish()
}

/// Verifies iteratively in `O(V + E)` that the direct-call graph over every
/// [`FuncId`] in `module` contains zero self-loops or mutual call cycles.
pub(super) fn module_call_graph_is_acyclic(module: &ZirModule) -> bool {
    let func_count = module.funcs.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); func_count];
    let mut reg_stack: Vec<RegionId> = Vec::new();

    for (fid, func) in module.funcs.iter_enumerated() {
        let src = fid.index();
        reg_stack.push(func.body);
        while let Some(rid) = reg_stack.pop() {
            let Some(region) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &region.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(target_fid),
                } = node.kind
                {
                    let dst = target_fid.index();
                    if dst < func_count {
                        adj[src].push(dst);
                    }
                } else {
                    let _ = for_each_child_region(module, node.kind, |child, _| {
                        reg_stack.push(child);
                        Ok(())
                    });
                }
            }
        }
    }

    // Iterative 3-color DFS (0 = unvisited, 1 = active on stack, 2 = finished).
    let mut color = vec![0u8; func_count];
    let mut dfs: Vec<(usize, usize)> = Vec::new();
    for start in 0..func_count {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        dfs.push((start, 0));
        while let Some((u, idx)) = dfs.last_mut() {
            let u_val = *u;
            if *idx < adj[u_val].len() {
                let v = adj[u_val][*idx];
                *idx += 1;
                if color[v] == 1 {
                    return false;
                }
                if color[v] == 0 {
                    color[v] = 1;
                    dfs.push((v, 0));
                }
            } else {
                color[u_val] = 2;
                dfs.pop();
            }
        }
    }
    true
}
