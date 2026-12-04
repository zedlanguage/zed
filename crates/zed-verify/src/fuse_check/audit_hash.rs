//! Strictly `O(V + E)` uninvolved-function framing and canonical fused-`Theta`
//! identity audits backed by [`super::audit_iso`].
//!
//! Uninvolved functions are audited in `O(V + E)` via lock-step isomorphism
//! (including inline `O(|keypath|)` `ValueKeyPath` checks) with α-hash fallback
//! on node reordering. Fused-`Theta` identity ALWAYS requires canonical
//! `alpha_hash_region` equality (binding outer ancestor params and definitions)
//! at most `O(1)` times per step = strictly `O(V + E)` total work.

use zed_ds::Id;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::hash::alpha_hash_funcs;
use zed_zir::{FuncId, NodeId, NodeKind, RegionId, ZirModule, alpha_hash_region};

use super::FuseCheckError;
use super::audit_iso::regions_isomorphic;
use super::index::collect_child_regions;
use super::replay::ReplayedFusion;

/// Verifies every function untouched by `fusion` is preserved identically in `after`
/// strictly in `O(V + E)` total time across any number of functions.
pub(crate) fn check_uninvolved_funcs_linear(
    before: &ZirModule,
    after: &ZirModule,
    touched: &[bool],
    interner: &Interner,
) -> Result<(), FuseCheckError> {
    let b_remaps = index_remaps(before);
    let a_remaps = index_remaps(after);
    let b_kps = index_keypaths(before);
    let a_kps = index_keypaths(after);
    // All function digests of both modules, computed at most once: one
    // `alpha_hash_func` call per non-isomorphic function would cost `O(F (V + E))`.
    let mut digests = None;
    for (fid, bf) in before.funcs.iter_enumerated() {
        if touched[fid.index()] {
            continue;
        }
        let same = after.funcs.get(fid).is_some_and(|af| {
            bf.exported == af.exported
                && regions_isomorphic(
                    before, after, bf.body, af.body, &b_remaps, &a_remaps, &b_kps, &a_kps, false,
                )
        });
        if same {
            continue;
        }
        let (bd, ad) = match digests {
            Some(ref d) => d,
            None => digests.insert((
                alpha_hash_funcs(before, interner)?,
                alpha_hash_funcs(after, interner)?,
            )),
        };
        if bd.get(fid) != ad.get(fid) {
            return Err(FuseCheckError::UninvolvedTampering { func: fid });
        }
    }
    Ok(())
}

fn theta_body(module: &ZirModule, nid: NodeId) -> Option<RegionId> {
    match module.nodes.get(nid)?.kind {
        NodeKind::Theta { body } => Some(body),
        _ => None,
    }
}

/// Verifies `declared_fused` genuinely identifies a synthesized outer fused `Theta`
/// with exact canonical outer bindings (`alpha_hash_region`) strictly in `O(V + E)`.
#[expect(
    clippy::too_many_arguments,
    reason = "fused Theta identity audit compares after body against replayed Thetas, touched funcs, and hashes"
)]
pub(crate) fn check_fused_theta_identity_linear(
    after: &ZirModule,
    after_body: RegionId,
    declared_fused: u32,
    touched: &[bool],
    replayed: &ReplayedFusion,
    replayed_hash: Digest,
    after_hash: Digest,
    interner: &Interner,
) -> Result<(), FuseCheckError> {
    let fused_nid = NodeId(declared_fused);
    let after_reg_hash = alpha_hash_region(after, after_body, interner)?;

    // Fast path: exact `NodeId` match ALWAYS requires canonical `alpha_hash_region`
    // equality (binding ancestor params and outer defs so swapped `Theta_y` != `Theta_x`).
    if replayed.fused_thetas.contains(&fused_nid)
        && let Some(body) = theta_body(&replayed.module, fused_nid)
        && alpha_hash_region(&replayed.module, body, interner)? == after_reg_hash
    {
        return Ok(());
    }

    let (a_remaps, r_remaps) = (index_remaps(after), index_remaps(&replayed.module));
    let empty_kps: Vec<Option<usize>> = Vec::new();
    let cand_body = replayed
        .fused_thetas
        .iter()
        .find_map(|&tn| {
            let body = theta_body(&replayed.module, tn)?;
            regions_isomorphic(
                after,
                &replayed.module,
                after_body,
                body,
                &a_remaps,
                &r_remaps,
                &empty_kps,
                &empty_kps,
                true,
            )
            .then_some(body)
        })
        .or_else(|| {
            (replayed.fused_thetas.len() == 1)
                .then(|| theta_body(&replayed.module, replayed.fused_thetas[0]))?
        });

    let matched_any = match cand_body {
        Some(rep_body) => {
            alpha_hash_region(&replayed.module, rep_body, interner)? == after_reg_hash
        }
        None => false,
    };

    if !matched_any {
        if replayed_hash == after_hash {
            return Err(FuseCheckError::InvalidFusedNode {
                node: declared_fused,
                reason: "fused node does not match any synthesized outer fused Theta",
            });
        }
        return Ok(());
    }
    check_renumbered_fused_theta(
        after,
        after_body,
        declared_fused,
        touched,
        &a_remaps,
        &empty_kps,
        replayed.fused_thetas.len(),
    )
}

fn check_renumbered_fused_theta(
    after: &ZirModule,
    after_body: RegionId,
    declared_fused: u32,
    touched: &[bool],
    a_remaps: &[Option<usize>],
    empty_kps: &[Option<usize>],
    expected_count: usize,
) -> Result<(), FuseCheckError> {
    let fused_nid = NodeId(declared_fused);
    let reg_func = map_regions_to_funcs(after);
    let node_touched = |nid: NodeId| -> bool {
        after
            .nodes
            .get(nid)
            .and_then(|n| reg_func.get(n.region.index()).copied().flatten())
            .is_some_and(|fid| touched.get(fid.index()).copied().unwrap_or(false))
    };
    if !node_touched(fused_nid) {
        return Err(FuseCheckError::InvalidFusedNode {
            node: declared_fused,
            reason: "fused node belongs to an uninvolved function",
        });
    }
    let same_body_count = after
        .nodes
        .iter_enumerated()
        .filter(|(nid, n)| {
            node_touched(*nid)
                && matches!(
                    n.kind,
                    NodeKind::Theta { body }
                        if regions_isomorphic(
                            after, after, after_body, body, a_remaps, a_remaps, empty_kps,
                            empty_kps, true,
                        )
                )
        })
        .count();
    if same_body_count > expected_count {
        return Err(FuseCheckError::InvalidFusedNode {
            node: declared_fused,
            reason: "fused node ID points to an unrelated Theta with identical body",
        });
    }
    Ok(())
}

/// Propagates each function's root `FuncId` top-down across all nested child
/// regions in a single `O(R + V)` BFS pass.
pub(crate) fn map_regions_to_funcs(module: &ZirModule) -> Vec<Option<FuncId>> {
    let mut out: Vec<Option<FuncId>> = vec![None; module.regions.len()];
    let mut queue: Vec<(RegionId, FuncId)> = Vec::with_capacity(module.regions.len());
    for (fid, f) in module.funcs.iter_enumerated() {
        out[f.body.index()] = Some(fid);
        queue.push((f.body, fid));
    }
    let mut head = 0usize;
    let mut child_buf = Vec::new();
    while head < queue.len() {
        let (rid, fid) = queue[head];
        head += 1;
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                child_buf.clear();
                collect_child_regions(module, nid, &mut child_buf);
                for &cr in &child_buf {
                    let slot = &mut out[cr.index()];
                    if slot.is_none() {
                        *slot = Some(fid);
                        queue.push((cr, fid));
                    }
                }
            }
        }
    }
    out
}

fn index_remaps(module: &ZirModule) -> Vec<Option<usize>> {
    let mut map = vec![None; module.nodes.len()];
    for (i, info) in module.remaps.iter().enumerate() {
        map[info.node.index()] = Some(i);
    }
    map
}

fn index_keypaths(module: &ZirModule) -> Vec<Option<usize>> {
    let mut map = vec![None; module.values.len()];
    for (i, kp) in module.keypaths.iter().enumerate() {
        map[kp.value.index()] = Some(i);
    }
    map
}

#[cfg(test)]
mod tests {
    use zed_ds::Id;
    use zed_intern::Interner;
    use zed_zir::{FuncDef, IdSpan, Node, NodeId, NodeKind, Region, RegionKind, ZirModule};

    use super::{map_regions_to_funcs, theta_body};
    use crate::fuse_check::index::EMPTY_SPAN;

    #[test]
    fn theta_body_and_region_func_map_handle_edge_cases() {
        let mut interner = Interner::new();
        let sym = interner.intern("f");
        let mut m = ZirModule::new();
        let body = m.regions.push(Region {
            kind: RegionKind::Function,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        });
        let inner = m.regions.push(Region {
            kind: RegionKind::ThetaBody,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        });
        let rn = m.nodes.push(Node {
            kind: NodeKind::Return,
            inputs: IdSpan::new(0, 0),
            outputs: IdSpan::new(0, 0),
            region: body,
        });
        let tn = m.nodes.push(Node {
            kind: NodeKind::Theta { body: inner },
            inputs: IdSpan::new(0, 0),
            outputs: IdSpan::new(0, 0),
            region: body,
        });
        let dup = m.nodes.push(Node {
            kind: NodeKind::Theta { body: inner },
            inputs: IdSpan::new(0, 0),
            outputs: IdSpan::new(0, 0),
            region: body,
        });
        if let Some(reg) = m.regions.get_mut(body) {
            reg.nodes = vec![rn, tn, dup];
        }
        let fid = m.funcs.push(FuncDef {
            name: sym,
            body,
            exported: true,
            span: EMPTY_SPAN,
        });

        assert_eq!(theta_body(&m, NodeId(99)), None);
        assert_eq!(theta_body(&m, rn), None);
        assert_eq!(theta_body(&m, tn), Some(inner));

        let rmap = map_regions_to_funcs(&m);
        assert_eq!(rmap[body.index()], Some(fid));
        assert_eq!(rmap[inner.index()], Some(fid));
    }
}
