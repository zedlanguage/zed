//! Fast paths and helpers for exact tied-SCC canonicalization:
//! 1. Single Hamilton cycles in `O(k * b)` (KMP minimal period + Duval/Shiloach).
//! 2. Dead-callsite leaf fingerprinting, twin checks, and orbit finalization.

use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::Interner;

use crate::error::ZirError;
use crate::facts::AliasClass;
use crate::hash::scc::{EdgeLabel, PeerGraph, TiedSccScratch, dead_peer_callee};
use crate::hash_facts::{hash_const, hash_edge_fact, hash_region_kind};
use crate::hash_region::RegionHasher;
use crate::ir::{FuncId, NodeId, NodeKind, Region, RegionId, ValueId, ValueOrigin, ZirModule};

const TAG_SCC_CANON: u8 = 0x13;
const TAG_SCC_CYCLE: u8 = 0x14;
const TAG_SCC_CYCLE_VIEW: u8 = 0x15;
const TAG_SCC_ORBIT_VIEW: u8 = 0x16;
const TAG_DEAD_CALLSITE: u8 = 0x17;

/// Attempts `O(k * b)` canonicalization when `graph` is a single directed
/// Hamilton cycle (`out_deg == 1` per member across live + dead SCC edges).
pub(crate) fn try_canonicalize_simple_cycle(
    graph: &PeerGraph,
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
    round: &mut Vec<(Digest, FuncId, RegionId)>,
) -> Result<bool, ZirError> {
    let k = graph.fids.len();
    let mut next = vec![usize::MAX; k];
    for (u, slot) in next.iter_mut().enumerate() {
        let Some(p) = graph.single_peer(u) else {
            return Ok(false);
        };
        *slot = p;
    }
    let mut cycle = Vec::with_capacity(k);
    let mut seen = vec![false; k];
    let mut cur = 0usize;
    while !seen[cur] {
        seen[cur] = true;
        cycle.push(cur);
        cur = next[cur];
    }
    if cycle.len() != k || cur != 0 {
        return Ok(false);
    }

    let mut body_hashes = Vec::with_capacity(k);
    for i in 0..k {
        let u = cycle[i];
        let v = cycle[(i + 1) % k];
        let uf = graph.fids[u];
        let vf = graph.fids[v];
        scratch.local_ranks.insert(uf, 0);
        scratch.local_ranks.insert(vf, 1);
        let d = hasher.hash_region_tree_fresh(
            graph.bodies[u],
            digests,
            Some(&scratch.local_ranks),
            Some(uf),
        );
        scratch.local_ranks.remove(uf);
        scratch.local_ranks.remove(vf);
        body_hashes.push(d?);
    }

    let period = kmp_minimal_period(&body_hashes);
    let s0 = minimal_rotation_start(&body_hashes);
    let mut ch = Hasher::new(Domain::Zir);
    ch.write_tag(TAG_SCC_CYCLE);
    ch.write_u64(k as u64);
    for offset in 0..k {
        ch.write_digest(body_hashes[(s0 + offset) % k]);
    }
    let cycle_digest = ch.finish();

    round.clear();
    for (idx, &u) in cycle.iter().enumerate() {
        let phase = (idx + k - s0) % period;
        let mut vh = Hasher::new(Domain::Zir);
        vh.write_tag(TAG_SCC_CYCLE_VIEW);
        vh.write_digest(cycle_digest);
        vh.write_u64(phase as u64);
        round.push((vh.finish(), graph.fids[u], graph.bodies[u]));
    }
    round.sort_unstable_by_key(|&(d, _, _)| d);
    Ok(true)
}

/// Computes the minimal repeating period of `s` in `O(k)` via KMP prefix function.
fn kmp_minimal_period(s: &[Digest]) -> usize {
    let n = s.len();
    let mut pi = vec![0usize; n];
    let mut matched = 0usize;
    for i in 1..n {
        while matched > 0 && s[i] != s[matched] {
            matched = pi[matched - 1];
        }
        if s[i] == s[matched] {
            matched += 1;
        }
        pi[i] = matched;
    }
    let cand = n - pi[n - 1];
    if n.is_multiple_of(cand) { cand } else { n }
}

/// Returns the starting index of the lexicographically minimal rotation of `s`
/// in `O(k)` worst-case time and `O(1)` extra space (Duval / Shiloach).
fn minimal_rotation_start(s: &[Digest]) -> usize {
    let n = s.len();
    let (mut i, mut j, mut l) = (0usize, 1usize, 0usize);
    while i < n && j < n && l < n {
        let a = s[(i + l) % n];
        let b = s[(j + l) % n];
        if a == b {
            l += 1;
        } else {
            if a > b {
                i += l + 1;
            } else {
                j += l + 1;
            }
            if i == j {
                j += 1;
            }
            l = 0;
        }
    }
    i.min(j)
}

#[expect(
    clippy::too_many_arguments,
    reason = "dead-apply recording threads module, region, fingerprint tables, scratch, and outputs"
)]
pub(crate) fn record_region_dead_applies(
    module: &ZirModule,
    interner: &Interner,
    rid: RegionId,
    is_root_body: bool,
    reg: &Region,
    self_idx: usize,
    stamp: u64,
    keypath_index: &DenseMap<ValueId, usize>,
    remap_nodes: &FastHashSet<NodeId>,
    scratch: &mut TiedSccScratch,
    dead: &mut FastHashMap<(usize, u64), u32>,
    complex: &mut bool,
) {
    if is_root_body {
        mark_region_used_values(module, reg, stamp, keypath_index, &mut scratch.used_values);
    }
    for &nid in &reg.nodes {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let Some(peer_idx) = dead_peer_callee(node.kind, nid, self_idx, stamp, scratch) else {
            continue;
        };
        let sig = if is_root_body
            && let Some(s) = dead_leaf_callsite_sig(
                module,
                interner,
                rid,
                reg,
                nid,
                stamp,
                keypath_index,
                remap_nodes,
                &scratch.root_depths,
                &scratch.used_values,
            ) {
            s
        } else {
            *complex = true;
            u64::MAX
        };
        *dead.entry((peer_idx, sig)).or_insert(0) += 1;
    }
}

fn mark_used(used_values: &mut [u64], vid: ValueId, stamp: u64) {
    if let Some(s) = used_values.get_mut(vid.index()) {
        *s = stamp;
    }
}

fn mark_region_used_values(
    module: &ZirModule,
    reg: &Region,
    stamp: u64,
    keypath_index: &DenseMap<ValueId, usize>,
    used_values: &mut [u64],
) {
    for &res in &reg.results {
        mark_used(used_values, res, stamp);
    }
    for &nid in &reg.nodes {
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            mark_used(used_values, inp, stamp);
        }
        if !keypath_index.is_empty() {
            for &out in module.node_outputs(nid).unwrap_or(&[]) {
                if let Some(&kp_idx) = keypath_index.get(out)
                    && let Some(kp) = module.keypaths.get(kp_idx)
                {
                    if let Some(src) = kp.source {
                        mark_used(used_values, src, stamp);
                    }
                    for step in kp.keypath.as_slice() {
                        if let crate::KeyStep::DynamicKey(dv) = *step {
                            mark_used(used_values, dv, stamp);
                        }
                    }
                }
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "dead callsite fingerprinting checks leaf purity, inputs, outputs, and region alias depth"
)]
fn dead_leaf_callsite_sig(
    module: &ZirModule,
    interner: &Interner,
    rid: RegionId,
    reg: &Region,
    nid: NodeId,
    stamp: u64,
    keypath_index: &DenseMap<ValueId, usize>,
    remap_nodes: &FastHashSet<NodeId>,
    root_depths: &DenseMap<RegionId, u32>,
    used_values: &[u64],
) -> Option<u64> {
    if remap_nodes.contains(&nid) {
        return None;
    }
    let outputs = module.node_outputs(nid)?;
    for &out in outputs {
        let fact = module.edge_fact(out)?;
        if used_values.get(out.index()).copied() == Some(stamp)
            || keypath_index.contains_key(out)
            || matches!(fact.alias, AliasClass::Region(r) if r != rid)
        {
            return None;
        }
    }
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_DEAD_CALLSITE);
    hash_region_kind(&mut h, reg.kind);
    let inputs = module.node_inputs(nid)?;
    h.write_u64(inputs.len() as u64);
    for &inp in inputs {
        let def = module.values.get(inp)?;
        let fact = module.edge_fact(inp)?;
        if keypath_index.contains_key(inp)
            || def.region != rid
            || matches!(fact.alias, AliasClass::Region(r) if r != rid)
        {
            return None;
        }
        match def.origin {
            ValueOrigin::RegionParam { index, .. } => {
                h.write_u8(1);
                h.write_u32(index);
            }
            ValueOrigin::NodeOutput { node: src_nid, .. } => {
                let src_node = module.nodes.get(src_nid)?;
                let (NodeKind::Const(cid), false) = (src_node.kind, remap_nodes.contains(&src_nid))
                else {
                    return None;
                };
                let cval = module.const_val(cid)?;
                h.write_u8(2);
                hash_const(&mut h, cval, interner);
            }
        }
        hash_edge_fact(&mut h, fact, interner, root_depths);
    }
    h.write_u64(outputs.len() as u64);
    for &out in outputs {
        hash_edge_fact(&mut h, module.edge_fact(out)?, interner, root_depths);
    }
    let bytes = h.finish().into_bytes();
    Some(u64::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ]))
}

pub(crate) struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    pub(crate) fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
        }
    }

    pub(crate) fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            let gp = self.parent[self.parent[x]];
            self.parent[x] = gp;
            x = gp;
        }
        x
    }

    pub(crate) fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[rb] = ra;
        }
    }
}

pub(crate) fn check_twin_signatures(graph: &PeerGraph, verts: &[usize], in_cell: &[bool]) -> bool {
    let v0 = verts[0];
    let rank0 = graph.base_ranks[v0];
    let (Some((ext_out0, int_lbl0)), Some((ext_in0, int_in0))) = (
        split_vertex_edges(&graph.out_edges[v0], in_cell, verts.len()),
        split_vertex_edges(&graph.in_edges[v0], in_cell, verts.len()),
    ) else {
        return false;
    };
    int_lbl0 == int_in0
        && verts[1..].iter().all(|&v| {
            graph.base_ranks[v] == rank0
                && split_vertex_edges(&graph.out_edges[v], in_cell, verts.len())
                    .zip(split_vertex_edges(&graph.in_edges[v], in_cell, verts.len()))
                    .is_some_and(|((eo, io), (ei, ii))| {
                        eo == ext_out0 && ei == ext_in0 && io == int_lbl0 && ii == int_lbl0
                    })
        })
}

type TwinEdges = (Vec<(usize, EdgeLabel)>, Option<EdgeLabel>);

fn split_vertex_edges(
    edges: &[(usize, EdgeLabel)],
    in_cell: &[bool],
    cell_len: usize,
) -> Option<TwinEdges> {
    let mut ext = Vec::new();
    let mut int_lbl: Option<EdgeLabel> = None;
    let mut int_count = 0usize;
    let mut prev_int_target = usize::MAX;
    for &(nbr, lbl) in edges {
        if in_cell[nbr] {
            if matches!(lbl, EdgeLabel::Live(_)) || nbr == prev_int_target {
                return None;
            }
            prev_int_target = nbr;
            match int_lbl {
                None => int_lbl = Some(lbl),
                Some(prev) if prev != lbl => return None,
                Some(_) => {}
            }
            int_count += 1;
        } else {
            ext.push((nbr, lbl));
        }
    }
    if int_count != 0 && int_count != cell_len - 1 {
        return None;
    }
    Some((ext, int_lbl))
}

pub(crate) fn build_automorphism(from_perm: &[usize], to_perm: &[usize]) -> Vec<usize> {
    let mut sigma = vec![0usize; from_perm.len()];
    for (&u, &v) in from_perm.iter().zip(to_perm) {
        sigma[u] = v;
    }
    sigma
}

pub(crate) fn first_divergence(a: &[usize], b: &[usize]) -> usize {
    let min_len = a.len().min(b.len());
    a.iter()
        .zip(b)
        .position(|(&x, &y)| x != y)
        .unwrap_or(min_len)
}

pub(crate) fn hash_perm_bodies(
    graph: &PeerGraph,
    perm: &[usize],
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
) -> Result<Vec<Digest>, ZirError> {
    for (pos, &u) in perm.iter().enumerate() {
        scratch
            .local_ranks
            .insert(graph.fids[u], u32::try_from(pos).unwrap_or(u32::MAX));
    }
    let mut bodies = Vec::with_capacity(perm.len());
    let mut res = Ok(());
    for &u in perm {
        let fid = graph.fids[u];
        match hasher.hash_region_tree_fresh(
            graph.bodies[u],
            digests,
            Some(&scratch.local_ranks),
            Some(fid),
        ) {
            Ok(d) => bodies.push(d),
            Err(e) => {
                res = Err(e);
                break;
            }
        }
    }
    for &fid in &graph.fids {
        scratch.local_ranks.remove(fid);
    }
    res?;
    Ok(bodies)
}

pub(crate) fn emit_orbit_digests(
    graph: &PeerGraph,
    best_perm: &[usize],
    best_bodies: &[Digest],
    orbits: &mut UnionFind,
    round: &mut Vec<(Digest, FuncId, RegionId)>,
) {
    let k = graph.fids.len();
    let mut ch = Hasher::new(Domain::Zir);
    ch.write_tag(TAG_SCC_CANON);
    ch.write_u64(k as u64);
    for &bd in best_bodies {
        ch.write_digest(bd);
    }
    let canon_scc_digest = ch.finish();

    let mut orbit_min_pos = vec![usize::MAX; k];
    for (pos, &u) in best_perm.iter().enumerate() {
        let r = orbits.find(u);
        if pos < orbit_min_pos[r] {
            orbit_min_pos[r] = pos;
        }
    }

    round.clear();
    for u in 0..k {
        let r = orbits.find(u);
        let orb_id = orbit_min_pos[r];
        let mut vh = Hasher::new(Domain::Zir);
        vh.write_tag(TAG_SCC_ORBIT_VIEW);
        vh.write_digest(canon_scc_digest);
        vh.write_u64(orb_id as u64);
        round.push((vh.finish(), graph.fids[u], graph.bodies[u]));
    }
    round.sort_unstable_by_key(|&(d, _, _)| d);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kmp_non_dividing_border_and_mark_used_oob() {
        let mk = |b: u8| {
            let mut h = Hasher::new(Domain::Zir);
            h.write_u8(b);
            h.finish()
        };
        let (a, b) = (mk(1), mk(2));
        assert_eq!(kmp_minimal_period(&[a, a, b, a, a]), 5);
        mark_used(&mut [], ValueId(0), 1);
    }
}
