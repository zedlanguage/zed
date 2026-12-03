//! Fast paths and helpers for exact tied-SCC canonicalization:
//! 1. Single Hamilton cycles in `O(k * b)` (KMP minimal period + Duval/Shiloach).
//! 2. Exact structural twin checks and orbit finalization.

use zed_ds::{DenseMap, UnionFind};
use zed_hash::{Digest, Domain, Hasher};

use crate::error::ZirError;
use crate::hash::scc::{EdgeLabel, PeerGraph, TiedSccScratch};
use crate::hash_region::RegionHasher;
use crate::ir::{FuncId, RegionId};

const TAG_SCC_CANON: u8 = 0x13;
const TAG_SCC_CYCLE: u8 = 0x14;
const TAG_SCC_CYCLE_VIEW: u8 = 0x15;
const TAG_SCC_ORBIT_VIEW: u8 = 0x16;

fn uf_id(idx: usize) -> u32 {
    u32::try_from(idx).unwrap_or(u32::MAX)
}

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

/// Returns `true` iff every pair of vertices in `verts` is a mathematically
/// exact structural twin (identical `base_rank`, external incident edges,
/// self-loop multisets, and uniform dead-only internal adjacency of degree `0`
/// or `verts.len() - 1` excluding self-loops).
pub(crate) fn check_twin_signatures(graph: &PeerGraph, verts: &[usize], in_cell: &[bool]) -> bool {
    let v0 = verts[0];
    let rank0 = graph.base_ranks[v0];
    let (Some((ext_out0, self_out0, int_lbl0)), Some((ext_in0, self_in0, int_in0))) = (
        split_vertex_edges(v0, &graph.out_edges[v0], in_cell, verts.len()),
        split_vertex_edges(v0, &graph.in_edges[v0], in_cell, verts.len()),
    ) else {
        return false;
    };
    int_lbl0 == int_in0
        && self_out0 == self_in0
        && verts[1..].iter().all(|&v| {
            graph.base_ranks[v] == rank0
                && split_vertex_edges(v, &graph.out_edges[v], in_cell, verts.len())
                    .zip(split_vertex_edges(
                        v,
                        &graph.in_edges[v],
                        in_cell,
                        verts.len(),
                    ))
                    .is_some_and(|((eo, so, io), (ei, si, ii))| {
                        eo == ext_out0
                            && so == self_out0
                            && io == int_lbl0
                            && ei == ext_in0
                            && si == self_in0
                            && ii == int_lbl0
                    })
        })
}

type TwinEdges = (Vec<(usize, EdgeLabel)>, Vec<EdgeLabel>, Option<EdgeLabel>);

fn split_vertex_edges(
    self_v: usize,
    edges: &[(usize, EdgeLabel)],
    in_cell: &[bool],
    cell_len: usize,
) -> Option<TwinEdges> {
    let mut ext = Vec::new();
    let mut self_lbls = Vec::new();
    let mut int_lbl: Option<EdgeLabel> = None;
    let mut int_count = 0usize;
    let mut prev_int_target = usize::MAX;
    for &(nbr, lbl) in edges {
        if nbr == self_v {
            self_lbls.push(lbl);
        } else if in_cell[nbr] {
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
    Some((ext, self_lbls, int_lbl))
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
        let r = orbits.find(uf_id(u)) as usize;
        if pos < orbit_min_pos[r] {
            orbit_min_pos[r] = pos;
        }
    }

    round.clear();
    for u in 0..k {
        let r = orbits.find(uf_id(u)) as usize;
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

    fn mk_peer_graph(out_edges: Vec<Vec<(usize, EdgeLabel)>>) -> PeerGraph {
        let k = out_edges.len();
        let mut in_edges = vec![Vec::new(); k];
        for (u, edges) in out_edges.iter().enumerate() {
            for &(v, lbl) in edges {
                in_edges[v].push((u, lbl));
            }
        }
        for edges in &mut in_edges {
            edges.sort_unstable();
        }
        PeerGraph {
            fids: (0..k).map(|i| FuncId(i as u32)).collect(),
            bodies: (0..k).map(|i| RegionId(i as u32)).collect(),
            base_ranks: vec![0; k],
            single_next: vec![None; k],
            out_edges,
            in_edges,
            has_complex_dead: false,
        }
    }

    #[test]
    fn kmp_non_dividing_border_and_self_loop_twin_checks() {
        let mk = |b: u8| {
            let mut h = Hasher::new(Domain::Zir);
            h.write_u8(b);
            h.finish()
        };
        let (a, b) = (mk(1), mk(2));
        assert_eq!(kmp_minimal_period(&[a, a, b, a, a]), 5);

        let d1 = EdgeLabel::Dead(1, 11);
        let d2 = EdgeLabel::Dead(1, 22);
        let in_all = [true, true, true];
        let verts = [0, 1, 2];

        // Directed 3-cycle with self-loops (C_3^+): self-loops must NOT count
        // toward internal peer degree `cell_len - 1`.
        let c3_plus = mk_peer_graph(vec![
            vec![(0, d1), (1, d1)],
            vec![(1, d1), (2, d1)],
            vec![(0, d1), (2, d1)],
        ]);
        assert!(!check_twin_signatures(&c3_plus, &verts, &in_all));

        // Complete 3-clique with uniform self-loops (K_3^+): true twin cell.
        let k3_plus = mk_peer_graph(vec![
            vec![(0, d2), (1, d1), (2, d1)],
            vec![(0, d1), (1, d2), (2, d1)],
            vec![(0, d1), (1, d1), (2, d2)],
        ]);
        assert!(check_twin_signatures(&k3_plus, &verts, &in_all));

        // Mismatched self-loops between members reject twin collapse.
        let bad_self = mk_peer_graph(vec![
            vec![(0, d2), (1, d1), (2, d1)],
            vec![(0, d1), (2, d1)],
            vec![(0, d1), (1, d1), (2, d2)],
        ]);
        assert!(!check_twin_signatures(&bad_self, &verts, &in_all));

        // Internal live edge, duplicate internal target, and mismatched internal
        // dead labels all fail closed.
        let live_int = mk_peer_graph(vec![
            vec![(1, EdgeLabel::Live(0))],
            vec![(0, EdgeLabel::Live(0))],
        ]);
        assert!(!check_twin_signatures(&live_int, &[0, 1], &[true, true]));
        let dup_int = mk_peer_graph(vec![vec![(1, d1), (1, d2)], vec![(0, d1), (0, d2)]]);
        assert!(!check_twin_signatures(&dup_int, &[0, 1], &[true, true]));
        let mismatch_int = mk_peer_graph(vec![
            vec![(1, d1), (2, d2)],
            vec![(0, d1), (2, d1)],
            vec![(0, d2), (1, d1)],
        ]);
        assert!(!check_twin_signatures(&mismatch_int, &verts, &in_all));
    }
}
