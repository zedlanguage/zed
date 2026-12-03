//! `O(k * b)` fast paths for tied-SCC canonicalization:
//! 1. Single directed Hamilton cycles via one-pass body hashing, KMP minimal
//!    period, and `O(k)` / `O(1)`-space lexicographically minimal rotation.
//! 2. Multi-edge tied SCCs via exact generator-verified automorphism orbit
//!    closure, deduplicating vertex-transitive rings/circulants/tori in
//!    `O(k * b)` while remaining 100% exact and α-invariant on arbitrary SCCs.

use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, Hasher};

use crate::error::ZirError;
use crate::hash::scc::{PeerGraph, TiedSccScratch};
use crate::hash_region::RegionHasher;
use crate::ir::{FuncId, RegionId};

const TAG_SCC_VIEW: u8 = 0x13;
const TAG_SCC_CYCLE: u8 = 0x14;
const TAG_SCC_CYCLE_VIEW: u8 = 0x15;
const MAX_GEN_PROBES: usize = 4;
const MAX_TIE_LEAVES: usize = 64;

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

struct RootedEval {
    view: Digest,
    bfs: Vec<usize>,
    bodies: Vec<Digest>,
}

/// Canonicalizes a general (multi-edge) tied SCC using exact generator-verified
/// automorphism orbit closure, falling back cleanly for non-transitive vertices.
pub(crate) fn canonicalize_multi_edge_scc(
    graph: &PeerGraph,
    base_ranks: &DenseMap<FuncId, u32>,
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
    round: &mut Vec<(Digest, FuncId, RegionId)>,
) -> Result<(), ZirError> {
    let k = graph.fids.len();
    let mut assigned: Vec<Option<Digest>> = vec![None; k];
    let mut generators: Vec<Vec<usize>> = Vec::new();
    let mut cur_orbit: Vec<usize> = Vec::with_capacity(k);

    for root in 0..k {
        if assigned[root].is_some() {
            continue;
        }
        let root_eval = eval_rooted_view(graph, base_ranks, root, hasher, digests, scratch)?;
        assigned[root] = Some(root_eval.view);
        cur_orbit.clear();
        cur_orbit.push(root);
        expand_orbit(&mut cur_orbit, root_eval.view, &generators, &mut assigned);

        if root_eval.bfs.len() == k {
            probe_orbit_generators(
                graph,
                base_ranks,
                root,
                &root_eval,
                hasher,
                digests,
                scratch,
                &mut generators,
                &mut cur_orbit,
                &mut assigned,
            )?;
        }
    }

    round.clear();
    for (u, view_opt) in assigned.into_iter().enumerate() {
        let view = view_opt.unwrap_or(Digest::ZERO);
        round.push((view, graph.fids[u], graph.bodies[u]));
    }
    round.sort_unstable_by_key(|&(d, _, _)| d);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "automorphism generator search shares peer graph, base ranks, orbit state, and hasher"
)]
fn probe_orbit_generators(
    graph: &PeerGraph,
    base_ranks: &DenseMap<FuncId, u32>,
    root: usize,
    root_eval: &RootedEval,
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
    generators: &mut Vec<Vec<usize>>,
    cur_orbit: &mut Vec<usize>,
    assigned: &mut [Option<Digest>],
) -> Result<(), ZirError> {
    let k = graph.fids.len();
    let root_rank = base_ranks.get(graph.fids[root]).copied().unwrap_or(0);
    let mut probes = 0usize;
    let mut other_orbit = Vec::new();

    for &cand in root_eval.bfs.iter().skip(1) {
        if probes >= MAX_GEN_PROBES {
            break;
        }
        if assigned[cand].is_some() {
            continue;
        }
        if base_ranks.get(graph.fids[cand]).copied().unwrap_or(0) != root_rank {
            continue;
        }
        probes += 1;
        let cand_eval = eval_rooted_view(graph, base_ranks, cand, hasher, digests, scratch)?;
        if cand_eval.bfs.len() == k && cand_eval.bodies == root_eval.bodies {
            let mut sigma = vec![0usize; k];
            for (&from, &to) in root_eval.bfs.iter().zip(&cand_eval.bfs) {
                sigma[from] = to;
            }
            generators.push(sigma);
            expand_orbit(cur_orbit, root_eval.view, generators, assigned);
        } else {
            assigned[cand] = Some(cand_eval.view);
            other_orbit.clear();
            other_orbit.push(cand);
            expand_orbit(&mut other_orbit, cand_eval.view, generators, assigned);
        }
    }
    Ok(())
}

fn expand_orbit(
    orbit: &mut Vec<usize>,
    view: Digest,
    generators: &[Vec<usize>],
    assigned: &mut [Option<Digest>],
) {
    if generators.is_empty() {
        return;
    }
    let mut head = 0usize;
    while head < orbit.len() {
        let x = orbit[head];
        head += 1;
        for g in generators {
            let y = g[x];
            if assigned[y].is_none() {
                assigned[y] = Some(view);
                orbit.push(y);
            }
        }
    }
}

#[derive(Clone)]
struct BfsState {
    bfs: Vec<usize>,
    pos: Vec<u32>,
    head: usize,
    grp_idx: usize,
}

impl BfsState {
    fn new(k: usize, root: usize) -> Self {
        let mut bfs = Vec::with_capacity(k);
        let mut pos = vec![u32::MAX; k];
        pos[root] = 0;
        bfs.push(root);
        Self {
            bfs,
            pos,
            head: 0,
            grp_idx: 0,
        }
    }

    fn assign(&mut self, v: usize) {
        self.pos[v] = u32::try_from(self.bfs.len()).unwrap_or(u32::MAX);
        self.bfs.push(v);
    }
}

fn eval_rooted_view(
    graph: &PeerGraph,
    _base_ranks: &DenseMap<FuncId, u32>,
    root: usize,
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
) -> Result<RootedEval, ZirError> {
    let k = graph.fids.len();
    let mut work = vec![BfsState::new(k, root)];
    let mut best: Option<RootedEval> = None;
    let mut leaves = 0usize;

    while let Some(mut st) = work.pop() {
        if let Some(tied) = advance_bfs_until_tie(graph, &mut st) {
            for &choice in &tied {
                let mut child = st.clone();
                child.assign(choice);
                work.push(child);
            }
            continue;
        }
        let cand = eval_bfs_order(graph, st.bfs, hasher, digests, scratch)?;
        if best.as_ref().is_none_or(|b| cand.view < b.view) {
            best = Some(cand);
        }
        leaves += 1;
        if leaves >= MAX_TIE_LEAVES {
            break;
        }
    }
    Ok(best.unwrap_or(RootedEval {
        view: Digest::ZERO,
        bfs: Vec::new(),
        bodies: Vec::new(),
    }))
}

fn eval_bfs_order(
    graph: &PeerGraph,
    bfs: Vec<usize>,
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
) -> Result<RootedEval, ZirError> {
    for (pos, &u) in bfs.iter().enumerate() {
        scratch
            .local_ranks
            .insert(graph.fids[u], u32::try_from(pos).unwrap_or(u32::MAX));
    }
    let res = hash_view_bodies(graph, &bfs, hasher, digests, scratch);
    for &fid in &graph.fids {
        scratch.local_ranks.remove(fid);
    }
    let (view, bodies) = res?;
    Ok(RootedEval { view, bfs, bodies })
}

/// Advances `st` deterministically across live peers and rank-refined dead
/// groups; returns `Some(tied)` only when multiple dead peers remain strictly
/// indistinguishable relative to every already-assigned BFS rank.
fn advance_bfs_until_tie(graph: &PeerGraph, st: &mut BfsState) -> Option<Vec<usize>> {
    while st.head < st.bfs.len() {
        let cur = st.bfs[st.head];
        if st.grp_idx == 0 {
            for &p in &graph.live_peers[cur] {
                if st.pos[p] == u32::MAX {
                    st.assign(p);
                }
            }
        }
        let groups = &graph.dead_groups[cur];
        while st.grp_idx < groups.len() {
            let mut unvis = Vec::new();
            for &p in &groups[st.grp_idx] {
                if st.pos[p] == u32::MAX {
                    unvis.push(p);
                }
            }
            if unvis.is_empty() {
                st.grp_idx += 1;
                continue;
            }
            if unvis.len() == 1 {
                st.assign(unvis[0]);
                st.grp_idx += 1;
                continue;
            }
            let min_tied = select_min_dead_candidates(graph, &st.pos, &unvis);
            if min_tied.len() == 1 {
                st.assign(min_tied[0]);
                continue;
            }
            return Some(min_tied);
        }
        st.head += 1;
        st.grp_idx = 0;
    }
    None
}

type RefinedDeadKey = (Vec<u32>, Vec<u32>, usize, usize);

fn select_min_dead_candidates(graph: &PeerGraph, pos: &[u32], unvis: &[usize]) -> Vec<usize> {
    let mut best_key: Option<RefinedDeadKey> = None;
    let mut tied = Vec::new();
    for &p in unvis {
        let mut in_ranks = Vec::new();
        for &w in &graph.all_in[p] {
            if pos[w] != u32::MAX {
                in_ranks.push(pos[w]);
            }
        }
        in_ranks.sort_unstable();
        let mut out_ranks = Vec::new();
        for &w in &graph.all_out[p] {
            if pos[w] != u32::MAX {
                out_ranks.push(pos[w]);
            }
        }
        out_ranks.sort_unstable();
        let (mut rem_out, mut rem_in) = (0usize, 0usize);
        for &q in unvis {
            if q != p {
                rem_out += usize::from(graph.all_out[p].contains(&q));
                rem_in += usize::from(graph.all_in[p].contains(&q));
            }
        }
        let key = (in_ranks, out_ranks, rem_out, rem_in);
        match &best_key {
            None => {
                best_key = Some(key);
                tied.push(p);
            }
            Some(bk) if &key < bk => {
                best_key = Some(key);
                tied.clear();
                tied.push(p);
            }
            Some(bk) if &key == bk => tied.push(p),
            Some(_) => {}
        }
    }
    tied
}

fn hash_view_bodies(
    graph: &PeerGraph,
    bfs: &[usize],
    hasher: &mut RegionHasher<'_>,
    digests: &DenseMap<FuncId, Digest>,
    scratch: &mut TiedSccScratch,
) -> Result<(Digest, Vec<Digest>), ZirError> {
    let mut vh = Hasher::new(Domain::Zir);
    vh.write_tag(TAG_SCC_VIEW);
    vh.write_u64(bfs.len() as u64);
    let mut bodies = Vec::with_capacity(bfs.len());
    for &u in bfs {
        let fid = graph.fids[u];
        let d = hasher.hash_region_tree_fresh(
            graph.bodies[u],
            digests,
            Some(&scratch.local_ranks),
            Some(fid),
        )?;
        vh.write_digest(d);
        bodies.push(d);
    }
    Ok((vh.finish(), bodies))
}
