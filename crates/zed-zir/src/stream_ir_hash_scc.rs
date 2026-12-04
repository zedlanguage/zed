//! Iterative `O((V + E) log V)` SCC-canonical α-invariant stage hashing for
//! cyclic [`StreamPlan`] graphs (`F-16`).
//!
//! Decomposes the stage dependency graph via iterative Tarjan SCC (yielding
//! SCCs in topological upstream-before-downstream order), hashes acyclic
//! singleton stages directly from finalized upstream digests, and hashes cyclic
//! SCCs via canonical Hopcroft 1-WL partition refinement so semantically
//! distinct feedback cycles never collide under `Arrangement` CSE.

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_hash::{Digest, Domain, Hasher};

use crate::stream_ir::{StreamPlan, StreamStage, stage_inputs};
use crate::stream_ir_hash::{hash_acyclic_stage, write_kind_payload, write_stage_header};

const STAGE_SCC_INIT_TAG: &str = "zed.zir.stream_ir.stage_scc_init.v1";
const STAGE_SCC_CANON_TAG: &str = "zed.zir.stream_ir.stage_scc_canon.v1";
const STAGE_SCC_NODE_TAG: &str = "zed.zir.stream_ir.stage_scc_node.v1";

/// Computes α-invariant stage digests for a cyclic [`StreamPlan`] in
/// `O((V + E) log V)` using topological Tarjan SCC decomposition and canonical
/// Hopcroft 1-WL refinement on cyclic components.
pub(crate) fn compute_cyclic_stage_alpha_digests(plan: &StreamPlan) -> Vec<Digest> {
    let stages = &plan.stages;
    let n = stages.len();
    let sccs = compute_dep_sccs_topo(stages);
    let mut digests = vec![Digest::ZERO; n];
    let mut local_epoch = vec![0u64; n];
    let mut local_idx = vec![0usize; n];
    let mut epoch = 0u64;

    for comp in &sccs {
        let is_cyclic = comp.len() > 1
            || stage_inputs(&stages[comp[0]].kind)
                .into_iter()
                .flatten()
                .any(|inp| inp.index() == comp[0]);
        if !is_cyclic {
            let u = comp[0];
            digests[u] = hash_acyclic_stage(&stages[u], &digests);
        } else {
            epoch = epoch.wrapping_add(1).max(1);
            hash_cyclic_scc(
                stages,
                comp,
                epoch,
                &mut local_epoch,
                &mut local_idx,
                &mut digests,
            );
        }
    }
    digests
}

/// Iterative Tarjan SCC on dependency edges (`stage -> input`), emitting every
/// upstream SCC strictly before any downstream consumer SCC.
fn compute_dep_sccs_topo(stages: &[StreamStage]) -> Vec<Vec<usize>> {
    let n = stages.len();
    let mut disc = vec![0u32; n];
    let mut low = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::with_capacity(n);
    let mut dfs_frames: Vec<(usize, u8)> = Vec::with_capacity(n);
    let mut sccs = Vec::new();
    let mut next_disc = 1u32;

    for start in 0..n {
        if disc[start] != 0 {
            continue;
        }
        visit_dep(
            start,
            &mut disc,
            &mut low,
            &mut on_stack,
            &mut tarjan_stack,
            &mut dfs_frames,
            &mut next_disc,
        );
        while let Some((u, slot)) = dfs_frames.pop() {
            let inputs = stage_inputs(&stages[u].kind);
            if usize::from(slot) < inputs.len() {
                dfs_frames.push((u, slot + 1));
                if let Some(inp) = inputs[usize::from(slot)] {
                    let v = inp.index();
                    if v < n {
                        if disc[v] == 0 {
                            visit_dep(
                                v,
                                &mut disc,
                                &mut low,
                                &mut on_stack,
                                &mut tarjan_stack,
                                &mut dfs_frames,
                                &mut next_disc,
                            );
                        } else if on_stack[v] {
                            low[u] = low[u].min(disc[v]);
                        }
                    }
                }
                continue;
            }
            if let Some(&(parent, _)) = dfs_frames.last() {
                low[parent] = low[parent].min(low[u]);
            }
            if low[u] == disc[u] {
                let mut comp = Vec::new();
                while let Some(w) = tarjan_stack.pop() {
                    on_stack[w] = false;
                    comp.push(w);
                    if w == u {
                        break;
                    }
                }
                sccs.push(comp);
            }
        }
    }
    sccs
}

#[inline]
fn visit_dep(
    u: usize,
    disc: &mut [u32],
    low: &mut [u32],
    on_stack: &mut [bool],
    tarjan_stack: &mut Vec<usize>,
    dfs_frames: &mut Vec<(usize, u8)>,
    next_disc: &mut u32,
) {
    disc[u] = *next_disc;
    low[u] = *next_disc;
    *next_disc += 1;
    on_stack[u] = true;
    tarjan_stack.push(u);
    dfs_frames.push((u, 0));
}

fn hash_cyclic_scc(
    stages: &[StreamStage],
    comp: &[usize],
    epoch: u64,
    local_epoch: &mut [u64],
    local_idx: &mut [usize],
    digests: &mut [Digest],
) {
    let k = comp.len();
    for (i, &u) in comp.iter().enumerate() {
        local_epoch[u] = epoch;
        local_idx[u] = i;
    }
    let mut init_digests = Vec::with_capacity(k);
    let mut in_adj: Vec<[Option<(usize, u8)>; 2]> = vec![[None, None]; k];
    let mut out_adj: Vec<Vec<(usize, u8)>> = vec![Vec::new(); k];

    for (i, &u) in comp.iter().enumerate() {
        let stage = &stages[u];
        let mut h = Hasher::new(Domain::Zir);
        h.write_str(STAGE_SCC_INIT_TAG);
        write_stage_header(&mut h, stage);
        write_kind_payload(&mut h, &stage.kind);
        for (slot_idx, inp_opt) in stage_inputs(&stage.kind).into_iter().enumerate() {
            let Some(inp) = inp_opt else {
                continue;
            };
            let v = inp.index();
            if v == u {
                h.write_tag(2);
                let slot = slot_idx as u8;
                in_adj[i][slot_idx] = Some((i, slot));
                out_adj[i].push((i, slot));
            } else if v < local_epoch.len() && local_epoch[v] == epoch {
                h.write_tag(1);
                let src_local = local_idx[v];
                let slot = slot_idx as u8;
                in_adj[i][slot_idx] = Some((src_local, slot));
                out_adj[src_local].push((i, slot));
            } else {
                h.write_tag(0);
                let ext = digests.get(v).copied().unwrap_or(Digest::ZERO);
                h.write_bytes(ext.as_bytes());
            }
        }
        init_digests.push(h.finish());
    }

    let mut part = PartitionState::from_init(&init_digests);
    part.refine(&in_adj, &out_adj);

    let scc_digest = compute_scc_canonical_digest(k, &part, &in_adj);
    for (i, &u) in comp.iter().enumerate() {
        let mut h = Hasher::new(Domain::Zir);
        h.write_str(STAGE_SCC_NODE_TAG);
        h.write_bytes(scc_digest.as_bytes());
        h.write_u32(u32::try_from(part.class_of[i]).unwrap_or(u32::MAX));
        digests[u] = h.finish();
    }
}

fn compute_scc_canonical_digest(
    k: usize,
    part: &PartitionState,
    in_adj: &[[Option<(usize, u8)>; 2]],
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(STAGE_SCC_CANON_TAG);
    h.write_u64(k as u64);
    h.write_u64(part.classes.len() as u64);
    for (c, members) in part.classes.iter().enumerate() {
        h.write_u64(members.len() as u64);
        h.write_bytes(part.class_init[c].as_bytes());
    }
    let mut canon_edges: Vec<(u32, u8, u32)> = Vec::with_capacity(k * 2);
    for (dst, ins) in in_adj.iter().enumerate() {
        let dst_c = u32::try_from(part.class_of[dst]).unwrap_or(u32::MAX);
        for &(src, slot) in ins.iter().flatten() {
            let src_c = u32::try_from(part.class_of[src]).unwrap_or(u32::MAX);
            canon_edges.push((src_c, slot, dst_c));
        }
    }
    canon_edges.sort_unstable();
    h.write_u64(canon_edges.len() as u64);
    for (src_c, slot, dst_c) in canon_edges {
        h.write_u32(src_c);
        h.write_tag(slot);
        h.write_u32(dst_c);
    }
    h.finish()
}

struct PartitionState {
    class_of: Vec<usize>,
    pos_in_class: Vec<usize>,
    classes: Vec<Vec<usize>>,
    class_init: Vec<Digest>,
    in_queue: Vec<bool>,
    queue: BinaryHeap<Reverse<usize>>,
}

impl PartitionState {
    fn from_init(init_digests: &[Digest]) -> Self {
        let k = init_digests.len();
        let mut order: Vec<usize> = (0..k).collect();
        order.sort_unstable_by_key(|&i| init_digests[i]);

        let mut class_of = vec![0usize; k];
        let mut pos_in_class = vec![0usize; k];
        let mut classes: Vec<Vec<usize>> = Vec::new();
        let mut class_init: Vec<Digest> = Vec::new();
        let mut in_queue: Vec<bool> = Vec::new();
        let mut queue: BinaryHeap<Reverse<usize>> = BinaryHeap::new();

        for i in order {
            let d = init_digests[i];
            if class_init.last().copied() != Some(d) {
                let cid = classes.len();
                classes.push(Vec::new());
                class_init.push(d);
                in_queue.push(true);
                queue.push(Reverse(cid));
            }
            let cid = classes.len() - 1;
            pos_in_class[i] = classes[cid].len();
            class_of[i] = cid;
            classes[cid].push(i);
        }
        Self {
            class_of,
            pos_in_class,
            classes,
            class_init,
            in_queue,
            queue,
        }
    }

    fn refine(&mut self, in_adj: &[[Option<(usize, u8)>; 2]], out_adj: &[Vec<(usize, u8)>]) {
        let k = self.class_of.len();
        let mut sig_epoch = vec![0u64; k];
        let mut sig_val = vec![(0u8, 0u32, 0u32); k];
        let mut touched_nodes: Vec<usize> = Vec::new();
        let mut cls_epoch = vec![0u64; k];
        let mut cls_bucket_idx = vec![0usize; k];
        let mut touched_classes: Vec<(usize, Vec<usize>)> = Vec::new();
        let mut ep = 0u64;

        while let Some(Reverse(splitter)) = self.queue.pop() {
            self.in_queue[splitter] = false;
            ep = ep.wrapping_add(1).max(1);
            touched_nodes.clear();
            touched_classes.clear();

            for &u in &self.classes[splitter] {
                for &(v, slot) in &out_adj[u] {
                    if sig_epoch[v] != ep {
                        sig_epoch[v] = ep;
                        sig_val[v] = (0, 0, 0);
                        touched_nodes.push(v);
                    }
                    sig_val[v].0 |= 1u8 << slot;
                }
                for &(w, slot) in in_adj[u].iter().flatten() {
                    if sig_epoch[w] != ep {
                        sig_epoch[w] = ep;
                        sig_val[w] = (0, 0, 0);
                        touched_nodes.push(w);
                    }
                    if slot == 0 {
                        sig_val[w].1 += 1;
                    } else {
                        sig_val[w].2 += 1;
                    }
                }
            }

            for &x in &touched_nodes {
                let b = self.class_of[x];
                if cls_epoch[b] != ep {
                    cls_epoch[b] = ep;
                    cls_bucket_idx[b] = touched_classes.len();
                    touched_classes.push((b, Vec::new()));
                }
                touched_classes[cls_bucket_idx[b]].1.push(x);
            }
            touched_classes.sort_unstable_by_key(|&(b, _)| b);

            for (b, mut members) in touched_classes.drain(..) {
                self.split_class(b, &mut members, &sig_val);
            }
        }
    }

    fn split_class(&mut self, b: usize, touched: &mut [usize], sig_val: &[(u8, u32, u32)]) {
        let total = self.classes[b].len();
        touched.sort_unstable_by_key(|&x| sig_val[x]);
        if touched.len() == total && sig_val[touched[0]] == sig_val[touched[touched.len() - 1]] {
            return;
        }
        let had_untouched = touched.len() < total;
        let b_was_queued = self.in_queue[b];
        let base_init = self.class_init[b];

        // Detach touched nodes from `classes[b]` in O(1) each via swap-remove.
        for &x in touched.iter() {
            let pos = self.pos_in_class[x];
            let last = self.classes[b].pop();
            if let Some(last_node) = last
                && pos < self.classes[b].len()
            {
                self.classes[b][pos] = last_node;
                self.pos_in_class[last_node] = pos;
            }
        }

        let mut split_ids: Vec<usize> = vec![b];
        let mut cursor = 0usize;
        let mut first_group = true;
        while cursor < touched.len() {
            let sig = sig_val[touched[cursor]];
            let start = cursor;
            while cursor < touched.len() && sig_val[touched[cursor]] == sig {
                cursor += 1;
            }
            let target_cid = if !had_untouched && first_group {
                b
            } else {
                let cid = self.classes.len();
                self.classes.push(Vec::with_capacity(cursor - start));
                self.class_init.push(base_init);
                self.in_queue.push(false);
                split_ids.push(cid);
                cid
            };
            first_group = false;
            for &x in &touched[start..cursor] {
                self.pos_in_class[x] = self.classes[target_cid].len();
                self.class_of[x] = target_cid;
                self.classes[target_cid].push(x);
            }
        }

        self.enqueue_split_children(b, b_was_queued, &split_ids);
    }

    fn enqueue_split_children(&mut self, b: usize, b_was_queued: bool, split_ids: &[usize]) {
        if b_was_queued {
            for &cid in split_ids {
                if cid != b && !self.in_queue[cid] {
                    self.in_queue[cid] = true;
                    self.queue.push(Reverse(cid));
                }
            }
            return;
        }
        let mut largest_cid = split_ids[0];
        let mut largest_len = self.classes[largest_cid].len();
        for &cid in &split_ids[1..] {
            let len = self.classes[cid].len();
            if len > largest_len {
                largest_len = len;
                largest_cid = cid;
            }
        }
        for &cid in split_ids {
            if cid != largest_cid && !self.in_queue[cid] {
                self.in_queue[cid] = true;
                self.queue.push(Reverse(cid));
            }
        }
    }
}
