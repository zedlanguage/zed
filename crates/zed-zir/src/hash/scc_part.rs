//! `O((k + E) log k)` Hopcroft/Paige-Tarjan equitable partition refinement with
//! an `O(small)` undo log (zero full-state clones across individualization
//! backtracking) for [`crate::hash::scc_canon`].

use std::collections::VecDeque;

use zed_hash::{Digest, Domain, Hasher};

use crate::hash::scc::{EdgeLabel, PeerGraph};

const TAG_REFINE_TRACE: u8 = 0x18;

#[derive(Clone, Copy)]
struct SplitRecord {
    old_id: usize,
    old_start: usize,
    old_len: usize,
    first_new_id: usize,
    num_new: usize,
}

/// Mutable ordered vertex partition with `O((k + E) log k)` equitable refinement
/// and stack-based undo without copying partition vectors on search branches.
pub(crate) struct Partition {
    pub(crate) perm: Vec<usize>,
    inv: Vec<usize>,
    pub(crate) cell_id: Vec<usize>,
    pub(crate) cell_start: Vec<usize>,
    pub(crate) cell_len: Vec<usize>,
    in_worklist: Vec<bool>,
    pub(crate) num_cells: usize,
    worklist: VecDeque<usize>,
    undo: Vec<SplitRecord>,
    // Reusable scratch buffers (cleared in O(|touched|), never O(k)).
    touched_verts: Vec<usize>,
    is_touched: Vec<bool>,
    vert_sigs: Vec<Vec<(u8, EdgeLabel)>>,
    subcells: Vec<(usize, usize)>,
}

impl Partition {
    /// Initializes an ordered partition grouped by ascending `graph.base_ranks`,
    /// enqueuing every initial cell as a refinement splitter.
    pub(crate) fn from_base_ranks(graph: &PeerGraph) -> Self {
        let k = graph.fids.len();
        let mut order: Vec<(u32, usize)> = graph
            .base_ranks
            .iter()
            .copied()
            .enumerate()
            .map(|(u, r)| (r, u))
            .collect();
        order.sort_unstable_by_key(|&(r, _)| r);

        let mut perm = Vec::with_capacity(k);
        let mut inv = vec![0usize; k];
        let mut cell_id = vec![0usize; k];
        let mut cell_start = Vec::with_capacity(k * 2);
        let mut cell_len = Vec::with_capacity(k * 2);
        let mut in_worklist = Vec::with_capacity(k * 2);
        let mut worklist = VecDeque::with_capacity(k);

        let mut pos = 0usize;
        while pos < k {
            let rank = order[pos].0;
            let start = pos;
            let cid = cell_start.len();
            while pos < k && order[pos].0 == rank {
                let v = order[pos].1;
                perm.push(v);
                inv[v] = pos;
                cell_id[v] = cid;
                pos += 1;
            }
            cell_start.push(start);
            cell_len.push(pos - start);
            in_worklist.push(true);
            worklist.push_back(cid);
        }
        let num_cells = cell_start.len();
        Self {
            perm,
            inv,
            cell_id,
            cell_start,
            cell_len,
            in_worklist,
            num_cells,
            worklist,
            undo: Vec::with_capacity(k * 2),
            touched_verts: Vec::with_capacity(k),
            is_touched: vec![false; k],
            vert_sigs: vec![Vec::new(); k],
            subcells: Vec::new(),
        }
    }

    pub(crate) fn undo_mark(&self) -> usize {
        self.undo.len()
    }

    pub(crate) fn cell_verts(&self, cid: usize) -> &[usize] {
        let s = self.cell_start[cid];
        &self.perm[s..s + self.cell_len[cid]]
    }

    /// Selects the canonically first non-singleton cell of minimum size (`>= 2`).
    pub(crate) fn target_cell(&self) -> Option<usize> {
        let mut best: Option<(usize, usize, usize)> = None;
        let mut pos = 0usize;
        while pos < self.perm.len() {
            let cid = self.cell_id[self.perm[pos]];
            let len = self.cell_len[cid];
            if len > 1 {
                let cand = (len, pos, cid);
                if best.is_none_or(|b| (cand.0, cand.1) < (b.0, b.1)) {
                    best = Some(cand);
                    if len == 2 {
                        break;
                    }
                }
            }
            pos += len;
        }
        best.map(|(_, _, cid)| cid)
    }

    fn swap_perm(&mut self, a: usize, b: usize) {
        if a == b {
            return;
        }
        self.perm.swap(a, b);
        let va = self.perm[a];
        let vb = self.perm[b];
        self.inv[va] = a;
        self.inv[vb] = b;
    }

    /// Splits vertex `v` out as a singleton at the right end of its current cell
    /// in `O(1)` time and enqueues the new singleton as the sole splitter.
    pub(crate) fn individualize(&mut self, v: usize) {
        let old_id = self.cell_id[v];
        let old_start = self.cell_start[old_id];
        let old_len = self.cell_len[old_id];
        let new_pos = old_start + old_len - 1;
        let v_pos = self.inv[v];
        self.swap_perm(v_pos, new_pos);

        self.cell_len[old_id] = old_len - 1;
        let new_id = self.cell_start.len();
        self.cell_start.push(new_pos);
        self.cell_len.push(1);
        self.in_worklist.push(true);
        self.cell_id[v] = new_id;
        self.num_cells += 1;

        self.worklist.clear();
        self.worklist.push_back(new_id);
        self.undo.push(SplitRecord {
            old_id,
            old_start,
            old_len,
            first_new_id: new_id,
            num_new: 1,
        });
    }

    /// Splits a proven exact twin cell `cid` directly into `cell_len[cid]`
    /// consecutive singletons in `O(|cid|)` time without needing refinement.
    pub(crate) fn split_cell_into_singletons(&mut self, cid: usize) {
        let old_start = self.cell_start[cid];
        let old_len = self.cell_len[cid];
        if old_len <= 1 {
            return;
        }
        self.cell_len[cid] = 1;
        let first_new_id = self.cell_start.len();
        for offset in 1..old_len {
            let pos = old_start + offset;
            let v = self.perm[pos];
            let nid = self.cell_start.len();
            self.cell_start.push(pos);
            self.cell_len.push(1);
            self.in_worklist.push(false);
            self.cell_id[v] = nid;
        }
        let num_new = old_len - 1;
        self.num_cells += num_new;
        self.undo.push(SplitRecord {
            old_id: cid,
            old_start,
            old_len,
            first_new_id,
            num_new,
        });
    }

    /// Restores the partition to `mark` in `O(smaller_subcells)` time.
    pub(crate) fn undo_to(&mut self, mark: usize) {
        self.worklist.clear();
        while self.undo.len() > mark {
            let Some(rec) = self.undo.pop() else {
                break;
            };
            for nid in rec.first_new_id..rec.first_new_id + rec.num_new {
                let s = self.cell_start[nid];
                let len = self.cell_len[nid];
                for pos in s..s + len {
                    let v = self.perm[pos];
                    self.cell_id[v] = rec.old_id;
                }
            }
            self.cell_start.truncate(rec.first_new_id);
            self.cell_len.truncate(rec.first_new_id);
            self.in_worklist.truncate(rec.first_new_id);
            self.cell_start[rec.old_id] = rec.old_start;
            self.cell_len[rec.old_id] = rec.old_len;
            self.in_worklist[rec.old_id] = false;
            self.num_cells -= rec.num_new;
        }
    }

    /// Refines `self` to the coarsest equitable partition compatible with all
    /// typed directed edges in `graph`, returning a strictly α-invariant
    /// refinement trace [`Digest`].
    pub(crate) fn equitable_refine(&mut self, graph: &PeerGraph) -> Digest {
        let mut trace = Hasher::new(Domain::Zir);
        trace.write_tag(TAG_REFINE_TRACE);
        let k = self.perm.len();

        while let Some(w_cid) = self.worklist.pop_front() {
            if w_cid >= self.in_worklist.len() {
                continue;
            }
            self.in_worklist[w_cid] = false;
            if self.num_cells == k {
                self.worklist.clear();
                break;
            }
            let w_start = self.cell_start[w_cid];
            let w_len = self.cell_len[w_cid];
            self.collect_touched_neighbors(graph, w_start, w_len);
            if self.touched_verts.is_empty() {
                continue;
            }
            self.sort_touched_by_cell_and_sig();
            self.apply_touched_splits(w_start, &mut trace);
            for &u in &self.touched_verts {
                self.vert_sigs[u].clear();
                self.is_touched[u] = false;
            }
            self.touched_verts.clear();
        }
        trace.write_u64(self.num_cells as u64);
        trace.finish()
    }

    fn collect_touched_neighbors(&mut self, graph: &PeerGraph, w_start: usize, w_len: usize) {
        for pos in w_start..w_start + w_len {
            let w = self.perm[pos];
            for &(u, lbl) in &graph.out_edges[w] {
                if self.cell_len[self.cell_id[u]] > 1 {
                    if !self.is_touched[u] {
                        self.is_touched[u] = true;
                        self.touched_verts.push(u);
                    }
                    self.vert_sigs[u].push((0, lbl));
                }
            }
            for &(u, lbl) in &graph.in_edges[w] {
                if self.cell_len[self.cell_id[u]] > 1 {
                    if !self.is_touched[u] {
                        self.is_touched[u] = true;
                        self.touched_verts.push(u);
                    }
                    self.vert_sigs[u].push((1, lbl));
                }
            }
        }
        for &u in &self.touched_verts {
            self.vert_sigs[u].sort_unstable();
        }
    }

    fn sort_touched_by_cell_and_sig(&mut self) {
        let cell_id = &self.cell_id;
        let cell_start = &self.cell_start;
        let vert_sigs = &self.vert_sigs;
        self.touched_verts.sort_unstable_by(|&a, &b| {
            cell_start[cell_id[a]]
                .cmp(&cell_start[cell_id[b]])
                .then_with(|| vert_sigs[a].cmp(&vert_sigs[b]))
        });
    }

    fn apply_touched_splits(&mut self, w_start: usize, trace: &mut Hasher) {
        let mut idx = 0usize;
        let total = self.touched_verts.len();
        while idx < total {
            let cid = self.cell_id[self.touched_verts[idx]];
            let start = self.cell_start[cid];
            let len = self.cell_len[cid];
            let mut end = idx + 1;
            while end < total && self.cell_id[self.touched_verts[end]] == cid {
                end += 1;
            }
            self.split_one_touched_cell(w_start, cid, start, len, idx, end, trace);
            idx = end;
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "cell split threads splitter origin, target cell metadata, touched range, and trace hasher"
    )]
    fn split_one_touched_cell(
        &mut self,
        w_start: usize,
        cid: usize,
        start: usize,
        len: usize,
        idx: usize,
        end: usize,
        trace: &mut Hasher,
    ) {
        let untouched = len - (end - idx);
        self.subcells.clear();
        if untouched > 0 {
            self.subcells.push((start, untouched));
        }
        let mut g_start = idx;
        let mut write_off = start + untouched;
        while g_start < end {
            let mut g_end = g_start + 1;
            let rep = self.touched_verts[g_start];
            while g_end < end && self.vert_sigs[self.touched_verts[g_end]] == self.vert_sigs[rep] {
                g_end += 1;
            }
            let glen = g_end - g_start;
            self.subcells.push((write_off, glen));
            write_off += glen;
            g_start = g_end;
        }
        if self.subcells.len() <= 1 {
            return;
        }
        self.write_split_trace(w_start, start, untouched, idx, end, trace);
        for rel in 0..(end - idx) {
            let v = self.touched_verts[idx + rel];
            let cur_pos = self.inv[v];
            self.swap_perm(cur_pos, start + untouched + rel);
        }
        self.commit_subcells(cid, start, len);
    }

    fn write_split_trace(
        &self,
        w_start: usize,
        start: usize,
        untouched: usize,
        idx: usize,
        end: usize,
        trace: &mut Hasher,
    ) {
        trace.write_u64(w_start as u64);
        trace.write_u64(start as u64);
        trace.write_u64(untouched as u64);
        let mut g_cur = idx;
        while g_cur < end {
            let rep = self.touched_verts[g_cur];
            let mut g_next = g_cur + 1;
            while g_next < end && self.vert_sigs[self.touched_verts[g_next]] == self.vert_sigs[rep]
            {
                g_next += 1;
            }
            trace.write_u64((g_next - g_cur) as u64);
            trace.write_u64(self.vert_sigs[rep].len() as u64);
            for &(dir, lbl) in &self.vert_sigs[rep] {
                trace.write_u8(dir);
                match lbl {
                    EdgeLabel::Live(slot) => {
                        trace.write_u8(0);
                        trace.write_u32(slot);
                    }
                    EdgeLabel::Dead(cnt, sig) => {
                        trace.write_u8(1);
                        trace.write_u32(cnt);
                        trace.write_u64(sig);
                    }
                }
            }
            g_cur = g_next;
        }
    }

    fn commit_subcells(&mut self, cid: usize, start: usize, len: usize) {
        let mut keep_idx = 0usize;
        for (i, &(_, slen)) in self.subcells.iter().enumerate() {
            if slen > self.subcells[keep_idx].1 {
                keep_idx = i;
            }
        }
        let (keep_start, keep_len) = self.subcells[keep_idx];
        self.cell_start[cid] = keep_start;
        self.cell_len[cid] = keep_len;

        let first_new_id = self.cell_start.len();
        let sub_count = self.subcells.len();
        for i in 0..sub_count {
            if i == keep_idx {
                continue;
            }
            let (s, slen) = self.subcells[i];
            let nid = self.cell_start.len();
            self.cell_start.push(s);
            self.cell_len.push(slen);
            self.in_worklist.push(true);
            for pos in s..s + slen {
                let v = self.perm[pos];
                self.cell_id[v] = nid;
            }
            self.worklist.push_back(nid);
        }
        let num_new = sub_count - 1;
        self.num_cells += num_new;
        self.undo.push(SplitRecord {
            old_id: cid,
            old_start: start,
            old_len: len,
            first_new_id,
            num_new,
        });
    }
}
