//! Selective per-symbol successor propagation for [`DirtyConeEngine`], enabling
//! `O(|changed_exports| + |affected_subscribers|)` incremental early cutoff on
//! `1x -> 8x` workspaces (`R9-02c/scope-graph-resolver`).

#![forbid(unsafe_code)]

use std::cmp::Reverse;

use zed_rt::{FactAddr, OwnedWord, RtHeap};

use crate::dirty_cone::engine::DirtyConeEngine;
use crate::dirty_cone::stage::{WaveCtx, release_delta_pairs, release_staged_entries};
use crate::dirty_cone::{ConeNodeId, DirtyConeError, NodeMode, WaveReport};

/// Result produced by a selective evaluator: new node value plus whether empty
/// selected successors indicate an active downstream early cutoff.
pub type SelectiveEvalOutput = (OwnedWord, bool);

type DynSelectiveEval<'a> = &'a mut dyn FnMut(
    ConeNodeId,
    &[OwnedWord],
    &mut RtHeap,
    &mut Vec<ConeNodeId>,
) -> Result<SelectiveEvalOutput, DirtyConeError>;

impl DirtyConeEngine {
    /// Commits a wave with selective per-node successor filtering while preserving
    /// strict `(VersionRank, ConeNodeId)` ordering, atomic two-phase rollback,
    /// CALM barrier accounting, and exact `MemoArena` RC ownership.
    pub fn commit_wave_selective<F>(
        &mut self,
        heap: &mut RtHeap,
        epoch: u64,
        deltas: Vec<(ConeNodeId, OwnedWord)>,
        mut eval: F,
    ) -> Result<WaveReport, DirtyConeError>
    where
        F: FnMut(
            ConeNodeId,
            &[OwnedWord],
            &mut RtHeap,
            &mut Vec<ConeNodeId>,
        ) -> Result<SelectiveEvalOutput, DirtyConeError>,
    {
        self.commit_wave_selective_dyn(heap, epoch, deltas, &mut eval)
    }

    fn commit_wave_selective_dyn(
        &mut self,
        heap: &mut RtHeap,
        epoch: u64,
        mut deltas: Vec<(ConeNodeId, OwnedWord)>,
        eval: DynSelectiveEval<'_>,
    ) -> Result<WaveReport, DirtyConeError> {
        self.wave_stamp += 1;
        let stamp = self.wave_stamp;
        if let Err(err) = self.validate_wave_deltas(epoch, stamp, &deltas) {
            release_delta_pairs(heap, deltas);
            return Err(err);
        }
        if let Err(err) = self.arena.get_ref(heap, FactAddr::ZERO) {
            release_delta_pairs(heap, deltas);
            return Err(DirtyConeError::Memo(err));
        }

        deltas.sort_unstable_by_key(|(id, _)| id.0);
        let mut ctx = WaveCtx::new(stamp, deltas.len());
        if let Err(err) = self.stage_wave_deltas(heap, deltas, &mut ctx) {
            release_staged_entries(heap, ctx.entries);
            return Err(err);
        }
        self.prequeue_evicted_cones(heap, &mut ctx);
        if let Err(err) = self.propagate_selective(heap, &mut ctx, eval) {
            release_staged_entries(heap, ctx.entries);
            return Err(err);
        }

        self.commit_staged(heap, epoch, ctx.touched_keys, ctx.entries)?;
        ctx.output_digests.sort_unstable_by_key(|(id, _)| id.0);
        self.stats.last_epoch = Some(epoch);
        self.stats.wave_count += 1;
        self.stats.total_evaluated += ctx.evaluated_nodes.len() as u64;
        self.stats.total_cutoffs += ctx.cutoff_nodes.len() as u64;
        self.stats.total_calm_barriers += ctx.calm_barriers_fired.len() as u64;
        Ok(WaveReport {
            epoch,
            dirty_cone_size: ctx.dirty_cone_size,
            evaluated_nodes: ctx.evaluated_nodes,
            cutoff_nodes: ctx.cutoff_nodes,
            calm_barriers_fired: ctx.calm_barriers_fired,
            input_digests: ctx.input_digests,
            output_digests: ctx.output_digests,
        })
    }

    fn propagate_selective(
        &mut self,
        heap: &mut RtHeap,
        ctx: &mut WaveCtx,
        eval: DynSelectiveEval<'_>,
    ) -> Result<(), DirtyConeError> {
        let mut pred_buf = Vec::new();
        let mut succ_buf = Vec::new();
        while let Some(Reverse((_, u))) = ctx.heap_q.pop() {
            ctx.dirty_cone_size += 1;
            let node = self.graph.nodes()[u.index()];
            succ_buf.clear();
            let mut all_cut_off = false;
            let new_val = self.eval_node(heap, u, ctx, &mut pred_buf, &mut |id, preds, h| {
                let (word, cut) = eval(id, preds, h, &mut succ_buf)?;
                all_cut_off = cut;
                Ok(word)
            })?;
            ctx.evaluated_nodes.push(u);
            if node.mode == NodeMode::CalmBarrier {
                ctx.calm_barriers_fired.push(u);
            }
            let (digest, updated) = self.stage_node_value(heap, u, new_val, ctx)?;
            if self.propagate_stamp[u.index()] != ctx.stamp {
                continue;
            }
            if updated {
                if self.graph.is_sink(u) {
                    ctx.output_digests.push((u, digest));
                }
                if succ_buf.is_empty() && all_cut_off {
                    ctx.cutoff_nodes.push(u);
                } else {
                    self.enqueue_explicit_succs(&succ_buf, ctx);
                }
            } else {
                ctx.cutoff_nodes.push(u);
            }
        }
        Ok(())
    }

    fn enqueue_explicit_succs(&mut self, succs: &[ConeNodeId], ctx: &mut WaveCtx) {
        let node_count = self.graph.node_count();
        for &dst in succs {
            let idx = dst.index();
            if idx >= node_count {
                continue;
            }
            self.propagate_stamp[idx] = ctx.stamp;
            if self.queued_stamp[idx] != ctx.stamp {
                self.queued_stamp[idx] = ctx.stamp;
                let rank = self.graph.nodes()[idx].rank;
                ctx.heap_q.push(Reverse((rank, dst)));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_rt::{ArenaPolicy, FactAddr, FactDomain, FactHasher, MemoLimits, OwnedWord, RtHeap};
    use zed_zir::VersionRank;

    use crate::dirty_cone::{
        ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError, DirtyConeGraph,
        NodeMode,
    };

    fn fa(tag: u8) -> FactAddr {
        let mut h = FactHasher::new(FactDomain::FactAddr);
        h.write_u8(tag);
        h.finish()
    }

    fn simple_graph() -> DirtyConeGraph {
        let nodes = vec![
            ConeNodeSpec {
                id: ConeNodeId(0),
                fact_addr: fa(0),
                rank: VersionRank::new(0, 0),
                mode: NodeMode::Monotone,
                zir_value: None,
            },
            ConeNodeSpec {
                id: ConeNodeId(1),
                fact_addr: fa(1),
                rank: VersionRank::new(1, 0),
                mode: NodeMode::Monotone,
                zir_value: None,
            },
            ConeNodeSpec {
                id: ConeNodeId(2),
                fact_addr: fa(2),
                rank: VersionRank::new(2, 0),
                mode: NodeMode::CalmBarrier,
                zir_value: None,
            },
            ConeNodeSpec {
                id: ConeNodeId(3),
                fact_addr: fa(3),
                rank: VersionRank::new(2, 1),
                mode: NodeMode::CalmBarrier,
                zir_value: None,
            },
        ];
        let edges = vec![
            ConeEdgeSpec {
                src: ConeNodeId(0),
                dst: ConeNodeId(1),
            },
            ConeEdgeSpec {
                src: ConeNodeId(1),
                dst: ConeNodeId(2),
            },
            ConeEdgeSpec {
                src: ConeNodeId(1),
                dst: ConeNodeId(3),
            },
        ];
        DirtyConeGraph::new(nodes, edges).expect("valid graph")
    }

    fn noop_eval(
        _: ConeNodeId,
        _: &[OwnedWord],
        _: &mut RtHeap,
        _: &mut Vec<ConeNodeId>,
    ) -> Result<(OwnedWord, bool), DirtyConeError> {
        Ok((OwnedWord::int(0), false))
    }

    #[test]
    fn selective_wave_covers_unchanged_cutoff_oob_succ_and_all_rollback_paths() {
        let mut engine = DirtyConeEngine::new(simple_graph());
        let mut heap = RtHeap::new();
        assert!(noop_eval(ConeNodeId(0), &[], &mut heap, &mut Vec::new()).is_ok());
        let w1 = heap.alloc_bytes_owned(b"v1").expect("alloc");
        let rep1 = engine
            .commit_wave_selective(&mut heap, 1, vec![(ConeNodeId(0), w1)], |id, _, h, out| {
                if id == ConeNodeId(1) {
                    out.push(ConeNodeId(3));
                    out.push(ConeNodeId(2));
                    out.push(ConeNodeId(99)); // out-of-bounds ignored safely
                }
                let word = h
                    .alloc_bytes_owned(b"same")
                    .map_err(zed_rt::MemoError::Heap)?;
                Ok((word, false))
            })
            .expect("wave 1");
        assert_eq!(
            rep1.evaluated_nodes,
            vec![ConeNodeId(1), ConeNodeId(2), ConeNodeId(3)]
        );

        // Wave 2: input changes, node 1 returns identical bytes -> `updated == false` cutoff!
        let w2 = heap
            .alloc_bytes_owned(b"wave2-heap-bytes-payload")
            .expect("alloc");
        let rep2 = engine
            .commit_wave_selective(&mut heap, 2, vec![(ConeNodeId(0), w2)], |_, _, h, _| {
                let word = h
                    .alloc_bytes_owned(b"same")
                    .map_err(zed_rt::MemoError::Heap)?;
                Ok((word, false))
            })
            .expect("wave 2");
        assert_eq!(rep2.evaluated_nodes, vec![ConeNodeId(1)]);
        assert_eq!(rep2.cutoff_nodes, vec![ConeNodeId(1)]);

        // Non-monotonic epoch fails closed and releases delta.
        let w_bad = heap.alloc_bytes_owned(b"v3").expect("alloc");
        assert!(matches!(
            engine.commit_wave_selective(&mut heap, 2, vec![(ConeNodeId(0), w_bad)], noop_eval),
            Err(DirtyConeError::NonMonotonicEpoch { .. })
        ));

        // Cross-heap mismatch fails closed cleanly.
        let mut other_heap = RtHeap::new();
        let w_other = other_heap
            .alloc_bytes_owned(b"cross-heap-bytes-payload")
            .expect("alloc");
        assert!(
            engine
                .commit_wave_selective(
                    &mut other_heap,
                    3,
                    vec![(ConeNodeId(0), w_other)],
                    noop_eval
                )
                .is_err()
        );
        assert_eq!(other_heap.live_objects(), 0);

        // Eval failure rolls back staged entries with zero heap leaks.
        let w3 = heap.alloc_bytes_owned(b"v3").expect("alloc");
        assert!(matches!(
            engine.commit_wave_selective(&mut heap, 3, vec![(ConeNodeId(0), w3)], |id, _, _, _| {
                Err(DirtyConeError::EvalFailed {
                    id,
                    detail: "boom".to_owned(),
                })
            }),
            Err(DirtyConeError::EvalFailed { .. })
        ));
        let _ = engine.release_all(&mut heap).expect("release");
        assert_eq!(heap.live_objects(), 0);

        // Budget-limited stage failure on input delta rolls back cleanly.
        let mut tight = DirtyConeEngine::with_config(
            simple_graph(),
            MemoLimits {
                max_entries: Some(0),
                max_bytes: None,
            },
            ArenaPolicy::Standard,
        );
        let w4 = heap.alloc_bytes_owned(b"v4").expect("alloc");
        assert!(
            tight
                .commit_wave_selective(&mut heap, 1, vec![(ConeNodeId(0), w4)], noop_eval)
                .is_err()
        );
        assert_eq!(heap.live_objects(), 0);
    }
}
