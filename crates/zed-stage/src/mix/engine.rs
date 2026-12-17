//! Strictly iterative `O(V + E)` worklist engine for direct memoized partial
//! evaluation (`mix`), exact `StageLimits(W, M)` metering, and Proof Erasure (`§3.7`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeId, ParBoolOp, RegionId, ValueId,
    ZirError, ZirModule,
};

use crate::bta::{BtaSeeds, BtaSummary};
use crate::memo::{MixL1Key, MixResidualCache};
use crate::mix::env::MixBudget;
use crate::mix::map_fold::StaticConstMap;
use crate::mix::prim_fold::CseOperand;
use crate::mix::spec_call::{ActiveSpecFrame, SpecFanoutGate, SpecFuncFinish};
use crate::mix::structured::StructuredFinish;
use crate::mix::trick_emit::TrickChainState;
use crate::mix::{MixConfig, MixError, MixStats};
use crate::residual::{StageSideTable, StageTag};
use crate::residual_topo::{ModuleTopoDeps, find_region_return_span};
use crate::spec::SpecArg;
use crate::spec_dedup::CanonicalSpecHash;

/// Estimated arena byte footprint charged per emitted ZIR node for `M` metering.
pub(crate) const NODE_ARENA_BYTES: usize = 64;

pub(crate) struct GammaFinish {
    pub(crate) dst_region: RegionId,
    pub(crate) new_pred: ValueId,
    pub(crate) new_fwd: Vec<ValueId>,
    pub(crate) new_branches: Vec<RegionId>,
    pub(crate) old_outs: Vec<ValueId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
}

pub(crate) struct LambdaFinish {
    pub(crate) dst_region: RegionId,
    pub(crate) new_body: RegionId,
    pub(crate) param_count: u32,
    pub(crate) result_count: u32,
    pub(crate) new_caps: Vec<ValueId>,
    pub(crate) old_out: ValueId,
    pub(crate) out_fact: EdgeFact,
    pub(crate) span: Span,
}

pub(crate) struct ThetaFinish {
    pub(crate) dst_region: RegionId,
    pub(crate) new_body: RegionId,
    pub(crate) new_carried: Vec<ValueId>,
    pub(crate) old_outs: Vec<ValueId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
}

pub(crate) struct ElseFinish {
    pub(crate) dst_region: RegionId,
    pub(crate) new_body: RegionId,
    pub(crate) new_arms: Vec<ElseArm>,
    pub(crate) new_default: Option<RegionId>,
    pub(crate) new_fwd: Vec<ValueId>,
    pub(crate) old_outs: Vec<ValueId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
}

pub(crate) struct ParBoolFinish {
    pub(crate) dst_region: RegionId,
    pub(crate) op: ParBoolOp,
    pub(crate) full_scan: bool,
    pub(crate) new_fwd: Vec<ValueId>,
    pub(crate) new_branches: Vec<RegionId>,
    pub(crate) old_out: ValueId,
    pub(crate) out_fact: EdgeFact,
    pub(crate) span: Span,
}

/// Raw unfinalized result produced by [`run_mix_pass`].
pub(crate) struct MixRunRaw {
    pub(crate) module: ZirModule,
    pub(crate) side_table: StageSideTable,
    pub(crate) stats: MixStats,
}

/// Undo-log entry enabling `O(1)` scoped value binding and `O(|touched|)` rewind.
pub(crate) struct UndoEntry {
    pub(crate) vid: ValueId,
    pub(crate) prev_val: Option<ValueId>,
    pub(crate) prev_const: Option<ConstVal>,
}

/// Active work-stack region cursor.
pub(crate) struct MixRegionWork {
    pub(crate) src_region: RegionId,
    pub(crate) dst_region: RegionId,
    pub(crate) func_id: FuncId,
    pub(crate) nodes: Vec<NodeId>,
    pub(crate) cursor: usize,
    pub(crate) spliced: bool,
    pub(crate) spliced_params: Vec<Option<ValueId>>,
    pub(crate) splice_outputs: Option<Vec<ValueId>>,
    pub(crate) is_fn_root: bool,
    pub(crate) param_remap: Option<Vec<Option<u32>>>,
    pub(crate) return_span: Option<Span>,
    pub(crate) pure_cse: FastHashMap<(zed_zir::PrimOp, Vec<CseOperand>), ValueId>,
}

impl MixRegionWork {
    pub(crate) fn normal(
        src_region: RegionId,
        dst_region: RegionId,
        func_id: FuncId,
        nodes: Vec<NodeId>,
    ) -> Self {
        Self {
            src_region,
            dst_region,
            func_id,
            nodes,
            cursor: 0,
            spliced: false,
            spliced_params: Vec::new(),
            splice_outputs: None,
            is_fn_root: false,
            param_remap: None,
            return_span: None,
            pure_cse: FastHashMap::default(),
        }
    }

    pub(crate) fn empty() -> Self {
        Self::normal(RegionId(0), RegionId(0), FuncId(0), Vec::new())
    }
}

/// Iterative work-stack item for [`MixEngine`].
pub(crate) enum MixWorkItem {
    Region(MixRegionWork),
    Finish(StructuredFinish),
    Trick(TrickChainState),
    FinishSpecFunc(SpecFuncFinish),
    RewindScope(usize),
}

/// Direct memoized partial evaluation engine over a single `PreSpecZir` module.
pub(crate) struct MixEngine<'a> {
    pub(crate) src: &'a ZirModule,
    pub(crate) bta: &'a BtaSummary,
    pub(crate) seeds: &'a BtaSeeds,
    pub(crate) l1_context_digest: Digest,
    pub(crate) interner: &'a mut Interner,
    pub(crate) config: MixConfig,
    pub(crate) cache: &'a mut MixResidualCache,
    pub(crate) builder: ModuleBuilder,
    pub(crate) topo_deps: ModuleTopoDeps,
    pub(crate) side_table: StageSideTable,
    pub(crate) stats: MixStats,
    pub(crate) budget: MixBudget,
    pub(crate) base_fids: Vec<FuncId>,
    pub(crate) hint_guard_set: FastHashSet<NodeId>,
    pub(crate) remaps_by_node: FastHashMap<NodeId, usize>,
    pub(crate) val_map: Vec<Option<ValueId>>,
    pub(crate) val_consts: Vec<Option<ConstVal>>,
    pub(crate) const_map_pool: Vec<StaticConstMap>,
    pub(crate) val_const_maps: FastHashMap<ValueId, u32>,
    pub(crate) const_map_undo: Vec<(usize, ValueId, Option<u32>)>,
    pub(crate) undo_log: Vec<UndoEntry>,
    pub(crate) stack: Vec<MixWorkItem>,
    pub(crate) active_specs: Vec<ActiveSpecFrame>,
    pub(crate) local_specs: FastHashMap<MixL1Key, (FuncId, Vec<usize>, Option<ConstVal>)>,
    pub(crate) local_l2: FastHashMap<CanonicalSpecHash, (FuncId, Vec<usize>)>,
    pub(crate) clone_counts: Vec<usize>,
    pub(crate) fanout_gate: SpecFanoutGate,
    pub(crate) first_err: Option<MixError>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "top-level mix pass wires module, BTA, seeds, L1 digest, target, interner, config, cache"
)]
pub(crate) fn run_mix_pass(
    src: &ZirModule,
    bta: &BtaSummary,
    seeds: &BtaSeeds,
    l1_context_digest: Digest,
    target_func: Option<FuncId>,
    target_args: &[SpecArg],
    interner: &mut Interner,
    config: MixConfig,
    cache: &mut MixResidualCache,
) -> Result<MixRunRaw, MixError> {
    let mut engine = MixEngine::new(src, bta, seeds, l1_context_digest, interner, config, cache);
    engine.run(target_func, target_args)?;
    let mut stats = engine.stats;
    stats.work_used = engine.budget.work_used;
    stats.mem_used = engine.budget.mem_used;
    stats.residualized_on_limit = engine.budget.limit_hit;
    let n_src = src.funcs.len();
    let root_fids: Vec<FuncId> = (0..n_src).map(|i| FuncId(i as u32)).collect();
    for tag in &src.intrinsics {
        if (tag.func.0 as usize) < n_src {
            engine.builder.record_intrinsic(tag.func, tag.id);
        }
    }
    for &fid in &src.cryptosafe_funcs {
        if (fid.0 as usize) < n_src {
            engine.builder.record_cryptosafe(fid);
            if let Some(&fb) = engine.base_fids.get(fid.0 as usize)
                && fb != fid
            {
                engine.builder.record_cryptosafe(fb);
            }
        }
    }
    for &fid in &src.memoized_funcs {
        if (fid.0 as usize) < n_src {
            engine.builder.record_memoized(fid);
            if let Some(&fb) = engine.base_fids.get(fid.0 as usize)
                && fb != fid
            {
                engine.builder.record_memoized(fb);
            }
        }
    }
    engine
        .builder
        .copy_ffi_metadata_from(src, |fid| ((fid.0 as usize) < n_src).then_some(fid));
    engine.builder.copy_linalg_ad_metadata(src, &root_fids);
    let mut module = engine.builder.finish();
    module.cpu_tiers = src.cpu_tiers.clone();
    module.tier_variants = src.tier_variants.clone();
    Ok(MixRunRaw {
        module,
        side_table: engine.side_table,
        stats,
    })
}

impl<'a> MixEngine<'a> {
    pub(crate) fn new(
        src: &'a ZirModule,
        bta: &'a BtaSummary,
        seeds: &'a BtaSeeds,
        l1_context_digest: Digest,
        interner: &'a mut Interner,
        config: MixConfig,
        cache: &'a mut MixResidualCache,
    ) -> Self {
        let f_count = src.funcs.len();
        let v_count = src.values.len();
        let mut side_table = DenseMap::with_capacity(v_count);
        for (vid, _) in src.values.iter_enumerated() {
            side_table.insert(vid, StageTag::Dynamic);
        }
        let hint_guard_set: FastHashSet<NodeId> = bta.static_hint_guards.iter().copied().collect();
        let remaps_by_node: FastHashMap<NodeId, usize> = src
            .remaps
            .iter()
            .enumerate()
            .rev()
            .map(|(i, r)| (r.node, i))
            .collect();
        Self {
            src,
            bta,
            seeds,
            l1_context_digest,
            interner,
            config,
            cache,
            builder: ModuleBuilder::new(),
            topo_deps: ModuleTopoDeps::build(src),
            side_table,
            stats: MixStats::default(),
            budget: MixBudget::new(config.limits, config.budget_policy),
            base_fids: Vec::with_capacity(f_count),
            hint_guard_set,
            remaps_by_node,
            val_map: vec![None; v_count],
            val_consts: vec![None; v_count],
            const_map_pool: Vec::new(),
            val_const_maps: FastHashMap::default(),
            const_map_undo: Vec::new(),
            undo_log: Vec::new(),
            stack: Vec::new(),
            active_specs: Vec::new(),
            local_specs: FastHashMap::default(),
            local_l2: FastHashMap::default(),
            clone_counts: vec![0; f_count],
            fanout_gate: SpecFanoutGate::new(f_count),
            first_err: None,
        }
    }

    fn run(
        &mut self,
        target_func: Option<FuncId>,
        target_args: &[SpecArg],
    ) -> Result<(), MixError> {
        let root_tasks = self.prepare_root_tasks(target_func, target_args)?;
        for task in root_tasks {
            let mark = self.undo_mark();
            self.bind_root_params(
                task.old_body,
                &task.new_params,
                task.param_remap.as_deref(),
                &task.static_binds,
            );
            let seeded = task.seeded_frame.clone();
            if let Some(frame) = task.seeded_frame {
                self.active_specs.push(frame);
            }
            let nodes = self.topo_nodes(task.old_body);
            let mut work = MixRegionWork::normal(task.old_body, task.new_body, task.fid, nodes);
            work.is_fn_root = true;
            work.param_remap = task.param_remap;
            if let Some(reg) = self.src.regions.get(task.old_body) {
                work.return_span = find_region_return_span(self.src, reg);
            }
            self.stack.push(MixWorkItem::Region(work));
            self.drain_work_stack();
            if let Some(frame) = seeded {
                let _ = self.active_specs.pop();
                self.local_specs.insert(
                    frame.l1_key,
                    (frame.emitted_fid, frame.surviving_params, None),
                );
            }
            self.rewind_to(mark);
            if let Some(err) = self.take_error() {
                return Err(err);
            }
        }
        Ok(())
    }

    pub(crate) fn drain_work_stack(&mut self) {
        while let Some(item) = self.stack.pop() {
            if self.first_err.is_some() || self.budget.abort_err.is_some() {
                self.stack.clear();
                break;
            }
            match item {
                MixWorkItem::Region(mut rw) => {
                    if rw.cursor < rw.nodes.len() {
                        let nid = rw.nodes[rw.cursor];
                        rw.cursor += 1;
                        self.step_node(&mut rw, nid);
                    } else {
                        self.finish_region(rw);
                    }
                }
                MixWorkItem::Finish(fin) => self.finish_structured_item(fin),
                MixWorkItem::Trick(st) => self.step_trick_chain(st),
                MixWorkItem::FinishSpecFunc(fin) => self.finish_spec_func(fin),
                MixWorkItem::RewindScope(mark) => self.rewind_to(mark),
            }
        }
    }

    fn finish_region(&mut self, rw: MixRegionWork) {
        let Some(old_reg) = self.src.regions.get(rw.src_region) else {
            return;
        };
        let old_results = old_reg.results.clone();
        if rw.spliced {
            if let Some(outs) = rw.splice_outputs {
                for (&old_out, &taken_res) in outs.iter().zip(old_results.iter()) {
                    if let Some(cm) = self.get_const_map(taken_res).cloned() {
                        self.record_const_map(old_out, cm);
                    } else {
                        let v = self.get_val(taken_res);
                        let c = self.get_const(taken_res).cloned();
                        self.bind_entry(old_out, v, c.clone());
                        if let Some(cv) = c {
                            let _ = self.side_table.insert(old_out, StageTag::StaticConst(cv));
                        }
                    }
                }
            }
            return;
        }
        let span = rw.return_span.unwrap_or_else(Span::synthetic);
        let mapped = self.materialize_vals(&old_results, rw.dst_region, span);
        let res = self.builder.set_region_results(rw.dst_region, &mapped);
        self.latch_zir(res, ());
        if let Some(ret_span) = rw.return_span {
            let r = self.builder.emit_return(rw.dst_region, &mapped, ret_span);
            let _ = self.latch_zir(r, NodeId(0));
        }
    }

    fn step_node(&mut self, rw: &mut MixRegionWork, nid: NodeId) {
        let _ = self.budget.charge_work(1);
        if self.budget.abort_err.is_some() {
            return;
        }
        let Some(node) = self.src.nodes.get(nid) else {
            self.latch_zir(
                Err::<(), _>(ZirError::NodeOutOfBounds {
                    node: nid,
                    count: self.src.nodes.len(),
                }),
                (),
            );
            return;
        };
        let kind = node.kind;
        let span = self.src.node_span(nid).unwrap_or_else(Span::synthetic);
        let old_ins = self.src.node_inputs(nid).unwrap_or(&[]).to_vec();
        let old_outs = self.src.node_outputs(nid).unwrap_or(&[]).to_vec();
        let out_facts: Vec<EdgeFact> = old_outs
            .iter()
            .map(|&v| self.src.edge_fact(v).cloned().unwrap_or_default())
            .collect();

        if self.try_erase_proof_node(nid, &old_outs) {
            self.stack.push(MixWorkItem::Region(std::mem::replace(
                rw,
                MixRegionWork::empty(),
            )));
            return;
        }
        if self.step_structured_node(rw, nid, kind, &old_ins, &old_outs, &out_facts, span) {
            return;
        }
        if self.step_leaf_node(rw, nid, kind, &old_ins, &old_outs, &out_facts, span) {
            return;
        }
        self.stack.push(MixWorkItem::Region(std::mem::replace(
            rw,
            MixRegionWork::empty(),
        )));
    }

    fn try_erase_proof_node(&mut self, nid: NodeId, old_outs: &[ValueId]) -> bool {
        if !self.config.erase_proofs {
            return false;
        }
        if !self.bta.node_bta(nid).is_some_and(|nb| nb.is_proof) {
            return false;
        }
        self.stats.erased_proof_nodes += 1;
        for &ov in old_outs {
            self.bind_entry(ov, None, Some(ConstVal::Unit));
            let _ = self.side_table.insert(ov, StageTag::Pruned);
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bta::{BtaConfig, analyze_bta};
    use zed_span::Span;
    use zed_zir::{ParamSpec, ZirType};

    #[test]
    fn step_node_oob_latches_node_out_of_bounds_error() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let mut mb = ModuleBuilder::new();
        let (f0, r0, p0) = mb
            .begin_function(
                interner.intern("oob_fn"),
                &[ParamSpec::new(int_f)],
                true,
                sp,
            )
            .expect("fn");
        mb.set_entry(f0);
        mb.set_region_results(r0, &[p0[0]]).expect("res");
        let mut m = mb.finish();
        let bta =
            analyze_bta(&m, &BtaSeeds::default(), &interner, BtaConfig::default()).expect("bta");
        m.regions.get_mut(r0).expect("r0").nodes.push(NodeId(999));
        let mut cache = MixResidualCache::default();
        let err = run_mix_pass(
            &m,
            &bta,
            &BtaSeeds::default(),
            Digest::from_bytes([0u8; 32]),
            None,
            &[],
            &mut interner,
            MixConfig::default(),
            &mut cache,
        );
        assert!(err.is_err());
    }
}
