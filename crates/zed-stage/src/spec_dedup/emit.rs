//! Strictly iterative `O(V + E)` emission of the compact deduplicated
//! [`ResidualZir`] module and [`DeduplicatedSpecUnit`] from a settled
//! [`DedupPlan`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, EdgeFact, FuncId, ModuleBuilder, NodeId, NodeKind, RegionId, ValueId,
    ZirError, ZirModule, validate_module,
};

use crate::StageError;
use crate::residual::{ResidualZir, plan_and_verify_rc};
use crate::residual_topo::{ModuleTopoDeps, param_specs_for, topo_order_region_nodes_with_deps};
use crate::spec::SpecId;
use crate::spec_dedup::emit_copy::{CopyItem, CopyRegion, empty_copy_region};
use crate::spec_dedup::fold::CandidateOutput;
use crate::spec_dedup::hash::DedupPlan;
use crate::spec_dedup::meta::remap_and_attach_keypath;
use crate::spec_dedup::{CanonicalSpecId, DeduplicatedSpecUnit, SpecDedupInput, SpecDedupTable};
use crate::tree_shake::identity_tree_shake_stats;

pub(crate) struct CompactEmitter<'a> {
    pub(crate) src: &'a ZirModule,
    pub(crate) cand_to_final_fid: &'a [FuncId],
    pub(crate) topo_deps: ModuleTopoDeps,
    pub(crate) builder: ModuleBuilder,
    pub(crate) val_map: Vec<Option<ValueId>>,
    pub(crate) node_map: Vec<Option<NodeId>>,
    pub(crate) stack: Vec<CopyItem>,
    pub(crate) first_err: Option<ZirError>,
}

pub(crate) fn emit_deduplicated_residual(
    input: &SpecDedupInput<'_>,
    cand: &CandidateOutput,
    plan: DedupPlan,
    interner: &mut Interner,
) -> Result<(ResidualZir, DeduplicatedSpecUnit), StageError> {
    if plan.shared_reps.is_empty() {
        let mut dedup = finalize_dedup_unit(input, plan);
        crate::tree_shake::remap_dedup_unit_funcs(
            &mut dedup,
            &input.base_residual.tree_shake_stats,
        );
        return Ok((input.base_residual.clone(), dedup));
    }
    let mut emitter = CompactEmitter {
        src: &cand.module,
        cand_to_final_fid: &plan.cand_to_final_fid,
        topo_deps: ModuleTopoDeps::build(&cand.module),
        builder: ModuleBuilder::new(),
        val_map: vec![None; cand.module.values.len()],
        node_map: vec![None; cand.module.nodes.len()],
        stack: Vec::new(),
        first_err: None,
    };

    let kept = emitter.preregister_kept_funcs(cand, &plan, interner)?;
    for (src_fid, new_body) in kept {
        emitter.copy_func_body(src_fid, new_body);
    }
    emitter.copy_metadata();
    if let Some(err) = emitter.first_err {
        return Err(StageError::InvalidZir(err));
    }

    let mut final_mod = emitter.builder.finish();
    final_mod.stream_plans = cand.module.stream_plans.clone();
    validate_module(&final_mod)?;
    let rc_plan = plan_and_verify_rc(&mut final_mod)?;
    for vid in zed_verify::find_multi_use_unique_values(&final_mod) {
        if let Some(fact) = final_mod.edge_facts.get_mut(vid.index()) {
            fact.alias = AliasClass::Shared;
        }
    }

    let tree_shake_stats = identity_tree_shake_stats(&final_mod);
    let residual = ResidualZir {
        pre_spec_hash: input.base_residual.pre_spec_hash,
        residual_module: final_mod,
        residual_rc_plan: rc_plan,
        side_table: input.base_residual.side_table.clone(),
        folded_values: input.base_residual.folded_values,
        pruned_branches: input.base_residual.pruned_branches,
        tree_shake_stats,
    };

    Ok((residual, finalize_dedup_unit(input, plan)))
}

fn finalize_dedup_unit(input: &SpecDedupInput<'_>, plan: DedupPlan) -> DeduplicatedSpecUnit {
    let canonical_to_func: FastHashMap<CanonicalSpecId, FuncId> = plan
        .table
        .base_entries
        .values()
        .chain(plan.table.shared_entries.iter())
        .filter_map(|e| e.zir_func.map(|fid| (e.id, fid)))
        .collect();

    let mut callsite_targets = FastHashMap::default();
    for (&(caller, call_expr), &target) in &input.spec.callsite_targets {
        let mapped_caller = caller.map(|c| resolve_spec_id(&plan.table, c));
        let mapped_target = resolve_spec_id(&plan.table, target);
        callsite_targets.insert((mapped_caller, call_expr), mapped_target);
    }

    let clones_before = input.spec.specs.len();
    let shared_after = plan.table.shared_entries.len();
    DeduplicatedSpecUnit {
        table: plan.table,
        callsite_targets,
        canonical_to_func,
        clones_before,
        shared_after,
        duplicates_eliminated: clones_before.saturating_sub(shared_after),
        dead_params_eliminated: plan.dead_params_eliminated,
    }
}

fn resolve_spec_id(table: &SpecDedupTable, id: SpecId) -> CanonicalSpecId {
    table.lookup_spec(id).unwrap_or(match id {
        SpecId::Base(d) => CanonicalSpecId::Base(d),
        SpecId::Clone(i) => CanonicalSpecId::Shared(i),
    })
}

fn intern_unique_spec_name(
    interner: &mut Interner,
    base_sym: SymId,
    shared_idx: usize,
    used: &mut FastHashSet<SymId>,
) -> SymId {
    let base_name = interner.resolve(base_sym).unwrap_or("fn").to_owned();
    let mut attempt = shared_idx;
    loop {
        let candidate = interner.intern(&format!("{base_name}__spec_{attempt}"));
        if used.insert(candidate) {
            return candidate;
        }
        attempt = attempt.saturating_add(1);
    }
}

impl CompactEmitter<'_> {
    pub(crate) fn latch<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.first_err.is_none() {
                    self.first_err = Some(e);
                }
                fallback
            }
        }
    }

    fn preregister_kept_funcs(
        &mut self,
        cand: &CandidateOutput,
        plan: &DedupPlan,
        interner: &mut Interner,
    ) -> Result<Vec<(FuncId, RegionId)>, StageError> {
        let mut kept = Vec::with_capacity(cand.base_count + plan.shared_reps.len());
        let mut used_names: FastHashSet<SymId> = FastHashSet::default();

        for i in 0..cand.base_count {
            let src_fid = FuncId(u32::try_from(i).unwrap_or(u32::MAX));
            let func = self
                .src
                .funcs
                .get(src_fid)
                .ok_or(ZirError::FuncOutOfBounds {
                    func: src_fid,
                    count: self.src.funcs.len(),
                })?;
            used_names.insert(func.name);
            let new_body =
                self.register_one_func(func.name, func.exported, func.span, func.body)?;
            kept.push((src_fid, new_body));
        }

        if let Some(entry) = self.src.entry {
            self.builder
                .set_entry(self.cand_to_final_fid[entry.index()]);
        }

        for (s_idx, &rep_fid) in plan.shared_reps.iter().enumerate() {
            let func = self
                .src
                .funcs
                .get(rep_fid)
                .ok_or(ZirError::FuncOutOfBounds {
                    func: rep_fid,
                    count: self.src.funcs.len(),
                })?;
            let uniq_name = intern_unique_spec_name(interner, func.name, s_idx, &mut used_names);
            let new_body = self.register_one_func(uniq_name, false, func.span, func.body)?;
            kept.push((rep_fid, new_body));
        }
        Ok(kept)
    }

    fn register_one_func(
        &mut self,
        name: SymId,
        exported: bool,
        span: Span,
        src_body: RegionId,
    ) -> Result<RegionId, ZirError> {
        let reg = self
            .src
            .regions
            .get(src_body)
            .ok_or(ZirError::RegionOutOfBounds {
                region: src_body,
                count: self.src.regions.len(),
            })?;
        let specs = param_specs_for(self.src, &reg.params);
        let (_, new_body, new_params) =
            self.builder.begin_function(name, &specs, exported, span)?;
        for (&op, &np) in reg.params.iter().zip(new_params.iter()) {
            self.val_map[op.index()] = Some(np);
        }
        Ok(new_body)
    }

    fn copy_func_body(&mut self, src_fid: FuncId, new_body: RegionId) {
        if let Some(func) = self.src.funcs.get(src_fid) {
            let nodes = topo_order_region_nodes_with_deps(self.src, func.body, &self.topo_deps);
            self.stack.push(CopyItem::Region(CopyRegion {
                src_rid: func.body,
                dst_rid: new_body,
                nodes,
                cursor: 0,
                return_span: None,
            }));
            self.drain_stack();
        }
    }

    fn drain_stack(&mut self) {
        while let Some(item) = self.stack.pop() {
            match item {
                CopyItem::Region(mut cr) => {
                    if cr.cursor < cr.nodes.len() {
                        let nid = cr.nodes[cr.cursor];
                        cr.cursor += 1;
                        self.step_copy_node(&mut cr, nid);
                    } else {
                        self.finish_copy_region(cr);
                    }
                }
                CopyItem::Finish(fin) => self.finish_copy_structured(*fin),
            }
        }
    }

    fn finish_copy_region(&mut self, cr: CopyRegion) {
        if let Some(old_reg) = self.src.regions.get(cr.src_rid) {
            let results = self.map_vals(&old_reg.results);
            let set_res = self.builder.set_region_results(cr.dst_rid, &results);
            self.latch(set_res, ());
            if let Some(ret_span) = cr.return_span {
                let ret_res = self.builder.emit_return(cr.dst_rid, &results, ret_span);
                let _ = self.latch(ret_res, NodeId(0));
            }
        }
    }

    fn step_copy_node(&mut self, cr: &mut CopyRegion, nid: NodeId) {
        if let Some(node) = self.src.nodes.get(nid) {
            let kind = node.kind;
            let span = self.src.node_span(nid).unwrap_or_else(Span::synthetic);
            let old_ins = self.src.node_inputs(nid).unwrap_or(&[]).to_vec();
            let old_outs = self.src.node_outputs(nid).unwrap_or(&[]).to_vec();
            let out_facts: Vec<EdgeFact> = old_outs
                .iter()
                .map(|&v| self.src.edge_fact(v).cloned().unwrap_or_default())
                .collect();

            if self.step_copy_structured(cr, nid, kind, &old_ins, &old_outs, &out_facts, span) {
                return;
            }
            self.step_copy_leaf(cr, nid, kind, &old_ins, &old_outs, &out_facts, span);
            let parent = std::mem::replace(cr, empty_copy_region());
            self.stack.push(CopyItem::Region(parent));
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "leaf copy threads region frame, node, kind, operands, facts, and span"
    )]
    fn step_copy_leaf(
        &mut self,
        cr: &mut CopyRegion,
        nid: NodeId,
        kind: NodeKind,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        match kind {
            NodeKind::Const(cid) => {
                if let Some(cval) = self.src.const_val(cid).cloned() {
                    let res = self
                        .builder
                        .emit_const(cr.dst_rid, cval, out_facts[0].clone(), span);
                    let (new_nid, new_out) = self.latch(res, (NodeId(0), ValueId(0)));
                    self.record_outs(nid, new_nid, old_outs, &[new_out]);
                }
            }
            NodeKind::LoadParam { index } => {
                let res =
                    self.builder
                        .emit_load_param(cr.dst_rid, index, out_facts[0].clone(), span);
                let (new_nid, new_out) = self.latch(res, (NodeId(0), ValueId(0)));
                self.record_outs(nid, new_nid, old_outs, &[new_out]);
            }
            NodeKind::Return => cr.return_span = Some(span),
            NodeKind::Prim(op) => {
                let new_ins = self.map_vals(old_ins);
                let res =
                    self.builder
                        .emit_prim(cr.dst_rid, op, &new_ins, out_facts[0].clone(), span);
                let (new_nid, new_out) = self.latch(res, (NodeId(0), ValueId(0)));
                self.record_outs(nid, new_nid, old_outs, &[new_out]);
            }
            NodeKind::Apply { target } => {
                let new_ins = self.map_vals(old_ins);
                let new_target = match target {
                    ApplyTarget::Direct(fid) => {
                        ApplyTarget::Direct(self.cand_to_final_fid[fid.index()])
                    }
                    ApplyTarget::Indirect => ApplyTarget::Indirect,
                };
                let res = self
                    .builder
                    .emit_apply(cr.dst_rid, new_target, &new_ins, out_facts, span);
                let (new_nid, outs) = self.latch(res, (NodeId(0), Vec::new()));
                self.record_outs(nid, new_nid, old_outs, &outs);
            }
            NodeKind::PortCall { port, op } => {
                let new_ins = self.map_vals(old_ins);
                let res = self
                    .builder
                    .emit_port_call(cr.dst_rid, port, op, &new_ins, out_facts, span);
                let (new_nid, outs) = self.latch(res, (NodeId(0), Vec::new()));
                self.record_outs(nid, new_nid, old_outs, &outs);
            }
            _ => {}
        }
    }

    pub(crate) fn record_outs(
        &mut self,
        old_nid: NodeId,
        new_nid: NodeId,
        old_outs: &[ValueId],
        new_outs: &[ValueId],
    ) {
        self.node_map[old_nid.index()] = Some(new_nid);
        for (&ov, &nv) in old_outs.iter().zip(new_outs.iter()) {
            self.val_map[ov.index()] = Some(nv);
        }
    }

    pub(crate) fn map_val(&mut self, old: ValueId) -> ValueId {
        let res =
            self.val_map
                .get(old.index())
                .copied()
                .flatten()
                .ok_or(ZirError::ValueOutOfBounds {
                    value: old,
                    count: self.src.values.len(),
                });
        self.latch(res, ValueId(0))
    }

    pub(crate) fn map_vals(&mut self, olds: &[ValueId]) -> Vec<ValueId> {
        olds.iter().map(|&v| self.map_val(v)).collect()
    }

    fn copy_metadata(&mut self) {
        let mut seen_intr: FastHashSet<FuncId> = FastHashSet::default();
        for tag in &self.src.intrinsics {
            if let Some(&new_fid) = self.cand_to_final_fid.get(tag.func.index())
                && seen_intr.insert(new_fid)
            {
                self.builder.record_intrinsic(new_fid, tag.id);
            }
        }
        let mut seen_crypto: FastHashSet<FuncId> = FastHashSet::default();
        for &fid in &self.src.cryptosafe_funcs {
            if let Some(&new_fid) = self.cand_to_final_fid.get(fid.index())
                && seen_crypto.insert(new_fid)
            {
                self.builder.record_cryptosafe(new_fid);
            }
        }
        self.builder.copy_ffi_metadata_from(self.src, |fid| {
            self.cand_to_final_fid.get(fid.index()).copied()
        });
        for &fid in &self.src.memoized_funcs {
            if let Some(&new_fid) = self.cand_to_final_fid.get(fid.index()) {
                self.builder.record_memoized(new_fid);
            }
        }
        for info in &self.src.remaps {
            if let Some(new_nid) = self.node_map.get(info.node.index()).copied().flatten() {
                let mut cloned = info.clone();
                cloned.node = new_nid;
                let res = self.builder.attach_remap(cloned);
                self.latch(res, ());
            }
        }
        let mut seen: FastHashSet<ValueId> = FastHashSet::default();
        for kp in &self.src.keypaths {
            let val_map = &self.val_map;
            let res = remap_and_attach_keypath(&mut self.builder, kp, &mut seen, |v| {
                val_map.get(v.index()).copied().flatten()
            });
            self.latch(res, ());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_emitter_latches_first_zir_error_without_panicking() {
        let m = ModuleBuilder::new().finish();
        let mut em = CompactEmitter {
            src: &m,
            cand_to_final_fid: &[],
            topo_deps: ModuleTopoDeps::build(&m),
            builder: ModuleBuilder::new(),
            val_map: Vec::new(),
            node_map: Vec::new(),
            stack: Vec::new(),
            first_err: None,
        };
        assert_eq!(
            em.latch(
                Err(ZirError::FuncOutOfBounds {
                    func: FuncId(0),
                    count: 0,
                }),
                7usize,
            ),
            7
        );
        assert_eq!(
            em.latch(
                Err(ZirError::ValueOutOfBounds {
                    value: ValueId(0),
                    count: 0,
                }),
                9usize,
            ),
            9
        );
        assert!(matches!(
            em.first_err,
            Some(ZirError::FuncOutOfBounds { .. })
        ));
        assert_eq!(em.map_val(ValueId(99)), ValueId(0));
        em.copy_func_body(FuncId(99), RegionId(0));
        em.finish_copy_region(empty_copy_region());
        let mut cr = empty_copy_region();
        em.step_copy_node(&mut cr, NodeId(99));
        em.step_copy_leaf(
            &mut cr,
            NodeId(0),
            NodeKind::Const(zed_zir::ConstId(99)),
            &[],
            &[],
            &[],
            Span::synthetic(),
        );
        em.step_copy_leaf(
            &mut cr,
            NodeId(0),
            NodeKind::Theta { body: RegionId(0) },
            &[],
            &[],
            &[],
            Span::synthetic(),
        );
    }
}
