//! Iterative topological `ModuleBuilder` rewriter producing specialized
//! [`ZirModule`]s with emitted `NodeKind::Const` values, spliced constant
//! `Gamma` branches, defining-region `StageTag::Pruned` attribution, and
//! preserved remap/keypath metadata.

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, NodeKind, RegionId, ValueId,
    ZirError, ZirModule,
};

use crate::residual::{StageTag, folded_const_edge_fact};
use crate::residual_fold::{FoldCache, ResidualBudget, compute_pure_funcs};
use crate::residual_regions::StructuredFinish;
use crate::residual_topo::{find_region_return_span, param_specs_for};

pub(crate) struct RewriteOutput {
    pub(crate) module: ZirModule,
    pub(crate) side_table: DenseMap<ValueId, StageTag>,
    pub(crate) folded_values: usize,
    pub(crate) pruned_branches: usize,
}

pub(crate) struct RegionWork {
    pub(crate) src_region: RegionId,
    pub(crate) dst_region: RegionId,
    pub(crate) nodes: Vec<NodeId>,
    pub(crate) cursor: usize,
    pub(crate) spliced: bool,
    pub(crate) spliced_params: Vec<ValueId>,
    pub(crate) splice_outputs: Option<Vec<ValueId>>,
    pub(crate) return_span: Option<Span>,
}

pub(crate) enum WorkItem {
    Predicate(ValueId, Option<bool>),
    Region(RegionWork),
    Finish(StructuredFinish),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum ConstRef {
    Src(ConstId),
    SideTable(ValueId),
}

pub(crate) struct ResidualRewriter<'a> {
    pub(crate) src: &'a ZirModule,
    pub(crate) settled_fn_consts: &'a FastHashMap<FuncId, ConstVal>,
    pub(crate) interner: &'a Interner,
    pub(crate) func_is_pure: Vec<bool>,
    pub(crate) fold_cache: FoldCache,
    pub(crate) budget: ResidualBudget,
    pub(crate) builder: ModuleBuilder,
    pub(crate) func_map: Vec<FuncId>,
    pub(crate) func_new_bodies: Vec<RegionId>,
    pub(crate) val_map: Vec<Option<ValueId>>,
    pub(crate) node_map: Vec<Option<NodeId>>,
    pub(crate) branch_truth: FastHashMap<ValueId, bool>,
    pub(crate) val_consts: FastHashMap<ValueId, ConstRef>,
    pub(crate) side_table: DenseMap<ValueId, StageTag>,
    pub(crate) folded_values: usize,
    pub(crate) pruned_branches: usize,
    pub(crate) cur_func_cryptosafe: bool,
    pub(crate) stack: Vec<WorkItem>,
    pub(crate) first_err: Option<ZirError>,
}

#[cfg(test)]
pub(crate) fn rewrite_residual_module(
    pre_spec: &ZirModule,
    settled_fn_consts: &FastHashMap<FuncId, ConstVal>,
    interner: &Interner,
    budget: ResidualBudget,
) -> Result<RewriteOutput, ZirError> {
    rewrite_residual_module_with_impure(pre_spec, settled_fn_consts, &[], interner, budget)
}

pub(crate) fn rewrite_residual_module_with_impure(
    pre_spec: &ZirModule,
    settled_fn_consts: &FastHashMap<FuncId, ConstVal>,
    extra_impure: &[FuncId],
    interner: &Interner,
    budget: ResidualBudget,
) -> Result<RewriteOutput, ZirError> {
    let mut side_table = DenseMap::new();
    for (vid, _) in pre_spec.values.iter_enumerated() {
        let _ = side_table.insert(vid, StageTag::Dynamic);
    }
    let mut rw = ResidualRewriter {
        src: pre_spec,
        settled_fn_consts,
        interner,
        func_is_pure: compute_pure_funcs(pre_spec, interner, extra_impure),
        fold_cache: FoldCache::new(pre_spec),
        budget,
        builder: ModuleBuilder::new(),
        func_map: Vec::with_capacity(pre_spec.funcs.len()),
        func_new_bodies: Vec::with_capacity(pre_spec.funcs.len()),
        val_map: vec![None; pre_spec.values.len()],
        node_map: vec![None; pre_spec.nodes.len()],
        branch_truth: FastHashMap::default(),
        val_consts: FastHashMap::default(),
        side_table,
        folded_values: 0,
        pruned_branches: 0,
        cur_func_cryptosafe: false,
        stack: Vec::new(),
        first_err: None,
    };
    rw.preregister_functions();
    if rw.first_err.is_none() {
        rw.rewrite_all_functions();
    }
    if rw.first_err.is_none() {
        rw.copy_metadata();
    }
    if let Some(err) = rw.first_err {
        return Err(err);
    }
    let mut module = rw.builder.finish();
    module.stream_plans = pre_spec.stream_plans.clone();
    Ok(RewriteOutput {
        module,
        side_table: rw.side_table,
        folded_values: rw.folded_values,
        pruned_branches: rw.pruned_branches,
    })
}

impl ResidualRewriter<'_> {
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

    fn preregister_functions(&mut self) {
        for (_, func) in self.src.funcs.iter_enumerated() {
            let Some(body) = self.src.regions.get(func.body) else {
                let err = ZirError::RegionOutOfBounds {
                    region: func.body,
                    count: self.src.regions.len(),
                };
                self.latch(Err::<(), _>(err), ());
                return;
            };
            let specs = param_specs_for(self.src, &body.params);
            let res = self
                .builder
                .begin_function(func.name, &specs, func.exported, func.span);
            let (new_fid, new_body, new_params) =
                self.latch(res, (FuncId(0), RegionId(0), Vec::new()));
            for (&old_p, &new_p) in body.params.iter().zip(new_params.iter()) {
                self.val_map[old_p.index()] = Some(new_p);
            }
            self.func_map.push(new_fid);
            self.func_new_bodies.push(new_body);
        }
        if let Some(entry) = self.src.entry {
            self.builder.set_entry(self.func_map[entry.index()]);
        }
    }

    fn rewrite_all_functions(&mut self) {
        for (old_fid, func) in self.src.funcs.iter_enumerated() {
            self.cur_func_cryptosafe = self.src.cryptosafe_funcs.contains(&old_fid);
            let new_body = self.func_new_bodies[old_fid.index()];
            if self.try_emit_settled_zero_arg_body(old_fid, func.body, new_body, func.span) {
                continue;
            }
            let nodes = self.fold_cache.topo_vec(self.src, func.body);
            self.stack.push(WorkItem::Region(RegionWork::normal(
                func.body, new_body, nodes,
            )));
            self.drain_work_stack();
        }
    }

    fn try_emit_settled_zero_arg_body(
        &mut self,
        old_fid: FuncId,
        old_body_rid: RegionId,
        new_body_rid: RegionId,
        span: Span,
    ) -> bool {
        let is_pure = self
            .func_is_pure
            .get(old_fid.index())
            .copied()
            .unwrap_or(false);
        let Some(old_reg) = self.src.regions.get(old_body_rid) else {
            return false;
        };
        if !is_pure || !old_reg.params.is_empty() || old_reg.results.len() != 1 {
            return false;
        }
        let Some(cval_ref) = self.settled_fn_consts.get(&old_fid) else {
            return false;
        };
        if !self.budget.charge_val(cval_ref) {
            return false;
        }
        let cval = cval_ref.clone();
        let res_vid = old_reg.results[0];
        let fact = folded_const_edge_fact(&cval, self.src.edge_fact(res_vid));
        let res = self
            .builder
            .emit_const(new_body_rid, cval.clone(), fact, span);
        let (_, new_vid) = self.latch(res, (NodeId(0), ValueId(0)));
        let set_res = self.builder.set_region_results(new_body_rid, &[new_vid]);
        self.latch(set_res, ());
        if let Some(ret_span) = find_region_return_span(self.src, old_reg) {
            let ret_res = self.builder.emit_return(new_body_rid, &[new_vid], ret_span);
            let _ = self.latch(ret_res, NodeId(0));
        }
        self.val_map[res_vid.index()] = Some(new_vid);
        self.record_charged_folded_const(res_vid, cval);
        true
    }

    fn drain_work_stack(&mut self) {
        while let Some(item) = self.stack.pop() {
            match item {
                WorkItem::Predicate(value, truth) => self.scope_predicate(value, truth),
                WorkItem::Region(mut rw) => {
                    if rw.cursor < rw.nodes.len() {
                        let nid = rw.nodes[rw.cursor];
                        rw.cursor += 1;
                        self.step_node(&mut rw, nid);
                    } else {
                        self.finish_region(rw);
                    }
                }
                WorkItem::Finish(fin) => self.finish_structured_item(fin),
            }
        }
    }

    fn finish_region(&mut self, rw: RegionWork) {
        let Some(old_reg) = self.src.regions.get(rw.src_region) else {
            return;
        };
        if rw.spliced {
            if let Some(gamma_outs) = rw.splice_outputs {
                for (&old_out, &taken_res) in gamma_outs.iter().zip(old_reg.results.iter()) {
                    let mapped = self.map_val(taken_res);
                    self.val_map[old_out.index()] = Some(mapped);
                    if let Some(&cref) = self.val_consts.get(&taken_res) {
                        self.val_consts.insert(old_out, cref);
                        if self.record_side_table_const(old_out, cref) {
                            self.folded_values += 1;
                        }
                    }
                }
            }
            return;
        }
        let mapped_results = self.map_vals(&old_reg.results);
        let set_res = self
            .builder
            .set_region_results(rw.dst_region, &mapped_results);
        self.latch(set_res, ());
        if let Some(ret_span) = rw.return_span {
            let ret_res = self
                .builder
                .emit_return(rw.dst_region, &mapped_results, ret_span);
            let _ = self.latch(ret_res, NodeId(0));
        }
    }

    fn step_node(&mut self, rw: &mut RegionWork, nid: NodeId) {
        let Some(node) = self.src.nodes.get(nid) else {
            let err = ZirError::NodeOutOfBounds {
                node: nid,
                count: self.src.nodes.len(),
            };
            self.latch(Err::<(), _>(err), ());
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

        if self.step_structured_node(rw, nid, kind, &old_ins, &old_outs, &out_facts, span) {
            return;
        }
        self.step_leaf_node(rw, nid, kind, &old_ins, &old_outs, &out_facts, span);
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "structured node dispatch threads frame, node id, kind, operands, facts, and span"
    )]
    fn step_structured_node(
        &mut self,
        rw: &mut RegionWork,
        nid: NodeId,
        kind: NodeKind,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> bool {
        match kind {
            NodeKind::Gamma { branches } => {
                self.step_gamma(rw, nid, branches, old_ins, old_outs, out_facts, span);
            }
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            } => self.step_lambda(
                rw,
                nid,
                body,
                (param_count, result_count),
                old_ins,
                old_outs[0],
                out_facts[0].clone(),
                span,
            ),
            NodeKind::Theta { body } => {
                self.step_theta(rw, nid, body, old_ins, old_outs, out_facts, span);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.step_else_handle(
                rw,
                nid,
                body,
                arms,
                default_arm,
                old_ins,
                old_outs,
                out_facts,
                span,
            ),
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => self.step_par_bool(
                rw,
                nid,
                (op, full_scan, branches),
                old_ins,
                old_outs,
                out_facts,
                span,
            ),
            _ => return false,
        }
        true
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "leaf node dispatch threads frame, node id, kind, operands, facts, and span"
    )]
    fn step_leaf_node(
        &mut self,
        rw: &mut RegionWork,
        nid: NodeId,
        kind: NodeKind,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        match kind {
            NodeKind::Const(cid) => {
                self.step_const(rw.dst_region, nid, cid, old_outs, out_facts, span);
            }
            NodeKind::LoadParam { index } => {
                self.step_load_param(rw, nid, index, old_outs, out_facts, span);
            }
            NodeKind::Return => {
                if !rw.spliced {
                    rw.return_span = Some(span);
                }
            }
            NodeKind::Prim(op) => {
                self.step_prim(rw.dst_region, nid, op, old_ins, old_outs, out_facts, span);
            }
            NodeKind::Apply { target } => self.step_apply(
                rw.dst_region,
                nid,
                target,
                old_ins,
                old_outs,
                out_facts,
                span,
            ),
            NodeKind::PortCall { port, op } => {
                let new_ins = self.map_vals(old_ins);
                let res =
                    self.builder
                        .emit_port_call(rw.dst_region, port, op, &new_ins, out_facts, span);
                let (new_nid, outs) = self.latch(res, (NodeId(0), Vec::new()));
                self.record_node_outs(nid, new_nid, old_outs, &outs);
            }
            _ => {}
        }
    }

    pub(crate) fn record_node_outs(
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
        let count = self.src.values.len();
        let res = self.val_map.get(old.index()).copied().flatten();
        let res = res.ok_or(ZirError::ValueOutOfBounds { value: old, count });
        self.latch(res, ValueId(0))
    }

    pub(crate) fn map_vals(&mut self, old: &[ValueId]) -> Vec<ValueId> {
        old.iter().map(|&v| self.map_val(v)).collect()
    }
}

pub(crate) fn empty_region_work() -> RegionWork {
    RegionWork::normal(RegionId(0), RegionId(0), Vec::new())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::StageLimits;

    #[test]
    fn rewriter_latches_bounds_errors_without_panicking() {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b
            .begin_function(interner.intern("bad"), &[], true, Span::synthetic())
            .expect("fn");
        let i_ty = EdgeFact::typed(zed_zir::ZirType::Int);
        let (_, c) = b
            .emit_const(
                body,
                ConstVal::Int(zed_num::Int::from(1)),
                i_ty,
                Span::synthetic(),
            )
            .expect("c");
        b.set_region_results(body, &[c]).expect("res");
        let base = b.finish();
        let empty = FastHashMap::default();
        let mut bad_reg = base.clone();
        if let Some(f) = bad_reg.funcs.get_mut(fid) {
            f.body = RegionId(99);
        }
        let budget = ResidualBudget::new(StageLimits::default());
        let r1 = rewrite_residual_module(&bad_reg, &empty, &interner, budget);
        assert!(matches!(r1, Err(ZirError::RegionOutOfBounds { .. })));
        let mut bad_node = base;
        if let Some(reg) = bad_node.regions.get_mut(body) {
            reg.nodes.push(NodeId(99));
        }
        let r2 = rewrite_residual_module(&bad_node, &empty, &interner, budget);
        assert!(matches!(r2, Err(ZirError::NodeOutOfBounds { .. })));
    }
}
