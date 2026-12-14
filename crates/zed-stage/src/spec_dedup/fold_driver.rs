//! Base and specialized clone preregistration, parameter projection, body
//! lowering loops, and per-function metadata copying for [`CandidateFolder`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_resolve::DefId;
use zed_span::Span;
use zed_zir::{FuncId, NodeId, ParamSpec, RegionId, ValueId, ZirError, ZirType};

use crate::StageError;
use crate::eval_ops::const_val_mem_bytes;
use crate::residual::folded_const_edge_fact;
use crate::residual_topo::{find_region_return_span, param_specs_for};
use crate::spec::{SpecArg, SpecId};
use crate::spec_dedup::fold::{CandidateFolder, RegionWork, WorkItem};
use crate::spec_dedup::meta::{DeclMeta, remap_and_attach_keypath};

impl CandidateFolder<'_> {
    pub(crate) fn preregister_base_funcs(&mut self) -> Result<(), StageError> {
        for (_, func) in self.src.funcs.iter_enumerated() {
            let body = self
                .src
                .regions
                .get(func.body)
                .ok_or(ZirError::RegionOutOfBounds {
                    region: func.body,
                    count: self.src.regions.len(),
                })?;
            let specs = param_specs_for(self.src, &body.params);
            let (new_fid, new_body, _) =
                self.builder
                    .begin_function(func.name, &specs, func.exported, func.span)?;
            self.base_cand_fids.push(new_fid);
            self.base_new_bodies.push(new_body);
        }
        if let Some(entry) = self.src.entry {
            self.builder.set_entry(self.base_cand_fids[entry.index()]);
        }
        Ok(())
    }

    pub(crate) fn preregister_clone_funcs(
        &mut self,
        decl_meta: &DeclMeta,
        preserve_base: &[bool],
    ) -> Result<(), StageError> {
        let mut protected_fids: FastHashSet<FuncId> = self
            .src
            .intrinsics
            .iter()
            .map(|t| t.func)
            .chain(self.src.foreign_imports.iter().map(|i| i.func))
            .collect();
        protected_fids.extend(self.src.linalg_tags.iter().map(|t| t.func));
        protected_fids.extend(
            self.src
                .ad_sites
                .iter()
                .filter(|s| !s.lowered)
                .map(|s| s.func),
        );
        for (ci, outcome) in self.input.spec.specs.iter().enumerate() {
            let base_fn = (!preserve_base.get(ci).copied().unwrap_or(false))
                .then(|| {
                    self.input
                        .func_ids
                        .get(outcome.def)
                        .filter(|fid| !protected_fids.contains(fid))
                        .and_then(|&fid| self.src.funcs.get(fid))
                })
                .flatten();
            let Some(base_fn) = base_fn else {
                self.push_unlowered_clone();
                continue;
            };
            let body = self
                .src
                .regions
                .get(base_fn.body)
                .ok_or(ZirError::RegionOutOfBounds {
                    region: base_fn.body,
                    count: self.src.regions.len(),
                })?;
            let (surviving, remap, specs) = self.compute_clone_params(
                outcome.def,
                &outcome.projected_args,
                &body.params,
                decl_meta,
            );
            let (new_fid, new_body, _) =
                self.builder
                    .begin_function(base_fn.name, &specs, false, base_fn.span)?;
            self.clone_cand_fids.push(Some(new_fid));
            self.clone_new_bodies.push(Some(new_body));
            self.clone_surviving_params.push(surviving);
            self.clone_param_remaps.push(remap);
            self.clone_base_arity.push(body.params.len());
        }
        Ok(())
    }

    fn push_unlowered_clone(&mut self) {
        self.clone_cand_fids.push(None);
        self.clone_new_bodies.push(None);
        self.clone_surviving_params.push(Vec::new());
        self.clone_param_remaps.push(Vec::new());
        self.clone_base_arity.push(0);
    }

    fn compute_clone_params(
        &self,
        def: DefId,
        projected: &[SpecArg],
        old_params: &[ValueId],
        decl_meta: &DeclMeta,
    ) -> (Vec<usize>, Vec<Option<u32>>, Vec<ParamSpec>) {
        let secret_flags = decl_meta.secret_params.get(&def);
        let arity_matches = old_params.len() == projected.len();
        let mut surviving = Vec::with_capacity(old_params.len());
        let mut remap = Vec::with_capacity(old_params.len());
        let mut specs = Vec::with_capacity(old_params.len());

        for (idx, &pvid) in old_params.iter().enumerate() {
            let fact = self.src.edge_fact(pvid).cloned().unwrap_or_default();
            let param_secret = secret_flags
                .and_then(|v| v.get(idx).copied())
                .unwrap_or(false);
            let can_subst = arity_matches
                && !param_secret
                && !matches!(fact.ty, ZirType::State(_))
                && matches!(
                    projected.get(idx),
                    Some(SpecArg::Const(val))
                        if const_val_mem_bytes(val) <= self.budget.limits.mem_limit_bytes
                );
            if can_subst {
                remap.push(None);
            } else {
                let new_idx = u32::try_from(surviving.len()).unwrap_or(u32::MAX);
                surviving.push(idx);
                remap.push(Some(new_idx));
                specs.push(ParamSpec {
                    name: self.src.values.get(pvid).and_then(|d| d.name),
                    fact,
                });
            }
        }
        (surviving, remap, specs)
    }

    pub(crate) fn lower_base_funcs(&mut self, protected_base_fids: &FastHashSet<FuncId>) {
        for (old_fid, func) in self.src.funcs.iter_enumerated() {
            if self.first_err.is_some() {
                break;
            }
            self.begin_fn_stamp();
            self.active_caller_spec = None;
            self.active_param_remap = None;
            self.suppress_callsite_rewrite = protected_base_fids.contains(&old_fid);
            self.cur_func_cryptosafe = self.src.cryptosafe_funcs.contains(&old_fid);
            let new_body = self.base_new_bodies[old_fid.index()];
            let new_params = self.builder_region_params(new_body);
            if let Some(old_reg) = self.src.regions.get(func.body) {
                for (&op, &np) in old_reg.params.iter().zip(new_params.iter()) {
                    self.set_val(op, np);
                }
            }
            if self.try_emit_settled_zero_arg(old_fid, func.body, new_body, func.span) {
                continue;
            }
            let nodes = self.fold_cache.topo_vec(self.src, func.body);
            self.record_touched_region_keypaths(func.body);
            self.stack.push(WorkItem::Region(RegionWork::normal(
                func.body, new_body, nodes, true,
            )));
            self.drain_work_stack();
            self.copy_touched_metadata();
        }
    }

    pub(crate) fn lower_clone_funcs(&mut self) {
        for ci in 0..self.input.spec.specs.len() {
            if self.first_err.is_some() {
                break;
            }
            let Some(new_body) = self.clone_new_bodies[ci] else {
                continue;
            };
            let outcome = &self.input.spec.specs[ci];
            if let Some(base_fn) = self
                .input
                .func_ids
                .get(outcome.def)
                .and_then(|&fid| self.src.funcs.get(fid))
            {
                self.begin_fn_stamp();
                self.active_caller_spec =
                    Some(SpecId::Clone(u32::try_from(ci).unwrap_or(u32::MAX)));
                self.active_param_remap = Some(self.clone_param_remaps[ci].clone());
                self.suppress_callsite_rewrite = false;
                self.cur_func_cryptosafe = self
                    .input
                    .func_ids
                    .get(outcome.def)
                    .is_some_and(|fid| self.src.cryptosafe_funcs.contains(fid));
                self.active_clone_simplified = !outcome.dead_branches.is_empty();
                self.seed_clone_params(ci, base_fn.body, new_body, base_fn.span);
                let nodes = self.fold_cache.topo_vec(self.src, base_fn.body);
                self.record_touched_region_keypaths(base_fn.body);
                self.stack.push(WorkItem::Region(RegionWork::normal(
                    base_fn.body,
                    new_body,
                    nodes,
                    true,
                )));
                self.drain_work_stack();
                self.copy_touched_metadata();
                self.clone_intrinsic_simplified[ci] = self.active_clone_simplified;
            }
        }
    }

    /// Marks every lowered clone that neither simplified intrinsically nor
    /// transitively calls an intrinsically simplified clone as unsimplified.
    ///
    /// Strictly `O(V + E)` iterative backward reachability so mutually
    /// recursive unsimplified clone cycles cannot certify one another.
    pub(crate) fn finalize_unsimplified_clones(&mut self) {
        if self.first_err.is_some() {
            return;
        }
        let n = self.clone_cand_fids.len();
        let mut rev_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (caller, callees) in self.clone_call_edges.iter().enumerate() {
            for &callee in callees {
                if callee < n {
                    rev_adj[callee].push(caller);
                }
            }
        }
        let mut useful = vec![false; n];
        let mut work = Vec::new();
        for ci in 0..n {
            if self.clone_cand_fids[ci].is_some() && self.clone_intrinsic_simplified[ci] {
                useful[ci] = true;
                work.push(ci);
            }
        }
        while let Some(callee) = work.pop() {
            for &caller in &rev_adj[callee] {
                if self.clone_cand_fids[caller].is_some() && !useful[caller] {
                    useful[caller] = true;
                    work.push(caller);
                }
            }
        }
        for (ci, cand_fid) in self.clone_cand_fids.iter().enumerate() {
            if cand_fid.is_some() && !useful[ci] {
                self.unsimplified_clones.push(ci);
            }
        }
    }

    fn seed_clone_params(&mut self, ci: usize, old_body: RegionId, new_body: RegionId, span: Span) {
        let new_params = self.builder_region_params(new_body);
        if let Some(old_reg) = self.src.regions.get(old_body) {
            let projected = &self.input.spec.specs[ci].projected_args;
            let mut next_new = 0usize;
            for (idx, &old_p) in old_reg.params.iter().enumerate() {
                if self.clone_param_remaps[ci]
                    .get(idx)
                    .copied()
                    .flatten()
                    .is_some()
                {
                    if let Some(&np) = new_params.get(next_new) {
                        self.set_val(old_p, np);
                    }
                    next_new += 1;
                    if let Some(SpecArg::Closure(g)) = projected.get(idx) {
                        self.closure_params.insert(old_p, *g);
                    }
                } else if let Some(SpecArg::Const(val)) = projected.get(idx) {
                    self.record_lazy_const_tagged(old_p, val.clone(), new_body, span, true);
                }
            }
        }
    }

    fn try_emit_settled_zero_arg(
        &mut self,
        old_fid: FuncId,
        old_body: RegionId,
        new_body: RegionId,
        span: Span,
    ) -> bool {
        let is_pure = self
            .func_is_pure
            .get(old_fid.index())
            .copied()
            .unwrap_or(false);
        let Some((old_reg, cval_ref)) = self
            .src
            .regions
            .get(old_body)
            .zip(self.input.settled_fn_consts.get(&old_fid))
        else {
            return false;
        };
        if !is_pure
            || !old_reg.params.is_empty()
            || old_reg.results.len() != 1
            || !self.budget.fold_budget.charge_val(cval_ref)
        {
            return false;
        }
        let cval = cval_ref.clone();
        let fact = folded_const_edge_fact(&cval, self.src.edge_fact(old_reg.results[0]));
        let res = self.builder.emit_const(new_body, cval, fact, span);
        let (_, new_vid) = self.latch_zir(res, (NodeId(0), ValueId(0)));
        let set_res = self.builder.set_region_results(new_body, &[new_vid]);
        self.latch_zir(set_res, ());
        if let Some(ret_span) = find_region_return_span(self.src, old_reg) {
            let ret_res = self.builder.emit_return(new_body, &[new_vid], ret_span);
            let _ = self.latch_zir(ret_res, NodeId(0));
        }
        true
    }

    fn copy_touched_metadata(&mut self) {
        let remap_nodes = std::mem::take(&mut self.touched_remaps);
        for old_nid in remap_nodes {
            if let Some(&idx) = self.remaps_by_node.get(&old_nid)
                && let Some(new_nid) = self.get_node(old_nid)
            {
                let mut cloned = self.src.remaps[idx].clone();
                cloned.node = new_nid;
                let res = self.builder.attach_remap(cloned);
                self.latch_zir(res, ());
            }
        }
        let kp_regions = std::mem::take(&mut self.touched_keypaths);
        if kp_regions.is_empty() {
            return;
        }
        let mut seen: FastHashSet<ValueId> = FastHashSet::default();
        for rid in kp_regions {
            if let Some(idxs) = self.keypaths_by_region.get(&rid).cloned() {
                for idx in idxs {
                    let kp = &self.src.keypaths[idx];
                    let stamp = self.cur_stamp;
                    let val_stamp = &self.val_stamp;
                    let val_map = &self.val_map;
                    let res = remap_and_attach_keypath(&mut self.builder, kp, &mut seen, |v| {
                        let i = v.index();
                        (i < val_stamp.len() && val_stamp[i] == stamp).then(|| val_map[i])
                    });
                    self.latch_zir(res, ());
                }
            }
        }
    }
}
