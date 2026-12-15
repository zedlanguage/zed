//! Undo-log scoped SSA value environment, security-isolation queries, lazy
//! constant materialization, and latched error helpers for [`MixEngine`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, ParamSpec, RegionId, RegionKind, ValueId,
    ZirError, ZirModule,
};

use crate::StageError;
use crate::StageLimits;
use crate::eval_ops::const_val_mem_bytes;
use crate::memo::MixL1Key;
use crate::mix::engine::{MixEngine, NODE_ARENA_BYTES, UndoEntry};
use crate::mix::spec_call::ActiveSpecFrame;
use crate::mix::{MixBudgetPolicy, MixError};
use crate::residual::{StageTag, folded_const_edge_fact};
use crate::residual_topo::{param_specs_for, topo_order_region_nodes_with_deps};
use crate::spec::SpecArg;

/// Exact `StageLimits(W, M)` resource meter enforcing `AbortOnLimit` vs
/// `ResidualizeOnLimit` with zero hidden heuristic cutoffs.
pub(crate) struct MixBudget {
    pub(crate) limits: StageLimits,
    pub(crate) policy: MixBudgetPolicy,
    pub(crate) work_used: u64,
    pub(crate) mem_used: usize,
    pub(crate) limit_hit: bool,
    pub(crate) abort_err: Option<StageError>,
}

impl MixBudget {
    pub(crate) const fn new(limits: StageLimits, policy: MixBudgetPolicy) -> Self {
        Self {
            limits,
            policy,
            work_used: 0,
            mem_used: 0,
            limit_hit: false,
            abort_err: None,
        }
    }

    pub(crate) fn charge_work(&mut self, units: u64) -> bool {
        let next = self.work_used.saturating_add(units);
        if next > self.limits.work_limit {
            self.limit_hit = true;
            if matches!(self.policy, MixBudgetPolicy::AbortOnLimit) && self.abort_err.is_none() {
                self.abort_err = Some(StageError::WorkLimitExceeded {
                    limit: self.limits.work_limit,
                });
            }
            return false;
        }
        self.work_used = next;
        true
    }

    pub(crate) fn charge_mem(&mut self, bytes: usize) -> bool {
        let next = self.mem_used.saturating_add(bytes);
        if next > self.limits.mem_limit_bytes {
            self.limit_hit = true;
            if matches!(self.policy, MixBudgetPolicy::AbortOnLimit) && self.abort_err.is_none() {
                self.abort_err = Some(StageError::MemoryLimitExceeded {
                    limit: self.limits.mem_limit_bytes,
                });
            }
            return false;
        }
        self.mem_used = next;
        true
    }

    #[must_use]
    pub(crate) const fn remaining_work(&self) -> u64 {
        self.limits.work_limit.saturating_sub(self.work_used)
    }

    #[must_use]
    pub(crate) const fn remaining_mem(&self) -> usize {
        self.limits.mem_limit_bytes.saturating_sub(self.mem_used)
    }
}

impl MixEngine<'_> {
    pub(crate) fn topo_nodes(&self, region: RegionId) -> Vec<NodeId> {
        topo_order_region_nodes_with_deps(self.src, region, &self.topo_deps)
    }

    pub(crate) fn is_security_isolated(&self, vid: ValueId) -> bool {
        self.bta
            .value_bta(vid)
            .is_some_and(|vb| vb.is_secret || vb.is_untrusted)
    }

    pub(crate) fn is_node_security_isolated(&self, nid: NodeId, ins: &[ValueId]) -> bool {
        if self
            .bta
            .node_bta(nid)
            .is_some_and(|nb| nb.is_secret || nb.is_untrusted)
        {
            return true;
        }
        ins.iter().any(|&v| self.is_security_isolated(v))
    }

    pub(crate) fn undo_mark(&self) -> usize {
        self.undo_log.len()
    }

    pub(crate) fn rewind_to(&mut self, mark: usize) {
        while let Some(&(umark, _, _)) = self.const_map_undo.last() {
            if umark < mark {
                break;
            }
            if let Some((_, vid, prev)) = self.const_map_undo.pop() {
                match prev {
                    Some(cm) => {
                        self.val_const_maps.insert(vid, cm);
                    }
                    None => {
                        self.val_const_maps.remove(&vid);
                    }
                }
            }
        }
        while self.undo_log.len() > mark {
            if let Some(entry) = self.undo_log.pop() {
                let idx = entry.vid.index();
                if idx < self.val_map.len() {
                    self.val_map[idx] = entry.prev_val;
                    self.val_consts[idx] = entry.prev_const;
                }
            }
        }
    }

    pub(crate) fn bind_entry(
        &mut self,
        vid: ValueId,
        val: Option<ValueId>,
        cval: Option<ConstVal>,
    ) {
        let idx = vid.index();
        if idx >= self.val_map.len() {
            return;
        }
        if !self.val_const_maps.is_empty()
            && let Some(prev_cm) = self.val_const_maps.remove(&vid)
        {
            self.const_map_undo
                .push((self.undo_log.len(), vid, Some(prev_cm)));
        }
        self.undo_log.push(UndoEntry {
            vid,
            prev_val: self.val_map[idx],
            prev_const: self.val_consts[idx].clone(),
        });
        self.val_map[idx] = val;
        self.val_consts[idx] = cval;
    }

    pub(crate) fn bind_const(&mut self, vid: ValueId, cval: Option<ConstVal>) {
        let cur = self.get_val(vid);
        self.bind_entry(vid, cur, cval);
    }

    pub(crate) fn record_const_val(&mut self, vid: ValueId, cval: ConstVal) {
        self.bind_entry(vid, None, Some(cval.clone()));
        let _ = self.side_table.insert(vid, StageTag::StaticConst(cval));
    }

    pub(crate) fn bind_node_outs(&mut self, old_outs: &[ValueId], new_outs: &[ValueId]) {
        for (&o, &n) in old_outs.iter().zip(new_outs.iter()) {
            self.bind_entry(o, Some(n), None);
        }
    }

    #[inline]
    pub(crate) fn get_val(&self, vid: ValueId) -> Option<ValueId> {
        self.val_map.get(vid.index()).copied().flatten()
    }

    #[inline]
    pub(crate) fn get_const(&self, vid: ValueId) -> Option<&ConstVal> {
        self.val_consts.get(vid.index()).and_then(Option::as_ref)
    }

    pub(crate) fn materialize_val(
        &mut self,
        vid: ValueId,
        dst_region: RegionId,
        span: Span,
    ) -> ValueId {
        if let Some(cval) = self.get_const(vid).cloned() {
            let fact = folded_const_edge_fact(&cval, self.src.edge_fact(vid));
            let _ = self
                .budget
                .charge_mem(NODE_ARENA_BYTES.saturating_add(const_val_mem_bytes(&cval)));
            let res = self.builder.emit_const(dst_region, cval, fact, span);
            let (_, nv) = self.latch_zir(res, (NodeId(0), ValueId(0)));
            return nv;
        }
        if let Some(v) = self.get_val(vid) {
            return v;
        }
        if let Some(cm_id) = self.get_const_map_id(vid) {
            return self.materialize_const_map_id(vid, cm_id, dst_region, span);
        }
        ValueId(0)
    }

    pub(crate) fn materialize_vals(
        &mut self,
        vids: &[ValueId],
        dst_region: RegionId,
        span: Span,
    ) -> Vec<ValueId> {
        vids.iter()
            .map(|&v| self.materialize_val(v, dst_region, span))
            .collect()
    }

    pub(crate) fn create_mapped_region(
        &mut self,
        kind: RegionKind,
        src_rid: RegionId,
        fwd_old: &[ValueId],
        propagate_consts: bool,
    ) -> RegionId {
        let old_params = match self.src_region(src_rid) {
            Ok(r) => r.params.clone(),
            Err(e) => {
                self.latch_err(e);
                return RegionId(0);
            }
        };
        let specs = param_specs_for(self.src, &old_params);
        let res = self.builder.create_region(kind, &specs);
        let (new_rid, new_params) = self.latch_zir(res, (RegionId(0), Vec::new()));
        for (idx, (&op, &np)) in old_params.iter().zip(new_params.iter()).enumerate() {
            let fv = propagate_consts
                .then(|| fwd_old.get(idx).copied())
                .flatten()
                .filter(|&v| !self.is_security_isolated(v));
            if let Some(cm_id) = fv.and_then(|v| self.get_const_map_id(v)) {
                self.bind_const_map_id(op, Some(np), cm_id);
            } else {
                let c = fv.and_then(|v| self.get_const(v).cloned());
                self.bind_entry(op, Some(np), c);
            }
        }
        new_rid
    }

    pub(crate) fn latch_zir<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                self.latch_err(MixError::Stage(StageError::InvalidZir(e)));
                fallback
            }
        }
    }

    pub(crate) fn latch_err(&mut self, err: MixError) {
        self.first_err.get_or_insert(err);
    }

    pub(crate) fn take_error(&mut self) -> Option<MixError> {
        if let Some(e) = self.first_err.take() {
            return Some(e);
        }
        self.budget.abort_err.take().map(MixError::Stage)
    }

    fn src_region(&self, rid: RegionId) -> Result<&zed_zir::Region, MixError> {
        let Some(reg) = self.src.regions.get(rid) else {
            return Err(MixError::Stage(StageError::InvalidZir(
                ZirError::RegionOutOfBounds {
                    region: rid,
                    count: self.src.regions.len(),
                },
            )));
        };
        Ok(reg)
    }

    pub(crate) fn prepare_root_tasks(
        &mut self,
        target_func: Option<FuncId>,
        target_args: &[SpecArg],
    ) -> Result<Vec<RootRegionTask>, MixError> {
        let mut root_tasks = Vec::with_capacity(self.src.funcs.len() + 1);
        let mut projected_fallback: Option<(FuncId, RegionId, zed_intern::SymId, Span)> = None;
        for (fid, fdef) in self.src.funcs.iter_enumerated() {
            let old_reg = self.src_region(fdef.body)?;
            let proj = self.build_root_func_params(fid, old_reg, target_func, target_args);
            let res = self
                .builder
                .begin_function(fdef.name, &proj.specs, fdef.exported, fdef.span);
            let (new_fid, new_body, new_params) =
                self.latch_zir(res, (FuncId(0), RegionId(0), Vec::new()));
            self.base_fids.push(new_fid);
            let seeded_frame = proj.param_remap.as_ref().map(|_| {
                let l1_key = MixL1Key::compute(
                    fid,
                    self.seeds.func_defs.get(&fid).copied(),
                    self.seeds.spec_masks.get(&fid),
                    &proj.eff_args,
                    self.l1_context_digest,
                    self.config.limits,
                    self.interner,
                );
                ActiveSpecFrame {
                    callee: fid,
                    l1_key,
                    args: proj.eff_args,
                    surviving_params: proj.surviving,
                    emitted_fid: new_fid,
                }
            });
            if proj.param_remap.is_some() && has_direct_calls_to(self.src, fid) {
                projected_fallback = Some((fid, fdef.body, fdef.name, fdef.span));
            }
            root_tasks.push(RootRegionTask {
                fid,
                old_body: fdef.body,
                new_body,
                new_params,
                param_remap: proj.param_remap,
                static_binds: proj.static_binds,
                seeded_frame,
            });
        }
        if let Some(entry) = self.src.entry
            && let Some(&mapped) = self.base_fids.get(entry.index())
        {
            self.builder.set_entry(mapped);
        }
        if let Some((tfid, old_body, fname, fspan)) = projected_fallback {
            let fb_task = self.emit_projected_fallback(tfid, old_body, fname, fspan)?;
            root_tasks.push(fb_task);
        }
        Ok(root_tasks)
    }

    fn emit_projected_fallback(
        &mut self,
        tfid: FuncId,
        old_body: RegionId,
        fname: zed_intern::SymId,
        fspan: Span,
    ) -> Result<RootRegionTask, MixError> {
        let old_reg = self.src_region(old_body)?;
        let full_specs = param_specs_for(self.src, &old_reg.params);
        let base = self.interner.resolve(fname).unwrap_or("fn").to_owned();
        let fb_name = self.interner.intern(&format!("{base}__mix_fallback"));
        let res = self
            .builder
            .begin_function(fb_name, &full_specs, false, fspan);
        let (fb_fid, fb_body, fb_params) =
            self.latch_zir(res, (FuncId(0), RegionId(0), Vec::new()));
        self.base_fids[tfid.index()] = fb_fid;
        Ok(RootRegionTask {
            fid: tfid,
            old_body,
            new_body: fb_body,
            new_params: fb_params,
            param_remap: None,
            static_binds: Vec::new(),
            seeded_frame: None,
        })
    }

    fn build_root_func_params(
        &self,
        fid: FuncId,
        old_reg: &zed_zir::Region,
        target_func: Option<FuncId>,
        target_args: &[SpecArg],
    ) -> RootParamProjection {
        if target_func != Some(fid)
            || target_args.is_empty()
            || self.seeds.cryptosafe_funcs.contains(&fid)
            || self.src.cryptosafe_funcs.contains(&fid)
        {
            return RootParamProjection {
                specs: param_specs_for(self.src, &old_reg.params),
                param_remap: None,
                static_binds: Vec::new(),
                eff_args: Vec::new(),
                surviving: (0..old_reg.params.len()).collect(),
            };
        }
        let mut specs = Vec::new();
        let mut remap = Vec::with_capacity(old_reg.params.len());
        let mut binds = Vec::new();
        let mut eff_args = Vec::with_capacity(old_reg.params.len());
        let mut surviving = Vec::new();
        for (idx, &pvid) in old_reg.params.iter().enumerate() {
            let blocked = self.is_security_isolated(pvid);
            let relevant = self
                .seeds
                .spec_masks
                .get(&fid)
                .is_none_or(|m| m.is_relevant(idx));
            if !blocked
                && relevant
                && let Some(SpecArg::Const(c)) = target_args.get(idx)
            {
                remap.push(None);
                binds.push((pvid, c.clone()));
                eff_args.push(SpecArg::Const(c.clone()));
            } else {
                let slot = u32::try_from(specs.len()).unwrap_or(u32::MAX);
                remap.push(Some(slot));
                surviving.push(idx);
                eff_args.push(SpecArg::Dynamic);
                specs.push(ParamSpec {
                    name: self.src.values.get(pvid).and_then(|d| d.name),
                    fact: self.src.edge_fact(pvid).cloned().unwrap_or_default(),
                });
            }
        }
        let opt_remap = (!binds.is_empty()).then_some(remap);
        RootParamProjection {
            specs,
            param_remap: opt_remap,
            static_binds: binds,
            eff_args,
            surviving,
        }
    }

    pub(crate) fn bind_root_params(
        &mut self,
        old_body: RegionId,
        new_params: &[ValueId],
        param_remap: Option<&[Option<u32>]>,
        static_binds: &[(ValueId, ConstVal)],
    ) {
        let old_params = self
            .src
            .regions
            .get(old_body)
            .map(|r| r.params.clone())
            .unwrap_or_default();
        for (idx, &old_p) in old_params.iter().enumerate() {
            let mapped = match param_remap {
                Some(r) => r
                    .get(idx)
                    .copied()
                    .flatten()
                    .and_then(|ni| new_params.get(ni as usize).copied()),
                None => new_params.get(idx).copied(),
            };
            self.bind_entry(old_p, mapped, None);
        }
        for (vid, cval) in static_binds {
            self.bind_const(*vid, Some(cval.clone()));
            let _ = self
                .side_table
                .insert(*vid, StageTag::StaticConst(cval.clone()));
        }
    }
}

struct RootParamProjection {
    specs: Vec<ParamSpec>,
    param_remap: Option<Vec<Option<u32>>>,
    static_binds: Vec<(ValueId, ConstVal)>,
    eff_args: Vec<SpecArg>,
    surviving: Vec<usize>,
}

pub(crate) struct RootRegionTask {
    pub(crate) fid: FuncId,
    pub(crate) old_body: RegionId,
    pub(crate) new_body: RegionId,
    pub(crate) new_params: Vec<ValueId>,
    pub(crate) param_remap: Option<Vec<Option<u32>>>,
    pub(crate) static_binds: Vec<(ValueId, ConstVal)>,
    pub(crate) seeded_frame: Option<ActiveSpecFrame>,
}

fn has_direct_calls_to(module: &ZirModule, target: FuncId) -> bool {
    module.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::Apply {
                target: ApplyTarget::Direct(c)
            } if c == target
        )
    })
}
