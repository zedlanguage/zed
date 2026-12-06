//! Flattened RVSDG value-dependency graph builder and initial BTA seed
//! application for [`crate::bta::reach`] (`O(V + E)`).

#![forbid(unsafe_code)]

use std::mem::size_of;

use zed_ds::{DiGraph, DiGraphBuilder, Id, NodeId as DsNodeId};
use zed_zir::{
    ApplyTarget, FuncId, IdSpan, NodeId, NodeKind, PortOp, PrimOp, Purity, RegionId, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::StageError;
use crate::bta::reach::{RegionSubtreeSummary, RegionTreeMeta};
use crate::bta::{BtaConfig, BtaError, BtaSeeds, FuncBtaSummary, ValueBta};

pub(crate) struct WireData {
    pub(crate) val_seeds: Vec<ValueBta>,
    pub(crate) closure_seed: Vec<RegionSubtreeSummary>,
    pub(crate) gamma_ctrl_scrutinee: Vec<u32>,
    pub(crate) indirect_apply_callee: Vec<u32>,
}

pub(crate) struct ValueWireState<'a> {
    module: &'a ZirModule,
    rmeta: &'a RegionTreeMeta,
    funcs: &'a [FuncBtaSummary],
    seeds: &'a BtaSeeds,
    config: BtaConfig,
    gb: DiGraphBuilder,
    data: WireData,
    limit_err: Option<StageError>,
}

impl<'a> ValueWireState<'a> {
    pub(crate) fn new(
        module: &'a ZirModule,
        rmeta: &'a RegionTreeMeta,
        funcs: &'a [FuncBtaSummary],
        seeds: &'a BtaSeeds,
        config: BtaConfig,
    ) -> Self {
        let v_count = module.values.len();
        Self {
            module,
            rmeta,
            funcs,
            seeds,
            config,
            gb: DiGraphBuilder::with_nodes(v_count),
            data: WireData {
                val_seeds: vec![ValueBta::STATIC; v_count],
                closure_seed: vec![RegionSubtreeSummary::PURE; v_count],
                gamma_ctrl_scrutinee: vec![u32::MAX; v_count],
                indirect_apply_callee: vec![u32::MAX; v_count],
            },
            limit_err: None,
        }
    }

    pub(crate) fn finish(self) -> (DiGraph, WireData) {
        (self.gb.build(), self.data)
    }
    #[inline]
    fn is_clean_settled(&self, v: ValueId) -> bool {
        self.seeds.settled_values.contains_key(&v)
            && !self.seeds.untrusted_values.contains(&v)
            && !self.seeds.secret_values.contains(&v)
    }
    fn seed_val(&mut self, v: ValueId, bta: ValueBta) {
        if let Some(slot) = self.data.val_seeds.get_mut(v.index()) {
            *slot = slot.join(bta);
        }
    }
    fn seed_if_unsettled(&mut self, v: ValueId, bta: ValueBta) {
        if !self.is_clean_settled(v) {
            self.seed_val(v, bta);
        }
    }
    fn add_dep(&mut self, consumer: ValueId, producer: ValueId, work: &mut u64, mem: &mut usize) {
        if self.limit_err.is_some() || self.is_clean_settled(consumer) {
            return;
        }
        *work = work.saturating_add(1);
        *mem = mem.saturating_add(size_of::<u32>());
        if *work > self.config.limits.work_limit {
            self.limit_err = Some(StageError::WorkLimitExceeded {
                limit: self.config.limits.work_limit,
            });
            return;
        }
        if *mem > self.config.limits.mem_limit_bytes {
            self.limit_err = Some(StageError::MemoryLimitExceeded {
                limit: self.config.limits.mem_limit_bytes,
            });
            return;
        }
        self.gb.add_edge(DsNodeId(consumer.0), DsNodeId(producer.0));
    }

    pub(crate) fn seed_regions_and_values(&mut self) {
        for (fid, func) in self.module.funcs.iter_enumerated() {
            let Some(reg) = self.module.regions.get(func.body) else {
                continue;
            };
            for (pi, &pv) in reg.params.iter().enumerate() {
                let p_idx = u32::try_from(pi).unwrap_or(u32::MAX);
                let mut vb = if let Some(&lvl) = self.seeds.static_params.get(&(fid, p_idx)) {
                    ValueBta::at_stage(lvl)
                } else {
                    ValueBta::DYNAMIC
                };
                vb.is_untrusted = self.seeds.untrusted_params.contains(&(fid, p_idx));
                vb.is_secret = self.seeds.secret_params.contains(&(fid, p_idx));
                self.seed_val(pv, vb.normalized());
                if matches!(
                    self.module.edge_fact(pv).map(|ef| &ef.ty),
                    Some(ZirType::Function { .. } | ZirType::Unknown)
                ) {
                    self.data.closure_seed[pv.index()] = RegionSubtreeSummary::IMPURE_DYNAMIC;
                }
            }
        }
        for (vid, vdef) in self.module.values.iter_enumerated() {
            if self.is_clean_settled(vid) {
                let mut vb = ValueBta::at_stage(self.seeds.settled_values[&vid]);
                vb.is_hint = self.seeds.hint_values.contains(&vid);
                vb.is_proof = self.seeds.proof_values.contains(&vid);
                self.data.val_seeds[vid.index()] = vb.normalized();
                continue;
            }
            let mut vb = ValueBta::STATIC;
            vb.is_untrusted = self.seeds.untrusted_values.contains(&vid);
            vb.is_secret = self.seeds.secret_values.contains(&vid);
            vb.is_hint = self.seeds.hint_values.contains(&vid);
            vb.is_proof = self.seeds.proof_values.contains(&vid);
            let from_pinned_read = matches!(
                vdef.origin,
                ValueOrigin::NodeOutput { node, .. }
                    if matches!(
                        self.module.nodes.get(node).map(|n| n.kind),
                        Some(NodeKind::PortCall { port, op: PortOp::Read })
                            if self.seeds.pinned_ports.contains(&port)
                    )
            );
            if let Some(ef) = self.module.edge_fact(vid) {
                if ef.purity == Purity::Impure && !from_pinned_read {
                    vb = vb.join(ValueBta::DYNAMIC);
                }
                if let ZirType::State(port) = ef.ty
                    && !self.seeds.pinned_ports.contains(&port)
                {
                    vb = vb.join(ValueBta::DYNAMIC);
                }
            }
            self.seed_val(vid, vb.normalized());
        }
    }

    pub(crate) fn wire_all_nodes(
        &mut self,
        work: &mut u64,
        mem: &mut usize,
    ) -> Result<(), BtaError> {
        for (nid, node) in self.module.nodes.iter_enumerated() {
            *work = work.saturating_add(1);
            if *work > self.config.limits.work_limit {
                return Err(StageError::WorkLimitExceeded {
                    limit: self.config.limits.work_limit,
                }
                .into());
            }
            let ins = self.module.node_inputs(nid).unwrap_or(&[]);
            let outs = self.module.node_outputs(nid).unwrap_or(&[]);
            if let Some((lam_body, lam_val)) = self.rmeta.enclosing_lambda[node.region.index()] {
                for &iv in ins {
                    if let Some(def) = self.module.values.get(iv)
                        && !self.rmeta.is_inside(def.region, lam_body)
                    {
                        self.add_dep(lam_val, iv, work, mem);
                    }
                }
            }
            self.wire_node(node.region, node.kind, ins, outs, work, mem);
            if let Some(err) = self.limit_err.take() {
                return Err(err.into());
            }
            self.apply_node_seeds(nid, outs);
        }
        Ok(())
    }

    fn apply_node_seeds(&mut self, nid: NodeId, outs: &[ValueId]) {
        let mut extra = ValueBta::STATIC;
        if self.seeds.hint_nodes.contains(&nid) {
            extra.is_hint = true;
        }
        if self.seeds.proof_nodes.contains(&nid) {
            extra.is_proof = true;
        }
        if let Some(&lvl) = self.seeds.stage_lifts.get(&nid) {
            extra.stage = extra.stage.join(lvl);
        }
        let extra = extra.normalized();
        if extra != ValueBta::STATIC {
            for &ov in outs {
                self.seed_val(ov, extra);
            }
        }
    }

    fn wire_node(
        &mut self,
        rid: RegionId,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
        work: &mut u64,
        mem: &mut usize,
    ) {
        match kind {
            NodeKind::Const(_) | NodeKind::Return => {}
            NodeKind::LoadParam { index } => {
                if let Some(&pv) = self
                    .module
                    .regions
                    .get(rid)
                    .and_then(|r| r.params.get(index as usize))
                    && let Some(&ov) = outs.first()
                {
                    self.add_dep(ov, pv, work, mem);
                }
            }
            NodeKind::Prim(op) => {
                let is_trmc = matches!(op, PrimOp::BoxAllocZeroed | PrimOp::WriteHoleSlot);
                for &ov in outs {
                    for &iv in ins {
                        self.add_dep(ov, iv, work, mem);
                    }
                    if is_trmc {
                        self.seed_if_unsettled(ov, ValueBta::DYNAMIC);
                    }
                }
            }
            NodeKind::PortCall { port, op } => {
                let pinned = op == PortOp::Read && self.seeds.pinned_ports.contains(&port);
                for &ov in outs {
                    for &iv in ins {
                        self.add_dep(ov, iv, work, mem);
                    }
                    if !pinned {
                        self.seed_if_unsettled(ov, ValueBta::DYNAMIC);
                    }
                }
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } => self.wire_direct_apply(callee, ins, outs, work, mem),
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => {
                for &ov in outs {
                    for &iv in ins {
                        self.add_dep(ov, iv, work, mem);
                    }
                    if !self.is_clean_settled(ov) {
                        if let Some(&callee_val) = ins.first() {
                            self.data.indirect_apply_callee[ov.index()] = callee_val.0;
                        } else {
                            self.seed_val(ov, ValueBta::DYNAMIC);
                        }
                    }
                }
            }
            NodeKind::Lambda {
                body, param_count, ..
            } => self.wire_lambda(body, param_count as usize, ins, outs, work, mem),
            NodeKind::Gamma { branches } => self.wire_gamma(branches, ins, outs, work, mem),
            NodeKind::ParBool { branches, .. } => {
                let brs = self.module.par_bool_branches(branches).unwrap_or(&[]);
                self.wire_branch_list(brs, ins, outs, work, mem);
            }
            NodeKind::Theta { body } => self.wire_theta(body, ins, outs, work, mem),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.wire_else(body, arms, default_arm, ins, outs, work, mem),
        }
    }

    fn wire_direct_apply(
        &mut self,
        callee: FuncId,
        ins: &[ValueId],
        outs: &[ValueId],
        work: &mut u64,
        mem: &mut usize,
    ) {
        let sum = self.funcs.get(callee.index()).copied().unwrap_or_default();
        let mut extra = ValueBta::at_stage(sum.min_stage);
        if !sum.is_pure_static_callable {
            extra = extra.join(ValueBta::DYNAMIC);
        }
        extra.is_untrusted |= sum.introduces_untrusted;
        extra.is_secret |= sum.introduces_secret;
        extra.is_hint |= sum.introduces_hint;
        let extra = extra.normalized();
        for &ov in outs {
            for &iv in ins {
                self.add_dep(ov, iv, work, mem);
            }
            self.seed_if_unsettled(ov, extra);
        }
    }

    fn wire_lambda(
        &mut self,
        body: RegionId,
        param_count: usize,
        ins: &[ValueId],
        outs: &[ValueId],
        work: &mut u64,
        mem: &mut usize,
    ) {
        if let Some(breg) = self.module.regions.get(body) {
            for &fp in breg.params.iter().take(param_count) {
                self.seed_val(fp, ValueBta::DYNAMIC);
                self.data.closure_seed[fp.index()] = RegionSubtreeSummary::IMPURE_DYNAMIC;
            }
            for (j, &cap) in ins.iter().enumerate() {
                if let Some(&cp) = breg.params.get(param_count + j) {
                    self.add_dep(cp, cap, work, mem);
                }
            }
        }
        if let Some(&lam_val) = outs.first() {
            for &cap in ins {
                self.add_dep(lam_val, cap, work, mem);
            }
            self.data.closure_seed[lam_val.index()] = self.rmeta.region_summary(body);
        }
    }

    fn wire_branch_list(
        &mut self,
        brs: &[RegionId],
        fwd: &[ValueId],
        outs: &[ValueId],
        work: &mut u64,
        mem: &mut usize,
    ) {
        let mut sub_sum = RegionSubtreeSummary::PURE;
        for &br_rid in brs {
            sub_sum = sub_sum.merge(self.rmeta.region_summary(br_rid));
            let Some(br) = self.module.regions.get(br_rid) else {
                continue;
            };
            for (&bp, &fv) in br.params.iter().zip(fwd) {
                self.add_dep(bp, fv, work, mem);
            }
            for (&ov, &rv) in outs.iter().zip(&br.results) {
                self.add_dep(ov, rv, work, mem);
            }
        }
        if !sub_sum.is_pure {
            let eff = sub_sum.effects.join(ValueBta::DYNAMIC);
            for &ov in outs {
                self.seed_if_unsettled(ov, eff);
            }
        }
    }

    fn wire_gamma(
        &mut self,
        branches: IdSpan,
        ins: &[ValueId],
        outs: &[ValueId],
        work: &mut u64,
        mem: &mut usize,
    ) {
        let scrut = ins.first().copied();
        let fwd = ins.get(1..).unwrap_or(&[]);
        let brs = self.module.gamma_branches(branches).unwrap_or(&[]);
        self.wire_branch_list(brs, fwd, outs, work, mem);
        if let Some(s) = scrut {
            for (k, &ov) in outs.iter().enumerate() {
                self.add_dep(ov, s, work, mem);
                let returned_as_data = brs.iter().any(|&br_rid| {
                    self.module
                        .regions
                        .get(br_rid)
                        .and_then(|r| r.results.get(k))
                        == Some(&s)
                });
                if !returned_as_data {
                    self.data.gamma_ctrl_scrutinee[ov.index()] = s.0;
                }
            }
        }
    }

    fn wire_theta(
        &mut self,
        body: RegionId,
        ins: &[ValueId],
        outs: &[ValueId],
        work: &mut u64,
        mem: &mut usize,
    ) {
        let Some(breg) = self.module.regions.get(body) else {
            return;
        };
        let sub_sum = self.rmeta.region_summary(body);
        let cont = breg.results.first().copied();
        let nexts = breg.results.get(1..).unwrap_or(&[]);
        for ((&iv, &bp), (&ov, &nv)) in ins.iter().zip(&breg.params).zip(outs.iter().zip(nexts)) {
            self.add_dep(bp, iv, work, mem);
            self.add_dep(bp, nv, work, mem);
            self.add_dep(ov, iv, work, mem);
            self.add_dep(ov, nv, work, mem);
            if let Some(cv) = cont {
                self.add_dep(bp, cv, work, mem);
                self.add_dep(ov, cv, work, mem);
            }
            if !sub_sum.is_pure {
                let eff = sub_sum.effects.join(ValueBta::DYNAMIC);
                self.seed_if_unsettled(bp, eff);
                self.seed_if_unsettled(ov, eff);
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "ElseHandle wiring threads body, arms, default arm, operand slices, and resource meters"
    )]
    fn wire_else(
        &mut self,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
        ins: &[ValueId],
        outs: &[ValueId],
        work: &mut u64,
        mem: &mut usize,
    ) {
        let body_res: &[ValueId] = self
            .module
            .regions
            .get(body)
            .map_or(&[], |r| r.results.as_slice());
        let mut sub_sum = self.rmeta.region_summary(body);
        if let Some(breg) = self.module.regions.get(body) {
            for (&bp, &iv) in breg.params.iter().zip(ins) {
                self.add_dep(bp, iv, work, mem);
            }
        }
        for (&ov, &rv) in outs.iter().zip(body_res) {
            self.add_dep(ov, rv, work, mem);
        }
        let arm_slice = self.module.else_arms(arms).unwrap_or(&[]);
        let has_handlers = !arm_slice.is_empty() || default_arm.is_some();
        for h_rid in arm_slice.iter().map(|a| a.handler).chain(default_arm) {
            sub_sum = sub_sum.merge(self.rmeta.region_summary(h_rid));
            let Some(hreg) = self.module.regions.get(h_rid) else {
                continue;
            };
            if let Some(&atom_param) = hreg.params.first() {
                for &rv in body_res {
                    self.add_dep(atom_param, rv, work, mem);
                }
                if body_res.is_empty() {
                    for &iv in ins {
                        self.add_dep(atom_param, iv, work, mem);
                    }
                }
            }
            for (&hp, &iv) in hreg.params.iter().skip(1).zip(ins) {
                self.add_dep(hp, iv, work, mem);
            }
            for (&ov, &rv) in outs.iter().zip(&hreg.results) {
                self.add_dep(ov, rv, work, mem);
            }
        }
        if has_handlers && let Some(&first_res) = body_res.first() {
            for &ov in outs {
                self.add_dep(ov, first_res, work, mem);
            }
        }
        if !sub_sum.is_pure {
            let eff = sub_sum.effects.join(ValueBta::DYNAMIC);
            for &ov in outs {
                self.seed_if_unsettled(ov, eff);
            }
        }
    }
}
