//! Strictly `O(V + E)` parametric per-callable / per-known-lambda state-ness
//! summary solver for [`super::validate_port_linearity`].
//!
//! Uses one module-wide Union-Find over disjoint SCC slices, instantiating each
//! callee's parametric summary freshly at every call site in `O(arity)` time so
//! polymorphic helpers (`id_unk(State)` vs `id_unk(Int)`) never contaminate
//! unrelated call sites.

use zed_ds::Id;
use zed_intern::SymId;

use super::linearity::summarize_region;
use super::state_graph::{CallableIndex, is_concrete_non_state, is_state_value_ty};
use super::type_check::mark_initial_non_token_origins;
use super::{LinearToken, MSG_LAM_OUTER, RegionStateSummary, is_root_unit_const, port_err};
use crate::error::ZirError;
use crate::facts::ZirType;
use crate::ir::{ApplyTarget, NodeId, NodeKind, RegionId, ValueId, ZirModule};

#[derive(Clone, Copy)]
pub(super) struct PortViolation {
    pub(super) region: RegionId,
    pub(super) node: NodeId,
    pub(super) value: ValueId,
    pub(super) reason: &'static str,
}

impl PortViolation {
    pub(super) const fn into_err(self) -> ZirError {
        port_err(self.region, self.node, self.value, self.reason)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SlotClass<'a> {
    FixedState(Option<&'a ZirType>),
    ConcreteNonState,
    Poly(u32),
}

pub(super) type SlotPair<'a> = (Vec<SlotClass<'a>>, Vec<SlotClass<'a>>);

pub(super) struct PolySlotAssign<'a> {
    pub(super) violations: Vec<Option<PortViolation>>,
    pub(super) slots: Vec<SlotPair<'a>>,
}

#[derive(Default)]
pub(super) struct CallableSummary<'a> {
    pub(super) param_slots: Vec<SlotClass<'a>>,
    pub(super) result_slots: Vec<SlotClass<'a>>,
    /// Distinct ports minted by this callable or its callees, sorted and capped at 2
    /// (a call site refuses any callee minting `> 1` port via `MSG_ROOT_MULTI`).
    pub(super) root_minted_ports: Vec<SymId>,
}

pub(super) struct ParametricSolver<'a> {
    pub(super) m: &'a ZirModule,
    pub(super) idx: CallableIndex,
    uf_parent: Vec<u32>,
    uf_rank: Vec<u8>,
    pub(super) cls_fixed_state: Vec<bool>,
    pub(super) cls_state_ty: Vec<Option<&'a ZirType>>,
    pub(super) cls_concrete_non_state: Vec<bool>,
    pub(super) cls_violation: Vec<Option<PortViolation>>,
    pub(super) state: Vec<bool>,
    pub(super) val_poly_slot: Vec<u32>,
    pub(super) summaries: Vec<CallableSummary<'a>>,
    pub(super) scc_poly_violations: Vec<Vec<Option<PortViolation>>>,
    region_sums: Vec<RegionStateSummary>,
    poly_rep: Vec<(u64, ValueId)>,
    pub(super) root_poly: Vec<(u64, u32)>,
    pub(super) stamp: u64,
}

impl<'a> ParametricSolver<'a> {
    pub(super) fn new(m: &'a ZirModule) -> Self {
        let idx = CallableIndex::build(m);
        let v_len = m.values.len();
        let uf_parent = (0..v_len)
            .map(|i| u32::try_from(i).unwrap_or(u32::MAX))
            .collect();
        let mut cls_fixed_state = vec![false; v_len];
        let mut cls_state_ty = vec![None; v_len];
        let mut cls_concrete_non_state = vec![false; v_len];
        for (i, fact) in m.edge_facts.iter().enumerate() {
            let vid = ValueId(u32::try_from(i).unwrap_or(u32::MAX));
            if is_state_value_ty(&fact.ty) {
                cls_fixed_state[i] = true;
                cls_state_ty[i] = Some(&fact.ty);
            } else if is_concrete_non_state(&fact.ty) && !idx.is_lambda_capture_val(m, vid) {
                cls_concrete_non_state[i] = true;
            }
        }
        mark_initial_non_token_origins(m, &cls_fixed_state, &mut cls_concrete_non_state);
        let state = cls_fixed_state.to_vec();
        let mut summaries = Vec::new();
        summaries.resize_with(idx.callables.len(), CallableSummary::default);
        let scc_poly_violations = vec![Vec::new(); idx.sccs.components.len()];
        let mut region_sums = Vec::new();
        region_sums.resize_with(m.regions.len(), RegionStateSummary::default);
        Self {
            m,
            idx,
            uf_parent,
            uf_rank: vec![0u8; v_len],
            cls_fixed_state,
            cls_state_ty,
            cls_concrete_non_state,
            cls_violation: vec![None; v_len],
            state,
            val_poly_slot: vec![u32::MAX; v_len],
            summaries,
            scc_poly_violations,
            region_sums,
            poly_rep: Vec::new(),
            root_poly: vec![(0, u32::MAX); v_len],
            stamp: 0,
        }
    }

    pub(super) fn solve_all(&mut self) -> Result<(), ZirError> {
        let scc_count = self.idx.sccs.components.len();
        for scc_idx in 0..scc_count {
            self.solve_scc(scc_idx)?;
        }
        for cid in 0..self.idx.callables.len() {
            self.check_escaping_lambda_state(cid)?;
        }
        self.check_non_token_origins()
    }

    pub(super) fn find(&mut self, v: ValueId) -> usize {
        let mut cur = v.index();
        while self.uf_parent[cur] as usize != cur {
            cur = self.uf_parent[cur] as usize;
        }
        let root = cur;
        let root_u32 = u32::try_from(root).unwrap_or(u32::MAX);
        cur = v.index();
        while self.uf_parent[cur] as usize != root {
            let next = self.uf_parent[cur] as usize;
            self.uf_parent[cur] = root_u32;
            cur = next;
        }
        root
    }

    fn union(&mut self, a: ValueId, b: ValueId) {
        let mut ra = self.find(a);
        let mut rb = self.find(b);
        if ra == rb {
            return;
        }
        if self.uf_rank[ra] < self.uf_rank[rb] {
            std::mem::swap(&mut ra, &mut rb);
        }
        self.uf_parent[rb] = u32::try_from(ra).unwrap_or(u32::MAX);
        if self.uf_rank[ra] == self.uf_rank[rb] {
            self.uf_rank[ra] = self.uf_rank[ra].saturating_add(1);
        }
        self.cls_fixed_state[ra] |= self.cls_fixed_state[rb];
        self.cls_concrete_non_state[ra] |= self.cls_concrete_non_state[rb];
        if self.cls_violation[ra].is_none() {
            self.cls_violation[ra] = self.cls_violation[rb];
        }
        self.merge_state_ty(ra, self.cls_state_ty[rb], b);
    }

    fn solve_scc(&mut self, scc_idx: usize) -> Result<(), ZirError> {
        let comp: Vec<usize> = self.idx.sccs.components[scc_idx]
            .iter()
            .map(|n| n.index())
            .collect();
        self.wire_scc_edges(scc_idx, &comp);
        self.materialize_and_check_scc(scc_idx, &comp)?;
        let mut poly_assign = self.assign_poly_slots(&comp);
        for &cid in &comp {
            for &(lam_reg, lam_nid, v) in &self.idx.callable_outer_lam_refs[cid] {
                if self.state[v.index()] {
                    return Err(port_err(lam_reg, lam_nid, v, MSG_LAM_OUTER));
                }
                let pk = self.val_poly_slot[v.index()];
                if pk != u32::MAX && poly_assign.violations[pk as usize].is_none() {
                    poly_assign.violations[pk as usize] = Some(PortViolation {
                        region: lam_reg,
                        node: lam_nid,
                        value: v,
                        reason: MSG_LAM_OUTER,
                    });
                }
            }
        }
        self.summarize_scc_regions(&comp, &mut poly_assign.violations)?;
        let mut scc_minted: Vec<SymId> = Vec::new();
        for &cid in &comp {
            let body = self.idx.callables[cid].body;
            for &tok in &self.region_sums[body.index()].fixed.consumed_outer {
                if let LinearToken::RootPort(port) = tok {
                    scc_minted.push(port);
                }
            }
        }
        scc_minted.sort_unstable();
        scc_minted.dedup();
        // Call sites refuse callees minting > 1 port (`MSG_ROOT_MULTI`), so keeping <= 2
        // witnesses makes per-member copies and call-site replays `O(1)`.
        scc_minted.truncate(2);
        let recheck = !scc_minted.is_empty() && self.scc_has_internal_call(scc_idx, &comp);
        self.store_scc_summaries(scc_idx, &comp, poly_assign, scc_minted);
        // Member visit order affects which error fires first, never the rejected module set.
        if recheck {
            let mut viols = std::mem::take(&mut self.scc_poly_violations[scc_idx]);
            let res = self.summarize_scc_regions(&comp, &mut viols);
            self.scc_poly_violations[scc_idx] = viols;
            res?;
        }
        Ok(())
    }

    fn summarize_scc_regions(
        &mut self,
        comp: &[usize],
        poly_viols: &mut [Option<PortViolation>],
    ) -> Result<(), ZirError> {
        for &cid in comp {
            let reg_len = self.idx.callable_regions[cid].len();
            for ri in 0..reg_len {
                let rid = self.idx.callable_regions[cid][ri];
                let sum = summarize_region(
                    self.m,
                    &self.idx,
                    &self.summaries,
                    rid,
                    &self.state,
                    &self.val_poly_slot,
                    &mut self.region_sums,
                    poly_viols,
                )?;
                self.region_sums[rid.index()] = sum;
            }
        }
        Ok(())
    }

    fn wire_scc_edges(&mut self, scc_idx: usize, comp: &[usize]) {
        for &cid in comp {
            let info = self.idx.callables[cid];
            if let Some(lam_nid) = info.owner_lambda
                && let Some(&lam_val) = self.m.node_outputs(lam_nid).and_then(|o| o.first())
                && let Some(ZirType::Function { params, results }) =
                    self.m.edge_fact(lam_val).map(|f| &f.ty)
            {
                let breg = &self.m.regions.as_slice()[info.body.index()];
                for (&pv, pty) in breg.params.iter().take(info.call_param_count).zip(params) {
                    self.apply_ty_hint(pv, pty);
                }
                for (&rv, rty) in breg.results.iter().take(info.result_count).zip(results) {
                    self.apply_ty_hint(rv, rty);
                }
            }
            let reg_len = self.idx.callable_regions[cid].len();
            for ri in 0..reg_len {
                let rid = self.idx.callable_regions[cid][ri];
                self.wire_region_nodes(scc_idx, rid);
            }
        }
    }

    fn apply_ty_hint(&mut self, v: ValueId, ty: &'a ZirType) {
        if is_state_value_ty(ty) {
            self.mark_fixed_state(v, Some(ty));
        } else if is_concrete_non_state(ty) {
            self.mark_concrete_non_state(v);
        }
    }

    fn wire_region_nodes(&mut self, scc_idx: usize, rid: RegionId) {
        let reg = &self.m.regions.as_slice()[rid.index()];
        for &nid in &reg.nodes {
            let ins = self.m.node_inputs(nid).unwrap_or(&[]);
            let outs = self.m.node_outputs(nid).unwrap_or(&[]);
            match self.m.nodes.as_slice()[nid.index()].kind {
                NodeKind::LoadParam { index } => {
                    if let (Some(&pv), Some(&ov)) = (reg.params.get(index as usize), outs.first()) {
                        self.union_vals(pv, ov);
                    }
                }
                kind @ (NodeKind::Gamma { branches } | NodeKind::ParBool { branches, .. }) => {
                    let fwd = crate::par_fork_io::par_node_fwd_inputs(kind, ins);
                    for &br in self.m.gamma_branches(branches).unwrap_or(&[]) {
                        self.union_child_io(br, fwd, outs, (0, 0, false));
                    }
                }
                kind @ (NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. }) => {
                    let _ = crate::par_fork_io::try_for_each_par_or_dag_io_edge::<
                        std::convert::Infallible,
                    >(self.m, kind, ins, outs, |a, b| {
                        self.union_vals(a, b);
                        Ok(())
                    });
                }
                NodeKind::Theta { body } => self.union_child_io(body, ins, outs, (0, 1, true)),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    self.union_child_io(body, ins, outs, (0, 0, false));
                    let arms = self.m.else_arms(arms).unwrap_or(&[]);
                    for hr in arms.iter().map(|a| a.handler).chain(default_arm) {
                        self.union_child_io(hr, ins, outs, (1, 0, false));
                    }
                }
                NodeKind::Lambda {
                    body, param_count, ..
                } => {
                    let breg = &self.m.regions.as_slice()[body.index()];
                    let off = param_count as usize;
                    for (i, &cap) in ins.iter().enumerate() {
                        if let Some(&pv) = breg.params.get(off + i)
                            && self.state[pv.index()]
                            && self
                                .m
                                .edge_fact(cap)
                                .is_some_and(|f| f.ty == ZirType::Unknown)
                        {
                            self.mark_fixed_state(cap, None);
                        }
                    }
                }
                NodeKind::Apply { target } => self.wire_apply(scc_idx, target, ins, outs),
                _ => {}
            }
        }
    }

    fn union_vals(&mut self, a: ValueId, b: ValueId) {
        self.union(a, b);
    }

    fn union_child_io(
        &mut self,
        child: RegionId,
        fwd: &[ValueId],
        outs: &[ValueId],
        cfg: (usize, usize, bool),
    ) {
        let (p_off, r_off, back) = cfg;
        let creg = &self.m.regions.as_slice()[child.index()];
        for (i, &fv) in fwd.iter().enumerate() {
            if let Some(&pv) = creg.params.get(p_off + i) {
                if back
                    && is_root_unit_const(self.m, fv)
                    && self
                        .m
                        .edge_fact(pv)
                        .is_some_and(|f| f.ty == ZirType::Unknown)
                {
                    continue;
                }
                self.union_vals(fv, pv);
            }
        }
        for (j, &rv) in creg.results.get(r_off..).unwrap_or(&[]).iter().enumerate() {
            if let Some(&ov) = outs.get(j) {
                self.union_vals(rv, ov);
            }
            if back && let Some(&pv) = creg.params.get(j) {
                self.union_vals(rv, pv);
            }
        }
    }

    fn wire_apply(
        &mut self,
        scc_idx: usize,
        target: ApplyTarget,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        let args = if matches!(target, ApplyTarget::Indirect) {
            ins.get(1..).unwrap_or(&[])
        } else {
            ins
        };
        if let Some(callee_cid) = self.idx.resolve_apply_callable(self.m, target, ins) {
            if self.idx.sccs.component_of[callee_cid] as usize == scc_idx {
                let cinfo = self.idx.callables[callee_cid];
                let creg = &self.m.regions.as_slice()[cinfo.body.index()];
                for (&arg, &pv) in args
                    .iter()
                    .zip(creg.params.iter().take(cinfo.call_param_count))
                {
                    self.union(arg, pv);
                }
                for (&rv, &ov) in creg.results.iter().take(cinfo.result_count).zip(outs) {
                    self.union(rv, ov);
                }
            } else {
                self.instantiate_summary(callee_cid, args, outs);
            }
            if matches!(target, ApplyTarget::Indirect)
                && let Some(&callee_val) = ins.first()
                && let Some(ZirType::Function { params, results }) =
                    self.m.edge_fact(callee_val).map(|f| &f.ty)
            {
                for (&arg, pty) in args.iter().zip(params) {
                    self.apply_ty_hint(arg, pty);
                }
                for (&out, rty) in outs.iter().zip(results) {
                    self.apply_ty_hint(out, rty);
                }
            }
        } else if matches!(target, ApplyTarget::Indirect) {
            if let Some(&cv) = ins.first() {
                self.mark_concrete_non_state(cv);
            }
            let fn_sig = ins
                .first()
                .and_then(|&cv| match self.m.edge_fact(cv).map(|f| &f.ty) {
                    Some(ZirType::Function { params, results }) => {
                        Some((params.as_slice(), results.as_slice()))
                    }
                    _ => None,
                });
            for (i, &arg) in args.iter().enumerate() {
                if let Some(pty) = fn_sig.and_then(|(ps, _)| ps.get(i))
                    && is_state_value_ty(pty)
                {
                    self.mark_fixed_state(arg, Some(pty));
                } else {
                    self.mark_concrete_non_state(arg);
                }
            }
            for (j, &out) in outs.iter().enumerate() {
                if let Some(rty) = fn_sig.and_then(|(_, rs)| rs.get(j))
                    && is_state_value_ty(rty)
                {
                    self.mark_fixed_state(out, Some(rty));
                } else {
                    self.mark_concrete_non_state(out);
                }
            }
        }
    }

    fn instantiate_summary(&mut self, callee_cid: usize, args: &[ValueId], outs: &[ValueId]) {
        let callee_scc = self.idx.sccs.component_of[callee_cid] as usize;
        let poly_len = self.scc_poly_violations[callee_scc].len();
        if self.poly_rep.len() < poly_len {
            self.poly_rep.resize(poly_len, (0, ValueId(0)));
        }
        self.stamp += 1;
        let cur_stamp = self.stamp;
        let p_len = self.summaries[callee_cid].param_slots.len().min(args.len());
        for i in 0..p_len {
            let slot = self.summaries[callee_cid].param_slots[i];
            self.bind_summary_slot(callee_scc, args[i], slot, cur_stamp);
        }
        let r_len = self.summaries[callee_cid]
            .result_slots
            .len()
            .min(outs.len());
        for j in 0..r_len {
            let slot = self.summaries[callee_cid].result_slots[j];
            self.bind_summary_slot(callee_scc, outs[j], slot, cur_stamp);
        }
    }

    fn bind_summary_slot(
        &mut self,
        callee_scc: usize,
        v: ValueId,
        slot: SlotClass<'a>,
        cur_stamp: u64,
    ) {
        match slot {
            SlotClass::FixedState(ty) => self.mark_fixed_state(v, ty),
            SlotClass::ConcreteNonState => self.mark_concrete_non_state(v),
            SlotClass::Poly(k) => {
                let ki = k as usize;
                if self.poly_rep[ki].0 == cur_stamp {
                    let rep = self.poly_rep[ki].1;
                    self.union(rep, v);
                } else {
                    self.poly_rep[ki] = (cur_stamp, v);
                }
                if let Some(viol) = self.scc_poly_violations[callee_scc][ki] {
                    self.attach_violation(v, viol);
                }
            }
        }
    }
}
