//! `O(V + E)` forward static ownership-cardinality, Perceus elision, and
//! non-escaping `StackLocal` analyzer backing [`crate::memory_plan`].
//!
//! Uses an `O(touched)` undo-log rollback across `Gamma` / `ElseHandle` branches
//! and `Theta` fixed-point iterations so outer-captured state never leaks across
//! sibling arms while preserving strict `O(V + E)` linear worst-case time.

#![forbid(unsafe_code)]

use zed_ds::{BitSet, DenseMap, Id};

use crate::ir::{FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};
use crate::memory_plan::{
    MemoryPlanSeedViolation, NodeElisionPlan, RegionElisionPlan, StaticCard, StaticMemoryPlan,
};
use crate::memory_plan_ops::{
    LiveState, build_external_root_mask, build_func_seed_tables, check_pre_reuse_dismantle,
    clamp_param_seed, escapes_container_elements, is_linear_cow_mutator, snapshot_input_cards,
    state_from_param_card, validate_observed_seeds,
};
use crate::rc_borrow::value_needs_rc;
use crate::rc_model::{ModuleRcPlan, NodeRcOps};
use crate::rc_plan::OwnershipMode;

pub(crate) struct Analyzer<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) rc: &'a ModuleRcPlan,
    pub(crate) live: Vec<LiveState>,
    pub(crate) undo: Vec<(usize, LiveState)>,
    pub(crate) value_card: Vec<StaticCard>,
    pub(crate) value_placement: Vec<crate::memory_plan::StaticPlacement>,
    pub(crate) node_elisions: Vec<NodeElisionPlan>,
    pub(crate) region_elisions: Vec<RegionElisionPlan>,
    pub(crate) func_return_cards: Vec<Vec<StaticCard>>,
    pub(crate) func_param_seeds: Vec<Vec<StaticCard>>,
    pub(crate) observed_call_cards: Vec<Option<Vec<StaticCard>>>,
    pub(crate) external_root_mask: BitSet,
    pub(crate) memoized_mask: BitSet,
    pub(crate) cryptosafe_mask: BitSet,
    pub(crate) stack_disqualified: BitSet,
    pub(crate) consumed_local: BitSet,
}

pub(crate) fn analyze_static_memory(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    param_seeds: &DenseMap<FuncId, Vec<StaticCard>>,
) -> StaticMemoryPlan {
    let mut a = Analyzer::new(module, rc, param_seeds, false);
    let has_explicit = !param_seeds.is_empty();
    for pass in 0..8 {
        let prev_rets = a.func_return_cards.clone();
        a.run_single_pass();
        let rets_changed = a.func_return_cards != prev_rets;
        let seeds_changed = a.refine_seeds_after_pass(pass == 0 && !has_explicit);
        if pass > 0 && !seeds_changed && !rets_changed {
            break;
        }
    }
    // Enforce soundness invariant: demote any seed still unsatisfied by call sites.
    if a.refine_seeds_after_pass(false) {
        a.run_single_pass();
    }
    a.finalize_placements_and_build()
}

pub(crate) fn analyze_and_verify_seeds(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    param_seeds: &DenseMap<FuncId, Vec<StaticCard>>,
) -> Result<StaticMemoryPlan, MemoryPlanSeedViolation> {
    let mut a = Analyzer::new(module, rc, param_seeds, true);
    for pass in 0..8 {
        let prev_rets = a.func_return_cards.clone();
        a.run_single_pass();
        if pass > 0 && a.func_return_cards == prev_rets {
            break;
        }
    }
    validate_observed_seeds(
        module,
        rc,
        &a.external_root_mask,
        param_seeds,
        &a.observed_call_cards,
    )?;
    Ok(a.finalize_placements_and_build())
}

impl<'a> Analyzer<'a> {
    fn new(
        module: &'a ZirModule,
        rc: &'a ModuleRcPlan,
        param_seeds: &DenseMap<FuncId, Vec<StaticCard>>,
        strict_seeds: bool,
    ) -> Self {
        let (nv, nn, nr, nf) = (
            module.values.len(),
            module.nodes.len(),
            module.regions.len(),
            module.funcs.len(),
        );
        let mut memoized_mask = BitSet::with_capacity(nf);
        for &fid in &module.memoized_funcs {
            if fid.index() < nf {
                memoized_mask.insert(fid.index());
            }
        }
        let mut cryptosafe_mask = BitSet::with_capacity(nf);
        for &fid in &module.cryptosafe_funcs {
            if fid.index() < nf {
                cryptosafe_mask.insert(fid.index());
            }
        }
        let external_root_mask = build_external_root_mask(module);
        let (func_param_seeds, func_return_cards) =
            build_func_seed_tables(module, rc, param_seeds, &external_root_mask, strict_seeds);
        Self {
            module,
            rc,
            live: vec![LiveState::scalar(); nv],
            undo: Vec::new(),
            value_card: vec![StaticCard::Scalar; nv],
            value_placement: vec![crate::memory_plan::StaticPlacement::Register; nv],
            node_elisions: vec![NodeElisionPlan::default(); nn],
            region_elisions: vec![RegionElisionPlan::default(); nr],
            func_return_cards,
            func_param_seeds,
            observed_call_cards: vec![None; nf],
            external_root_mask,
            memoized_mask,
            cryptosafe_mask,
            stack_disqualified: BitSet::with_capacity(nv),
            consumed_local: BitSet::with_capacity(nv),
        }
    }

    fn run_single_pass(&mut self) {
        self.reset_pass_state();
        for (fid, fdef) in self.module.funcs.iter_enumerated() {
            let in_crypto = self.cryptosafe_mask.contains(fid.index());
            let seeds = self.func_param_seeds[fid.index()].clone();
            let ret_cards = self.eval_region(fdef.body, &seeds, false, in_crypto, false);
            self.func_return_cards[fid.index()] = if self.memoized_mask.contains(fid.index()) {
                ret_cards
                    .into_iter()
                    .map(|c| {
                        if c.is_unique() {
                            StaticCard::KnownShared
                        } else {
                            c
                        }
                    })
                    .collect()
            } else {
                ret_cards
            };
        }
    }

    fn refine_seeds_after_pass(&mut self, allow_promote: bool) -> bool {
        let mut changed = false;
        for fi in 0..self.func_param_seeds.len() {
            let is_ext = self.external_root_mask.contains(fi);
            let obs = self.observed_call_cards[fi].as_deref();
            for (pi, seed) in self.func_param_seeds[fi].iter_mut().enumerate() {
                if matches!(*seed, StaticCard::Scalar | StaticCard::Borrowed) {
                    continue;
                }
                let next = if is_ext {
                    StaticCard::Dynamic
                } else if let Some(obs_args) = obs {
                    let oc = obs_args.get(pi).copied().unwrap_or(StaticCard::Dynamic);
                    if allow_promote && matches!(oc, StaticCard::Unique | StaticCard::KnownShared) {
                        oc
                    } else if *seed == oc {
                        *seed
                    } else {
                        StaticCard::Dynamic
                    }
                } else {
                    StaticCard::Dynamic
                };
                if next != *seed {
                    *seed = next;
                    changed = true;
                }
            }
        }
        changed
    }

    fn reset_pass_state(&mut self) {
        self.live.fill(LiveState::scalar());
        self.undo.clear();
        self.value_card.fill(StaticCard::Scalar);
        self.value_placement
            .fill(crate::memory_plan::StaticPlacement::Register);
        self.node_elisions.fill(NodeElisionPlan::default());
        self.region_elisions.fill(RegionElisionPlan::default());
        self.observed_call_cards.fill(None);
        let nv = self.module.values.len();
        self.stack_disqualified = BitSet::with_capacity(nv);
        self.consumed_local = BitSet::with_capacity(nv);
    }

    pub(crate) fn write_live(&mut self, vid: ValueId, st: LiveState) {
        let i = vid.index();
        if i < self.live.len() {
            self.undo.push((i, self.live[i]));
            self.live[i] = st;
        }
    }

    pub(crate) fn define_val(&mut self, vid: ValueId, st: LiveState) {
        self.write_live(vid, st);
        if vid.index() < self.value_card.len() {
            self.value_card[vid.index()] = st.card;
        }
    }

    pub(crate) fn rollback(
        &mut self,
        mark: usize,
        touched_outer: &mut Vec<usize>,
        cur_region: RegionId,
    ) {
        while self.undo.len() > mark {
            if let Some((idx, old)) = self.undo.pop() {
                let def_reg = u32::try_from(idx)
                    .ok()
                    .and_then(|raw| self.module.values.get(ValueId(raw)))
                    .map(|d| d.region);
                if def_reg != Some(cur_region) {
                    touched_outer.push(idx);
                }
                self.live[idx] = old;
            }
        }
    }

    pub(crate) fn is_outer_in_theta(&self, vid: ValueId, rid: RegionId, in_theta: bool) -> bool {
        in_theta && self.module.values.get(vid).is_some_and(|d| d.region != rid)
    }

    pub(crate) fn eval_region(
        &mut self,
        rid: RegionId,
        param_cards: &[StaticCard],
        in_par: bool,
        in_crypto: bool,
        in_theta: bool,
    ) -> Vec<StaticCard> {
        let Some(region) = self.module.regions.get(rid) else {
            return Vec::new();
        };
        let Some(rplan) = self.rc.region(rid) else {
            return vec![StaticCard::Dynamic; region.results.len()];
        };
        for (idx, &pvid) in region.params.iter().enumerate() {
            let needs_rc = value_needs_rc(self.module, pvid);
            let mode = rplan
                .param_modes
                .get(idx)
                .copied()
                .unwrap_or(OwnershipMode::Owned);
            let card = clamp_param_seed(needs_rc, mode, param_cards.get(idx).copied());
            self.define_val(pvid, state_from_param_card(card, in_par));
            if needs_rc {
                self.stack_disqualified.insert(pvid.index());
            }
        }
        let mut re = RegionElisionPlan::default();
        self.apply_rc_ops(
            rid,
            &rplan.entry_ops,
            &mut re.unique_entry_drop_mask,
            &mut re.shared_entry_drop_mask,
            in_par,
            in_theta,
        );
        for &nid in &rplan.node_order {
            self.eval_node(rid, nid, in_par, in_crypto, in_theta);
        }
        self.apply_rc_ops(
            rid,
            &rplan.exit_ops,
            &mut re.unique_exit_drop_mask,
            &mut re.shared_exit_drop_mask,
            in_par,
            in_theta,
        );
        if rid.index() < self.region_elisions.len() {
            self.region_elisions[rid.index()] = re;
        }
        self.collect_region_result_cards(rid, &region.results, in_par, in_theta)
    }

    fn collect_region_result_cards(
        &mut self,
        rid: RegionId,
        results: &[ValueId],
        in_par: bool,
        in_theta: bool,
    ) -> Vec<StaticCard> {
        results
            .iter()
            .map(|&rv| {
                self.stack_disqualified.insert(rv.index());
                let st = self
                    .live
                    .get(rv.index())
                    .copied()
                    .unwrap_or(LiveState::dynamic());
                if !value_needs_rc(self.module, rv) {
                    StaticCard::Scalar
                } else if st.is_provably_unique()
                    && !in_par
                    && !self.is_outer_in_theta(rv, rid, in_theta)
                {
                    StaticCard::Unique
                } else if st.is_provably_shared() {
                    StaticCard::KnownShared
                } else {
                    StaticCard::Dynamic
                }
            })
            .collect()
    }

    fn eval_node(
        &mut self,
        rid: RegionId,
        nid: NodeId,
        in_par: bool,
        in_crypto: bool,
        in_theta: bool,
    ) {
        let Some(node) = self.module.nodes.get(nid) else {
            return;
        };
        let nops: NodeRcOps = self.rc.node(nid).cloned().unwrap_or_default();
        let ins = self.module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outs = self.module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let mut el = check_pre_reuse_dismantle(
            self.module,
            &self.live,
            rid,
            nid,
            &nops.pre,
            in_par,
            in_theta,
        );
        self.apply_rc_ops(
            rid,
            &nops.pre,
            &mut el.unique_pre_drop_mask,
            &mut el.shared_pre_drop_mask,
            in_par,
            in_theta,
        );
        let cow_slot0_unique = !in_par
            && matches!(node.kind, NodeKind::Prim(op) if is_linear_cow_mutator(op))
            && ins.first().copied().is_some_and(|v0| {
                !self.is_outer_in_theta(v0, rid, in_theta)
                    && nops.input_modes.first().copied() == Some(OwnershipMode::Owned)
                    && self
                        .live
                        .get(v0.index())
                        .copied()
                        .is_some_and(LiveState::is_provably_unique)
                    && !ins[1..].contains(&v0)
            });
        el.elide_cow_check = cow_slot0_unique;
        let in_cards = snapshot_input_cards(
            self.module,
            &self.live,
            rid,
            &ins,
            &nops.input_modes,
            in_par,
            in_theta,
        );
        self.consume_owned_inputs(node.kind, &ins, &nops.input_modes);
        self.eval_node_outputs(
            rid,
            node.kind,
            &ins,
            &outs,
            &in_cards,
            cow_slot0_unique,
            in_par,
            in_crypto,
            in_theta,
        );
        self.apply_rc_ops(
            rid,
            &nops.post,
            &mut el.unique_post_drop_mask,
            &mut el.shared_post_drop_mask,
            in_par,
            in_theta,
        );
        if nid.index() < self.node_elisions.len() {
            self.node_elisions[nid.index()] = el;
        }
    }

    fn consume_owned_inputs(&mut self, kind: NodeKind, ins: &[ValueId], modes: &[OwnershipMode]) {
        let escapes_elements = escapes_container_elements(kind);
        for (idx, &v) in ins.iter().enumerate() {
            if !value_needs_rc(self.module, v) {
                continue;
            }
            let mode = modes.get(idx).copied().unwrap_or(OwnershipMode::Owned);
            if mode == OwnershipMode::Owned {
                let mut st = self
                    .live
                    .get(v.index())
                    .copied()
                    .unwrap_or(LiveState::dynamic());
                st.local_handles = st.local_handles.saturating_sub(1);
                st.escaped = true;
                st.exact_rc = 0;
                st.card = StaticCard::Dynamic;
                self.write_live(v, st);
                let linear_self =
                    idx == 0 && matches!(kind, NodeKind::Prim(op) if is_linear_cow_mutator(op));
                if (escapes_elements && !linear_self)
                    || matches!(
                        kind,
                        NodeKind::Apply { .. }
                            | NodeKind::PortCall { .. }
                            | NodeKind::Lambda { .. }
                    )
                {
                    self.stack_disqualified.insert(v.index());
                }
            } else if borrowed_input_may_retain(kind) {
                let mut st = self
                    .live
                    .get(v.index())
                    .copied()
                    .unwrap_or(LiveState::dynamic());
                st.escaped = true;
                st.exact_rc = 0;
                if st.card.is_unique() {
                    st.card = StaticCard::Dynamic;
                }
                self.write_live(v, st);
                self.stack_disqualified.insert(v.index());
            }
        }
    }
}

const fn borrowed_input_may_retain(kind: NodeKind) -> bool {
    match kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return => false,
        NodeKind::Prim(op) => !matches!(
            op,
            PrimOp::ArrayLen
                | PrimOp::ArrayGet
                | PrimOp::TupleGet(_)
                | PrimOp::RecordGet(_)
                | PrimOp::MapLen
                | PrimOp::MapGet
                | PrimOp::MapContains
                | PrimOp::SetLen
                | PrimOp::SetContains
                | PrimOp::BytesLen
                | PrimOp::BytesGet
                | PrimOp::StrLen
                | PrimOp::Eq
                | PrimOp::Ne
                | PrimOp::Lt
                | PrimOp::Le
                | PrimOp::Gt
                | PrimOp::Ge
                | PrimOp::AtomIs(_)
                | PrimOp::AtomTag
                | PrimOp::AtomPayload
        ),
        _ => true,
    }
}
