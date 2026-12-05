//! Compositional [`ExitSpec`] schema table, sentinel constant emission, and
//! iterative exit-tuple builders for RVSDG contification lowering.

use zed_ds::Id;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;

use crate::contify::{HostGroup, rid_idx, widen_with_sentinel};
use crate::contify_rewrite::Rewriter;
use crate::facts::{AliasClass, EdgeFact, ZirType};
use crate::ir::{ConstVal, RegionId, ValueId};

/// Compact handle into [`ExitTable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ExitId(pub(crate) u32);

/// Compositional exit contract describing what tuple a lowered region must yield.
#[derive(Clone, Debug)]
pub(crate) enum ExitSpec {
    /// Normal region exit yielding its original results directly.
    Direct { result_facts: Vec<EdgeFact> },
    /// Capturing exit for a `HostGroup` hosted at the current region.
    ///
    /// Tuple layout: `[outer_exit_vals (if has_direct_exit), tag?, slot_vals...]`.
    EnterGroup { group_id: u32, outer_exit: ExitId },
    /// Loop-body exit for a `ThetaLoop` `HostGroup`.
    ///
    /// Tuple layout inside `Gamma`/`ElseHandle`:
    /// `[outer_exit_vals..., continue_pred: Bool, state?, slot_vals...]`.
    /// Rotated at `ThetaBody.results` to:
    /// `[continue_pred: Bool, state?, slot_vals..., outer_exit_vals...]`.
    LoopBody { group_id: u32, outer_exit: ExitId },
}

/// Arena of [`ExitSpec`] contracts created during one module rewrite pass.
pub(crate) struct ExitTable {
    specs: Vec<ExitSpec>,
}

impl ExitTable {
    pub(crate) const fn new() -> Self {
        Self { specs: Vec::new() }
    }

    pub(crate) fn push(&mut self, spec: ExitSpec) -> ExitId {
        let id = u32::try_from(self.specs.len()).unwrap_or(u32::MAX);
        self.specs.push(spec);
        ExitId(id)
    }

    pub(crate) fn get(&self, id: ExitId) -> &ExitSpec {
        &self.specs[id.0 as usize]
    }

    pub(crate) fn is_direct(&self, id: ExitId) -> bool {
        matches!(self.get(id), ExitSpec::Direct { .. })
    }

    /// Computes the exact [`EdgeFact`] slice yielded by regions lowered under `id`.
    pub(crate) fn exit_facts(&self, id: ExitId, groups: &[HostGroup]) -> Vec<EdgeFact> {
        let mut chain = Vec::new();
        let mut cur = id;
        loop {
            match self.get(cur) {
                ExitSpec::Direct { result_facts } => {
                    let mut facts = result_facts.clone();
                    while let Some(wrapper) = chain.pop() {
                        facts = wrap_facts(wrapper, facts, groups);
                    }
                    return facts;
                }
                ExitSpec::EnterGroup {
                    group_id,
                    outer_exit,
                } => {
                    let g = &groups[*group_id as usize];
                    if !g.has_direct_exit {
                        let mut facts = Vec::new();
                        if let Some(tag_f) = enter_tag_fact(g) {
                            facts.push(tag_f);
                        }
                        facts.extend(g.slot_facts.iter().cloned());
                        while let Some(wrapper) = chain.pop() {
                            facts = wrap_facts(wrapper, facts, groups);
                        }
                        return facts;
                    }
                    chain.push(WrapStep::Enter(*group_id));
                    cur = *outer_exit;
                }
                ExitSpec::LoopBody {
                    group_id,
                    outer_exit,
                } => {
                    chain.push(WrapStep::Loop(*group_id));
                    cur = *outer_exit;
                }
            }
        }
    }

    /// Computes the widened outer exit facts carried alongside a `HostGroup`.
    pub(crate) fn widened_facts(&self, id: ExitId, groups: &[HostGroup]) -> Vec<EdgeFact> {
        self.exit_facts(id, groups)
            .into_iter()
            .map(widen_edge_fact)
            .collect()
    }
}

#[derive(Clone, Copy)]
enum WrapStep {
    Enter(u32),
    Loop(u32),
}

fn wrap_facts(step: WrapStep, outer_raw: Vec<EdgeFact>, groups: &[HostGroup]) -> Vec<EdgeFact> {
    let mut facts: Vec<EdgeFact> = outer_raw.into_iter().map(widen_edge_fact).collect();
    match step {
        WrapStep::Enter(gid) => {
            let g = &groups[gid as usize];
            if let Some(tag_f) = enter_tag_fact(g) {
                facts.push(tag_f);
            }
            facts.extend(g.slot_facts.iter().cloned());
        }
        WrapStep::Loop(gid) => {
            let g = &groups[gid as usize];
            facts.push(EdgeFact::typed(ZirType::Bool));
            if g.members.len() > 1 {
                facts.push(EdgeFact::typed(ZirType::Int));
            }
            facts.extend(g.slot_facts.iter().cloned());
        }
    }
    facts
}

/// Returns the tag [`EdgeFact`] for `EnterGroup`, or `None` when omitted (1 member, no direct exit).
pub(crate) fn enter_tag_fact(g: &HostGroup) -> Option<EdgeFact> {
    let arms = g.members.len() + usize::from(g.has_direct_exit);
    if arms <= 1 {
        None
    } else if arms == 2 {
        Some(EdgeFact::typed(ZirType::Bool))
    } else {
        Some(EdgeFact::typed(ZirType::Int))
    }
}

/// Widens `fact` with `Unit` sentinel when heap/mixed and clears `domain` for sentinels.
pub(crate) fn widen_edge_fact(fact: EdgeFact) -> EdgeFact {
    EdgeFact::typed(widen_with_sentinel(&fact.ty))
}

/// Remaps `AliasClass::Region(old)` to the rebuilt module's region handle.
pub(crate) fn remap_fact(
    fact: &EdgeFact,
    region_map: &[Option<RegionId>],
    fallback_region: RegionId,
) -> EdgeFact {
    let mut cloned = fact.clone();
    if let AliasClass::Region(old_r) = cloned.alias {
        let mapped = region_map
            .get(rid_idx(old_r))
            .copied()
            .flatten()
            .unwrap_or(fallback_region);
        cloned.alias = AliasClass::Region(mapped);
    }
    cloned
}

impl Rewriter<'_> {
    /// Emits a zero-allocation sentinel constant compatible with `fact`.
    pub(crate) fn emit_sentinel_const(
        &mut self,
        dst_region: RegionId,
        fact: &EdgeFact,
        span: Span,
    ) -> ValueId {
        let (val, c_fact) = match &fact.ty {
            ZirType::Unit => (ConstVal::Unit, EdgeFact::typed(ZirType::Unit)),
            ZirType::Bool => (ConstVal::Bool(false), EdgeFact::typed(ZirType::Bool)),
            ZirType::Int => (ConstVal::Int(Int::from(0)), EdgeFact::typed(ZirType::Int)),
            ZirType::F64 => (
                ConstVal::F64(CanonF64::new(0.0)),
                EdgeFact::typed(ZirType::F64),
            ),
            ZirType::F32 => (
                ConstVal::F32(CanonF32::new(0.0)),
                EdgeFact::typed(ZirType::F32),
            ),
            _ => (ConstVal::Unit, EdgeFact::typed(ZirType::Unit)),
        };
        self.emit_const(dst_region, val, c_fact, span)
    }

    fn emit_tag_const(
        &mut self,
        dst_region: RegionId,
        group_id: u32,
        tag_val: u32,
        span: Span,
    ) -> Option<ValueId> {
        let tf = enter_tag_fact(&self.planned.groups[group_id as usize])?;
        let val = if tf.ty == ZirType::Bool {
            ConstVal::Bool(tag_val != 0)
        } else {
            ConstVal::Int(Int::from(i64::from(tag_val)))
        };
        Some(self.emit_const(dst_region, val, tf, span))
    }

    /// Wraps a direct return `raw_vals` into the exit tuple required by `exit_id`.
    pub(crate) fn emit_exit_for_direct(
        &mut self,
        dst_region: RegionId,
        raw_vals: Vec<ValueId>,
        exit_id: ExitId,
        span: Span,
    ) -> Vec<ValueId> {
        let mut chain = Vec::new();
        let mut cur = exit_id;
        loop {
            match self.exits.get(cur) {
                ExitSpec::Direct { .. } => break,
                ExitSpec::EnterGroup {
                    group_id,
                    outer_exit,
                } => {
                    chain.push(WrapStep::Enter(*group_id));
                    cur = *outer_exit;
                }
                ExitSpec::LoopBody {
                    group_id,
                    outer_exit,
                } => {
                    chain.push(WrapStep::Loop(*group_id));
                    cur = *outer_exit;
                }
            }
        }
        self.wrap_direct_chain(dst_region, raw_vals, &chain, span)
    }

    /// Emits the exit tuple for a tail call targeting `(target_group, target_state)` with `real_args`.
    pub(crate) fn emit_exit_for_group_call(
        &mut self,
        dst_region: RegionId,
        target_group: u32,
        target_state: u32,
        real_args: &[ValueId],
        active_exit: ExitId,
        span: Span,
    ) -> Vec<ValueId> {
        let mut inner_wrappers = Vec::new();
        let mut cur = active_exit;
        let base_vals = loop {
            match *self.exits.get(cur) {
                ExitSpec::EnterGroup {
                    group_id,
                    outer_exit,
                } if group_id == target_group => {
                    break self.emit_enter_group_call(
                        dst_region,
                        group_id,
                        outer_exit,
                        target_state,
                        real_args,
                        span,
                    );
                }
                ExitSpec::LoopBody {
                    group_id,
                    outer_exit,
                } if group_id == target_group => {
                    break self.emit_loop_body_call(
                        dst_region,
                        group_id,
                        outer_exit,
                        target_state,
                        real_args,
                        span,
                    );
                }
                ExitSpec::EnterGroup {
                    group_id,
                    outer_exit,
                } => {
                    inner_wrappers.push(WrapStep::Enter(group_id));
                    cur = outer_exit;
                }
                ExitSpec::LoopBody {
                    group_id,
                    outer_exit,
                } => {
                    inner_wrappers.push(WrapStep::Loop(group_id));
                    cur = outer_exit;
                }
                ExitSpec::Direct { .. } => {
                    self.record_scope_err(ValueId(0), dst_region);
                    break Vec::new();
                }
            }
        };
        self.wrap_direct_chain(dst_region, base_vals, &inner_wrappers, span)
    }

    fn emit_enter_group_call(
        &mut self,
        dst_region: RegionId,
        group_id: u32,
        outer_exit: ExitId,
        target_state: u32,
        real_args: &[ValueId],
        span: Span,
    ) -> Vec<ValueId> {
        let has_direct = self.planned.groups[group_id as usize].has_direct_exit;
        let mut out = Vec::new();
        if has_direct {
            for f in self.exits.widened_facts(outer_exit, &self.planned.groups) {
                out.push(self.emit_sentinel_const(dst_region, &f, span));
            }
        }
        let tag_num = if has_direct {
            target_state + 1
        } else {
            target_state
        };
        if let Some(tv) = self.emit_tag_const(dst_region, group_id, tag_num, span) {
            out.push(tv);
        }
        self.append_padded_args(dst_region, group_id, real_args, span, &mut out);
        out
    }

    fn emit_loop_body_call(
        &mut self,
        dst_region: RegionId,
        group_id: u32,
        outer_exit: ExitId,
        target_state: u32,
        real_args: &[ValueId],
        span: Span,
    ) -> Vec<ValueId> {
        let multi = self.planned.groups[group_id as usize].members.len() > 1;
        let mut out = Vec::new();
        for f in self.exits.widened_facts(outer_exit, &self.planned.groups) {
            out.push(self.emit_sentinel_const(dst_region, &f, span));
        }
        out.push(self.emit_const(
            dst_region,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            span,
        ));
        if multi {
            out.push(self.emit_const(
                dst_region,
                ConstVal::Int(Int::from(i64::from(target_state))),
                EdgeFact::typed(ZirType::Int),
                span,
            ));
        }
        self.append_padded_args(dst_region, group_id, real_args, span, &mut out);
        out
    }

    fn wrap_direct_chain(
        &mut self,
        dst_region: RegionId,
        mut vals: Vec<ValueId>,
        wrappers_outer_last: &[WrapStep],
        span: Span,
    ) -> Vec<ValueId> {
        for &step in wrappers_outer_last.iter().rev() {
            match step {
                WrapStep::Enter(gid) => {
                    if let Some(tv) = self.emit_tag_const(dst_region, gid, 0, span) {
                        vals.push(tv);
                    }
                    let sfs = self.planned.groups[gid as usize].slot_facts.clone();
                    for sf in &sfs {
                        vals.push(self.emit_sentinel_const(dst_region, sf, span));
                    }
                }
                WrapStep::Loop(gid) => {
                    vals.push(self.emit_const(
                        dst_region,
                        ConstVal::Bool(false),
                        EdgeFact::typed(ZirType::Bool),
                        span,
                    ));
                    if self.planned.groups[gid as usize].members.len() > 1 {
                        vals.push(self.emit_const(
                            dst_region,
                            ConstVal::Int(Int::from(0)),
                            EdgeFact::typed(ZirType::Int),
                            span,
                        ));
                    }
                    let sfs = self.planned.groups[gid as usize].slot_facts.clone();
                    for sf in &sfs {
                        vals.push(self.emit_sentinel_const(dst_region, sf, span));
                    }
                }
            }
        }
        vals
    }

    fn append_padded_args(
        &mut self,
        dst_region: RegionId,
        group_id: u32,
        real_args: &[ValueId],
        span: Span,
        out: &mut Vec<ValueId>,
    ) {
        let sfs = self.planned.groups[group_id as usize].slot_facts.clone();
        for (idx, sf) in sfs.iter().enumerate() {
            if let Some(&arg) = real_args.get(idx) {
                out.push(arg);
            } else {
                out.push(self.emit_sentinel_const(dst_region, sf, span));
            }
        }
    }
}

/// Returns the `ValueId` index helper cleanly.
#[inline]
pub(crate) fn vid_idx(v: ValueId) -> usize {
    v.index()
}

/// Returns `true` when any result of `host_region`, member bodies, or group
/// tail calls has a `State`-bearing or `Unknown` type (unsafe for sentinels).
pub(crate) fn group_results_risky(
    module: &crate::ir::ZirModule,
    lambdas: &[crate::contify::LambdaInfo],
    host_region: RegionId,
    members: &[u32],
    calls: &[crate::contify::TailCallSite],
) -> bool {
    use crate::validate_ports::state_graph::type_has_state;

    let risky = |v: ValueId| {
        module
            .edge_fact(v)
            .is_none_or(|f| f.ty == ZirType::Unknown || type_has_state(&f.ty))
    };
    let host_risky = module
        .regions
        .get(host_region)
        .is_some_and(|r| r.results.iter().copied().any(risky));
    let body_risky = members.iter().any(|&m| {
        module
            .regions
            .get(lambdas[m as usize].body)
            .is_some_and(|r| r.results.iter().copied().any(risky))
    });
    let call_risky = calls.iter().any(|c| {
        module
            .node_outputs(c.apply_node)
            .unwrap_or(&[])
            .iter()
            .copied()
            .any(risky)
    });
    host_risky || body_risky || call_risky
}

/// Records one formal or call-site argument type into `(any_state, any_unk, all_eq)`.
pub(crate) fn record_slot_ty<'a>(
    ty: &'a ZirType,
    first_ty: &mut Option<&'a ZirType>,
    flags: &mut (bool, bool, bool),
) {
    use crate::validate_ports::state_graph::type_has_state;

    flags.0 |= type_has_state(ty);
    flags.1 |= *ty == ZirType::Unknown;
    match *first_ty {
        None => *first_ty = Some(ty),
        Some(prev) if prev != ty => flags.2 = false,
        Some(_) => {}
    }
}
