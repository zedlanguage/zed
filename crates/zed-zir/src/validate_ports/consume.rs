//! Iterative `O(n log n)` linear `mustConsume(by:, else:)` and `onAbort`
//! resource-token verification over [`ZirModule`] (`design/04-04 §4`,
//! `design/05-06 §4.1`, `R5-01a/port-types`).
//!
//! Guarantees that every value carrying a declared `mustConsume` resource tag
//! is consumed exactly once by an authorized consumer (or returned out of its
//! defining function) along every normal, `Gamma`, `Theta`, and `ElseHandle`
//! exit path. An optional `with onAbort(fn)` handler executes solely during
//! Step-2 abnormal stop-release unwinding and never satisfies normal exit.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use super::consume_ctrl::{
    ConsumeRegionSummary, Site, check_else, check_gamma, check_lambda, check_theta,
    collect_and_check_region_slots,
};
use super::consume_graph::{
    check_exit_returns, check_exposed_outputs, order_func_roots_callees_first,
    partition_region_vals, propagate_must_consume_tags,
};
use super::state_graph::{canon_val, compute_region_postorder};
use crate::ir::{ApplyTarget, NodeId, NodeKind, RegionId, ValueId, ZirModule};

/// Static contract for one linear `with mustConsume(by:, else:)` resource tag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MustConsumeSpec {
    /// Resource tag carried in [`crate::ZirType::State`] edges (e.g. `"StoreTxn"`).
    pub resource_tag: SymId,
    /// Closed non-empty list of authorized normal consumer symbols (`by: [f1, ..., fk]`).
    pub consumers: Vec<SymId>,
    /// Author's remediation message from `else: "..."` surfaced in `E_UNCONSUMED_RESOURCE`.
    pub else_msg: String,
    /// Optional Step-2 abnormal stop-release handler (`with onAbort(fn)`).
    ///
    /// Never satisfies normal scope drop; if not also listed in `consumers`,
    /// calling `on_abort` directly is rejected as an unauthorized consumer.
    pub on_abort: Option<SymId>,
}

/// Specific linearity or consumer-protocol violation detected by [`validate_must_consume`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConsumeViolationKind {
    /// `MustConsumeSpec` declared zero authorized consumers.
    EmptyConsumerSet,
    /// Resource token was dropped at region or function exit without calling an authorized consumer.
    UnconsumedAtExit,
    /// Resource token was consumed more than once on an executable path (or by both `ElseHandle` body and handler).
    DoubleConsumed,
    /// Resource token was passed to a function outside its closed `by: [...]` consumer set.
    UnauthorizedConsumer {
        /// Called function symbol (or `SymId(u32::MAX)` for indirect closure calls).
        called: SymId,
        /// `true` when `called` matches the type's Step-2-only `onAbort` handler.
        is_on_abort: bool,
    },
    /// Linear `mustConsume` token was captured by a `Lambda` closure.
    CapturedByLambda,
    /// Outer linear `mustConsume` token was consumed or returned inside a `Theta` loop body.
    LeakedInLoop,
    /// Branches of `Gamma` or arms of `ElseHandle` disagreed on consuming/moving a `mustConsume` token.
    BranchConsumptionMismatch,
    /// Linear `mustConsume` token was passed into a non-consumer primitive or port-call operand.
    PackedIntoPrimitive,
}

/// Structured violation emitted by [`validate_must_consume`] for `E_UNCONSUMED_RESOURCE`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumeViolation {
    /// Exact category of linear resource violation.
    pub kind: ConsumeViolationKind,
    /// Offending resource tag from [`MustConsumeSpec::resource_tag`].
    pub resource_tag: SymId,
    /// Enclosing RVSDG region where the violation occurred.
    pub region: RegionId,
    /// Offending node (or first node in `region` for exit drops).
    pub node: NodeId,
    /// Offending resource value handle.
    pub value: ValueId,
    /// Author's exact `else:` message from the matching [`MustConsumeSpec`].
    pub else_msg: String,
    /// Closed list of authorized consumer symbols for verified repair synthesis.
    pub consumers: Vec<SymId>,
    /// `true` iff the matching [`MustConsumeSpec`] declared `with onAbort(fn)`.
    pub has_on_abort: bool,
}

pub(super) struct ReadCtx<'a> {
    pub(super) m: &'a ZirModule,
    pub(super) specs: &'a [MustConsumeSpec],
    pub(super) consumer_sets: Vec<FastHashSet<SymId>>,
    pub(super) val_spec: Vec<Option<usize>>,
    pub(super) func_by_body: FastHashMap<RegionId, usize>,
}

impl ReadCtx<'_> {
    pub(super) fn spec_of(&self, vid: ValueId) -> Option<usize> {
        self.val_spec.get(vid.index()).copied().flatten()
    }

    pub(super) fn is_authorized_consumer(&self, spec_idx: usize, name: SymId) -> bool {
        self.consumer_sets[spec_idx].contains(&name)
    }

    pub(super) fn record(
        &self,
        out: &mut Vec<ConsumeViolation>,
        spec_idx: usize,
        kind: ConsumeViolationKind,
        region: RegionId,
        node: NodeId,
        value: ValueId,
    ) {
        let spec = &self.specs[spec_idx];
        out.push(ConsumeViolation {
            kind,
            resource_tag: spec.resource_tag,
            region,
            node,
            value,
            else_msg: spec.else_msg.clone(),
            consumers: spec.consumers.clone(),
            has_on_abort: spec.on_abort.is_some(),
        });
    }
}

/// Verifies linear single-consumption of every declared `mustConsume(by:, else:)`
/// resource token across all normal, `Gamma`, `Theta`, `Lambda`, and `ElseHandle`
/// paths in `module` in `O(n log n)` time and `O(V + E)` memory.
pub fn validate_must_consume(
    module: &ZirModule,
    specs: &[MustConsumeSpec],
) -> Result<(), Vec<ConsumeViolation>> {
    if specs.is_empty() {
        return Ok(());
    }
    if !crate::port_ops::module_ids_in_bounds(module) {
        return Err(vec![super::consume_graph::malformed_module_violation(
            &specs[0],
        )]);
    }
    let mut spec_by_tag = FastHashMap::default();
    let mut consumer_sets = Vec::with_capacity(specs.len());
    let mut violations = Vec::new();
    for (idx, spec) in specs.iter().enumerate() {
        let set: FastHashSet<_> = spec.consumers.iter().copied().collect();
        if set.is_empty() {
            violations.push(ConsumeViolation {
                kind: ConsumeViolationKind::EmptyConsumerSet,
                resource_tag: spec.resource_tag,
                region: RegionId(0),
                node: NodeId(0),
                value: ValueId(0),
                else_msg: spec.else_msg.clone(),
                consumers: Vec::new(),
                has_on_abort: spec.on_abort.is_some(),
            });
        } else {
            spec_by_tag.insert(spec.resource_tag, idx);
        }
        consumer_sets.push(set);
    }
    if spec_by_tag.is_empty() {
        return Err(violations);
    }

    let val_spec = propagate_must_consume_tags(module, &spec_by_tag, specs, &consumer_sets);
    if !val_spec.iter().any(Option::is_some) {
        return violations.is_empty().then_some(()).ok_or(violations);
    }

    let func_roots = order_func_roots_callees_first(module);
    let post = compute_region_postorder(module, &func_roots);
    let mut func_by_body = FastHashMap::default();
    for (fidx, fdef) in module.funcs.as_slice().iter().enumerate() {
        func_by_body.insert(fdef.body, fidx);
    }
    let mut summaries = Vec::new();
    summaries.resize_with(module.regions.len(), ConsumeRegionSummary::default);
    let ctx = ReadCtx {
        m: module,
        specs,
        consumer_sets,
        val_spec,
        func_by_body,
    };
    for rid in post {
        let sum = check_region(&ctx, &mut summaries, rid, &mut violations);
        summaries[rid.index()] = sum;
    }
    if violations.is_empty() {
        Ok(())
    } else {
        violations.sort_by_key(|v| (v.region.0, v.node.0, v.value.0, v.kind));
        Err(violations)
    }
}

fn check_region(
    ctx: &ReadCtx<'_>,
    summaries: &mut [ConsumeRegionSummary],
    rid: RegionId,
    violations: &mut Vec<ConsumeViolation>,
) -> ConsumeRegionSummary {
    let reg = &ctx.m.regions.as_slice()[rid.index()];
    let first_nid = reg.nodes.first().copied().unwrap_or(NodeId(0));
    let (mut consumed, mut returned) = (FastHashSet::default(), FastHashSet::default());

    for &nid in &reg.nodes {
        check_node(
            ctx,
            summaries,
            rid,
            nid,
            &mut consumed,
            &mut returned,
            violations,
        );
    }
    check_exit_returns(
        ctx,
        rid,
        first_nid,
        &reg.results,
        &consumed,
        &mut returned,
        violations,
    );
    check_unconsumed_at_exit(ctx, rid, first_nid, &consumed, &returned, violations);
    let ret_slot_specs = collect_and_check_region_slots(ctx, rid, violations);
    let (consumed_params, consumed_outer) =
        partition_region_vals(ctx.m, rid, &reg.params, consumed);
    let (returned_params, returned_outer) =
        partition_region_vals(ctx.m, rid, &reg.params, returned);
    ConsumeRegionSummary {
        consumed_outer,
        consumed_params,
        returned_outer,
        returned_params,
        ret_slot_specs,
    }
}

fn check_unconsumed_at_exit(
    ctx: &ReadCtx<'_>,
    rid: RegionId,
    first_nid: NodeId,
    consumed: &FastHashSet<ValueId>,
    returned: &FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let reg = &ctx.m.regions.as_slice()[rid.index()];
    for &nid in &reg.nodes {
        if matches!(
            ctx.m.nodes.as_slice()[nid.index()].kind,
            NodeKind::LoadParam { .. }
        ) {
            continue;
        }
        for &out in ctx.m.node_outputs(nid).unwrap_or(&[]) {
            if let Some(spec_idx) = ctx.spec_of(out)
                && !consumed.contains(&out)
                && !returned.contains(&out)
            {
                ctx.record(
                    violations,
                    spec_idx,
                    ConsumeViolationKind::UnconsumedAtExit,
                    rid,
                    nid,
                    out,
                );
            }
        }
    }
    if let Some(&fidx) = ctx.func_by_body.get(&rid) {
        let fname = ctx.m.funcs.as_slice()[fidx].name;
        for &pv in &reg.params {
            if let Some(spec_idx) = ctx.spec_of(pv)
                && !ctx.is_authorized_consumer(spec_idx, fname)
                && ctx.specs[spec_idx].on_abort != Some(fname)
                && !consumed.contains(&pv)
                && !returned.contains(&pv)
            {
                ctx.record(
                    violations,
                    spec_idx,
                    ConsumeViolationKind::UnconsumedAtExit,
                    rid,
                    first_nid,
                    pv,
                );
            }
        }
    }
}

fn check_node(
    ctx: &ReadCtx<'_>,
    summaries: &mut [ConsumeRegionSummary],
    rid: RegionId,
    nid: NodeId,
    consumed: &mut FastHashSet<ValueId>,
    returned: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let kind = ctx.m.nodes.as_slice()[nid.index()].kind;
    let ins = ctx.m.node_inputs(nid).unwrap_or(&[]);
    let site = Site { rid, nid };
    match kind {
        NodeKind::Apply { target } => {
            check_apply(ctx, summaries, rid, nid, target, ins, consumed, violations);
        }
        NodeKind::Gamma { branches } => {
            let fwd = crate::par_fork_io::par_node_fwd_inputs(kind, ins);
            check_gamma(ctx, summaries, site, branches, fwd, consumed, violations);
        }
        NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            super::par_fork_consume::check_par_or_dag_consume(
                ctx, summaries, site, kind, ins, consumed, violations,
            );
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            check_else(
                ctx,
                summaries,
                site,
                body,
                arms,
                default_arm,
                ins,
                consumed,
                violations,
            );
        }
        NodeKind::Theta { body } => {
            check_theta(ctx, summaries, site, body, ins, consumed, violations);
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => {
            check_lambda(
                ctx,
                summaries,
                site,
                body,
                param_count as usize,
                ins,
                violations,
            );
        }
        NodeKind::PortCall {
            op: crate::ir::PortOp::Sync,
            ..
        } => {
            super::consume_graph::check_port_sync_consume(ctx, rid, nid, ins, consumed, violations)
        }
        NodeKind::Prim(crate::ir::PrimOp::AtomIs(_) | crate::ir::PrimOp::IsAnyAtom) => {}
        NodeKind::Prim(_) | NodeKind::PortCall { .. } => {
            for &v in ins {
                if let Some(s) = ctx.spec_of(v) {
                    ctx.record(
                        violations,
                        s,
                        ConsumeViolationKind::PackedIntoPrimitive,
                        rid,
                        nid,
                        v,
                    );
                }
            }
        }
        NodeKind::Return => check_exit_returns(ctx, rid, nid, ins, consumed, returned, violations),
        NodeKind::Const(_) | NodeKind::LoadParam { .. } => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks Apply node inputs and exposed outputs against callee summaries"
)]
fn check_apply(
    ctx: &ReadCtx<'_>,
    summaries: &[ConsumeRegionSummary],
    rid: RegionId,
    nid: NodeId,
    target: ApplyTarget,
    ins: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let site = Site { rid, nid };
    if let ApplyTarget::Direct(callee) = target {
        let cbody = ctx.m.funcs.as_slice()[callee.index()].body;
        let outs = ctx.m.node_outputs(nid).unwrap_or(&[]);
        let fb = ins.first().copied().unwrap_or(ValueId(0));
        check_exposed_outputs(
            ctx,
            site,
            &summaries[cbody.index()].ret_slot_specs,
            outs,
            fb,
            violations,
        );
    }
    for (arg_idx, &v) in ins.iter().enumerate() {
        let Some(spec_idx) = ctx.spec_of(v) else {
            continue;
        };
        if !consumed.insert(canon_val(ctx.m, v)) {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::DoubleConsumed,
                rid,
                nid,
                v,
            );
            continue;
        }
        match target {
            ApplyTarget::Direct(callee) => {
                check_direct_apply_arg(
                    ctx, summaries, site, callee, arg_idx, spec_idx, v, violations,
                );
            }
            ApplyTarget::Indirect => ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::UnauthorizedConsumer {
                    called: SymId(u32::MAX),
                    is_on_abort: false,
                },
                rid,
                nid,
                v,
            ),
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks one direct-Apply resource argument against authorized consumer set and callee summary"
)]
fn check_direct_apply_arg(
    ctx: &ReadCtx<'_>,
    summaries: &[ConsumeRegionSummary],
    site: Site,
    callee: crate::ir::FuncId,
    arg_idx: usize,
    spec_idx: usize,
    v: ValueId,
    violations: &mut Vec<ConsumeViolation>,
) {
    let cdef = &ctx.m.funcs.as_slice()[callee.index()];
    let cname = cdef.name;
    if ctx.is_authorized_consumer(spec_idx, cname) {
        return;
    }
    if ctx.specs[spec_idx].on_abort == Some(cname) {
        ctx.record(
            violations,
            spec_idx,
            ConsumeViolationKind::UnauthorizedConsumer {
                called: cname,
                is_on_abort: true,
            },
            site.rid,
            site.nid,
            v,
        );
        return;
    }
    let csum = &summaries[cdef.body.index()];
    if !csum.consumed_params.contains(&arg_idx) && !csum.returned_params.contains(&arg_idx) {
        ctx.record(
            violations,
            spec_idx,
            ConsumeViolationKind::UnauthorizedConsumer {
                called: cname,
                is_on_abort: false,
            },
            site.rid,
            site.nid,
            v,
        );
    }
}
