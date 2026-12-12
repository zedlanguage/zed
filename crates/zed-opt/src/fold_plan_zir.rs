//! Extraction and ZIR lowering helpers for canonical [`FoldPlan`]s over
//! `Theta` reduction loops in a [`ZirModule`].
//!
//! A loop-carried slot `k` of a pure `Theta` node is a reduction accumulator
//! when the body's next value for slot `k` is a pure binary monoid `Prim` in
//! the loop body whose one operand is the slot's body parameter and whose other
//! operand is independent of it (both the parameter and the updated value each
//! have a single use in the module), and all four edges (`init`, `param`,
//! `other`, `next`) carry `Purity::Pure` and the same concrete non-union fold
//! carrier.
//!
//! Extraction preserves loop semantics: a sequential loop is a left-to-right
//! fold, so reassociating policies are selected only for exact associative
//! combiners, or for commutative IEEE combiners under an explicit
//! [`Determinism::Nondeterministic`] opt-in. All other loops keep
//! [`crate::FoldPolicy::LeftToRight`]. Analysis runs in `O(V + E)`.

use zed_hash::{Digest, Domain, Hasher};
use zed_zir::{
    ApplyTarget, NodeId, NodeKind, Purity, RegionId, ValueId, ZirModule, validate::validate_module,
};

use crate::OptError;
use crate::fold_plan::{
    AccumulatorSide, Determinism, FoldCarrier, FoldPlan, PolicyRequest, classify_monoid,
};
use crate::fold_plan_zir_map::{init_is_identity, producer};

pub use crate::fold_plan_zir_map::{
    carrier_of, const_matches_identity, emit_identity_const, loop_policy, monoid_op_of, prim_op_of,
};

/// One reduction accumulator recognized inside a `Theta` loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExtractedFold {
    /// The `Theta` node owning the loop.
    pub theta: NodeId,
    /// Loop-carried slot index of the accumulator.
    pub slot: u32,
    /// Body `Prim` node computing the next accumulator.
    pub update: NodeId,
    /// Initial carried value entering the loop.
    pub init: ValueId,
    /// Canonical plan.
    pub plan: FoldPlan,
    /// Deterministic plan digest (independent of node and value numbering).
    pub digest: Digest,
}

/// Computes a deterministic framed BLAKE3 digest (`Domain::Zir`) over a slice of
/// extracted fold plans (independent of node and value numbering).
#[must_use]
pub fn module_fold_digest(folds: &[ExtractedFold]) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(0xF1);
    h.write_u64(u64::try_from(folds.len()).unwrap_or(u64::MAX));
    for fold in folds {
        h.write_u32(fold.slot);
        h.write_digest(fold.digest);
    }
    h.finish()
}

/// Counts every semantic use of every value across node inputs, `LoadParam`
/// reads, and region results in `O(V + E)`.
///
/// `NodeKind::Return` inputs are skipped because ZIR validation requires them
/// to duplicate their enclosing region's `results` slice.
fn use_counts(module: &ZirModule) -> Vec<u32> {
    let mut counts = vec![0u32; module.values.len()];
    let mut bump = |v: ValueId| {
        if let Some(c) = counts.get_mut(v.0 as usize) {
            *c = c.saturating_add(1);
        }
    };
    for (nid, node) in module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Return => continue,
            NodeKind::LoadParam { index } => {
                module
                    .regions
                    .get(node.region)
                    .and_then(|r| r.params.get(index as usize))
                    .copied()
                    .into_iter()
                    .for_each(&mut bump);
            }
            _ => {
                module
                    .node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .copied()
                    .for_each(&mut bump);
            }
        }
    }
    for (_, region) in module.regions.iter_enumerated() {
        region.results.iter().copied().for_each(&mut bump);
    }
    counts
}

/// Computes per-region purity (`true` iff no `PortCall`, indirect `Apply`, or
/// effectful output lives inside the region or any directly executed child
/// `Gamma`/`Theta`/`ElseHandle`/`Apply(Direct)`).
fn compute_region_purity(module: &ZirModule) -> Vec<bool> {
    let n = module.regions.len();
    let mut pure = vec![true; n];
    let mut parents: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (nid, node) in module.nodes.iter_enumerated() {
        let r_idx = node.region.0 as usize;
        if r_idx >= n {
            continue;
        }
        if matches!(
            node.kind,
            NodeKind::PortCall { .. }
                | NodeKind::Apply {
                    target: ApplyTarget::Indirect
                }
        ) || module.node_outputs(nid).unwrap_or(&[]).iter().any(|&v| {
            module
                .edge_fact(v)
                .is_some_and(|f| f.purity != Purity::Pure)
        }) {
            pure[r_idx] = false;
        }
        record_executed_children(module, r_idx, node.kind, &mut parents);
    }
    let mut stack: Vec<usize> = pure
        .iter()
        .enumerate()
        .filter_map(|(i, &p)| (!p).then_some(i))
        .collect();
    while let Some(cur) = stack.pop() {
        for &p in &parents[cur] {
            if pure[p] {
                pure[p] = false;
                stack.push(p);
            }
        }
    }
    pure
}

fn record_executed_children(
    module: &ZirModule,
    parent: usize,
    kind: NodeKind,
    parents: &mut [Vec<usize>],
) {
    let mut link = |child: RegionId| {
        if let Some(list) = parents.get_mut(child.0 as usize) {
            list.push(parent);
        }
    };
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &b in module.gamma_branches(branches).unwrap_or(&[]) {
                link(b);
            }
        }
        NodeKind::Theta { body } => link(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            link(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                link(arm.handler);
            }
            if let Some(def) = default_arm {
                link(def);
            }
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            module.funcs.get(fid).into_iter().for_each(|f| link(f.body));
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        }
        | NodeKind::Lambda { .. }
        | NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

/// Checks that `param`, `other`, `next`, and `init` all carry `Purity::Pure`
/// and agree on the same concrete non-union [`FoldCarrier`] (rejecting `Unknown`).
fn unified_carrier(
    module: &ZirModule,
    param: ValueId,
    other: ValueId,
    next: ValueId,
    init: ValueId,
) -> Option<FoldCarrier> {
    let concrete = |v: ValueId| -> Option<FoldCarrier> {
        let fact = module.edge_fact(v)?;
        if fact.purity != Purity::Pure {
            return None;
        }
        carrier_of(&fact.ty)
    };
    let carrier = concrete(param)?;
    if concrete(other)? != carrier || concrete(next)? != carrier || concrete(init)? != carrier {
        return None;
    }
    Some(carrier)
}

struct SlotCtx<'a> {
    module: &'a ZirModule,
    counts: &'a [u32],
    determinism: Determinism,
}

fn analyze_slot(
    ctx: &SlotCtx<'_>,
    theta: NodeId,
    body: RegionId,
    slot: usize,
    param: ValueId,
    next: ValueId,
    init: ValueId,
) -> Option<ExtractedFold> {
    let module = ctx.module;
    if ctx.counts.get(param.0 as usize).copied() != Some(1)
        || ctx.counts.get(next.0 as usize).copied() != Some(1)
    {
        return None;
    }
    let update = producer(module, next)?;
    let node = module.nodes.get(update)?;
    if node.region != body {
        return None;
    }
    let NodeKind::Prim(prim) = node.kind else {
        return None;
    };
    let (side, other) = match module.node_inputs(update)? {
        [a, b] if *a == param && *b != param => (AccumulatorSide::Left, *b),
        [a, b] if *b == param && *a != param => (AccumulatorSide::Right, *a),
        _ => return None,
    };
    let op = monoid_op_of(prim)?;
    let carrier = unified_carrier(module, param, other, next, init)?;
    let spec = classify_monoid(op, carrier).ok()?;
    let policy = loop_policy(&spec, ctx.determinism);
    let plan = FoldPlan::from_spec(spec, PolicyRequest::Explicit(policy), ctx.determinism)
        .ok()?
        .with_shape(side, init_is_identity(module, init, spec.identity));
    Some(ExtractedFold {
        theta,
        slot: u32::try_from(slot).ok()?,
        update,
        init,
        plan,
        digest: plan.digest(),
    })
}

/// Extracts every pure reduction accumulator from every pure `Theta` loop in
/// `module`, in ascending `(theta, slot)` order.
pub fn extract_fold_plans(
    module: &ZirModule,
    determinism: Determinism,
) -> Result<Vec<ExtractedFold>, OptError> {
    validate_module(module)?;
    let counts = use_counts(module);
    let region_pure = compute_region_purity(module);
    let ctx = SlotCtx {
        module,
        counts: &counts,
        determinism,
    };
    let mut out = Vec::new();
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::Theta { body } = node.kind else {
            continue;
        };
        if !region_pure.get(body.0 as usize).copied().unwrap_or(false) {
            continue;
        }
        let region = module.regions.get(body);
        let params = region.map_or(&[][..], |r| r.params.as_slice());
        let nexts = region.map_or(&[][..], |r| r.results.get(1..).unwrap_or(&[]));
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let slots = params.iter().zip(inputs).zip(nexts).enumerate();
        for (slot, ((&param, &init), &next)) in slots {
            out.extend(analyze_slot(&ctx, nid, body, slot, param, next, init));
        }
    }
    Ok(out)
}
