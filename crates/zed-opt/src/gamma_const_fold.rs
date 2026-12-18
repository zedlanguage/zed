//! Strictly iterative `O(|V| + |E|)` dominator-scoped path-sensitive
//! constant/tag propagation and dead `Gamma` arm folding.
//!
//! 1. Folds `NodeKind::Gamma` nodes whose scrutinee is a compile-time constant
//!    (`Bool` / `Int` / single-arm) directly into the taken arm via
//!    `crate::laws::clone::inline_region_into` and dense compaction.
//! 2. Inside each remaining `Gamma` arm, refines dominating predicates
//!    (`Eq(x, const)`, `Ne(x, const)`, `AtomIs(x, tag)`, `Bool` conditions,
//!    `Not`, `And`, `Or`, and multi-arm `Int` switches) into scoped path facts
//!    so nested redundant `Gamma`s, `AtomIs` checks, and constant comparisons
//!    collapse completely.
//! 3. Strictly skips `@cryptosafe` functions and `ParBool { full_scan: true }`
//!    regions, preserving Perceus RC balance and [`validate_module`].

#![forbid(unsafe_code)]

mod env;
#[cfg(test)]
mod tests;

use zed_zir::{
    NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ZirError, ZirModule, validate_module,
};

use self::env::{
    ArmFact, KnownFact, ScopedEnv, const_to_fact, eval_prim_with_env, extract_gamma_arm_facts,
    static_gamma_arm,
};
use crate::laws::clone::{inline_region_into, node_span};
use crate::laws::compact::compact_module;
use crate::laws::index::{ModuleIndex, RewriteBatch};

/// Bounded fixpoint rounds to fold newly exposed inner `Gamma`s after arm inlining.
const MAX_FOLD_ROUNDS: usize = 4;

/// Summary metrics returned by [`fold_gamma_constants`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GammaConstFoldReport {
    /// Number of constant-scrutinee `Gamma` nodes folded into their taken arm.
    pub gammas_folded: usize,
    /// Number of predicates, comparisons, and tag checks folded to constants.
    pub preds_folded: usize,
    /// Number of dominating path facts applied inside `Gamma` arms.
    pub path_facts_applied: usize,
    /// Number of `Gamma` nodes skipped due to `@cryptosafe` constant-time rules.
    pub cryptosafe_skipped: usize,
}

impl GammaConstFoldReport {
    /// Returns `true` when at least one `Gamma` or predicate was folded.
    #[must_use]
    pub const fn changed(&self) -> bool {
        self.gammas_folded > 0 || self.preds_folded > 0
    }
}

enum WorkItem {
    EnterRegion {
        rid: RegionId,
        crypto: bool,
        arm_facts: Vec<ArmFact>,
        cap_pairs: Vec<(ValueId, ValueId)>,
    },
    ExitScope {
        mark: usize,
    },
}

/// Runs dominator-scoped path-sensitive constant/tag propagation and dead
/// `Gamma` arm folding in strictly iterative `O(|V| + |E|)` time.
///
/// # Errors
/// Returns [`ZirError`] if the input or compacted output module fails
/// [`validate_module`].
pub fn fold_gamma_constants(module: &mut ZirModule) -> Result<GammaConstFoldReport, ZirError> {
    validate_module(module)?;
    let report = fold_gamma_constants_validated(module);
    if report.changed() {
        validate_module(module)?;
    }
    Ok(report)
}

/// Runs [`fold_gamma_constants`] on an already-validated [`ZirModule`].
pub fn fold_gamma_constants_validated(module: &mut ZirModule) -> GammaConstFoldReport {
    let mut total = GammaConstFoldReport::default();
    for _ in 0..MAX_FOLD_ROUNDS {
        let mut round = GammaConstFoldReport::default();
        let idx = ModuleIndex::build(module);
        let mut batch = RewriteBatch::new(module, usize::MAX);
        run_single_round(module, &idx, &mut batch, &mut round);
        total.cryptosafe_skipped += round.cryptosafe_skipped;
        total.path_facts_applied += round.path_facts_applied;
        if !round.changed() {
            break;
        }
        total.gammas_folded += round.gammas_folded;
        total.preds_folded += round.preds_folded;
        let Ok(compacted) = compact_module(module, &mut batch) else {
            break;
        };
        *module = compacted;
    }
    total
}

fn run_single_round(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    report: &mut GammaConstFoldReport,
) {
    let mut env = ScopedEnv::default();
    let func_entries: Vec<(RegionId, bool)> = module
        .funcs
        .iter_enumerated()
        .map(|(fid, f)| (f.body, module.is_cryptosafe_func(fid)))
        .collect();
    let mut stack: Vec<WorkItem> = Vec::with_capacity(module.regions.len() * 2);
    for (body, crypto) in func_entries.into_iter().rev() {
        stack.push(WorkItem::EnterRegion {
            rid: body,
            crypto,
            arm_facts: Vec::new(),
            cap_pairs: Vec::new(),
        });
    }

    while let Some(item) = stack.pop() {
        match item {
            WorkItem::ExitScope { mark } => env.rollback(mark),
            WorkItem::EnterRegion {
                rid,
                crypto,
                arm_facts,
                cap_pairs,
            } => {
                let mark = env.mark();
                stack.push(WorkItem::ExitScope { mark });
                seed_arm_scope(&mut env, &arm_facts, &cap_pairs, report);
                visit_region_nodes(
                    module, idx, batch, &mut env, rid, crypto, &mut stack, report,
                );
            }
        }
    }
}

fn seed_arm_scope(
    env: &mut ScopedEnv,
    arm_facts: &[ArmFact],
    cap_pairs: &[(ValueId, ValueId)],
    report: &mut GammaConstFoldReport,
) {
    for &(outer, param) in cap_pairs {
        env.copy_from(outer, param);
    }
    for &fact in arm_facts {
        if env.apply_arm_fact(fact) {
            report.path_facts_applied += 1;
        }
        let target = match fact {
            ArmFact::Pos(v, _) | ArmFact::Neg(v, _) => v,
        };
        for &(outer, param) in cap_pairs {
            if outer == target {
                let mapped = match fact {
                    ArmFact::Pos(_, k) => ArmFact::Pos(param, k),
                    ArmFact::Neg(_, n) => ArmFact::Neg(param, n),
                };
                if env.apply_arm_fact(mapped) {
                    report.path_facts_applied += 1;
                }
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative region walker threads module, index, rewrite batch, scoped env, and DFS stack"
)]
fn visit_region_nodes(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    env: &mut ScopedEnv,
    rid: RegionId,
    crypto: bool,
    stack: &mut Vec<WorkItem>,
    report: &mut GammaConstFoldReport,
) {
    let nodes = module
        .regions
        .get(rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let mut children: Vec<WorkItem> = Vec::new();
    for nid in nodes {
        if batch.is_dead(nid) {
            continue;
        }
        let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        match kind {
            NodeKind::Const(cid) => {
                if let Some(cval) = module.const_val(cid)
                    && let Some(fact) = const_to_fact(cval)
                    && let Some(&out_v) = module.node_outputs(nid).and_then(|o| o.first())
                {
                    env.set_fact(out_v, fact);
                }
            }
            NodeKind::Prim(op) => {
                process_prim_node(module, batch, env, rid, nid, op, crypto, report);
            }
            NodeKind::Gamma { branches } => {
                process_gamma_node(
                    module,
                    idx,
                    batch,
                    env,
                    rid,
                    nid,
                    branches,
                    crypto,
                    &mut children,
                    report,
                );
            }
            _ => push_other_children(module, kind, crypto, &mut children),
        }
    }
    for child in children.into_iter().rev() {
        stack.push(child);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "primitive node folder threads module, batch, env, location, op, crypto flag, and report"
)]
fn process_prim_node(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    env: &mut ScopedEnv,
    rid: RegionId,
    nid: NodeId,
    op: PrimOp,
    crypto: bool,
    report: &mut GammaConstFoldReport,
) {
    let Some(&out_v) = module.node_outputs(nid).and_then(|o| o.first()) else {
        return;
    };
    if let PrimOp::AtomWrap(tag) = op {
        env.set_fact(out_v, KnownFact::AtomTag(tag));
        return;
    }
    if crypto {
        return;
    }
    let out_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
    if out_fact.purity != Purity::Pure {
        return;
    }
    let ins: Vec<ValueId> = module
        .node_inputs(nid)
        .unwrap_or(&[])
        .iter()
        .map(|&v| batch.resolve(v))
        .collect();
    let Some(folded) = eval_prim_with_env(module, env, op, &ins) else {
        return;
    };
    let span = node_span(module, nid);
    let (_, new_v) = batch.emit_const(module, rid, Some(nid), folded.clone(), out_fact, span);
    batch.substitute(out_v, new_v);
    batch.mark_dead(nid);
    if let Some(fact) = const_to_fact(&folded) {
        env.set_fact(out_v, fact);
        env.set_fact(new_v, fact);
    }
    report.preds_folded += 1;
}

#[expect(
    clippy::too_many_arguments,
    reason = "Gamma folder/refiner handles constant arm inlining and scoped child arm enqueuing"
)]
fn process_gamma_node(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    env: &ScopedEnv,
    rid: RegionId,
    nid: NodeId,
    branches: zed_zir::IdSpan,
    crypto: bool,
    children: &mut Vec<WorkItem>,
    report: &mut GammaConstFoldReport,
) {
    let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
    if crypto {
        report.cryptosafe_skipped += 1;
        for br in brs {
            children.push(WorkItem::EnterRegion {
                rid: br,
                crypto: true,
                arm_facts: Vec::new(),
                cap_pairs: Vec::new(),
            });
        }
        return;
    }
    let ins: Vec<ValueId> = module
        .node_inputs(nid)
        .unwrap_or(&[])
        .iter()
        .map(|&v| batch.resolve(v))
        .collect();
    let Some(&sel) = ins.first() else {
        return;
    };
    if let Some(arm_idx) = static_gamma_arm(env, sel, brs.len()) {
        let outs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let cap_args = &ins[1..];
        let mapped = inline_region_into(batch, module, idx, brs[arm_idx], rid, Some(nid), cap_args);
        if mapped.len() == outs.len() {
            for (old_o, new_o) in outs.into_iter().zip(mapped) {
                batch.substitute(old_o, new_o);
            }
            batch.mark_dead(nid);
            report.gammas_folded += 1;
            return;
        }
    }
    let arm_facts_all = extract_gamma_arm_facts(module, env, sel, brs.len());
    for (br, facts) in brs.into_iter().zip(arm_facts_all) {
        let params = module
            .regions
            .get(br)
            .map(|r| r.params.clone())
            .unwrap_or_default();
        let cap_pairs = ins[1..].iter().copied().zip(params).collect();
        children.push(WorkItem::EnterRegion {
            rid: br,
            crypto: false,
            arm_facts: facts,
            cap_pairs,
        });
    }
}

fn push_other_children(
    module: &ZirModule,
    kind: NodeKind,
    crypto: bool,
    children: &mut Vec<WorkItem>,
) {
    let mut push = |rid: RegionId, c: bool| {
        children.push(WorkItem::EnterRegion {
            rid,
            crypto: c,
            arm_facts: Vec::new(),
            cap_pairs: Vec::new(),
        });
    };
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => push(body, crypto),
        NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br, crypto);
            }
        }
        NodeKind::ParBool {
            full_scan,
            branches,
            ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br, crypto || full_scan);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            push(body, crypto);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                push(arm.handler, crypto);
            }
            if let Some(def) = default_arm {
                push(def, crypto);
            }
        }
        _ => {}
    }
}
