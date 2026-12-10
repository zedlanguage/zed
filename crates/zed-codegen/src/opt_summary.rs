//! Lightweight `O(V + E)` per-function optimization summary extraction (`A2`).
//!
//! Computes deterministic per-function [`OptStats`] (Perceus reuse sites,
//! contified lambdas, self-tail-calls lowered, elided bounds checks, and
//! unboxed scalars) without invoking Cranelift machine-code emission.

use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{ModuleRcPlan, NodeKind, RegionId, ZirModule};

use crate::CodegenError;
use crate::abi_map::ValRepr;
use crate::proof_opts::{ModuleOptPlan, OptStats, analyze_module_opts};
use crate::tail_call::tail_borrow::TailBorrowPlan;
use crate::tail_call::{analyze_func_tail_calls_with_plan, prepare_module_for_codegen};

/// Per-function optimization summary paired with its declaration span (`A2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FuncOptSummary {
    /// Interned top-level function name.
    pub name: SymId,
    /// Function declaration source span.
    pub span: Span,
    /// Per-function optimization counters.
    pub stats: OptStats,
}

/// Computes module-wide and per-function optimization counters in pure `O(V + E)`
/// time without invoking Cranelift machine-code emission (used by `A2` remarks).
pub fn summarize_func_opt_stats(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    enable_proof_opts: bool,
) -> Result<(OptStats, Vec<FuncOptSummary>), CodegenError> {
    let prepared = prepare_module_for_codegen(zir, rc)?;
    let p_zir = prepared.zir();
    let p_rc = prepared.rc();
    let mut opt_plan = analyze_module_opts(p_zir, p_rc, enable_proof_opts);
    opt_plan.stats.contified_lambdas = prepared.contify_stats().lambdas_contified;

    let tail_borrow = TailBorrowPlan::build(p_zir, p_rc);
    let mut funcs = Vec::with_capacity(p_zir.funcs.len());
    let mut total_tails = 0usize;
    for (fid, fdef) in p_zir.funcs.iter_enumerated() {
        let tail_plan = analyze_func_tail_calls_with_plan(
            p_zir,
            p_rc,
            &opt_plan,
            &tail_borrow,
            None,
            fid,
            fdef.body,
        );
        let tails = tail_plan.tail_call_count();
        total_tails += tails;
        let mut stats = collect_func_region_stats(p_zir, &opt_plan, fdef.body, tails);
        stats.contified_lambdas = prepared.contified_for_func(fid);
        funcs.push(FuncOptSummary {
            name: fdef.name,
            span: fdef.span,
            stats,
        });
    }
    opt_plan.stats.tail_calls_lowered = total_tails;
    Ok((opt_plan.stats, funcs))
}

pub(crate) fn collect_func_region_stats(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    root: RegionId,
    tail_calls_lowered: usize,
) -> OptStats {
    let mut stats = OptStats {
        tail_calls_lowered,
        ..OptStats::default()
    };
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if let Some(region) = zir.regions.get(rid) {
            for &vid in &region.params {
                stats.unboxed_scalars += usize::from(opt.repr(vid) != ValRepr::BoxedWord);
            }
            for &nid in &region.nodes {
                let info = opt.node(nid);
                stats.reuse_sites += usize::from(info.reuse_from.is_some());
                stats.elided_bounds_checks += usize::from(info.elide_bounds);
                stats.elided_div_zero_checks += usize::from(info.elide_div_zero);
                stats.elided_overflow_checks += usize::from(info.elide_overflow);
                stats.const_folded += usize::from(info.const_fold.is_some());
                stats.eliminated_branches += usize::from(info.static_gamma_branch.is_some());
                stats.dce_eliminated += usize::from(info.is_dead);
                stats.lvn_eliminated += usize::from(info.cse_alias.is_some());
                for &vid in zir.node_outputs(nid).unwrap_or(&[]) {
                    stats.unboxed_scalars += usize::from(opt.repr(vid) != ValRepr::BoxedWord);
                }
                if let Some(node) = zir.nodes.get(nid) {
                    push_child_regions(zir, node.kind, &mut stack);
                }
            }
        }
    }
    stats
}

fn push_child_regions(zir: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            for arm in zir.else_arms(arms).unwrap_or(&[]) {
                stack.push(arm.handler);
            }
            stack.extend(default_arm);
        }
        _ => {}
    }
}
