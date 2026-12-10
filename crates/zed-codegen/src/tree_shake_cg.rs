//! Defensive pre-lowering interprocedural IR tree-shaking, handle-remapping,
//! and module-preparation helpers for `zed-codegen` (`R9-04b/tree-shake-pipeline-cg`,
//! `design/05-04 §1.6`).
//!
//! Ensures Cranelift JIT and AOT lowering never emit CLIF or object symbols for
//! unreachable private/dead functions even when a caller bypasses `zed-stage`,
//! while preserving exact caller-side `FuncId` lookups, `FuelLimits`, and
//! `ShareRoots` compatibility for library, REPL, and `live_eval` modules.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_ds::Id;
use zed_zir::{
    AliasClass, ContifyDecision, ContifyPlan, ContifyStats, FuncId, ModuleRcPlan, NodeKind,
    RegionId, ShareRoots, TreeShakeRoots, TreeShakeStats, ZirModule, analyze_contification,
    apply_alias_facts, compute_reachable_funcs, contify_module_in_place, plan_module_rc,
    tree_shake_module, verify_rc_balance,
};

use crate::CodegenError;
use crate::abi_map::ValRepr;
use crate::proof_fold::domain_i128_bounds;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower_fuel::FuelLimits;
use crate::tail_call::FuncTailPlan;

/// Returns `true` when `root` can execute at least one call that is NOT a
/// lowered zero-frame tail call (self-loop, `return_call`, or `return_call_indirect`).
pub(crate) fn region_has_non_tail_calls(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    root: RegionId,
    tail_plan: &FuncTailPlan,
) -> bool {
    region_has_non_tail_calls_inner(zir, Some(opt), root, tail_plan)
}

pub(crate) fn region_has_non_tail_calls_unopt(
    zir: &ZirModule,
    root: RegionId,
    tail_plan: &FuncTailPlan,
) -> bool {
    region_has_non_tail_calls_inner(zir, None, root, tail_plan)
}

fn region_has_non_tail_calls_inner(
    zir: &ZirModule,
    opt: Option<&ModuleOptPlan>,
    root: RegionId,
    tail_plan: &FuncTailPlan,
) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for &nid in zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let nopt = opt.map(|o| o.node(nid)).unwrap_or_default();
            if nopt.is_dead || tail_plan.is_any_tail_apply(nid) {
                continue;
            }
            if let Some(node) = zir.nodes.get(nid) {
                match node.kind {
                    NodeKind::Apply { .. } => return true,
                    NodeKind::Gamma { branches } => {
                        let Some(brs) = zir.gamma_branches(branches) else {
                            return true;
                        };
                        let chosen = nopt.static_gamma_branch.and_then(|c| brs.get(c));
                        stack.extend_from_slice(chosen.map_or(brs, std::slice::from_ref));
                    }
                    kind => crate::ssa_lower_frame::push_child_regions(zir, kind, &mut stack),
                }
            }
        }
    }
    false
}

/// Contified and RC-verified [`ZirModule`] + [`ModuleRcPlan`] ready for codegen.
pub(crate) enum PreparedModule<'a> {
    /// Original module and RC plan borrowed without copying (zero contifiable lambdas).
    Borrowed {
        zir: &'a ZirModule,
        rc: &'a ModuleRcPlan,
        contify_stats: ContifyStats,
    },
    /// Freshly tree-shaken and/or contified module with recomputed, verified Perceus RC plan.
    Owned {
        owned: Box<(ZirModule, ModuleRcPlan)>,
        contify_stats: ContifyStats,
        per_func_contified: Vec<usize>,
        shake_remap: Option<Vec<Option<FuncId>>>,
    },
}

impl PreparedModule<'_> {
    #[inline]
    pub(crate) fn zir(&self) -> &ZirModule {
        match self {
            Self::Borrowed { zir, .. } => zir,
            Self::Owned { owned, .. } => &owned.0,
        }
    }

    #[inline]
    pub(crate) fn rc(&self) -> &ModuleRcPlan {
        match self {
            Self::Borrowed { rc, .. } => rc,
            Self::Owned { owned, .. } => &owned.1,
        }
    }

    #[inline]
    pub(crate) const fn contify_stats(&self) -> ContifyStats {
        match self {
            Self::Borrowed { contify_stats, .. } | Self::Owned { contify_stats, .. } => {
                *contify_stats
            }
        }
    }

    #[inline]
    pub(crate) fn shake_remap(&self) -> Option<&[Option<FuncId>]> {
        match self {
            Self::Borrowed { .. } => None,
            Self::Owned { shake_remap, .. } => shake_remap.as_deref(),
        }
    }

    #[inline]
    pub(crate) fn contified_for_func(&self, fid: FuncId) -> usize {
        match self {
            Self::Borrowed { .. } => 0,
            Self::Owned {
                per_func_contified, ..
            } => per_func_contified.get(fid.0 as usize).copied().unwrap_or(0),
        }
    }
}

fn count_contified_per_func(zir: &ZirModule, plan: &ContifyPlan) -> Vec<usize> {
    let mut counts = vec![0usize; zir.funcs.len()];
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        let mut stack = vec![fdef.body];
        let mut count = 0usize;
        while let Some(rid) = stack.pop() {
            let Some(reg) = zir.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                if plan
                    .decision(nid)
                    .is_some_and(ContifyDecision::is_contified)
                {
                    count += 1;
                }
                if let Some(node) = zir.nodes.get(nid) {
                    crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack);
                    if let NodeKind::Lambda { body, .. } = node.kind {
                        stack.push(body);
                    }
                }
            }
        }
        counts[fid.0 as usize] = count;
    }
    counts
}

/// Compiled JIT parameter representation and proved integer domain bounds.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ParamExpectation {
    pub(crate) repr: ValRepr,
    pub(crate) bounds: Option<(i128, i128)>,
}

/// Builds per-parameter [`ParamExpectation`]s for a lowered JIT function body.
#[must_use]
pub(crate) fn build_param_expectations(
    zir: &ZirModule,
    opt_plan: &ModuleOptPlan,
    body: RegionId,
) -> Vec<ParamExpectation> {
    zir.regions
        .get(body)
        .map_or(&[][..], |r| &r.params)
        .iter()
        .map(|&pvid| {
            let repr = opt_plan.repr(pvid);
            let dom = zir.edge_fact(pvid).and_then(|f| f.domain.as_ref());
            let bounds = (repr == ValRepr::UnboxedI64)
                .then(|| dom.and_then(domain_i128_bounds))
                .flatten();
            ParamExpectation { repr, bounds }
        })
        .collect()
}

/// Returns `true` when `roots` pins explicit raw `RegionId`/`NodeId`/`ValueId`
/// handles that cannot be remapped through `FuncId`-only compaction.
#[must_use]
pub(crate) fn share_roots_has_raw_ids(roots: &ShareRoots) -> bool {
    !roots.parallel_regions.is_empty()
        || !roots.parallel_nodes.is_empty()
        || !roots.shared_values.is_empty()
}

/// Remaps [`ShareRoots::parallel_funcs`] through `func_remap` in `O(|funcs|)`.
#[must_use]
pub(crate) fn remap_share_roots(roots: &ShareRoots, func_remap: &[Option<FuncId>]) -> ShareRoots {
    let parallel_funcs: BTreeSet<FuncId> = roots
        .parallel_funcs
        .iter()
        .filter_map(|fid| func_remap.get(fid.index()).copied().flatten())
        .collect();
    ShareRoots {
        parallel_regions: BTreeSet::new(),
        parallel_nodes: BTreeSet::new(),
        parallel_funcs,
        shared_values: BTreeSet::new(),
        exported_may_run_parallel: roots.exported_may_run_parallel,
        ports_share_values: roots.ports_share_values,
    }
}

/// Remaps optional [`FuelLimits`] and [`ShareRoots`] when defensive codegen
/// tree-shaking compacted `FuncId`s.
#[must_use]
pub(crate) fn remap_jit_overrides(
    shake_remap: Option<&[Option<FuncId>]>,
    fuel_limits: Option<&FuelLimits>,
    share_roots: Option<&ShareRoots>,
) -> (Option<FuelLimits>, Option<ShareRoots>) {
    let Some(remap) = shake_remap else {
        return (None, None);
    };
    let remapped_fuel = fuel_limits
        .filter(|f| !f.is_empty())
        .map(|f| f.remap(remap));
    let remapped_share = share_roots.map(|s| remap_share_roots(s, remap));
    (remapped_fuel, remapped_share)
}

/// Remaps [`crate::ssa_vec_backends::BackendKernelBundle::polymorphic_funcs`]
/// through `shake_remap` when defensive tree-shaking compacted `FuncId`s,
/// avoiding cloning when no polymorphic handles need remapping.
#[must_use]
pub(crate) fn remap_backend_bundle_opt(
    shake_remap: Option<&[Option<FuncId>]>,
    backends: Option<&crate::ssa_vec_backends::BackendKernelBundle>,
) -> Option<crate::ssa_vec_backends::BackendKernelBundle> {
    let remap = shake_remap?;
    let bundle = backends?;
    if bundle.polymorphic_funcs.is_empty() {
        return None;
    }
    let mut out = bundle.clone();
    out.polymorphic_funcs = bundle
        .polymorphic_funcs
        .iter()
        .filter_map(|fid| remap.get(fid.index()).copied().flatten())
        .collect();
    Some(out)
}

/// Prepared module plus optional fuel-widened ZIR and remapped overrides shared
/// between Cranelift JIT and AOT lowering.
pub(crate) struct PreparedCodegen<'a> {
    pub(crate) prepared: PreparedModule<'a>,
    widened_zir: Option<ZirModule>,
    remapped_fuel: Option<FuelLimits>,
    remapped_share: Option<ShareRoots>,
}

impl<'a> PreparedCodegen<'a> {
    pub(crate) fn zir(&self) -> &ZirModule {
        self.widened_zir
            .as_ref()
            .unwrap_or_else(|| self.prepared.zir())
    }

    pub(crate) fn rc(&self) -> &ModuleRcPlan {
        self.prepared.rc()
    }

    pub(crate) fn fuel<'b>(&'b self, raw: Option<&'b FuelLimits>) -> Option<&'b FuelLimits> {
        self.remapped_fuel.as_ref().or(raw)
    }

    pub(crate) fn share<'b>(&'b self, raw: Option<&'b ShareRoots>) -> Option<&'b ShareRoots> {
        self.remapped_share.as_ref().or(raw)
    }
}

/// Prepares `(zir, rc_plan)` for lowering while honoring raw-ID `ShareRoots`
/// guards, remapping `fuel_limits` / `share_roots` across defensive
/// tree-shaking, and widening ZIR for fuel budgets.
pub(crate) fn prepare_module_with_overrides<'a>(
    zir: &'a ZirModule,
    rc_plan: &'a ModuleRcPlan,
    share_roots: Option<&ShareRoots>,
    fuel_limits: Option<&FuelLimits>,
    fuel_exhausted_atom: u32,
) -> Result<PreparedCodegen<'a>, CodegenError> {
    let allow_shake = !share_roots.is_some_and(share_roots_has_raw_ids);
    let prepared = crate::tail_call::prepare_module_for_codegen_opts(zir, rc_plan, allow_shake)?;
    let (remapped_fuel, remapped_share) =
        remap_jit_overrides(prepared.shake_remap(), fuel_limits, share_roots);
    let eff_fuel = remapped_fuel.as_ref().or(fuel_limits);
    let widened_zir = eff_fuel
        .filter(|f| !f.is_empty())
        .map(|f| crate::ssa_lower_fuel::widen_zir_for_fuel(prepared.zir(), f, fuel_exhausted_atom));
    Ok(PreparedCodegen {
        prepared,
        widened_zir,
        remapped_fuel,
        remapped_share,
    })
}

/// Computes the inverse mapping `new_fid -> orig_fid` from a dense forward
/// `func_remap` table in `O(|remap|)` time.
#[must_use]
pub(crate) fn invert_func_remap(func_remap: &[Option<FuncId>], new_len: usize) -> Vec<FuncId> {
    let mut inv = vec![FuncId(0); new_len];
    for (orig_idx, slot) in func_remap.iter().enumerate() {
        if let Some(new_fid) = *slot
            && new_fid.index() < new_len
        {
            inv[new_fid.index()] = FuncId(u32::try_from(orig_idx).unwrap_or(u32::MAX));
        }
    }
    inv
}

fn plan_apply_verify_rc(module: &mut ZirModule) -> Result<ModuleRcPlan, CodegenError> {
    let rc_plan = plan_module_rc(module)?;
    apply_alias_facts(module, &rc_plan);
    verify_rc_balance(module, &rc_plan)?;
    Ok(rc_plan)
}

/// Defensively prunes unreachable functions from `zir` under
/// [`TreeShakeRoots::EntryAndExported`] prior to contification and SSA lowering.
pub(crate) fn defensive_shake_if_needed(
    zir: &ZirModule,
) -> Result<Option<(ZirModule, ModuleRcPlan, TreeShakeStats)>, CodegenError> {
    let has_roots = zir.entry.is_some() || zir.funcs.iter_enumerated().any(|(_, f)| f.exported);
    if !has_roots {
        return Ok(None);
    }
    let reach = compute_reachable_funcs(zir, &TreeShakeRoots::EntryAndExported)?;
    if reach.iter().all(|&live| live) {
        return Ok(None);
    }
    let (mut shaken, stats) = tree_shake_module(zir, &TreeShakeRoots::EntryAndExported)?;
    for fact in &mut shaken.edge_facts {
        fact.alias = AliasClass::Unknown;
    }
    let rc_plan = plan_apply_verify_rc(&mut shaken)?;
    Ok(Some((shaken, rc_plan, stats)))
}

/// Runs defensive tree-shaking (when `allow_shake`) followed by dominator
/// tail-lambda contification and Perceus RC verification on `(zir, rc_plan)`.
pub(crate) fn run_prepare_module<'a>(
    zir: &'a ZirModule,
    rc_plan: &'a ModuleRcPlan,
    allow_shake: bool,
) -> Result<PreparedModule<'a>, CodegenError> {
    let shaken = if allow_shake {
        defensive_shake_if_needed(zir)?
    } else {
        None
    };
    let (active_zir, active_rc, shake_remap) = match shaken {
        Some((sz, src, stats)) => (Some(sz), Some(src), Some(stats.func_remap)),
        None => (None, None, None),
    };
    let cur_zir = active_zir.as_ref().unwrap_or(zir);
    let has_lambda = cur_zir
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Lambda { .. }));
    let plan = if has_lambda {
        Some(analyze_contification(cur_zir)?)
    } else {
        None
    };
    let contify_n = plan.as_ref().map_or(0, ContifyPlan::contifiable_count);
    if contify_n == 0 {
        let contify_stats = plan
            .as_ref()
            .map_or_else(ContifyStats::default, ContifyPlan::stats);
        if let (Some(sz), Some(src)) = (active_zir, active_rc) {
            return Ok(PreparedModule::Owned {
                owned: Box::new((sz, src)),
                contify_stats,
                per_func_contified: Vec::new(),
                shake_remap,
            });
        }
        return Ok(PreparedModule::Borrowed {
            zir,
            rc: rc_plan,
            contify_stats,
        });
    }
    let per_func_contified = plan
        .as_ref()
        .map_or_else(Vec::new, |p| count_contified_per_func(cur_zir, p));
    let mut owned = active_zir.unwrap_or_else(|| zir.clone());
    let contify_stats = contify_module_in_place(&mut owned)?;
    let new_rc = plan_apply_verify_rc(&mut owned)?;
    Ok(PreparedModule::Owned {
        owned: Box::new((owned, new_rc)),
        contify_stats,
        per_func_contified,
        shake_remap,
    })
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, FuncDef, FuncId, ModuleBuilder, ModuleRcPlan, RegionId, ZirType,
    };

    use super::{defensive_shake_if_needed, invert_func_remap, run_prepare_module};

    #[test]
    fn tree_shake_cg_fail_closed_and_remap_bounds_edges() {
        assert_eq!(
            invert_func_remap(&[Some(FuncId(5)), None], 1),
            vec![FuncId(0)]
        );

        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let mut b = ModuleBuilder::new();
        let (_, dr, _) = b
            .begin_function(interner.intern("dead"), &[], false, sp)
            .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (_, dc) = b
            .emit_const(dr, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
            .unwrap_or((zed_zir::NodeId(0), zed_zir::ValueId(0)));
        let _ = b.set_region_results(dr, &[dc]);
        let (ef, er, _) = b
            .begin_function(interner.intern("main"), &[], true, sp)
            .unwrap_or((FuncId(1), RegionId(1), Vec::new()));
        let (_, c1) = b
            .emit_const(er, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
            .unwrap_or((zed_zir::NodeId(0), zed_zir::ValueId(0)));
        let _ = b.set_region_results(er, &[c1]);
        b.set_entry(ef);
        let mut bad_body = b.finish();
        if let Some(f) = bad_body.funcs.get_mut(ef) {
            f.body = RegionId(99);
        }
        assert!(defensive_shake_if_needed(&bad_body).is_err());

        let mut b2 = ModuleBuilder::new();
        let (ef2, er2, _) = b2
            .begin_function(interner.intern("lam_bad"), &[], true, sp)
            .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let fn_f = EdgeFact::typed(ZirType::Function {
            params: vec![],
            results: vec![ZirType::Int],
        });
        let (_, lv) = b2
            .emit_lambda(er2, RegionId(99), 0, 1, &[], fn_f, sp)
            .unwrap_or((zed_zir::NodeId(0), zed_zir::ValueId(0)));
        let _ = b2.set_region_results(er2, &[lv]);
        b2.set_entry(ef2);
        let bad_lam = b2.finish();
        let empty_rc = ModuleRcPlan::default();
        assert!(run_prepare_module(&bad_lam, &empty_rc, false).is_err());
        let mut bad_func = bad_lam;
        bad_func.funcs.push(FuncDef {
            name: interner.intern("ghost"),
            body: RegionId(99),
            exported: true,
            span: sp,
        });
        assert!(run_prepare_module(&bad_func, &empty_rc, true).is_err());
    }
}
