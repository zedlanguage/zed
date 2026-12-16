//! Mandatory post-specialization interprocedural IR tree-shaking for
//! [`crate::ResidualZir`], [`crate::spec_dedup`], and [`crate::mix`]
//! (`R9-04b/tree-shake-pipeline-cg`, `design/05-01 §1.11`, `design/05-04 §1.6`).
//!
//! Eliminates superseded unspecialized originals, pruned-branch-only callees,
//! and dead constants/atoms from `ResidualZir` before optimization and native
//! codegen while preserving `pre_spec_hash`, dense `FuncId` remapping tables,
//! structural validation, and verified Perceus RC balance.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{AliasClass, FuncId, ModuleRcPlan, ZirModule, tree_shake_module, validate_module};

use crate::StageError;
use crate::residual::{ResidualZir, plan_and_verify_rc};
use crate::spec_dedup::DeduplicatedSpecUnit;

pub use zed_zir::{TreeShakeRoots, TreeShakeStats};

/// Builds identity [`TreeShakeStats`] for a module whose functions were all
/// retained without compaction (`O(|funcs|)`).
#[must_use]
pub fn identity_tree_shake_stats(module: &ZirModule) -> TreeShakeStats {
    let n = module.funcs.len();
    let func_remap = (0..n)
        .map(|i| Some(FuncId(u32::try_from(i).unwrap_or(u32::MAX))))
        .collect();
    TreeShakeStats {
        funcs_before: n,
        funcs_after: n,
        funcs_removed: 0,
        regions_removed: 0,
        nodes_removed: 0,
        func_remap,
    }
}

/// Selects the default post-specialization root set for `module`.
///
/// Returns `Some(TreeShakeRoots::EntryAndExported)` whenever `module` declares
/// an `entry` or at least one `exported` function, and `None` strictly for
/// rootless synthetic fragments (`entry == None` and zero exported functions)
/// so library/unit-check fragments stay lossless.
#[must_use]
pub fn default_residual_roots(module: &ZirModule) -> Option<TreeShakeRoots> {
    let has_roots =
        module.entry.is_some() || module.funcs.iter_enumerated().any(|(_, f)| f.exported);
    has_roots.then_some(TreeShakeRoots::EntryAndExported)
}

/// Builds an executable-focused explicit root set retaining `module.entry`
/// (when present) together with `extra_roots` (such as explicit `@export`
/// entrypoints), falling back to [`TreeShakeRoots::EntryAndExported`] when no
/// entry or extra root exists.
#[must_use]
pub fn executable_entry_roots(module: &ZirModule, extra_roots: &[FuncId]) -> TreeShakeRoots {
    let cap = extra_roots.len() + usize::from(module.entry.is_some());
    let mut roots = Vec::with_capacity(cap);
    let mut seen = FastHashSet::with_capacity_and_hasher(cap, Default::default());
    if let Some(entry) = module.entry {
        seen.insert(entry);
        roots.push(entry);
    }
    for &fid in extra_roots {
        if seen.insert(fid) {
            roots.push(fid);
        }
    }
    if roots.is_empty() {
        TreeShakeRoots::EntryAndExported
    } else {
        TreeShakeRoots::Explicit(roots)
    }
}

/// Builds the post-`mix` tree-shaking root set, preserving `entry`, all
/// `exported` functions, and any explicitly targeted specialization root
/// `target_func` (`mix_function`).
#[must_use]
pub(crate) fn mix_roots_for_target(
    module: &ZirModule,
    target_func: Option<FuncId>,
) -> Option<TreeShakeRoots> {
    let Some(target) = target_func else {
        return default_residual_roots(module);
    };
    if module.entry == Some(target) || module.funcs.get(target).is_some_and(|f| f.exported) {
        return Some(TreeShakeRoots::EntryAndExported);
    }
    let mut roots = Vec::new();
    if let Some(entry) = module.entry {
        roots.push(entry);
    }
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if fdef.exported && Some(fid) != module.entry {
            roots.push(fid);
        }
    }
    if target.index() < module.funcs.len() {
        roots.push(target);
    }
    (!roots.is_empty()).then_some(TreeShakeRoots::Explicit(roots))
}

fn validate_and_plan_rc(module: &mut ZirModule) -> Result<ModuleRcPlan, StageError> {
    validate_module(module)?;
    plan_and_verify_rc(module).map_err(StageError::from)
}

/// Runs [`zed_zir::tree_shake_module`] against `roots`, clears stale alias
/// facts when compacted, validates structural integrity, and plans + verifies
/// exact Perceus RC balance on the resulting residual module.
pub fn shake_residual_module(
    module: ZirModule,
    roots: &TreeShakeRoots,
) -> Result<(ZirModule, ModuleRcPlan, TreeShakeStats), StageError> {
    let (mut shaken, stats) = tree_shake_module(&module, roots)?;
    drop(module);
    if stats.funcs_removed > 0 || stats.regions_removed > 0 || stats.nodes_removed > 0 {
        for fact in &mut shaken.edge_facts {
            fact.alias = AliasClass::Unknown;
        }
    }
    let rc_plan = validate_and_plan_rc(&mut shaken)?;
    Ok((shaken, rc_plan, stats))
}

/// Applies default post-specialization tree-shaking (`default_residual_roots`)
/// to `module`, preserving rootless synthetic fragments cleanly.
pub(crate) fn shake_residual_module_default(
    module: ZirModule,
) -> Result<(ZirModule, ModuleRcPlan, TreeShakeStats), StageError> {
    match default_residual_roots(&module) {
        Some(roots) => shake_residual_module(module, &roots),
        None => {
            let mut m = module;
            let rc_plan = validate_and_plan_rc(&mut m)?;
            let stats = identity_tree_shake_stats(&m);
            Ok((m, rc_plan, stats))
        }
    }
}

/// Applies mandatory post-`mix` tree-shaking to `module` (preserving
/// `target_func` when set), returning the compacted module and exact
/// [`TreeShakeStats`] ahead of final validation and RC planning.
pub(crate) fn shake_mix_module(
    module: ZirModule,
    target_func: Option<FuncId>,
) -> Result<(ZirModule, TreeShakeStats), StageError> {
    let Some(roots) = mix_roots_for_target(&module, target_func) else {
        let stats = identity_tree_shake_stats(&module);
        return Ok((module, stats));
    };
    let (shaken, stats) = tree_shake_module(&module, &roots)?;
    Ok((shaken, stats))
}

/// Composes two sequential `FuncId` remappings `first` (`A -> B`) and `second`
/// (`B -> C`) in strictly `O(|A|)` time (`A -> C`).
#[must_use]
pub fn compose_func_remap(
    first: &[Option<FuncId>],
    second: &[Option<FuncId>],
) -> Vec<Option<FuncId>> {
    first
        .iter()
        .map(|opt| opt.and_then(|mid| second.get(mid.index()).copied().flatten()))
        .collect()
}

fn compose_tree_shake_stats(first: &TreeShakeStats, second: &TreeShakeStats) -> TreeShakeStats {
    let funcs_before = first.funcs_before;
    let funcs_after = second.funcs_after;
    TreeShakeStats {
        funcs_before,
        funcs_after,
        funcs_removed: funcs_before.saturating_sub(funcs_after),
        regions_removed: first.regions_removed.saturating_add(second.regions_removed),
        nodes_removed: first.nodes_removed.saturating_add(second.nodes_removed),
        func_remap: compose_func_remap(&first.func_remap, &second.func_remap),
    }
}

/// Tree-shakes an existing [`ResidualZir`] against an explicit root policy
/// `roots` (such as [`executable_entry_roots`]), preserving `pre_spec_hash`,
/// `side_table`, fold/prune counters, and composing `tree_shake_stats` cleanly.
pub fn shake_residual_zir(
    residual: &ResidualZir,
    roots: &TreeShakeRoots,
) -> Result<(ResidualZir, TreeShakeStats), StageError> {
    let (shaken_mod, rc_plan, step_stats) =
        shake_residual_module(residual.residual_module.clone(), roots)?;
    let combined = compose_tree_shake_stats(&residual.tree_shake_stats, &step_stats);
    let out = ResidualZir {
        pre_spec_hash: residual.pre_spec_hash,
        residual_module: shaken_mod,
        residual_rc_plan: rc_plan,
        side_table: residual.side_table.clone(),
        folded_values: residual.folded_values,
        pruned_branches: residual.pruned_branches,
        tree_shake_stats: combined,
    };
    Ok((out, step_stats))
}

/// Applies mandatory post-specialization tree-shaking to a deduplicated
/// `(ResidualZir, DeduplicatedSpecUnit)` pair and remaps every surviving
/// [`crate::spec_dedup::SpecDedupEntry::zir_func`] and
/// [`DeduplicatedSpecUnit::canonical_to_func`] entry densely in `O(V + E)`.
pub(crate) fn shake_deduplicated_residual(
    mut res: ResidualZir,
    mut dedup: DeduplicatedSpecUnit,
) -> Result<(ResidualZir, DeduplicatedSpecUnit), StageError> {
    let Some(roots) = default_residual_roots(&res.residual_module) else {
        return Ok((res, dedup));
    };
    let (mut shaken, stats) = tree_shake_module(&res.residual_module, &roots)?;
    if stats.funcs_removed == 0 && stats.regions_removed == 0 && stats.nodes_removed == 0 {
        return Ok((res, dedup));
    }
    for fact in &mut shaken.edge_facts {
        fact.alias = AliasClass::Unknown;
    }
    let rc_plan = validate_and_plan_rc(&mut shaken)?;
    for vid in zed_verify::find_multi_use_unique_values(&shaken) {
        if let Some(fact) = shaken.edge_facts.get_mut(vid.index()) {
            fact.alias = AliasClass::Shared;
        }
    }
    remap_dedup_unit_funcs(&mut dedup, &stats);
    res.residual_module = shaken;
    res.residual_rc_plan = rc_plan;
    res.tree_shake_stats = compose_tree_shake_stats(&res.tree_shake_stats, &stats);
    Ok((res, dedup))
}

pub(crate) fn remap_dedup_unit_funcs(dedup: &mut DeduplicatedSpecUnit, stats: &TreeShakeStats) {
    for entry in dedup.table.base_entries.values_mut() {
        entry.zir_func = entry.zir_func.and_then(|f| stats.remapped_func(f));
    }
    for entry in &mut dedup.table.shared_entries {
        entry.zir_func = entry.zir_func.and_then(|f| stats.remapped_func(f));
    }
    let mut remapped: FastHashMap<_, _> = FastHashMap::default();
    for (&cid, &old_fid) in &dedup.canonical_to_func {
        if let Some(new_fid) = stats.remapped_func(old_fid) {
            remapped.insert(cid, new_fid);
        }
    }
    dedup.canonical_to_func = remapped;
}

#[cfg(test)]
mod tests {
    use zed_hash::Digest;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_resolve::DefId;
    use zed_span::Span;
    use zed_zir::{
        AliasClass, ConstVal, EdgeFact, FuncId, ModuleBuilder, ModuleRcPlan, PrimOp, RegionId,
        ZirType,
    };

    use super::{
        TreeShakeRoots, identity_tree_shake_stats, mix_roots_for_target,
        shake_deduplicated_residual, shake_residual_module, shake_residual_module_default,
    };
    use crate::residual::ResidualZir;
    use crate::spec_dedup::{
        CanonicalSpecHash, CanonicalSpecId, DeduplicatedSpecUnit, SpecDedupEntry,
    };

    #[test]
    fn tree_shake_stage_fail_closed_rootless_and_dedup_edges() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let mut b = ModuleBuilder::new();
        let (f0, r0, _) = b
            .begin_function(interner.intern("rootless"), &[], false, sp)
            .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (_, c1) = b
            .emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
            .unwrap_or((zed_zir::NodeId(0), zed_zir::ValueId(0)));
        let _ = b.set_region_results(r0, &[c1]);
        let rootless = b.finish();
        assert_eq!(mix_roots_for_target(&rootless, Some(FuncId(99))), None);

        let dummy_res = ResidualZir {
            pre_spec_hash: Digest::ZERO,
            residual_module: rootless.clone(),
            residual_rc_plan: ModuleRcPlan::default(),
            side_table: Default::default(),
            folded_values: 0,
            pruned_branches: 0,
            tree_shake_stats: identity_tree_shake_stats(&rootless),
        };
        assert!(shake_deduplicated_residual(dummy_res, DeduplicatedSpecUnit::default()).is_ok());

        let mut bad_rootless = rootless;
        if let Some(f) = bad_rootless.funcs.get_mut(f0) {
            f.body = RegionId(99);
        }
        assert!(shake_residual_module_default(bad_rootless.clone()).is_err());
        assert!(
            shake_residual_module(bad_rootless, &TreeShakeRoots::Explicit(vec![FuncId(99)]))
                .is_err()
        );
    }

    #[test]
    fn tree_shake_stage_dedup_remap_and_multi_use_edges() {
        let mut interner = Interner::new();
        let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
        let mut bm = ModuleBuilder::new();
        let (_, dr, _) = bm
            .begin_function(interner.intern("dead"), &[], false, sp)
            .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (_, dc) = bm
            .emit_const(dr, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
            .unwrap_or((zed_zir::NodeId(0), zed_zir::ValueId(0)));
        let _ = bm.set_region_results(dr, &[dc]);
        let (mf, mr, _) = bm
            .begin_function(interner.intern("main"), &[], true, sp)
            .unwrap_or((FuncId(1), RegionId(1), Vec::new()));
        let mut uniq_s = EdgeFact::typed(ZirType::Str);
        uniq_s.alias = AliasClass::Unique;
        let (_, sv) = bm
            .emit_const(mr, ConstVal::Str("x".to_owned()), uniq_s, sp)
            .unwrap_or((zed_zir::NodeId(0), zed_zir::ValueId(0)));
        let (_, tp) = bm
            .emit_prim(mr, PrimOp::TupleMake, &[sv, sv], EdgeFact::unknown(), sp)
            .unwrap_or((zed_zir::NodeId(0), zed_zir::ValueId(0)));
        let _ = bm.set_region_results(mr, &[tp]);
        bm.set_entry(mf);
        let mut mu_mod = bm.finish();
        if let Some(ef) = mu_mod.edge_facts.get_mut(sv.0 as usize) {
            ef.alias = AliasClass::Unique;
        }
        assert_eq!(
            mix_roots_for_target(&mu_mod, Some(FuncId(0))),
            Some(TreeShakeRoots::Explicit(vec![FuncId(1), FuncId(0)]))
        );
        let entry = SpecDedupEntry {
            id: CanonicalSpecId::Base(DefId(0)),
            hash: CanonicalSpecHash(Digest::ZERO),
            fact_digest: Digest::ZERO,
            source_def: DefId(0),
            zir_func: Some(FuncId(1)),
            surviving_params: Vec::new(),
            effects: Default::default(),
            facts: Default::default(),
            is_cryptosafe: false,
            is_sanitizer: false,
            merged_keys: Vec::new(),
            merged_clones: Vec::new(),
        };
        let mut dedup_in = DeduplicatedSpecUnit::default();
        dedup_in.table.base_entries.insert(DefId(0), entry.clone());
        dedup_in.table.shared_entries.push(entry);
        dedup_in
            .canonical_to_func
            .insert(CanonicalSpecId::Base(DefId(0)), FuncId(1));
        let mu_res = ResidualZir {
            pre_spec_hash: Digest::ZERO,
            residual_module: mu_mod.clone(),
            residual_rc_plan: ModuleRcPlan::default(),
            side_table: Default::default(),
            folded_values: 0,
            pruned_branches: 0,
            tree_shake_stats: identity_tree_shake_stats(&mu_mod),
        };
        let shaken = shake_deduplicated_residual(mu_res, dedup_in);
        assert!(shaken.is_ok());
        if let Ok((res2, dedup2)) = shaken {
            assert_eq!(res2.residual_module.funcs.len(), 1);
            assert_eq!(
                dedup2
                    .canonical_to_func
                    .get(&CanonicalSpecId::Base(DefId(0))),
                Some(&FuncId(0))
            );
            assert!(shake_deduplicated_residual(res2, dedup2).is_ok());
        }
    }
}
