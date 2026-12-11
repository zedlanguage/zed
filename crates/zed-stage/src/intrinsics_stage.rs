//! Staging-time intrinsic pruning, per-tier specialization and fallback tree shaking.

#![forbid(unsafe_code)]

mod clone_fn;
mod clone_kind;

use zed_check::{IntrinsicCheckConfig, standard_prelude_with_collections};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::SyntaxMode::DotAssign;
use zed_syntax::{ParseOutput, SyntaxMode, parse_module_with_prelude};
use zed_zir::{
    ApplyTarget, CpuTierSpec, FuncDef, FuncId, IntrinsicId, ModuleRcPlan, NodeKind, PrimOp,
    RegionId, TierVariantEntry, TreeShakeRoots, TreeShakeStats, ZirModule,
};

use crate::tree_shake::{default_residual_roots, shake_residual_module};
use crate::{StageError, StageLimits, StagedUnit};

use self::clone_fn::{clone_func_for_tier, specialize_func_body_in_place};
use self::clone_kind::SideTableIndex;

/// Deterministic report summarizing staging-time intrinsic pruning,
/// multi-tier specialization, and fallback-body tree-shaking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntrinsicStageReport {
    /// Number of `PrimOp::TargetHasIntrinsic` nodes folded to compile-time constants.
    pub pruned_queries: usize,
    /// Number of constant-predicate `Gamma` branches pruned at staging time.
    pub pruned_gammas: usize,
    /// Number of tier-sensitive base functions specialized across `--cpu-tiers`.
    pub specialized_funcs: usize,
    /// Total per-tier variant functions (`fn__tierK`) synthesized.
    pub tier_variants_created: usize,
    /// Number of `@intrinsic` pure-Zed fallback bodies pruned because every live call lowered natively.
    pub fallbacks_pruned: usize,
    /// Number of `@intrinsic` pure-Zed fallback bodies retained (used by at least one tier or `@cryptosafe`).
    pub fallbacks_retained: usize,
    /// Resulting post-shake compaction statistics.
    pub tree_shake: TreeShakeStats,
}

impl Default for IntrinsicStageReport {
    fn default() -> Self {
        Self {
            pruned_queries: 0,
            pruned_gammas: 0,
            specialized_funcs: 0,
            tier_variants_created: 0,
            fallbacks_pruned: 0,
            fallbacks_retained: 0,
            tree_shake: TreeShakeStats {
                funcs_before: 0,
                funcs_after: 0,
                funcs_removed: 0,
                regions_removed: 0,
                nodes_removed: 0,
                func_remap: Vec::new(),
            },
        }
    }
}

/// Compiles `source` through the interleaved `Check <-> PE` compilation DAG,
/// enforcing the Zero-Duplication Barrier (`check_executions[v] <= 1`).
pub fn compile_unit_interleaved(
    file: FileId,
    source: &str,
    interner: &mut Interner,
    limits: StageLimits,
) -> Result<StagedUnit, StageError> {
    let cfg = IntrinsicCheckConfig::default();
    compile_unit_interleaved_with_intrinsics(file, source, cfg, interner, limits)
}

/// Runs the interleaved `Check <-> PE` compilation DAG and residual ZIR builder
/// over an already-parsed and already-resolved unit.
pub fn compile_parsed_unit_interleaved(
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    source: Option<&str>,
    interner: &mut Interner,
    limits: StageLimits,
) -> Result<StagedUnit, StageError> {
    crate::pipeline::compile_parsed_unit_with_intrinsics(
        parsed,
        resolved,
        source,
        (IntrinsicCheckConfig::default(), limits, true),
        interner,
        None,
        None,
    )
}

/// Compiles `source` through the interleaved `Check <-> PE` DAG with explicit
/// [`IntrinsicCheckConfig`] (used by `zed-driver` to trust compiler-linked
/// embedded prelude declarations while failing closed on user `@intrinsic`).
pub fn compile_unit_interleaved_with_intrinsics(
    file: FileId,
    source: &str,
    intrinsic_cfg: IntrinsicCheckConfig,
    interner: &mut Interner,
    limits: StageLimits,
) -> Result<StagedUnit, StageError> {
    compile_unit_interleaved_with_mode(file, source, intrinsic_cfg, interner, limits, DotAssign)
}

/// [`compile_unit_interleaved_with_intrinsics`] parsing `source` under an
/// explicit [`SyntaxMode`] (e.g. default-local / dot-exposed `DotAssign`).
pub fn compile_unit_interleaved_with_mode(
    file: FileId,
    source: &str,
    intrinsic_cfg: IntrinsicCheckConfig,
    interner: &mut Interner,
    limits: StageLimits,
    mode: SyntaxMode,
) -> Result<StagedUnit, StageError> {
    let start = intrinsic_cfg.trusted_prelude_start;
    let parsed = parse_module_with_prelude(file, source, interner, mode, start);
    let prelude = standard_prelude_with_collections(interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    crate::pipeline::compile_parsed_unit_with_intrinsics(
        parsed,
        resolved,
        Some(source),
        (intrinsic_cfg, limits, true),
        interner,
        None,
        None,
    )
}

pub(crate) fn parse_resolve(
    file: FileId,
    source: &str,
    interner: &mut Interner,
    mode: SyntaxMode,
) -> (ParseOutput, ResolvedUnit) {
    let parsed = parse_module_with_prelude(file, source, interner, mode, None);
    let prelude = standard_prelude_with_collections(interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    (parsed, resolved)
}

/// Returns `true` iff `id` has a native instruction lowering in `zed-codegen` on `tier`.
#[must_use]
pub fn tier_lowers_intrinsic_natively(
    tier: &CpuTierSpec,
    id: IntrinsicId,
    in_cryptosafe: bool,
) -> bool {
    if !tier.supports_intrinsic(id) {
        return false;
    }
    let sig = id.signature();
    if in_cryptosafe && (!sig.const_time_safe || !tier.ct_dit_active) {
        return false;
    }
    matches!(
        id,
        IntrinsicId::BitPopcount
            | IntrinsicId::BitClz
            | IntrinsicId::BitCtz
            | IntrinsicId::BitRotl
            | IntrinsicId::BitRotr
            | IntrinsicId::BitBswap
            | IntrinsicId::BitBitreverse
            | IntrinsicId::MathSqrt
            | IntrinsicId::MathFma
            | IntrinsicId::MathAbs
            | IntrinsicId::MathFloor
            | IntrinsicId::MathCeil
            | IntrinsicId::MathTrunc
            | IntrinsicId::MathRoundEven
            | IntrinsicId::MathCopysign
            | IntrinsicId::MathMinIeee
            | IntrinsicId::MathMaxIeee
    )
}

fn scan_func_intrinsics(
    module: &ZirModule,
    body: RegionId,
    intrinsic_map: &FastHashMap<FuncId, IntrinsicId>,
) -> (Vec<IntrinsicId>, Vec<IntrinsicId>, Vec<IntrinsicId>) {
    let mut queries = Vec::new();
    let mut calls = Vec::new();
    let mut lambda_calls = Vec::new();
    let mut work = vec![(body, false)];
    while let Some((rid, in_lambda)) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Prim(PrimOp::TargetHasIntrinsic(id)) => queries.push(id),
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => {
                    if let Some(&id) = intrinsic_map.get(&callee) {
                        calls.push(id);
                        if in_lambda {
                            lambda_calls.push(id);
                        }
                    }
                }
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        work.push((br, in_lambda));
                    }
                }
                NodeKind::Lambda { body: b, .. } => work.push((b, true)),
                NodeKind::Theta { body: b } => work.push((b, in_lambda)),
                NodeKind::ElseHandle {
                    body: b,
                    arms,
                    default_arm,
                } => {
                    work.push((b, in_lambda));
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        work.push((a.handler, in_lambda));
                    }
                    if let Some(d) = default_arm {
                        work.push((d, in_lambda));
                    }
                }
                _ => {}
            }
        }
    }
    (queries, calls, lambda_calls)
}

fn build_intrinsic_map(module: &ZirModule) -> FastHashMap<FuncId, IntrinsicId> {
    let mut map = FastHashMap::default();
    for tag in &module.intrinsics {
        map.insert(tag.func, tag.id);
    }
    map
}

/// Evaluates `PrimOp::TargetHasIntrinsic` to compile-time constants for a single
/// active `tier`, prunes inactive `Gamma` arms before `zed-opt`, and marks
/// pure-Zed fallback bodies eligible for native omission while keeping their
/// real fallback bodies intact for ISA/boxed/indirect-call safety.
pub fn stage_intrinsics_single_target(
    mut module: ZirModule,
    tier: &CpuTierSpec,
) -> Result<(ZirModule, ModuleRcPlan, IntrinsicStageReport), StageError> {
    let intrinsic_map = build_intrinsic_map(&module);
    let mut report = IntrinsicStageReport::default();
    let bodies: Vec<(FuncId, RegionId)> = module
        .funcs
        .iter_enumerated()
        .map(|(fid, f)| (fid, f.body))
        .collect();
    let mut side_idx = SideTableIndex::build(&module);
    for (fid, body) in bodies {
        let (queries, _, _) = scan_func_intrinsics(&module, body, &intrinsic_map);
        if !queries.is_empty() {
            let st = specialize_func_body_in_place(&mut module, &mut side_idx, fid, tier)?;
            report.pruned_queries += st.pruned_queries;
            report.pruned_gammas += st.pruned_gammas;
        }
    }
    module.cpu_tiers = vec![tier.clone()];
    let (pruned, retained) = prune_native_only_fallbacks(&mut module, std::slice::from_ref(tier));
    report.fallbacks_pruned = pruned;
    report.fallbacks_retained = retained;
    let (shaken, rc, stats) = finish_intrinsic_shake(module)?;
    report.tree_shake = stats;
    Ok((shaken, rc, report))
}

/// Selectively specializes tier-sensitive functions once per tier in `tiers`
/// (`fn__tier0`, `fn__tier1`, ...), substituting `TargetHasIntrinsic` statically
/// and pruning dead arms inside each tier's RVSDG before `zed-opt` runs, while
/// leaving tier-invariant functions emitted once.
pub fn stage_intrinsics_multi_tier(
    mut module: ZirModule,
    tiers: &[CpuTierSpec],
    interner: &mut Interner,
) -> Result<(ZirModule, ModuleRcPlan, IntrinsicStageReport), StageError> {
    if tiers.len() <= 1 {
        let fallback = CpuTierSpec::baseline(zed_zir::TargetArch::host());
        let sole = tiers.first().unwrap_or(&fallback);
        return stage_intrinsics_single_target(module, sole);
    }
    let intrinsic_map = build_intrinsic_map(&module);
    let mut sensitive: Vec<(FuncId, FuncDef)> = Vec::new();
    for (fid, &fdef) in module.funcs.iter_enumerated() {
        if intrinsic_map.contains_key(&fid) {
            continue;
        }
        let in_cs = module.is_cryptosafe_func(fid);
        let (queries, calls, _) = scan_func_intrinsics(&module, fdef.body, &intrinsic_map);
        let query_varies = queries.iter().any(|&id| {
            let first = tiers[0].supports_intrinsic(id);
            tiers
                .iter()
                .skip(1)
                .any(|t| t.supports_intrinsic(id) != first)
        });
        let call_varies = calls.iter().any(|&id| {
            let first = tier_lowers_intrinsic_natively(&tiers[0], id, in_cs);
            tiers
                .iter()
                .skip(1)
                .any(|t| tier_lowers_intrinsic_natively(t, id, in_cs) != first)
        });
        if query_varies || call_varies {
            sensitive.push((fid, fdef));
        }
    }

    let mut report = IntrinsicStageReport {
        specialized_funcs: sensitive.len(),
        ..IntrinsicStageReport::default()
    };
    module.cpu_tiers = tiers.to_vec();

    let mut side_idx = SideTableIndex::build(&module);
    let cs_set: FastHashSet<FuncId> = module.cryptosafe_funcs.iter().copied().collect();
    for (base_fid, base_def) in sensitive {
        let base_name = interner.resolve_or_empty(base_def.name).to_owned();
        let is_cs = cs_set.contains(&base_fid);
        for (idx, tier) in tiers.iter().enumerate() {
            let var_name = interner.intern(&format!("{base_name}__tier{idx}"));
            let (var_fid, st) =
                clone_func_for_tier(&mut module, &mut side_idx, base_fid, var_name, false, tier)?;
            report.pruned_queries += st.pruned_queries;
            report.pruned_gammas += st.pruned_gammas;
            report.tier_variants_created += 1;
            if is_cs {
                module.cryptosafe_funcs.push(var_fid);
            }
            module.tier_variants.push(TierVariantEntry {
                base_func: base_fid,
                tier_idx: u16::try_from(idx).unwrap_or(u16::MAX),
                variant_func: var_fid,
            });
        }
    }

    let (pruned, retained) = prune_native_only_fallbacks(&mut module, tiers);
    report.fallbacks_pruned = pruned;
    report.fallbacks_retained = retained;
    let (shaken, rc, stats) = finish_intrinsic_shake(module)?;
    report.tree_shake = stats;
    Ok((shaken, rc, report))
}

fn prune_native_only_fallbacks(module: &mut ZirModule, tiers: &[CpuTierSpec]) -> (usize, usize) {
    if module.intrinsics.is_empty() {
        return (0, 0);
    }
    let intrinsic_map = build_intrinsic_map(module);
    let mut variant_tier: FastHashMap<FuncId, usize> = FastHashMap::default();
    let mut dispatch_bases: FastHashSet<FuncId> = FastHashSet::default();
    for tv in &module.tier_variants {
        variant_tier.insert(tv.variant_func, usize::from(tv.tier_idx));
        dispatch_bases.insert(tv.base_func);
    }
    let mut needs_fallback_ids: FastHashSet<IntrinsicId> = FastHashSet::default();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if intrinsic_map.contains_key(&fid) || dispatch_bases.contains(&fid) {
            continue;
        }
        let in_cs = module.is_cryptosafe_func(fid);
        let active_tiers: &[CpuTierSpec] = match variant_tier.get(&fid).copied() {
            Some(ti) if ti < tiers.len() => &tiers[ti..=ti],
            _ => tiers,
        };
        let (_, calls, funcrefs) = scan_func_intrinsics(module, fdef.body, &intrinsic_map);
        for id in funcrefs {
            needs_fallback_ids.insert(id);
        }
        for id in calls {
            if !needs_fallback_ids.contains(&id)
                && active_tiers
                    .iter()
                    .any(|t| !tier_lowers_intrinsic_natively(t, id, in_cs))
            {
                needs_fallback_ids.insert(id);
            }
        }
    }
    let tags = module.intrinsics.clone();
    let (mut pruned, mut retained) = (0usize, 0usize);
    for tag in tags {
        if module.entry == Some(tag.func) || needs_fallback_ids.contains(&tag.id) {
            retained += 1;
        } else {
            // Preserve the real pure-Zed body intact so any runtime `cap_to_host`
            // downgrade or boxed `Word` fallback remains bit-identical; only clear
            // `exported` so `tree_shake` and `zed-codegen` can omit it when unreachable.
            if let Some(f) = module.funcs.get_mut(tag.func) {
                f.exported = false;
            }
            pruned += 1;
        }
    }
    (pruned, retained)
}

fn finish_intrinsic_shake(
    module: ZirModule,
) -> Result<(ZirModule, ModuleRcPlan, TreeShakeStats), StageError> {
    let mut seen: FastHashSet<FuncId> = FastHashSet::default();
    let mut roots_vec = Vec::new();
    let mut push_root = |fid: FuncId| {
        if seen.insert(fid) {
            roots_vec.push(fid);
        }
    };
    if let Some(entry) = module.entry {
        push_root(entry);
    }
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if fdef.exported {
            push_root(fid);
        }
    }
    let roots = if roots_vec.is_empty() {
        default_residual_roots(&module).unwrap_or(TreeShakeRoots::EntryAndExported)
    } else {
        TreeShakeRoots::Explicit(roots_vec)
    };
    shake_residual_module(module, &roots)
}

#[cfg(test)]
mod tests {
    use zed_zir::{ElseArm, ForkMode, IdSpan, JoinMode, ModuleBuilder, ParBoolOp};

    use super::clone_kind::{child_regions_of, rebuild_kind_with_children};
    use super::*;

    #[test]
    fn compound_region_rebuilding_covers_all_kinds() {
        let mut interner = Interner::new();
        let mut m = ModuleBuilder::new().finish();
        let (r0, r1, r2) = (RegionId(0), RegionId(1), RegionId(2));
        m.region_pool.extend_from_slice(&[r0, r1]);
        let span2 = IdSpan::new(0, 2);
        let atom = interner.intern("err");
        m.else_arm_pool.push(ElseArm { atom, handler: r1 });
        let kinds = [
            NodeKind::Gamma { branches: span2 },
            NodeKind::ParBool {
                op: ParBoolOp::And,
                full_scan: false,
                branches: span2,
            },
            NodeKind::ParFork {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                branches: span2,
            },
            NodeKind::DagSchedule {
                fork_mode: ForkMode::Always,
                chunks: span2,
                schedule_idx: 0,
            },
            NodeKind::Lambda {
                body: r0,
                param_count: 1,
                result_count: 1,
            },
            NodeKind::Theta { body: r0 },
            NodeKind::ElseHandle {
                body: r0,
                arms: IdSpan::new(0, 1),
                default_arm: Some(r2),
            },
            NodeKind::LoadParam { index: 0 },
        ];
        for k in kinds {
            let ch = child_regions_of(&m, k);
            let rebuilt = rebuild_kind_with_children(&mut m, k, &ch);
            assert_eq!(child_regions_of(&m, rebuilt).len(), ch.len());
        }
    }
}
