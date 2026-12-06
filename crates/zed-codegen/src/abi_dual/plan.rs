//! Strictly iterative `O(V + E)` module-wide Dual-Strategy lowering planner,
//! One-Representation-Per-Type verifier, and independent plan audit.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_zir::{FuncId, ValueId, ZirModule, ZirType, validate_module};

use super::model::{
    AbiBoundaryKind, AbiDualError, DualFuncPlan, DualLoweringConfig, DualLoweringPlan,
    DualNicheContext, DualNicheKind, LoweringStrategy, ValueLoweringEntry, hash_dual_plan,
    hash_layout_witness,
};
use super::niche::{classify_dual_niche, compute_layout_witness, seal_result_row};

fn collect_export_boundary_values(
    module: &ZirModule,
    config: &DualLoweringConfig,
) -> FastHashSet<ValueId> {
    let mut vals = FastHashSet::default();
    for &fid in &config.abi_export_funcs {
        if let Some(fdef) = module.funcs.get(fid)
            && let Some(region) = module.regions.get(fdef.body)
        {
            vals.extend(region.params.iter().copied());
            vals.extend(region.results.iter().copied());
        }
    }
    vals
}

fn effective_value_ctx(
    vid: ValueId,
    config: &DualLoweringConfig,
    export_vals: &FastHashSet<ValueId>,
) -> DualNicheContext {
    let mut ctx = config.value_contexts.get(&vid).copied().unwrap_or_default();
    if export_vals.contains(&vid) {
        ctx.boundary = AbiBoundaryKind::ExternalCAbi;
    }
    ctx
}

fn plan_single_func(
    module: &ZirModule,
    fid: FuncId,
    primary_strategy: LoweringStrategy,
    value_entries: &[ValueLoweringEntry],
    config: &DualLoweringConfig,
    export_vals: &FastHashSet<ValueId>,
) -> Option<DualFuncPlan> {
    let fdef = module.funcs.get(fid)?;
    let region = module.regions.get(fdef.body)?;
    let is_polymorphic = config.polymorphic_funcs.contains(&fid);
    let strategy = if is_polymorphic {
        primary_strategy
    } else {
        LoweringStrategy::MonomorphizedSpeed
    };
    let uses_witness_table_params =
        is_polymorphic && strategy == LoweringStrategy::LayoutPolymorphicWitness;

    let mut param_witnesses = Vec::with_capacity(region.params.len());
    for &pv in &region.params {
        if let Some(entry) = value_entries.get(pv.0 as usize) {
            param_witnesses.push(entry.witness);
        }
    }
    let mut sealed_results = Vec::with_capacity(region.results.len());
    for &rv in &region.results {
        let fact = module.edge_fact(rv);
        let ty = fact.map_or(&ZirType::Unknown, |f| &f.ty);
        let dom = fact.and_then(|f| f.domain.as_ref());
        let rctx = effective_value_ctx(rv, config, export_vals);
        sealed_results.push(seal_result_row(ty, dom, rctx));
    }
    Some(DualFuncPlan {
        func: fid,
        is_polymorphic,
        strategy,
        uses_witness_table_params,
        param_witnesses,
        sealed_results,
    })
}

/// Computes a deterministic `O(V + E)` Dual-Strategy & Safe Niche lowering plan
/// across every function and SSA value in `module`.
pub fn plan_module_dual_lowering(
    module: &ZirModule,
    config: &DualLoweringConfig,
) -> Result<DualLoweringPlan, AbiDualError> {
    validate_module(module)?;
    let primary_strategy = config.profile.lowering_strategy();
    let export_vals = collect_export_boundary_values(module, config);

    let mut value_entries = Vec::with_capacity(module.values.len());
    let (mut niched_i64, mut niched_ptr, mut niched_f64, mut unboxed_single) =
        (0usize, 0usize, 0usize, 0usize);

    for raw in 0..module.values.len() {
        let vid = ValueId(u32::try_from(raw).unwrap_or(u32::MAX));
        let fact = module.edge_fact(vid);
        let ty = fact.map_or(&ZirType::Unknown, |f| &f.ty);
        let dom = fact.and_then(|f| f.domain.as_ref());
        let ctx = effective_value_ctx(vid, config, &export_vals);
        let witness = compute_layout_witness(ty, dom);
        let niche = classify_dual_niche(ty, dom, ctx);
        match niche.kind {
            DualNicheKind::NichedI64 { .. } => niched_i64 += 1,
            DualNicheKind::NichedPtr { .. } => niched_ptr += 1,
            DualNicheKind::NichedF64 => niched_f64 += 1,
            DualNicheKind::UnboxedSingleton => unboxed_single += 1,
            DualNicheKind::UnboxedScalar | DualNicheKind::StandardWord => {}
        }
        value_entries.push(ValueLoweringEntry {
            value: vid,
            witness,
            niche,
        });
    }

    let mut func_plans = Vec::with_capacity(module.funcs.len());
    let (mut witness_table_func_count, mut monomorphized_func_count) = (0usize, 0usize);
    for raw in 0..module.funcs.len() {
        let fid = FuncId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(fp) = plan_single_func(
            module,
            fid,
            primary_strategy,
            &value_entries,
            config,
            &export_vals,
        ) {
            if fp.uses_witness_table_params {
                witness_table_func_count += 1;
            } else {
                monomorphized_func_count += 1;
            }
            func_plans.push(fp);
        }
    }

    let mut plan = DualLoweringPlan {
        profile: config.profile,
        strategy: primary_strategy,
        func_plans,
        value_entries,
        niched_i64_count: niched_i64,
        niched_ptr_count: niched_ptr,
        niched_f64_count: niched_f64,
        unboxed_singleton_count: unboxed_single,
        witness_table_func_count,
        monomorphized_func_count,
        plan_digest: [0u8; 32],
    };
    plan.plan_digest = hash_dual_plan(&plan);
    Ok(plan)
}

/// Verifies the **One Representation Per Type** invariant (`design/05-04 §1.5(2)`):
/// a concrete type produces the exact same [`super::LayoutWitnessTable`] across
/// [`LoweringStrategy::MonomorphizedSpeed`] and [`LoweringStrategy::LayoutPolymorphicWitness`].
pub fn verify_one_repr_per_type(
    speed_plan: &DualLoweringPlan,
    witness_plan: &DualLoweringPlan,
) -> Result<(), AbiDualError> {
    if speed_plan.value_entries.len() != witness_plan.value_entries.len() {
        return Err(AbiDualError::InvariantViolation(
            "value count diverged between speed and witness plans",
        ));
    }
    for (s, w) in speed_plan
        .value_entries
        .iter()
        .zip(witness_plan.value_entries.iter())
    {
        if s.value != w.value || s.witness != w.witness {
            return Err(AbiDualError::InvariantViolation(
                "One Representation Per Type violated across lowering strategies",
            ));
        }
    }
    Ok(())
}

fn verify_value_entries(
    module: &ZirModule,
    plan: &DualLoweringPlan,
    config: &DualLoweringConfig,
    export_vals: &FastHashSet<ValueId>,
) -> Result<(), AbiDualError> {
    let (mut n_i64, mut n_ptr, mut n_f64, mut n_single) = (0usize, 0usize, 0usize, 0usize);
    for (idx, entry) in plan.value_entries.iter().enumerate() {
        if entry.value.0 as usize != idx {
            return Err(AbiDualError::InvariantViolation(
                "value_entries out of canonical ValueId order",
            ));
        }
        if hash_layout_witness(&entry.witness) != entry.witness.layout_digest {
            return Err(AbiDualError::InvariantViolation(
                "value LayoutWitnessTable digest mismatch",
            ));
        }
        if !entry.niche.abi_boundary_materializes_word {
            return Err(AbiDualError::InvariantViolation(
                "value niche plan broke abi_boundary_materializes_word invariant",
            ));
        }
        let ctx = effective_value_ctx(entry.value, config, export_vals);
        if !ctx.boundary.allows_internal_niche() && entry.niche.kind != DualNicheKind::StandardWord
        {
            return Err(AbiDualError::InvariantViolation(
                "external ABI boundary value did not materialize StandardWord",
            ));
        }
        let fact = module.edge_fact(entry.value);
        let ty = fact.map_or(&ZirType::Unknown, |f| &f.ty);
        let dom = fact.and_then(|f| f.domain.as_ref());
        if entry.witness != compute_layout_witness(ty, dom)
            || entry.niche != classify_dual_niche(ty, dom, ctx)
        {
            return Err(AbiDualError::InvariantViolation(
                "value witness or niche plan disagrees with module type and domain",
            ));
        }
        match entry.niche.kind {
            DualNicheKind::NichedI64 { .. } => n_i64 += 1,
            DualNicheKind::NichedPtr { .. } => n_ptr += 1,
            DualNicheKind::NichedF64 => n_f64 += 1,
            DualNicheKind::UnboxedSingleton => n_single += 1,
            DualNicheKind::UnboxedScalar | DualNicheKind::StandardWord => {}
        }
    }
    if n_i64 != plan.niched_i64_count
        || n_ptr != plan.niched_ptr_count
        || n_f64 != plan.niched_f64_count
        || n_single != plan.unboxed_singleton_count
    {
        return Err(AbiDualError::InvariantViolation(
            "value niche summary counts disagree with value_entries",
        ));
    }
    Ok(())
}

fn verify_sealed_results(
    module: &ZirModule,
    f: &DualFuncPlan,
    results: &[ValueId],
    config: &DualLoweringConfig,
    export_vals: &FastHashSet<ValueId>,
) -> Result<(), AbiDualError> {
    if f.sealed_results.len() != results.len() {
        return Err(AbiDualError::InvariantViolation(
            "func_plan sealed_results length disagrees with region results",
        ));
    }
    let is_export = config.abi_export_funcs.contains(&f.func);
    for (sr, &rv) in f.sealed_results.iter().zip(results.iter()) {
        if sr.requires_witness_table {
            return Err(AbiDualError::InvariantViolation(
                "SealedResultRow must not require witness table overhead",
            ));
        }
        if !sr.niche_plan.abi_boundary_materializes_word {
            return Err(AbiDualError::InvariantViolation(
                "SealedResultRow broke abi_boundary_materializes_word invariant",
            ));
        }
        if is_export && sr.niche_plan.kind != DualNicheKind::StandardWord {
            return Err(AbiDualError::InvariantViolation(
                "exported function result did not materialize StandardWord at ABI boundary",
            ));
        }
        let fact = module.edge_fact(rv);
        let ty = fact.map_or(&ZirType::Unknown, |ef| &ef.ty);
        let dom = fact.and_then(|ef| ef.domain.as_ref());
        let rctx = effective_value_ctx(rv, config, export_vals);
        if sr != &seal_result_row(ty, dom, rctx) {
            return Err(AbiDualError::InvariantViolation(
                "SealedResultRow disagrees with module result type and domain",
            ));
        }
    }
    Ok(())
}

fn verify_func_plans(
    module: &ZirModule,
    plan: &DualLoweringPlan,
    config: &DualLoweringConfig,
    export_vals: &FastHashSet<ValueId>,
) -> Result<(), AbiDualError> {
    let primary = config.profile.lowering_strategy();
    let (mut wt_cnt, mut mono_cnt) = (0usize, 0usize);
    for (idx, f) in plan.func_plans.iter().enumerate() {
        if f.func.0 as usize != idx {
            return Err(AbiDualError::InvariantViolation(
                "func_plans out of canonical FuncId order",
            ));
        }
        let Some(region) = module
            .funcs
            .get(f.func)
            .and_then(|fd| module.regions.get(fd.body))
        else {
            return Err(AbiDualError::InvariantViolation(
                "func_plan references missing module function or body region",
            ));
        };
        let exp_poly = config.polymorphic_funcs.contains(&f.func);
        let exp_strat = if exp_poly {
            primary
        } else {
            LoweringStrategy::MonomorphizedSpeed
        };
        let exp_wt = exp_poly && exp_strat == LoweringStrategy::LayoutPolymorphicWitness;
        if f.is_polymorphic != exp_poly
            || f.strategy != exp_strat
            || f.uses_witness_table_params != exp_wt
        {
            return Err(AbiDualError::InvariantViolation(
                "func_plan strategy or witness-table flags disagree with config",
            ));
        }
        if f.param_witnesses.len() != region.params.len()
            || f.param_witnesses
                .iter()
                .zip(region.params.iter())
                .any(|(pw, &pv)| {
                    plan.value_entries
                        .get(pv.0 as usize)
                        .is_none_or(|e| &e.witness != pw)
                })
        {
            return Err(AbiDualError::InvariantViolation(
                "func_plan param_witnesses disagree with region parameters",
            ));
        }
        verify_sealed_results(module, f, &region.results, config, export_vals)?;
        if f.uses_witness_table_params {
            wt_cnt += 1;
        } else {
            mono_cnt += 1;
        }
    }
    if wt_cnt != plan.witness_table_func_count || mono_cnt != plan.monomorphized_func_count {
        return Err(AbiDualError::InvariantViolation(
            "function lowering summary counts disagree with func_plans",
        ));
    }
    Ok(())
}

/// Independently audits `plan` against `(module, config)` in `O(V + E)` time:
/// ZIR validity, profile/strategy agreement, digest integrity, per-value witness &
/// niche re-derivation, canonical `ValueId`/`FuncId` ordering, parameter/result ABI
/// boundary compliance (`StandardWord` on `@export("c")` params & results), and all
/// 6 summary counts.
pub fn verify_dual_lowering_plan(
    module: &ZirModule,
    plan: &DualLoweringPlan,
    config: &DualLoweringConfig,
) -> Result<(), AbiDualError> {
    validate_module(module)?;
    if plan.profile != config.profile {
        return Err(AbiDualError::InvariantViolation(
            "dual-strategy plan profile disagrees with caller config",
        ));
    }
    if plan.strategy != config.profile.lowering_strategy() {
        return Err(AbiDualError::InvariantViolation(
            "dual-strategy plan strategy disagrees with build profile",
        ));
    }
    if hash_dual_plan(plan) != plan.plan_digest {
        return Err(AbiDualError::InvariantViolation(
            "dual-strategy plan digest mismatch",
        ));
    }
    if plan.value_entries.len() != module.values.len() {
        return Err(AbiDualError::InvariantViolation(
            "value_entries length does not match module values",
        ));
    }
    if plan.func_plans.len() != module.funcs.len() {
        return Err(AbiDualError::InvariantViolation(
            "func_plans length does not match module functions",
        ));
    }
    let export_vals = collect_export_boundary_values(module, config);
    verify_value_entries(module, plan, config, &export_vals)?;
    verify_func_plans(module, plan, config, &export_vals)
}
