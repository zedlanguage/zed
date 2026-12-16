//! Executable-root tree-shaking bridge for `zed-driver` JIT and standalone
//! AOT lowering (`R9-04b/tree-shake-pipeline-cg`, `design/05-04 §1.6`).
//!
//! Ensures standalone executables (`emit_aot_for_unit`) and single-entry JIT
//! runs (`compile_jit_for_unit`) prune unreachable non-`local` helpers,
//! dead-branch-only callees, and superseded unspecialized originals down to
//! `entry` (plus explicit `@export(...)` FFI entrypoints for AOT), while
//! remapping attached `@fuel(n)` budgets cleanly.

#![forbid(unsafe_code)]

use zed_check::elab::reach::decl_has_export_annot;
use zed_codegen::strategy::TargetSpec;
use zed_codegen::{
    AotConfig, AotObject, FuelLimits, JitConfig, JitModule, emit_module_object_with_exit_reclaim,
    emit_module_object_with_fuel_and_exit_reclaim,
};
use zed_hash::FastHashSet;
use zed_stage::{TreeShakeStats, executable_entry_roots, shake_residual_module};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{FuncId, ModuleRcPlan, ZirModule, compute_reachable_funcs};

use crate::DriverError;
use crate::oracle::fuel_bridge::extract_codegen_fuel_limits;
use crate::pipeline::{BuildConfig, CompiledUnit};

/// Collects [`FuncId`]s in `unit`'s `ResidualZir` corresponding to top-level
/// declarations carrying an explicit `@export(...)` annotation (e.g. `@export("c")`).
#[must_use]
pub(crate) fn collect_explicit_export_fids(unit: &CompiledUnit) -> Vec<FuncId> {
    let Some(elab) = unit.elaborated() else {
        return Vec::new();
    };
    let remap = unit
        .residual()
        .map(|r| r.tree_shake_stats.func_remap.as_slice());
    let parsed = &unit.staged.parsed;
    let resolved = &unit.staged.resolved;
    let mut out = Vec::new();
    let mut seen = FastHashSet::default();
    for &raw_id in &parsed.top_decls {
        if !decl_has_export_annot(&parsed.arena, raw_id, &unit.interner) {
            continue;
        }
        let did = unwrap_decl_annot(&parsed.arena, raw_id);
        let Some(def_id) = resolved.decl_def(did) else {
            continue;
        };
        let Some(&pre_fid) = elab.func_ids.get(def_id) else {
            continue;
        };
        let mapped = match remap {
            Some(map) => map.get(pre_fid.0 as usize).copied().flatten(),
            None => Some(pre_fid),
        };
        if let Some(fid) = mapped
            && seen.insert(fid)
        {
            out.push(fid);
        }
    }
    out
}

fn has_executable_entry(unit: Option<&CompiledUnit>, module: &ZirModule) -> bool {
    let Some(entry_fid) = module.entry else {
        return false;
    };
    let Some(u) = unit else {
        return true;
    };
    let Some(f) = module.funcs.get(entry_fid) else {
        return false;
    };
    matches!(u.interner.resolve(f.name), Some("main" | "__entry"))
}

/// Tree-shakes `module` strictly from `module.entry` (plus explicit
/// `@export(...)` roots when `keep_explicit_exports` is `true`) whenever the
/// unit has a real executable entrypoint (`main` or synthesized `__entry`),
/// preserving exported library APIs on library units without `main`. Returns
/// `Ok(None)` without copying when every function in `module` is already
/// reachable.
pub(crate) fn shake_for_executable_lowering(
    unit: Option<&CompiledUnit>,
    module: &ZirModule,
    keep_explicit_exports: bool,
) -> Result<Option<(ZirModule, ModuleRcPlan, TreeShakeStats)>, DriverError> {
    if !has_executable_entry(unit, module) {
        return Ok(None);
    }
    let extra = match (unit, keep_explicit_exports) {
        (Some(u), true) => collect_explicit_export_fids(u),
        _ => Vec::new(),
    };
    let roots = executable_entry_roots(module, &extra);
    let reach = compute_reachable_funcs(module, &roots).map_err(zed_stage::StageError::from)?;
    if reach.iter().all(|&live| live) {
        return Ok(None);
    }
    let (shaken, rc_plan, stats) = shake_residual_module(module.clone(), &roots)?;
    Ok(Some((shaken, rc_plan, stats)))
}

/// Remaps `fuel` through `unit.residual().tree_shake_stats.func_remap` when
/// targeting `ResidualZir` (`use_residual == true`), and optionally through a
/// subsequent executable tree-shake remap `exec_remap`.
#[must_use]
pub(crate) fn remap_unit_fuel_limits(
    unit: &CompiledUnit,
    fuel: FuelLimits,
    use_residual: bool,
    exec_remap: Option<&[Option<FuncId>]>,
) -> FuelLimits {
    if fuel.is_empty() {
        return fuel;
    }
    let after_res = if use_residual
        && let Some(res) = unit.residual()
        && res.tree_shake_stats.funcs_removed > 0
    {
        fuel.remap(&res.tree_shake_stats.func_remap)
    } else {
        fuel
    };
    match exec_remap {
        Some(map) => after_res.remap(map),
        None => after_res,
    }
}

fn unwrap_decl_annot(ast: &AstArena, mut decl_id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(decl_id) {
        decl_id = *decl;
    }
    decl_id
}

/// Compiles `module` via Cranelift JIT specialized for `target`, pruning
/// unreachable functions down to `module.entry` and remapping `unit`'s
/// `@fuel(n)` limits whenever present.
pub(crate) fn compile_jit_shaken(
    unit: Option<&CompiledUnit>,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    cfg: JitConfig,
    (use_residual, target): (bool, &TargetSpec),
) -> Result<JitModule, DriverError> {
    let shaken = shake_for_executable_lowering(unit, module, false)?;
    let (eff_mod, eff_rc, exec_remap) = match &shaken {
        Some((m, rc, stats)) => (m, rc, Some(stats.func_remap.as_slice())),
        None => (module, rc_plan, None),
    };
    let fuel = unit.map(|u| {
        let raw_fuel = extract_codegen_fuel_limits(u);
        remap_unit_fuel_limits(u, raw_fuel, use_residual, exec_remap)
    });
    JitModule::compile_for_target(eff_mod, eff_rc, cfg, fuel.as_ref(), target)
        .map_err(DriverError::from)
}

/// Emits a relocatable AOT object for `unit`, pruning unreachable functions
/// down to `entry` + explicit `@export(...)` roots and remapping `@fuel(n)`
/// limits whenever present.
pub(crate) fn emit_aot_shaken(
    unit: &CompiledUnit,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    config: &BuildConfig,
) -> Result<AotObject, DriverError> {
    emit_aot_shaken_with_module(unit, module, rc_plan, config).map(|(obj, _)| obj)
}

/// Emits a relocatable AOT object for `unit` and also returns the post-shake
/// [`ZirModule`] when executable tree-shaking compacted `FuncId`s, so callers
/// like `zedc size` align ELF `zed_fn_K` / `zed_entry_K` symbols with the exact
/// shaken function table.
fn emit_aot_module_inner(
    eff_mod: &ZirModule,
    eff_rc: &ModuleRcPlan,
    sources: &zed_span::SourceMap,
    interner: &zed_intern::Interner,
    (atoms, file_id): (zed_codegen::AtomTable, zed_span::FileId),
    fuel: &FuelLimits,
    config: &BuildConfig,
) -> Result<AotObject, DriverError> {
    let module_name = sources
        .get(file_id)
        .map_or("zed_unit", |f| f.name())
        .to_owned();
    let cfg = AotConfig {
        opt_level: config.opt_level,
        enable_proof_opts: config.enable_proof_opts,
        atoms,
        emit_dwarf: config.emit_dwarf,
        emit_main: true,
        stack_limit: config.stack_limit,
        port_caps: config.port_caps.clone(),
        main_limits: config.main_limits,
        output_mode: config.output_mode,
        comp_dir: config.comp_dir.clone(),
        module_name,
        target: config.target,
    };
    let (srcs, int) = (Some(sources), Some(interner));
    let res = if !fuel.is_empty() {
        emit_module_object_with_fuel_and_exit_reclaim(
            eff_mod,
            eff_rc,
            srcs,
            int,
            &cfg,
            fuel,
            config.exit_reclaim,
        )
    } else {
        emit_module_object_with_exit_reclaim(eff_mod, eff_rc, srcs, int, &cfg, config.exit_reclaim)
    };
    res.map_err(DriverError::from)
}

pub(crate) fn emit_aot_shaken_with_module(
    unit: &CompiledUnit,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    config: &BuildConfig,
) -> Result<(AotObject, Option<ZirModule>), DriverError> {
    let shaken = shake_for_executable_lowering(Some(unit), module, true)?;
    let (eff_mod, eff_rc, exec_remap) = match &shaken {
        Some((m, rc, stats)) => (m, rc, Some(stats.func_remap.as_slice())),
        None => (module, rc_plan, None),
    };
    let raw_fuel = extract_codegen_fuel_limits(unit);
    let fuel = remap_unit_fuel_limits(unit, raw_fuel, true, exec_remap);
    let obj = emit_aot_module_inner(
        eff_mod,
        eff_rc,
        &unit.sources,
        &unit.interner,
        (unit.atoms, unit.file_id),
        &fuel,
        config,
    )?;
    Ok((obj, shaken.map(|(m, _, _)| m)))
}

/// Consumes `unit`, immediately dropping dead frontend/staging arenas (`parsed`,
/// `resolved`, `typed`, `elaborated`, `staging`, `egraph_certs`) before shaking
/// `ResidualZir` by value and invoking Cranelift AOT emission.
pub(crate) fn emit_aot_shaken_consuming(
    unit: CompiledUnit,
    config: &BuildConfig,
) -> Result<AotObject, DriverError> {
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(crate::DiagFormat::Plain),
        });
    }
    let extra = collect_explicit_export_fids(&unit);
    let raw_fuel = extract_codegen_fuel_limits(&unit);
    let fuel_after_res = remap_unit_fuel_limits(&unit, raw_fuel, true, None);
    let has_exec = unit
        .residual()
        .is_some_and(|r| has_executable_entry(Some(&unit), &r.residual_module));
    let CompiledUnit {
        sources,
        file_id,
        interner,
        atoms,
        staged,
        ..
    } = unit;
    let res = staged.residual.ok_or(DriverError::MissingEntry)?;
    let zed_stage::ResidualZir {
        residual_module,
        residual_rc_plan,
        ..
    } = res;
    drop(staged.parsed);
    drop(staged.resolved);
    drop(staged.typed);
    drop(staged.elaborated);
    drop(staged.staging);
    drop(staged.known);
    drop(staged.spec);
    drop(staged.spec_dedup);
    drop(staged.rec_effects);
    let (eff_mod, eff_rc, exec_remap) = if has_exec {
        let roots = executable_entry_roots(&residual_module, &extra);
        let reach = compute_reachable_funcs(&residual_module, &roots)
            .map_err(zed_stage::StageError::from)?;
        if reach.iter().all(|&live| live) {
            (residual_module, residual_rc_plan, None)
        } else {
            drop(residual_rc_plan);
            let (shaken, rc_plan, stats) = shake_residual_module(residual_module, &roots)?;
            (shaken, rc_plan, Some(stats.func_remap))
        }
    } else {
        (residual_module, residual_rc_plan, None)
    };
    let fuel = match exec_remap.as_deref() {
        Some(map) if !fuel_after_res.is_empty() => fuel_after_res.remap(map),
        _ => fuel_after_res,
    };
    emit_aot_module_inner(
        &eff_mod,
        &eff_rc,
        &sources,
        &interner,
        (atoms, file_id),
        &fuel,
        config,
    )
}

#[cfg(test)]
mod tests {
    use zed_codegen::strategy::TargetSpec;
    use zed_codegen::{FuelLimits, JitConfig};
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, FuncId, ModuleBuilder, RegionId, ZirType, plan_module_rc};

    use super::{
        collect_explicit_export_fids, compile_jit_shaken, has_executable_entry,
        remap_unit_fuel_limits, shake_for_executable_lowering,
    };
    use crate::{CompileConfig, compile_source};

    #[test]
    fn tree_shake_bridge_entry_and_error_edges() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let mut b = ModuleBuilder::new();
        let (f0, r0, _) = b
            .begin_function(interner.intern("m"), &[], true, sp)
            .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (_, c1) = b
            .emit_const(r0, ConstVal::Int(Int::from(1)), int_f, sp)
            .unwrap_or((zed_zir::NodeId(0), zed_zir::ValueId(0)));
        let _ = b.set_region_results(r0, &[c1]);
        let no_entry = b.finish();
        assert!(!has_executable_entry(None, &no_entry));
        let mut with_entry = no_entry.clone();
        with_entry.entry = Some(f0);
        assert!(has_executable_entry(None, &with_entry));
        assert_eq!(
            plan_module_rc(&with_entry).map(|rc| compile_jit_shaken(
                None,
                &with_entry,
                &rc,
                JitConfig::default(),
                (false, &TargetSpec::default())
            )
            .is_ok()),
            Ok(true)
        );
        let mut bad_entry = no_entry;
        bad_entry.entry = Some(FuncId(99));
        assert!(shake_for_executable_lowering(None, &bad_entry, false).is_err());

        assert_eq!(
            compile_source(
                "err.zed",
                "main() -> int = unknown_x;",
                CompileConfig::default()
            )
            .map(|u| collect_explicit_export_fids(&u).is_empty()),
            Ok(true)
        );
        assert_eq!(
            compile_source(
                "no_stage.zed",
                "@export(\"c\")\nstruct S { x: int }\n@export(\"c\")\nf(x: i64) -> i64 = x;\nmain() -> int = 0;\n",
                CompileConfig::default(),
            )
            .map(|mut u| {
                u.staged.residual = None;
                collect_explicit_export_fids(&u).len()
            }),
            Ok(1)
        );
        assert_eq!(
            compile_source("ok.zed", "main() -> int = 1;", CompileConfig::default()).map(|u| {
                let no_exec = !has_executable_entry(Some(&u), &bad_entry);
                let fuel = FuelLimits::new().with_limit(FuncId(0), 5);
                let mapped = remap_unit_fuel_limits(&u, fuel, true, Some(&[Some(FuncId(0))]));
                (no_exec, mapped.limit_of(FuncId(0)))
            }),
            Ok((true, Some(5)))
        );
    }
}
