//! Layer-4 driver lowering for pending symbolic (`diff`, `simplify`, `expand`)
//! and higher-order (`hvp`) AD sites plus Griewank–Walther Revolve checkpoint
//! schedule verification (`R6-02b`).

#![forbid(unsafe_code)]

use zed_check::ad::E_AD_UNSUPPORTED;
use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_opt::ad_opt::{HvpConfig, hvp_function, plan_revolve, simulate_revolve_plan};
use zed_opt::symbolic::{
    AlgebraLaws, BinderSpec, SymArena, WorkBudget, anf, cnf, collect, derivative, dnf, expand,
    from_zir_region_with_math, integral, nnf, simplify, to_zir_region_with_math,
};
use zed_span::{SourceMap, Span};
use zed_stage::StagedUnit;
use zed_zir::{
    FuncId, JvpConfig, JvpKinkPolicy, JvpMathCatalog, JvpMathOp, JvpMode, ModuleRcPlan, VjpConfig,
    VjpTapePolicy, ZirAdKind, ZirAdSite, ZirModule, ad_helper_sym_seed, apply_alias_facts,
    compact_module_funcs, extract_func_subgraph, gradient_function, jvp_function, plan_module_rc,
    splice_func_no_compact_seeded, validate_module, verify_rc_balance, vjp_function,
};

use crate::diag_bridge::{DiagFormat, render_diagnostics};
use crate::{DriverError, rt_err};

#[derive(Clone, Copy)]
enum SymSiteKind {
    Diff,
    Simplify,
    Expand,
    Integral,
    Nnf,
    Anf,
    Dnf,
    Cnf,
    Collect,
}

impl SymSiteKind {
    const fn name(self) -> &'static str {
        match self {
            Self::Diff => "derivative",
            Self::Simplify => "simplify",
            Self::Expand => "expand",
            Self::Integral => "integral",
            Self::Nnf => "nnf",
            Self::Anf => "anf",
            Self::Dnf => "dnf",
            Self::Cnf => "cnf",
            Self::Collect => "collect",
        }
    }
}

fn sym_diag_err(
    sym_kind: SymSiteKind,
    span: Span,
    sources: Option<&SourceMap>,
    err: impl std::fmt::Display,
) -> DriverError {
    let msg = format!("symbolic `{}` failed: {err}", sym_kind.name());
    let doc = DiagDoc::error(E_AD_UNSUPPORTED, span, msg);
    let empty;
    let map = match sources {
        Some(s) => s,
        None => {
            empty = SourceMap::new();
            &empty
        }
    };
    let rendered = render_diagnostics(&[doc], map, DiagFormat::Plain);
    DriverError::CompileFailed {
        error_count: 1,
        rendered,
    }
}

#[derive(Clone, Copy)]
enum DeferredAdKind {
    Jvp,
    Vjp,
    Grad,
}

/// Completes all pending Layer-4 symbolic/HVP AD sites across both
/// `elaborated.module` (Pre-PE) and `residual.residual_module` (Post-PE),
/// validates any configured Revolve checkpoint schedules, re-verifies Perceus
/// RC balance, and refreshes `elaborated.kernel` from the finalized ZIR.
pub(crate) fn lower_staged_ad_sites(
    staged: &mut StagedUnit,
    interner: &Interner,
    sources: Option<&SourceMap>,
) -> Result<(), DriverError> {
    let Some(elab) = staged.elaborated.as_mut() else {
        return Ok(());
    };
    if elab.module.ad_sites.is_empty() {
        return Ok(());
    }
    verify_revolve_schedules(&elab.module.ad_sites)?;

    let mut lowered_elab = false;
    if elab.module.has_pending_ad_sites() {
        lower_pending_sites_in_module(&mut elab.module, interner, sources)?;
        elab.rc_plan = revalidate_and_plan_rc(&mut elab.module)?;
        elab.kernel =
            zed_check::elab::zir_module_to_kernel_oracle(&elab.module, interner).map_err(rt_err)?;
        lowered_elab = true;
    }

    if let Some(res) = staged.residual.as_mut()
        && (res.residual_module.has_pending_ad_sites() || lowered_elab)
    {
        if res.residual_module.has_pending_ad_sites() {
            lower_pending_sites_in_module(&mut res.residual_module, interner, sources)?;
        }
        res.residual_rc_plan = revalidate_and_plan_rc(&mut res.residual_module)?;
    }
    Ok(())
}

fn verify_revolve_schedules(sites: &[ZirAdSite]) -> Result<(), DriverError> {
    for site in sites {
        if let (Some(slots), Some(steps)) = (site.checkpoints, site.steps) {
            let plan = plan_revolve(steps, slots.max(1)).map_err(rt_err)?;
            let sim = simulate_revolve_plan(&plan).map_err(rt_err)?;
            if !sim.exact_reverse_order || sim.peak_live_slots > plan.max_slots {
                return Err(rt_err("Revolve checkpoint simulation invariant violated"));
            }
        }
    }
    Ok(())
}

fn math_catalog_roots(catalog: &JvpMathCatalog) -> Vec<FuncId> {
    [
        JvpMathOp::Sin,
        JvpMathOp::Cos,
        JvpMathOp::Tan,
        JvpMathOp::Exp,
        JvpMathOp::Log,
        JvpMathOp::Sqrt,
        JvpMathOp::Fma,
    ]
    .into_iter()
    .filter_map(|op| catalog.lookup_op(op))
    .collect()
}

const fn sym_site_kind(kind: ZirAdKind) -> Option<SymSiteKind> {
    match kind {
        ZirAdKind::SymDiff => Some(SymSiteKind::Diff),
        ZirAdKind::SymSimplify => Some(SymSiteKind::Simplify),
        ZirAdKind::SymExpand => Some(SymSiteKind::Expand),
        ZirAdKind::SymIntegral => Some(SymSiteKind::Integral),
        ZirAdKind::SymNnf => Some(SymSiteKind::Nnf),
        ZirAdKind::SymAnf => Some(SymSiteKind::Anf),
        ZirAdKind::SymDnf => Some(SymSiteKind::Dnf),
        ZirAdKind::SymCnf => Some(SymSiteKind::Cnf),
        ZirAdKind::SymCollect => Some(SymSiteKind::Collect),
        ZirAdKind::Jvp | ZirAdKind::Vjp | ZirAdKind::Grad | ZirAdKind::Hvp => None,
    }
}

fn lower_pending_sites_in_module(
    module: &mut ZirModule,
    interner: &Interner,
    sources: Option<&SourceMap>,
) -> Result<(), DriverError> {
    let math_full = JvpMathCatalog::from_module(module, interner);
    let math_roots = math_catalog_roots(&math_full);
    let mut helper_sym = ad_helper_sym_seed(module);
    let site_count = module.ad_sites.len();
    let mut spliced_any = false;
    for idx in 0..site_count {
        let site = module.ad_sites[idx].clone();
        if site.lowered {
            continue;
        }
        if let Some(sk) = sym_site_kind(site.kind) {
            lower_symbolic_site(module, site, sk, &math_full, sources, &mut helper_sym)?;
        } else {
            match site.kind {
                ZirAdKind::Hvp => {
                    lower_hvp_site(module, site, &math_roots, interner, &mut helper_sym)?;
                }
                ZirAdKind::Jvp => lower_deferred_first_order_site(
                    module,
                    site,
                    DeferredAdKind::Jvp,
                    &math_roots,
                    interner,
                    &mut helper_sym,
                )?,
                ZirAdKind::Vjp => lower_deferred_first_order_site(
                    module,
                    site,
                    DeferredAdKind::Vjp,
                    &math_roots,
                    interner,
                    &mut helper_sym,
                )?,
                ZirAdKind::Grad => lower_deferred_first_order_site(
                    module,
                    site,
                    DeferredAdKind::Grad,
                    &math_roots,
                    interner,
                    &mut helper_sym,
                )?,
                _ => {}
            }
        }
        spliced_any = true;
        module.ad_sites[idx].lowered = true;
    }
    if spliced_any {
        compact_module_funcs(module).map_err(rt_err)?;
    }
    Ok(())
}

fn eval_symbolic_op(
    arena: &mut SymArena,
    bundle: &mut zed_opt::symbolic::ZirSymBundle,
    site: &ZirAdSite,
    sym_kind: SymSiteKind,
    laws: AlgebraLaws,
    site_span: Span,
    sources: Option<&SourceMap>,
) -> Result<zed_opt::symbolic::SymId, DriverError> {
    let b = WorkBudget::DEFAULT;
    let res = match sym_kind {
        SymSiteKind::Diff => {
            let axis = u32::try_from(site.axis).unwrap_or(0);
            derivative(arena, bundle.expr, axis, laws, b).map(|d| {
                if !arena.contains_float(d.expr) || laws == AlgebraLaws::Reals {
                    simplify(arena, d.expr, &bundle.assumptions, laws, b).map_or(d.expr, |s| s.expr)
                } else {
                    d.expr
                }
            })
        }
        SymSiteKind::Simplify => {
            simplify(arena, bundle.expr, &bundle.assumptions, laws, b).map(|r| r.expr)
        }
        SymSiteKind::Expand => expand(arena, bundle.expr, laws, b).map(|r| r.1.expr),
        SymSiteKind::Integral => {
            let const_idx = u32::try_from(bundle.assumptions.specs().len()).unwrap_or(1);
            integral(arena, bundle.expr, 0, const_idx, &bundle.assumptions, b).map(|r| {
                bundle
                    .assumptions
                    .push(BinderSpec::new(bundle.result_carrier));
                r.expr
            })
        }
        SymSiteKind::Nnf => nnf(arena, bundle.expr, b).map(|r| r.expr),
        SymSiteKind::Anf => anf(arena, bundle.expr, &bundle.assumptions, b).map(|r| r.expr),
        SymSiteKind::Dnf => dnf(arena, bundle.expr, &bundle.assumptions, b).map(|r| r.expr),
        SymSiteKind::Cnf => cnf(arena, bundle.expr, &bundle.assumptions, b).map(|r| r.expr),
        SymSiteKind::Collect => collect(arena, bundle.expr, &bundle.assumptions, b).map(|r| r.expr),
    };
    res.map_err(|err| sym_diag_err(sym_kind, site_span, sources, err))
}

fn lower_symbolic_site(
    module: &mut ZirModule,
    site: ZirAdSite,
    sym_kind: SymSiteKind,
    math: &JvpMathCatalog,
    sources: Option<&SourceMap>,
    helper_sym: &mut u32,
) -> Result<(), DriverError> {
    let Some(fdef) = module.funcs.get(site.primal_func).copied() else {
        return Err(rt_err("symbolic AD primal function out of bounds"));
    };
    let site_span = module
        .funcs
        .get(site.func)
        .map_or(fdef.span, |dst| dst.span);
    let mut arena = SymArena::new();
    let mut bundle = from_zir_region_with_math(module, fdef.body, &mut arena, math)
        .map_err(|err| sym_diag_err(sym_kind, site_span, sources, err))?;
    let laws = if site.use_reals {
        AlgebraLaws::Reals
    } else {
        AlgebraLaws::StrictIeee
    };
    let root_expr = eval_symbolic_op(
        &mut arena,
        &mut bundle,
        &site,
        sym_kind,
        laws,
        site_span,
        sources,
    )?;
    let Some(dst_def) = module.funcs.get(site.func).copied() else {
        return Err(rt_err("symbolic AD target function out of bounds"));
    };
    let (sym_mod, extern_map) = to_zir_region_with_math(
        &arena,
        root_expr,
        &bundle.assumptions,
        dst_def.name,
        dst_def.span,
        math,
    )
    .map_err(rt_err)?;
    splice_func_no_compact_seeded(
        module,
        site.func,
        &sym_mod,
        FuncId(0),
        &extern_map,
        helper_sym,
    )
    .map_err(rt_err)
}

fn lower_hvp_site(
    module: &mut ZirModule,
    site: ZirAdSite,
    math_roots: &[FuncId],
    interner: &Interner,
    helper_sym: &mut u32,
) -> Result<(), DriverError> {
    let (sub_mod, sub_root) =
        extract_func_subgraph(module, site.primal_func, math_roots).map_err(rt_err)?;
    let math = JvpMathCatalog::from_module(&sub_mod, interner);
    let nd_sym = interner.get("notDifferentiable").unwrap_or(SymId(0));
    let mut cfg = if site.use_reals {
        HvpConfig::reals(nd_sym)
    } else {
        HvpConfig::strict_ieee(nd_sym)
    }
    .with_math(math)
    .with_ad_opt(true)
    .with_return_grad_and_hvp(false);
    if site.kinks_zero {
        cfg.vjp.kink_policy = JvpKinkPolicy::ZeroSubgradient;
    }
    if let Some(slots) = site.checkpoints {
        cfg = cfg.with_tape_policy(VjpTapePolicy::Checkpointed {
            max_slots: slots.max(1),
            step_hint: site.steps,
        });
    }
    let res = hvp_function(&sub_mod, sub_root, &cfg).map_err(rt_err)?;
    splice_func_no_compact_seeded(
        module,
        site.func,
        &res.module,
        res.hvp_func,
        &[],
        helper_sym,
    )
    .map_err(rt_err)
}

fn lower_deferred_first_order_site(
    module: &mut ZirModule,
    site: ZirAdSite,
    ad_kind: DeferredAdKind,
    math_roots: &[FuncId],
    interner: &Interner,
    helper_sym: &mut u32,
) -> Result<(), DriverError> {
    let (sub_mod, sub_root) =
        extract_func_subgraph(module, site.primal_func, math_roots).map_err(rt_err)?;
    let math = JvpMathCatalog::from_module(&sub_mod, interner);
    let mode = if site.use_reals {
        JvpMode::Reals
    } else {
        JvpMode::StrictIeee
    };
    let nd_sym = interner.get("notDifferentiable").unwrap_or(SymId(0));
    let kink_policy = if site.kinks_zero {
        JvpKinkPolicy::ZeroSubgradient
    } else {
        JvpKinkPolicy::NotDifferentiableAtom(nd_sym)
    };
    match ad_kind {
        DeferredAdKind::Jvp => {
            let cfg = JvpConfig {
                mode,
                kink_policy,
                math,
            };
            let res = jvp_function(&sub_mod, sub_root, &cfg).map_err(rt_err)?;
            let root = res.jvp_func_of(sub_root).unwrap_or(FuncId(0));
            splice_func_no_compact_seeded(module, site.func, &res.module, root, &[], helper_sym)
                .map_err(rt_err)
        }
        DeferredAdKind::Vjp | DeferredAdKind::Grad => {
            let tape_policy = match site.checkpoints {
                Some(slots) => VjpTapePolicy::Checkpointed {
                    max_slots: slots.max(1),
                    step_hint: site.steps,
                },
                None => VjpTapePolicy::LinearTape,
            };
            let cfg = VjpConfig {
                mode,
                kink_policy,
                math,
                tape_policy,
                tape_budget_bytes: 64 * 1024,
            };
            let raw = if matches!(ad_kind, DeferredAdKind::Grad) {
                gradient_function(&sub_mod, sub_root, &cfg)
            } else {
                vjp_function(&sub_mod, sub_root, &cfg)
            };
            let res = raw.map_err(rt_err)?;
            let root = res.vjp_func_of(sub_root).unwrap_or(FuncId(0));
            splice_func_no_compact_seeded(module, site.func, &res.module, root, &[], helper_sym)
                .map_err(rt_err)
        }
    }
}

fn revalidate_and_plan_rc(module: &mut ZirModule) -> Result<ModuleRcPlan, DriverError> {
    validate_module(module).map_err(rt_err)?;
    let rc_plan = plan_module_rc(module).map_err(rt_err)?;
    apply_alias_facts(module, &rc_plan);
    verify_rc_balance(module, &rc_plan).map_err(rt_err)?;
    Ok(rc_plan)
}

#[cfg(test)]
#[path = "ad_lower_tests.rs"]
mod tests;
