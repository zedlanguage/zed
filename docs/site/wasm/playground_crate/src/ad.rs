//! Symbolic and first/higher-order AD lowering for in-browser playground execution.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_opt::ad_opt::{HvpConfig, hvp_function};
use zed_opt::symbolic::{
    AlgebraLaws, BinderSpec, SymArena, WorkBudget, anf, cnf, collect, derivative, dnf, expand,
    from_zir_region_with_math, integral, nnf, simplify, to_zir_region_with_math,
};
use zed_stage::StagedUnit;
use zed_zir::{
    FuncId, JvpConfig, JvpKinkPolicy, JvpMathCatalog, JvpMathOp, JvpMode, VjpConfig, VjpTapePolicy,
    ZirAdKind, ZirAdSite, ZirModule, ad_helper_sym_seed, apply_alias_facts, compact_module_funcs,
    extract_func_subgraph, gradient_function, jvp_function, plan_module_rc,
    splice_func_no_compact_seeded, validate_module, verify_rc_balance, vjp_function,
};

type AdRes = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy)]
enum SymKind {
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

#[derive(Clone, Copy)]
enum FirstOrderKind {
    Jvp,
    Vjp,
    Grad,
}

pub fn lower_staged_ad(staged: &mut StagedUnit, interner: &Interner) -> Result<(), String> {
    lower_staged_ad_inner(staged, interner).map_err(|e| e.to_string())
}

fn lower_staged_ad_inner(staged: &mut StagedUnit, interner: &Interner) -> AdRes {
    let Some(elab) = staged.elaborated.as_mut() else {
        return Ok(());
    };
    if elab.module.ad_sites.is_empty() || !elab.module.has_pending_ad_sites() {
        return Ok(());
    }
    lower_pending(&mut elab.module, interner)?;
    validate_module(&elab.module)?;
    let rc_plan = plan_module_rc(&elab.module)?;
    apply_alias_facts(&mut elab.module, &rc_plan);
    verify_rc_balance(&elab.module, &rc_plan)?;
    elab.rc_plan = rc_plan;
    let prev_trace = std::mem::take(&mut elab.kernel.def_trace_syms);
    elab.kernel = zed_check::elab::zir_module_to_kernel_oracle(&elab.module, interner)?;
    elab.kernel.def_trace_syms = prev_trace;
    Ok(())
}

fn sym_kind(kind: ZirAdKind) -> Option<SymKind> {
    match kind {
        ZirAdKind::SymDiff => Some(SymKind::Diff),
        ZirAdKind::SymSimplify => Some(SymKind::Simplify),
        ZirAdKind::SymExpand => Some(SymKind::Expand),
        ZirAdKind::SymIntegral => Some(SymKind::Integral),
        ZirAdKind::SymNnf => Some(SymKind::Nnf),
        ZirAdKind::SymAnf => Some(SymKind::Anf),
        ZirAdKind::SymDnf => Some(SymKind::Dnf),
        ZirAdKind::SymCnf => Some(SymKind::Cnf),
        ZirAdKind::SymCollect => Some(SymKind::Collect),
        ZirAdKind::Jvp | ZirAdKind::Vjp | ZirAdKind::Grad | ZirAdKind::Hvp => None,
    }
}

fn math_roots(cat: &JvpMathCatalog) -> Vec<FuncId> {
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
    .filter_map(|op| cat.lookup_op(op))
    .collect()
}

fn lower_pending(module: &mut ZirModule, interner: &Interner) -> AdRes {
    let math_full = JvpMathCatalog::from_module(module, interner);
    let roots = math_roots(&math_full);
    let mut helper_sym = ad_helper_sym_seed(module);
    let count = module.ad_sites.len();
    for idx in 0..count {
        let site = module.ad_sites[idx].clone();
        if site.lowered {
            continue;
        }
        if let Some(sk) = sym_kind(site.kind) {
            lower_sym(module, site, sk, &math_full, &mut helper_sym)?;
        } else {
            let fo = match site.kind {
                ZirAdKind::Hvp => {
                    lower_hvp(module, site, &roots, interner, &mut helper_sym)?;
                    module.ad_sites[idx].lowered = true;
                    continue;
                }
                ZirAdKind::Jvp => FirstOrderKind::Jvp,
                ZirAdKind::Vjp => FirstOrderKind::Vjp,
                _ => FirstOrderKind::Grad,
            };
            lower_first_order(module, site, fo, &roots, interner, &mut helper_sym)?;
        }
        module.ad_sites[idx].lowered = true;
    }
    compact_module_funcs(module)?;
    Ok(())
}

fn lower_sym(
    module: &mut ZirModule,
    site: ZirAdSite,
    kind: SymKind,
    math: &JvpMathCatalog,
    helper_sym: &mut u32,
) -> AdRes {
    let fdef = module
        .funcs
        .get(site.primal_func)
        .copied()
        .ok_or("symbolic AD primal out of bounds")?;
    let mut arena = SymArena::new();
    let mut bundle = from_zir_region_with_math(module, fdef.body, &mut arena, math)?;
    let laws = if site.use_reals {
        AlgebraLaws::Reals
    } else {
        AlgebraLaws::StrictIeee
    };
    let b = WorkBudget::DEFAULT;
    let root = match kind {
        SymKind::Diff => {
            let axis = u32::try_from(site.axis).unwrap_or(0);
            let d = derivative(&mut arena, bundle.expr, axis, laws, b)?;
            if !arena.contains_float(d.expr) || laws == AlgebraLaws::Reals {
                simplify(&mut arena, d.expr, &bundle.assumptions, laws, b)
                    .map_or(d.expr, |s| s.expr)
            } else {
                d.expr
            }
        }
        SymKind::Simplify => simplify(&mut arena, bundle.expr, &bundle.assumptions, laws, b)?.expr,
        SymKind::Expand => expand(&mut arena, bundle.expr, laws, b)?.1.expr,
        SymKind::Integral => {
            let cidx = u32::try_from(bundle.assumptions.specs().len()).unwrap_or(1);
            let r = integral(&mut arena, bundle.expr, 0, cidx, &bundle.assumptions, b)?;
            bundle
                .assumptions
                .push(BinderSpec::new(bundle.result_carrier));
            r.expr
        }
        SymKind::Nnf => nnf(&mut arena, bundle.expr, b)?.expr,
        SymKind::Anf => anf(&mut arena, bundle.expr, &bundle.assumptions, b)?.expr,
        SymKind::Dnf => dnf(&mut arena, bundle.expr, &bundle.assumptions, b)?.expr,
        SymKind::Cnf => cnf(&mut arena, bundle.expr, &bundle.assumptions, b)?.expr,
        SymKind::Collect => collect(&mut arena, bundle.expr, &bundle.assumptions, b)?.expr,
    };
    let dst = module
        .funcs
        .get(site.func)
        .copied()
        .ok_or("symbolic AD target out of bounds")?;
    let (sym_mod, ext) =
        to_zir_region_with_math(&arena, root, &bundle.assumptions, dst.name, dst.span, math)?;
    splice_func_no_compact_seeded(module, site.func, &sym_mod, FuncId(0), &ext, helper_sym)?;
    Ok(())
}

fn lower_hvp(
    module: &mut ZirModule,
    site: ZirAdSite,
    roots: &[FuncId],
    interner: &Interner,
    helper_sym: &mut u32,
) -> AdRes {
    let (sub_mod, sub_root) = extract_func_subgraph(module, site.primal_func, roots)?;
    let math = JvpMathCatalog::from_module(&sub_mod, interner);
    let nd = interner.get("notDifferentiable").unwrap_or(SymId(0));
    let mut cfg = if site.use_reals {
        HvpConfig::reals(nd)
    } else {
        HvpConfig::strict_ieee(nd)
    }
    .with_math(math)
    .with_ad_opt(true)
    .with_return_grad_and_hvp(false);
    if site.kinks_zero {
        cfg.vjp.kink_policy = JvpKinkPolicy::ZeroSubgradient;
    }
    let res = hvp_function(&sub_mod, sub_root, &cfg)?;
    splice_func_no_compact_seeded(
        module,
        site.func,
        &res.module,
        res.hvp_func,
        &[],
        helper_sym,
    )?;
    Ok(())
}

fn lower_first_order(
    module: &mut ZirModule,
    site: ZirAdSite,
    kind: FirstOrderKind,
    roots: &[FuncId],
    interner: &Interner,
    helper_sym: &mut u32,
) -> AdRes {
    let (sub_mod, sub_root) = extract_func_subgraph(module, site.primal_func, roots)?;
    let math = JvpMathCatalog::from_module(&sub_mod, interner);
    let mode = if site.use_reals {
        JvpMode::Reals
    } else {
        JvpMode::StrictIeee
    };
    let nd = interner.get("notDifferentiable").unwrap_or(SymId(0));
    let kink = if site.kinks_zero {
        JvpKinkPolicy::ZeroSubgradient
    } else {
        JvpKinkPolicy::NotDifferentiableAtom(nd)
    };
    match kind {
        FirstOrderKind::Jvp => {
            let res = jvp_function(
                &sub_mod,
                sub_root,
                &JvpConfig {
                    mode,
                    kink_policy: kink,
                    math,
                },
            )?;
            let root = res.jvp_func_of(sub_root).unwrap_or(FuncId(0));
            splice_func_no_compact_seeded(module, site.func, &res.module, root, &[], helper_sym)?;
        }
        FirstOrderKind::Vjp | FirstOrderKind::Grad => {
            let cfg = VjpConfig {
                mode,
                kink_policy: kink,
                math,
                tape_policy: VjpTapePolicy::LinearTape,
                tape_budget_bytes: 64 * 1024,
            };
            let res = if matches!(kind, FirstOrderKind::Grad) {
                gradient_function(&sub_mod, sub_root, &cfg)?
            } else {
                vjp_function(&sub_mod, sub_root, &cfg)?
            };
            let root = res.vjp_func_of(sub_root).unwrap_or(FuncId(0));
            splice_func_no_compact_seeded(module, site.func, &res.module, root, &[], helper_sym)?;
        }
    }
    Ok(())
}
