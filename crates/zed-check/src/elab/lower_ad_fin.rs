//! Eager Layer-2 AD finalization (`jvp`, `vjp`, `grad`), Layer-4 pending site
//! registration (`hvp`, `diff`, `simplify`, `expand`), and companion elementary
//! math reachability seeding (`R6-02b`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, JvpConfig, JvpKinkPolicy, JvpMathCatalog, JvpMathOp,
    JvpMode, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, VjpConfig, VjpTapePolicy, ZirAdKind,
    ZirAdSite, ZirError, ZirModule, ZirType, ad_helper_sym_seed, compact_module_funcs,
    extract_func_subgraph, gradient_function, jvp_function, splice_func_no_compact_seeded,
    vjp_function,
};

use crate::ad::wire::AdSurfaceKind;
use crate::elab::ElabError;
use crate::elab::lower_ad::PendingAdElab;
use crate::elab::lower_expr_step::ZirLowerer;

/// Collects top-level elementary math callables (`sin`, `cos`, `tan`, `exp`,
/// `log`, `sqrt`, `fma`) so AST reachability retains analytic derivative
/// companions (e.g. `cos` for `d(sin)`) whenever a unit contains AD calls.
pub(crate) fn collect_ad_companion_math_defs(
    all_callables: &[DefId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> Vec<DefId> {
    let mut out = Vec::new();
    for &def_id in all_callables {
        if let Some(info) = resolved.def(def_id)
            && matches!(
                interner.resolve(info.name),
                Some("sin" | "cos" | "tan" | "exp" | "log" | "sqrt" | "fma")
            )
        {
            out.push(def_id);
        }
    }
    out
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

#[derive(Clone, Copy)]
enum EagerAdKind {
    Jvp,
    Vjp,
    Grad,
}

fn ad_plan_err<T, E: std::fmt::Display>(
    res: Result<T, E>,
    kind: &'static str,
    ad_fid: FuncId,
) -> Result<T, ElabError> {
    match res {
        Ok(v) => Ok(v),
        Err(e) => Err(ElabError::Zir(ZirError::InvalidAttachedPlan {
            kind,
            index: ad_fid.0 as usize,
            detail: e.to_string(),
        })),
    }
}

/// Finalizes all pending AD / symbolic sites on the finished [`ZirModule`]:
/// lowers `Jvp`/`Vjp`/`Grad` immediately via `zed-zir` passes on extracted
/// `O(|subgraph|)` slices, records `Hvp`/`Sym*` as pending `ZirAdSite`s for
/// Layer-4 lowering in `zed-driver`, and compacts once at the end (`O(V + E)`).
pub(crate) fn finalize_pending_ad_sites(
    module: &mut ZirModule,
    entries: &[PendingAdElab],
    not_diff_sym: Option<SymId>,
    interner: &Interner,
) -> Result<(), ElabError> {
    if entries.is_empty() {
        return Ok(());
    }
    let nd_sym = not_diff_sym.unwrap_or(SymId(0));
    let math_roots = math_catalog_roots(&JvpMathCatalog::from_module(module, interner));
    let mut helper_sym = ad_helper_sym_seed(module);
    let mut unlowered: FastHashSet<FuncId> = FastHashSet::default();
    let mut spliced_any = false;
    for entry in entries {
        let plan = &entry.plan;
        let dep_unlowered = unlowered.contains(&entry.primal_fid);
        let zir_kind = surface_to_zir_ad_kind(plan.kind);
        let eager_kind = if dep_unlowered {
            None
        } else {
            match plan.kind {
                AdSurfaceKind::Jvp => Some(EagerAdKind::Jvp),
                AdSurfaceKind::Vjp => Some(EagerAdKind::Vjp),
                AdSurfaceKind::Grad => Some(EagerAdKind::Grad),
                _ => None,
            }
        };
        if let Some(ek) = eager_kind {
            run_eager_zir_ad(
                module,
                entry,
                ek,
                &math_roots,
                nd_sym,
                interner,
                &mut helper_sym,
            )?;
            spliced_any = true;
        } else {
            unlowered.insert(entry.ad_fid);
        }
        module.ad_sites.push(ZirAdSite {
            func: entry.ad_fid,
            primal_func: entry.primal_fid,
            kind: zir_kind,
            axis: plan.axis,
            use_reals: plan.use_reals,
            kinks_zero: plan.kinks_zero,
            checkpoints: plan.checkpoints,
            steps: plan.steps,
            lowered: eager_kind.is_some(),
        });
    }
    if spliced_any {
        compact_module_funcs(module)?;
    }
    Ok(())
}

fn run_eager_zir_ad(
    module: &mut ZirModule,
    entry: &PendingAdElab,
    eager_kind: EagerAdKind,
    math_roots: &[FuncId],
    nd_sym: SymId,
    interner: &Interner,
    helper_sym: &mut u32,
) -> Result<(), ElabError> {
    let plan = &entry.plan;
    let (sub_mod, sub_root) = extract_func_subgraph(module, entry.primal_fid, math_roots)?;
    let math = JvpMathCatalog::from_module(&sub_mod, interner);
    let mode = if plan.use_reals {
        JvpMode::Reals
    } else {
        JvpMode::StrictIeee
    };
    let kink_policy = if plan.kinks_zero {
        JvpKinkPolicy::ZeroSubgradient
    } else {
        JvpKinkPolicy::NotDifferentiableAtom(nd_sym)
    };
    match eager_kind {
        EagerAdKind::Jvp => {
            let cfg = JvpConfig {
                mode,
                kink_policy,
                math,
            };
            let res = ad_plan_err(
                jvp_function(&sub_mod, sub_root, &cfg),
                "ad_jvp",
                entry.ad_fid,
            )?;
            let root = res.jvp_func_of(sub_root).unwrap_or(FuncId(0));
            splice_func_no_compact_seeded(module, entry.ad_fid, &res.module, root, &[], helper_sym)
                .map_err(ElabError::from)
        }
        EagerAdKind::Vjp | EagerAdKind::Grad => {
            let tape_policy = match plan.checkpoints {
                Some(slots) => VjpTapePolicy::Checkpointed {
                    max_slots: slots.max(1),
                    step_hint: plan.steps,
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
            splice_eager_vjp(
                module,
                &sub_mod,
                (entry.ad_fid, sub_root),
                matches!(eager_kind, EagerAdKind::Grad),
                &cfg,
                helper_sym,
            )
        }
    }
}

fn splice_eager_vjp(
    module: &mut ZirModule,
    sub_mod: &ZirModule,
    (ad_fid, sub_root): (FuncId, FuncId),
    is_grad: bool,
    cfg: &VjpConfig,
    helper_sym: &mut u32,
) -> Result<(), ElabError> {
    let raw = if is_grad {
        gradient_function(sub_mod, sub_root, cfg)
    } else {
        vjp_function(sub_mod, sub_root, cfg)
    };
    let res = ad_plan_err(raw, "ad_vjp", ad_fid)?;
    let root = res.vjp_func_of(sub_root).unwrap_or(FuncId(0));
    splice_func_no_compact_seeded(module, ad_fid, &res.module, root, &[], helper_sym)?;
    Ok(())
}

const fn surface_to_zir_ad_kind(kind: AdSurfaceKind) -> ZirAdKind {
    match kind {
        AdSurfaceKind::Jvp => ZirAdKind::Jvp,
        AdSurfaceKind::Vjp => ZirAdKind::Vjp,
        AdSurfaceKind::Grad => ZirAdKind::Grad,
        AdSurfaceKind::Hvp => ZirAdKind::Hvp,
        AdSurfaceKind::SymDiff => ZirAdKind::SymDiff,
        AdSurfaceKind::SymSimplify => ZirAdKind::SymSimplify,
        AdSurfaceKind::SymExpand => ZirAdKind::SymExpand,
        AdSurfaceKind::SymIntegral => ZirAdKind::SymIntegral,
        AdSurfaceKind::SymNnf => ZirAdKind::SymNnf,
        AdSurfaceKind::SymAnf => ZirAdKind::SymAnf,
        AdSurfaceKind::SymDnf => ZirAdKind::SymDnf,
        AdSurfaceKind::SymCnf => ZirAdKind::SymCnf,
        AdSurfaceKind::SymCollect => ZirAdKind::SymCollect,
    }
}

const fn continuous_minmax_tag(ty: &ZirType) -> Option<u8> {
    match ty {
        ZirType::F64 => Some(0),
        ZirType::F32 => Some(1),
        ZirType::Rat => Some(2),
        _ => None,
    }
}

/// Lowers polymorphic `min(a, b)` / `max(a, b)`: for continuous carriers
/// (`f64`, `f32`, `rat`), calls a cached 2-param top-level `"min"` / `"max"`
/// helper so `JvpMathCatalog::from_module` recognizes `JvpMathOp::{Min, Max}`
/// and propagates `#notDifferentiable` at tie kinks; for discrete carriers,
/// emits an inline `Gamma`.
pub(crate) fn emit_min_max_gamma(
    ctx: &mut ZirLowerer<'_>,
    is_min: bool,
    a: ValueId,
    b: ValueId,
    ret_fact: EdgeFact,
    span: Span,
) -> ValueId {
    if let Some(tag) = continuous_minmax_tag(&ret_fact.ty)
        && let Some(sym) = ctx.interner.get(if is_min { "min" } else { "max" })
    {
        let fid = if let Some(&cached) = ctx.pending_ad.min_max_funcs.get(&(is_min, tag)) {
            cached
        } else {
            let specs = [
                ParamSpec::new(ret_fact.clone()),
                ParamSpec::new(ret_fact.clone()),
            ];
            let (body_rid, ps) = ctx.create_region(RegionKind::Function, &specs);
            let res =
                emit_inline_min_max_gamma(ctx, body_rid, is_min, ps[0], ps[1], &ret_fact, span);
            ctx.set_region_results(body_rid, &[res]);
            let fid = ctx.add_function(sym, body_rid, false, span);
            ctx.pending_ad.min_max_funcs.insert((is_min, tag), fid);
            fid
        };
        return ctx.emit_apply(
            ctx.cur_region,
            ApplyTarget::Direct(fid),
            &[a, b],
            &ret_fact,
            span,
        );
    }
    emit_inline_min_max_gamma(ctx, ctx.cur_region, is_min, a, b, &ret_fact, span)
}

fn emit_inline_min_max_gamma(
    ctx: &mut ZirLowerer<'_>,
    r: RegionId,
    is_min: bool,
    a: ValueId,
    b: ValueId,
    ret_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    if matches!(ret_fact.ty, ZirType::F64 | ZirType::F32) {
        return emit_float_min_max_gamma(ctx, r, is_min, a, b, ret_fact, span);
    }
    let op = if is_min { PrimOp::Lt } else { PrimOp::Gt };
    let pred = ctx.emit_prim(r, op, &[a, b], EdgeFact::typed(ZirType::Bool), span);
    let (br_f, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_f, &[b]);
    let (br_t, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_t, &[a]);
    ctx.emit_gamma(r, pred, &[], &[br_f, br_t], ret_fact, span)
}

/// Emits exact IEEE 754-2019 `minimum`/`maximum` `Gamma` lowering for `f64`/`f32`:
/// propagates `NaN` from either operand and orders `-0.0 < +0.0`.
fn emit_float_min_max_gamma(
    ctx: &mut ZirLowerer<'_>,
    r: RegionId,
    is_min: bool,
    a: ValueId,
    b: ValueId,
    ret_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let zero_cv = if ret_fact.ty == ZirType::F32 {
        ConstVal::F32(CanonF32::new(0.0))
    } else {
        ConstVal::F64(CanonF64::new(0.0))
    };
    let cmp_op = if is_min { PrimOp::Lt } else { PrimOp::Gt };
    let a_nan = ctx.emit_prim(r, PrimOp::Ne, &[a, a], bool_f.clone(), span);
    let (br_not_a_nan, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let b_nan = ctx.emit_prim(br_not_a_nan, PrimOp::Ne, &[b, b], bool_f.clone(), span);
    let (br_ord, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let a_wins = ctx.emit_prim(br_ord, cmp_op, &[a, b], bool_f.clone(), span);
    let (br_not_a_wins, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let b_wins = ctx.emit_prim(br_not_a_wins, cmp_op, &[b, a], bool_f.clone(), span);
    let (br_eq, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let zero = ctx.emit_const(br_eq, zero_cv, ret_fact.clone(), span);
    let is_zero = ctx.emit_prim(br_eq, PrimOp::Eq, &[a, zero], bool_f, span);
    let (br_nonzero, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_nonzero, &[a]);
    let (br_zero, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let z_res = if is_min {
        let na = ctx.emit_prim(br_zero, PrimOp::Neg, &[a], ret_fact.clone(), span);
        let nb = ctx.emit_prim(br_zero, PrimOp::Neg, &[b], ret_fact.clone(), span);
        let sum = ctx.emit_prim(br_zero, PrimOp::Add, &[na, nb], ret_fact.clone(), span);
        ctx.emit_prim(br_zero, PrimOp::Neg, &[sum], ret_fact.clone(), span)
    } else {
        ctx.emit_prim(br_zero, PrimOp::Add, &[a, b], ret_fact.clone(), span)
    };
    ctx.set_region_results(br_zero, &[z_res]);
    let eq_res = ctx.emit_gamma(br_eq, is_zero, &[], &[br_nonzero, br_zero], ret_fact, span);
    ctx.set_region_results(br_eq, &[eq_res]);
    let (br_b_wins, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_b_wins, &[b]);
    let not_a_res = ctx.emit_gamma(
        br_not_a_wins,
        b_wins,
        &[],
        &[br_eq, br_b_wins],
        ret_fact,
        span,
    );
    ctx.set_region_results(br_not_a_wins, &[not_a_res]);
    let (br_a_wins, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_a_wins, &[a]);
    let ord_res = ctx.emit_gamma(
        br_ord,
        a_wins,
        &[],
        &[br_not_a_wins, br_a_wins],
        ret_fact,
        span,
    );
    ctx.set_region_results(br_ord, &[ord_res]);
    let (br_b_nan, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_b_nan, &[b]);
    let not_a_nan_res = ctx.emit_gamma(
        br_not_a_nan,
        b_nan,
        &[],
        &[br_ord, br_b_nan],
        ret_fact,
        span,
    );
    ctx.set_region_results(br_not_a_nan, &[not_a_nan_res]);
    let (br_a_nan, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_a_nan, &[a]);
    ctx.emit_gamma(r, a_nan, &[], &[br_not_a_nan, br_a_nan], ret_fact, span)
}

#[cfg(test)]
#[path = "lower_ad_fin_tests.rs"]
mod tests;
