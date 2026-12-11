//! Multi-arm overload value lowering, punned argument/field resolution, and
//! default-filling eta-wrapper synthesis for [`ZirLowerer`] and [`KernelLowerer`]
//! (`R1-07b/lower-expr`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Term, TermId};
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_zir::{ApplyTarget, EdgeFact, FuncId, ParamSpec, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_step::{LowerStep, SavedLambdaEnv, ZirLowerer};
use crate::infer_step::PunSite;

/// Resolves a punned call argument (`f:`) or record field (`{ f: }`) in [`ZirLowerer`],
/// selecting unique multi-arm overload targets (including trailing defaulted
/// parameters) and failing closed on ambiguous escaping overload values.
pub(crate) fn eval_pun_source(
    ctx: &mut ZirLowerer<'_>,
    sym: SymId,
    span: Span,
    site: Option<PunSite>,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let sel = site.and_then(|st| ctx.typed.selected_pun_entry(st));
    let target = match sel {
        Some(Some(d)) => Some(d),
        Some(None) => None,
        None => resolve_pun_fallback(ctx, sym, site),
    };
    if sel == Some(None) || target.is_some_and(|d| ctx.overload_alias_defs.contains(&d)) {
        return Err(ElabError::UnsupportedExpr {
            kind: "multi-arm overload value",
            span,
        });
    }
    if let Some(def_id) = target {
        if let Some(&val) = ctx.def_values.get(&def_id) {
            vals.push(val);
            return Ok(());
        }
        if let Some(tb) = ctx.top_binds.get(&def_id).cloned() {
            work.push(LowerStep::FinishTopBind {
                def_id,
                tuple_slot: tb.tuple_slot,
                fact: tb.fact,
                span: tb.span,
            });
            work.push(LowerStep::EnterExpr(tb.value_expr));
            return Ok(());
        }
        if let Some(&fid) = ctx.func_ids.get(def_id) {
            let arity = site
                .and_then(|st| ctx.typed.rec_summary.selected_pun_arities.get(&st).copied())
                .map(|a| a as usize);
            let lam = eta_wrap_func(ctx, def_id, fid, arity, span)?;
            vals.push(lam);
            return Ok(());
        }
    }
    Err(ElabError::UnresolvedBinding { name: sym, span })
}

fn resolve_pun_fallback(ctx: &ZirLowerer<'_>, sym: SymId, site: Option<PunSite>) -> Option<DefId> {
    let res = match site {
        Some(PunSite::CallArg(cid, idx)) => ctx.resolved.call_arg_pun_resolution(cid, idx as usize),
        Some(PunSite::RecordField(rid, idx)) => {
            ctx.resolved.record_field_pun_resolution(rid, idx as usize)
        }
        None => None,
    };
    if let Some(Resolution::Single(d)) = res {
        return Some(*d);
    }
    if let Some(&d) = ctx.scope_syms.get(&sym) {
        Some(d)
    } else {
        ctx.top_syms.get(&sym).copied()
    }
}

/// Wraps a top-level or lifted function `fid` in a first-class ZIR closure,
/// synthesizing omitted trailing default parameter expressions when
/// `target_arity` is smaller than `meta.ast_params.len()`.
pub(crate) fn eta_wrap_func(
    ctx: &mut ZirLowerer<'_>,
    def_id: DefId,
    fid: FuncId,
    target_arity: Option<usize>,
    span: Span,
) -> Result<ValueId, ElabError> {
    let (param_facts, ret_fact, ast_params) = {
        let Some(meta) = ctx.func_meta.get(&def_id) else {
            return Err(ElabError::UnresolvedBinding {
                name: SymId(0),
                span,
            });
        };
        (
            meta.param_facts.clone(),
            meta.ret_fact.clone(),
            meta.ast_params.clone(),
        )
    };
    let k = target_arity.unwrap_or(param_facts.len());
    if k >= param_facts.len() {
        let specs: Vec<ParamSpec> = param_facts.iter().cloned().map(ParamSpec::new).collect();
        let (lam_rid, p_vids) = ctx.create_region(RegionKind::Lambda, &specs);
        let out = ctx.emit_apply(lam_rid, ApplyTarget::Direct(fid), &p_vids, &ret_fact, span);
        ctx.set_region_results(lam_rid, &[out]);
        let fn_fact = EdgeFact::typed(ZirType::Function {
            params: param_facts.into_iter().map(|f| f.ty).collect(),
            results: vec![ret_fact.ty],
        });
        let p_cnt = u32::try_from(p_vids.len()).unwrap_or(u32::MAX);
        return Ok(ctx.emit_lambda(ctx.cur_region, lam_rid, p_cnt, 1, &[], fn_fact, span));
    }
    eta_wrap_with_defaults(ctx, fid, k, &param_facts, &ret_fact, &ast_params, span)
}

fn eta_wrap_with_defaults(
    ctx: &mut ZirLowerer<'_>,
    fid: FuncId,
    k: usize,
    param_facts: &[EdgeFact],
    ret_fact: &EdgeFact,
    ast_params: &[zed_syntax::ast::Param],
    span: Span,
) -> Result<ValueId, ElabError> {
    let kept_facts = &param_facts[..k];
    let specs: Vec<ParamSpec> = kept_facts.iter().cloned().map(ParamSpec::new).collect();
    let (lam_rid, p_vids) = ctx.create_region(RegionKind::Lambda, &specs);
    let saved = SavedLambdaEnv {
        region: ctx.cur_region,
        def_values: std::mem::take(&mut ctx.def_values),
        scope_syms: std::mem::take(&mut ctx.scope_syms),
        def_undo: std::mem::take(&mut ctx.def_undo),
        sym_undo: std::mem::take(&mut ctx.sym_undo),
        this_val: ctx.this_val.take(),
        non_tail_depth: std::mem::replace(&mut ctx.non_tail_depth, 0),
    };
    ctx.cur_region = lam_rid;
    ctx.def_values = FastHashMap::default();
    let mut call_args = Vec::with_capacity(param_facts.len());
    for (i, &pv) in p_vids.iter().enumerate() {
        call_args.push(pv);
        if let Some(p) = ast_params.get(i)
            && let Some(&pdef) = ctx.binder_defs.get(&(p.name, p.span))
        {
            ctx.def_values.insert(pdef, pv);
            ctx.scope_syms.insert(p.name, pdef);
        }
    }
    let err = lower_trailing_defaults(
        ctx,
        ast_params.get(k..).unwrap_or(&[]),
        &mut call_args,
        span,
    );
    ctx.cur_region = saved.region;
    ctx.def_values = saved.def_values;
    ctx.scope_syms = saved.scope_syms;
    ctx.def_undo = saved.def_undo;
    ctx.sym_undo = saved.sym_undo;
    ctx.this_val = saved.this_val;
    ctx.non_tail_depth = saved.non_tail_depth;
    if let Some(e) = err {
        return Err(e);
    }

    let out = ctx.emit_apply(
        lam_rid,
        ApplyTarget::Direct(fid),
        &call_args,
        ret_fact,
        span,
    );
    ctx.set_region_results(lam_rid, &[out]);
    let fn_fact = EdgeFact::typed(ZirType::Function {
        params: kept_facts.iter().map(|f| f.ty.clone()).collect(),
        results: vec![ret_fact.ty.clone()],
    });
    let p_cnt = u32::try_from(k).unwrap_or(u32::MAX);
    Ok(ctx.emit_lambda(ctx.cur_region, lam_rid, p_cnt, 1, &[], fn_fact, span))
}

fn lower_trailing_defaults(
    ctx: &mut ZirLowerer<'_>,
    trailing: &[zed_syntax::ast::Param],
    call_args: &mut Vec<ValueId>,
    span: Span,
) -> Option<ElabError> {
    for p in trailing {
        let Some(def_e) = p.default else {
            return Some(ElabError::UnsupportedExpr {
                kind: "multi-arm overload value",
                span,
            });
        };
        match lower_expr_iter(ctx, def_e) {
            Ok(dv) => {
                call_args.push(dv);
                if let Some(&pdef) = ctx.binder_defs.get(&(p.name, p.span)) {
                    ctx.def_values.insert(pdef, dv);
                    ctx.scope_syms.insert(p.name, pdef);
                }
            }
            Err(e) => return Some(e),
        }
    }
    None
}

/// Resolves a selected function reference at `eid` in [`KernelLowerer`],
/// applying trailing-default eta-wrapping when recorded on `TypedUnit`.
pub(crate) fn push_kfunc_ref(
    ctx: &mut KernelLowerer<'_>,
    eid: zed_syntax::ast::ExprId,
    def_id: DefId,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let arity = ctx
        .typed
        .rec_summary
        .selected_expr_arities
        .get(&eid)
        .map(|&a| a as usize);
    vals.push(eta_wrap_kfunc(ctx, def_id, arity, span)?);
    Ok(())
}

/// Resolves a function reference `def_id` inside [`KernelLowerer`], wrapping it
/// in a `k`-parameter lambda filling omitted trailing default expressions when
/// `target_arity == Some(k)` with `k < params.len()`.
pub(crate) fn eta_wrap_kfunc(
    ctx: &mut KernelLowerer<'_>,
    def_id: DefId,
    target_arity: Option<usize>,
    span: Span,
) -> Result<TermId, ElabError> {
    let sym_out = ctx
        .gen_state
        .def_rebinds
        .get(&def_id)
        .copied()
        .unwrap_or_else(|| def_sym(def_id));
    let Some(k) = target_arity else {
        return Ok(ctx.arena.alloc_spanned(Term::Var(sym_out), span));
    };
    let Some(info) = ctx.func_infos.get(&def_id).cloned() else {
        return Ok(ctx.arena.alloc_spanned(Term::Var(sym_out), span));
    };
    if k >= info.params.len() {
        return Ok(ctx.arena.alloc_spanned(Term::Var(sym_out), span));
    }

    let mark = ctx.sym_undo.len();
    let mut lam_params = Vec::with_capacity(k);
    let mut arg_terms = Vec::with_capacity(info.params.len());
    for p in info.params.iter().take(k) {
        let psym = ctx.binder_or_fresh(p.name, p.span);
        ctx.bind_scope(p.name, psym);
        lam_params.push(psym);
        arg_terms.push(ctx.arena.alloc_spanned(Term::Var(psym), span));
    }
    let def_res = lower_k_trailing_defaults(ctx, &info.params[k..], &mut arg_terms, span);
    ctx.rollback_scope(mark);
    let def_lets = def_res?;

    let callee = ctx.arena.alloc_spanned(Term::Var(sym_out), span);
    let mut body = ctx.arena.alloc_spanned(
        Term::App {
            callee,
            args: arg_terms,
        },
        span,
    );
    for (dsym, dt) in def_lets.into_iter().rev() {
        body = ctx.arena.alloc_spanned(
            Term::Let {
                name: dsym,
                value: dt,
                body,
            },
            span,
        );
    }
    Ok(ctx.arena.alloc_spanned(
        Term::Lambda {
            params: lam_params,
            body,
        },
        span,
    ))
}

fn lower_k_trailing_defaults(
    ctx: &mut KernelLowerer<'_>,
    trailing: &[zed_syntax::ast::Param],
    arg_terms: &mut Vec<TermId>,
    span: Span,
) -> Result<Vec<(SymId, TermId)>, ElabError> {
    let mut def_lets = Vec::with_capacity(trailing.len());
    for p in trailing {
        let Some(def_e) = p.default else {
            return Err(ElabError::UnsupportedExpr {
                kind: "multi-arm overload value",
                span,
            });
        };
        let dt = ctx.lower_expr_iter(def_e)?;
        let dsym = ctx.binder_or_fresh(p.name, p.span);
        ctx.bind_scope(p.name, dsym);
        def_lets.push((dsym, dt));
        arg_terms.push(ctx.arena.alloc_spanned(Term::Var(dsym), span));
    }
    Ok(def_lets)
}

#[cfg(test)]
#[path = "lower_overload_val_tests.rs"]
mod tests;
