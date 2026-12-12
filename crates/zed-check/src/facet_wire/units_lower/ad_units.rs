//! Unified functorial dimensional-unit propagation across all algebraic &
//! calculus operators (`derivative`/`diff`, `integral`, `gradient`/`grad`,
//! `jvp`, `vjp`, `hvp`, `simplify`, `expand`, `collect`) (`R9-04`).
//!
//! For any primal callable `f: (x_0: U_0, ..., x_{m-1}: U_{m-1}) -> U_y`
//! (whether a top-level function, an inline lambda with explicit or synthesized
//! body units, a local binding `vel = derivative(pos)`, or a nested chain
//! `derivative(derivative(pos))`), derives the exact dimensional signature:
//! - `derivative(f, axis: k)` -> `(U_0, ...) -> Δ(U_y) · Δ(U_k)⁻¹`
//! - `integral(f)` -> `(x: U_0, c: Δ(U_y) · Δ(U_0)) -> Δ(U_y) · Δ(U_0)`
//! - `gradient(f)` -> `(U_0, ...) -> (Δ(U_y)·Δ(U_0)⁻¹, ...)`
//! - `jvp(f)` -> `(U_0, ..., Δ(U_0), ...) -> (U_y, Δ(U_y))`
//! - `vjp(f)` -> `(U_0, ..., u) -> (U_y, (Δ(U_y)·Δ(U_0)⁻¹, ...))`
//! - `hvp(f)` -> `(U_0, ..., Δ(U_0), ...) -> (Δ(U_y)·Δ(U_0)⁻¹, ...)`
//! - `simplify(f)` / `expand(f)` / `collect(f)` -> `(U_0, ...) -> U_y`

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::{Unit, UnitForm};
use zed_domains::units_affine::NumericKind;
use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId, Param};

use super::sigs::{Shared, UnitCallee, callee_sig, declared, facet_texts, grade, numeric_of_ty};
use super::walk::Walker;
use crate::ad::E_AD_UNIT_MISMATCH;
use crate::ad::wire::{AdCallPlan, AdSurfaceKind, AdTarget};
use crate::unit_check::{
    AssumedUnitPosition, QuantityType, UnitCheckContext, UnitCheckEnv, UnitCheckMode, UnitOrigin,
    check_unit_expr,
};

#[derive(Clone, Debug)]
struct DerivedFnUnits {
    params: Vec<Option<QuantityType>>,
    ret_scalar: Option<QuantityType>,
    ret_tuple: Option<Vec<Option<QuantityType>>>,
    fallback_num: NumericKind,
}

impl DerivedFnUnits {
    fn has_any_unit(&self) -> bool {
        self.params.iter().any(Option::is_some)
            || self.ret_scalar.is_some()
            || self.ret_tuple.iter().flatten().any(Option::is_some)
    }
}

/// Derives and registers unit signatures for all AD/symbolic call expressions
/// and local lambda/AD bindings before body unit checking runs.
pub(super) fn register_ad_unit_callees(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    diags: &mut Vec<DiagDoc>,
) {
    if sh.typed.linalg_ad.ad_calls.is_empty() && sh.typed.linalg_ad.local_fn_bindings.is_empty() {
        return;
    }
    let order = topo_order_ad_calls(&sh.typed.linalg_ad.ad_calls);
    let mut derived: FastHashMap<ExprId, DerivedFnUnits> = FastHashMap::default();
    let mut lambda_cache: FastHashMap<ExprId, DerivedFnUnits> = FastHashMap::default();

    for call_id in order {
        let Some(plan) = sh.typed.linalg_ad.ad_calls.get(&call_id).cloned() else {
            continue;
        };
        let Some(primal) = extract_target_units(sh, env, ctx, &plan, &derived, &mut lambda_cache)
        else {
            continue;
        };
        if !primal.has_any_unit() {
            continue;
        }
        match derive_ad_sig(env, &plan, &primal, sh.interner) {
            Ok(Some(sig)) => {
                let sym_name = format!("%ad_u{}", call_id.0);
                let sym = sh.interner.intern(&sym_name);
                let callee = build_unit_callee(sym, &sig);
                ctx.fns.insert(sym, callee_sig(&callee));
                sh.ad_expr_callees.insert(call_id, callee);
                derived.insert(call_id, sig);
            }
            Ok(None) => {}
            Err(d) => diags.push(*d),
        }
    }

    let bindings: Vec<_> = sh
        .typed
        .linalg_ad
        .local_fn_bindings
        .iter()
        .map(|(&d, &e)| (d, e))
        .collect();
    for (def_id, rhs) in bindings {
        if let Some(callee) = sh.ad_expr_callees.get(&rhs).cloned() {
            sh.callees.insert(def_id, callee);
            continue;
        }
        if matches!(sh.ast.expr(rhs), Some(Expr::Lambda { .. })) {
            let sig = lambda_cache
                .get(&rhs)
                .cloned()
                .or_else(|| extract_lambda_units(sh, env, ctx, rhs));
            if let Some(sig) = sig.filter(DerivedFnUnits::has_any_unit) {
                let sym = sh.def_sym(def_id);
                let callee = build_unit_callee(sym, &sig);
                ctx.fns.insert(sym, callee_sig(&callee));
                sh.callees.insert(def_id, callee);
            }
        }
    }
}

fn topo_order_ad_calls(calls: &FastHashMap<ExprId, AdCallPlan>) -> Vec<ExprId> {
    let mut keys: Vec<ExprId> = calls.keys().copied().collect();
    keys.sort_unstable();
    let mut visited: FastHashSet<ExprId> = FastHashSet::default();
    let mut out = Vec::with_capacity(keys.len());
    for root in keys {
        if visited.contains(&root) {
            continue;
        }
        let mut stack = vec![(root, false)];
        while let Some((id, ready)) = stack.pop() {
            if ready {
                out.push(id);
                continue;
            }
            if !visited.insert(id) {
                continue;
            }
            stack.push((id, true));
            if let Some(plan) = calls.get(&id)
                && let AdTarget::NestedAd(inner) = plan.target
                && !visited.contains(&inner)
            {
                stack.push((inner, false));
            }
        }
    }
    out
}

fn extract_target_units(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    plan: &AdCallPlan,
    derived: &FastHashMap<ExprId, DerivedFnUnits>,
    lambda_cache: &mut FastHashMap<ExprId, DerivedFnUnits>,
) -> Option<DerivedFnUnits> {
    let fallback_num = numeric_of_ty(&sh.typed.arena, plan.ret_ty).unwrap_or(NumericKind::F64);
    match plan.target {
        AdTarget::NestedAd(inner) => derived.get(&inner).cloned(),
        AdTarget::InlineLambda(lam_eid) => {
            if let Some(cached) = lambda_cache.get(&lam_eid) {
                return Some(cached.clone());
            }
            let sig = extract_lambda_units(sh, env, ctx, lam_eid)?;
            lambda_cache.insert(lam_eid, sig.clone());
            Some(sig)
        }
        AdTarget::TopFunc(def_id) => {
            let mut params = vec![None; plan.param_tys.len()];
            let mut ret_scalar = None;
            if let Some(c) = sh.callees.get(&def_id) {
                let offset = usize::from(c.is_method);
                for (i, slot) in c.slot_sig.iter().skip(offset).enumerate() {
                    if let (Some(&k), Some(dst)) = (slot.as_ref(), params.get_mut(i)) {
                        *dst = c.param_q.get(k).cloned();
                    }
                }
                ret_scalar = c.ret.clone();
            }
            if ret_scalar.is_none()
                && let Some((body, param_defs)) = sh.fn_bodies.get(&def_id).cloned()
            {
                ret_scalar = synth_body_unit(sh, env, ctx, body, &param_defs);
            }
            Some(DerivedFnUnits {
                params,
                ret_scalar,
                ret_tuple: None,
                fallback_num,
            })
        }
    }
}

fn extract_lambda_units(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    lam_eid: ExprId,
) -> Option<DerivedFnUnits> {
    let Some(Expr::Lambda { params, body, .. }) = sh.ast.expr(lam_eid).cloned() else {
        return None;
    };
    let mut param_units = Vec::with_capacity(params.len());
    let mut body_params = Vec::new();
    for p in &params {
        let q = grade_param(sh, env, p);
        if let Some(def) = sh.binders.get(&(p.name, p.span)).copied() {
            if let Some(qty) = &q {
                body_params.push((def, qty.clone()));
            } else if let Some(num) = sh
                .typed
                .def_type(def)
                .and_then(|t| numeric_of_ty(&sh.typed.arena, t))
            {
                body_params.push((def, QuantityType::unitless(num)));
            }
        }
        param_units.push(q);
    }
    let body_num = sh
        .typed
        .expr_type(body)
        .and_then(|t| numeric_of_ty(&sh.typed.arena, t));
    let ret_scalar = synth_body_unit(sh, env, ctx, body, &body_params);
    Some(DerivedFnUnits {
        params: param_units,
        ret_scalar,
        ret_tuple: None,
        fallback_num: body_num.unwrap_or(NumericKind::F64),
    })
}

fn grade_param(sh: &mut Shared<'_>, env: &mut UnitCheckEnv, p: &Param) -> Option<QuantityType> {
    let texts = facet_texts(sh.ast, sh.interner, p.ty);
    let def = sh.binders.get(&(p.name, p.span)).copied()?;
    let numeric = numeric_of_ty(&sh.typed.arena, sh.typed.def_type(def)?)?;
    let g = grade(
        env,
        sh.interner,
        texts,
        AssumedUnitPosition::ParamOrStructField,
        p.span,
    )
    .flatten()?;
    Some(declared(numeric, g))
}

fn synth_body_unit(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    body: ExprId,
    param_defs: &[(zed_resolve::DefId, QuantityType)],
) -> Option<QuantityType> {
    let saved_vars = std::mem::take(&mut ctx.vars);
    let mut known = FastHashMap::default();
    for (def, q) in param_defs {
        let sym = sh.def_sym(*def);
        ctx.vars.insert(sym, q.clone());
        known.insert(*def, sym);
    }
    let low = Walker::new(sh, known, None).run(body);
    let res = if low.root.unknown {
        None
    } else {
        check_unit_expr(
            env,
            &low.arena,
            ctx,
            low.root.id,
            &UnitCheckMode::Synth,
            sh.interner,
        )
        .ok()
        .map(|c| c.ty)
        .filter(|q| q.unit.is_some())
    };
    ctx.vars = saved_vars;
    res
}

fn extract_delta_unit(
    env: &UnitCheckEnv,
    q: &QuantityType,
    span: Span,
    interner: &zed_intern::Interner,
) -> Result<Unit, Box<DiagDoc>> {
    let u = q.effective_unit();
    match u.form {
        UnitForm::Linear => Ok(u),
        UnitForm::Point { axis, .. } => Ok(env
            .registry()
            .resolved_by_axis(axis)
            .map(|r| r.underlying_linear.clone())
            .unwrap_or_else(Unit::one)),
        UnitForm::Log { .. } => Err(Box::new(DiagDoc::error(
            E_AD_UNIT_MISMATCH,
            span,
            format!(
                "logarithmic unit `{}` cannot be differentiated or integrated directly",
                env.format_unit_diag(&u, interner),
            ),
        ))),
    }
}

fn combine_delta(
    env: &UnitCheckEnv,
    y_opt: Option<&QuantityType>,
    x_opt: Option<&QuantityType>,
    is_div: bool,
    fallback: NumericKind,
    span: Span,
    interner: &zed_intern::Interner,
) -> Result<Option<QuantityType>, Box<DiagDoc>> {
    if y_opt.is_none() && x_opt.is_none() {
        return Ok(None);
    }
    let num = y_opt
        .map(|q| q.numeric)
        .or_else(|| x_opt.map(|q| q.numeric))
        .unwrap_or(fallback);
    let uy = match y_opt {
        Some(q) => extract_delta_unit(env, q, span, interner)?,
        None => Unit::one(),
    };
    let ux = match x_opt {
        Some(q) => extract_delta_unit(env, q, span, interner)?,
        None => Unit::one(),
    };
    let out_vec = if is_div {
        uy.vec.div(&ux.vec)
    } else {
        uy.vec.mul(&ux.vec)
    };
    let out_kind = if uy.kind == ux.kind { None } else { uy.kind };
    let unit = Unit::linear(out_vec, out_kind);
    let assumed = y_opt.is_some_and(|q| q.unit.as_ref().is_some_and(|g| g.assumed))
        || x_opt.is_some_and(|q| q.unit.as_ref().is_some_and(|g| g.assumed));
    let qty = if assumed {
        QuantityType::assumed(num, unit, UnitOrigin::Derived)
    } else {
        QuantityType::strict(num, unit, UnitOrigin::Derived)
    };
    Ok(Some(qty))
}

fn derive_ad_sig(
    env: &UnitCheckEnv,
    plan: &AdCallPlan,
    primal: &DerivedFnUnits,
    interner: &zed_intern::Interner,
) -> Result<Option<DerivedFnUnits>, Box<DiagDoc>> {
    let sp = plan.span;
    let fb = primal.fallback_num;
    let y = primal.ret_scalar.as_ref();
    let out = match plan.kind {
        AdSurfaceKind::SymDiff => {
            let xk = primal.params.get(plan.axis).and_then(Option::as_ref);
            let ret = combine_delta(env, y, xk, true, fb, sp, interner)?;
            DerivedFnUnits {
                params: primal.params.clone(),
                ret_scalar: ret,
                ret_tuple: None,
                fallback_num: fb,
            }
        }
        AdSurfaceKind::SymIntegral => {
            let x0 = primal.params.first().and_then(Option::as_ref);
            let u_int = combine_delta(env, y, x0, false, fb, sp, interner)?;
            let params = vec![x0.cloned(), u_int.clone()];
            DerivedFnUnits {
                params,
                ret_scalar: u_int,
                ret_tuple: None,
                fallback_num: fb,
            }
        }
        AdSurfaceKind::Grad => {
            let grads = derive_grad_vec(env, primal, sp, interner)?;
            let (ret_scalar, ret_tuple) = split_scalar_or_tuple(grads);
            DerivedFnUnits {
                params: primal.params.clone(),
                ret_scalar,
                ret_tuple,
                fallback_num: fb,
            }
        }
        AdSurfaceKind::Jvp => {
            let dy = match y {
                Some(q) => Some(QuantityType::strict(
                    q.numeric,
                    extract_delta_unit(env, q, sp, interner)?,
                    UnitOrigin::Derived,
                )),
                None => None,
            };
            let mut params = primal.params.clone();
            params.extend(vec![None; primal.params.len()]);
            DerivedFnUnits {
                params,
                ret_scalar: None,
                ret_tuple: Some(vec![y.cloned(), dy]),
                fallback_num: fb,
            }
        }
        AdSurfaceKind::Vjp => {
            let grads = derive_grad_vec(env, primal, sp, interner)?;
            let dx_slot = (grads.len() == 1).then(|| grads[0].clone()).flatten();
            let mut params = primal.params.clone();
            params.push(None);
            DerivedFnUnits {
                params,
                ret_scalar: None,
                ret_tuple: Some(vec![y.cloned(), dx_slot]),
                fallback_num: fb,
            }
        }
        AdSurfaceKind::Hvp => {
            let grads = derive_grad_vec(env, primal, sp, interner)?;
            let (ret_scalar, ret_tuple) = split_scalar_or_tuple(grads);
            let mut params = primal.params.clone();
            params.extend(vec![None; primal.params.len()]);
            DerivedFnUnits {
                params,
                ret_scalar,
                ret_tuple,
                fallback_num: fb,
            }
        }
        AdSurfaceKind::SymSimplify
        | AdSurfaceKind::SymExpand
        | AdSurfaceKind::SymCollect
        | AdSurfaceKind::SymNnf
        | AdSurfaceKind::SymAnf
        | AdSurfaceKind::SymDnf
        | AdSurfaceKind::SymCnf => primal.clone(),
    };
    Ok(out.has_any_unit().then_some(out))
}

fn derive_grad_vec(
    env: &UnitCheckEnv,
    primal: &DerivedFnUnits,
    span: Span,
    interner: &zed_intern::Interner,
) -> Result<Vec<Option<QuantityType>>, Box<DiagDoc>> {
    let y = primal.ret_scalar.as_ref();
    let mut out = Vec::with_capacity(primal.params.len());
    for p in &primal.params {
        out.push(combine_delta(
            env,
            y,
            p.as_ref(),
            true,
            primal.fallback_num,
            span,
            interner,
        )?);
    }
    Ok(out)
}

fn split_scalar_or_tuple(
    mut elems: Vec<Option<QuantityType>>,
) -> (Option<QuantityType>, Option<Vec<Option<QuantityType>>>) {
    if elems.len() == 1 {
        (elems.pop().flatten(), None)
    } else {
        (None, Some(elems))
    }
}

fn build_unit_callee(sym: zed_intern::SymId, sig: &DerivedFnUnits) -> UnitCallee {
    let mut slot_sig = Vec::with_capacity(sig.params.len());
    let mut param_q = Vec::new();
    for p in &sig.params {
        if let Some(q) = p {
            slot_sig.push(Some(param_q.len()));
            param_q.push(q.clone());
        } else {
            slot_sig.push(None);
        }
    }
    UnitCallee {
        sym,
        params: Vec::new(),
        is_method: false,
        slot_sig,
        param_q,
        ret: sig.ret_scalar.clone(),
        tuple_ret: sig.ret_tuple.clone(),
    }
}
