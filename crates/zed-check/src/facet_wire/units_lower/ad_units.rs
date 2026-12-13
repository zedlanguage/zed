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

mod ad_sig;

use zed_diag::DiagDoc;
use zed_domains::units_affine::NumericKind;
use zed_hash::{FastHashMap, FastHashSet};
use zed_syntax::ast::{Expr, ExprId, Param};

use self::ad_sig::derive_ad_sig;
use super::sigs::{
    Shared, TupleElemUnit, build_derived_callee, callee_sig, declared, facet_texts, grade,
    numeric_of_ty,
};
use super::walk::Walker;
use crate::ad::wire::{AdCallPlan, AdTarget};
use crate::unit_check::{
    AssumedUnitPosition, QuantityType, UnitCheckContext, UnitCheckEnv, UnitCheckMode,
    check_unit_expr,
};

#[derive(Clone, Debug)]
pub(super) struct DerivedFnUnits {
    pub(super) params: Vec<Option<QuantityType>>,
    pub(super) ret_scalar: Option<QuantityType>,
    pub(super) ret_tuple: Option<Vec<Option<TupleElemUnit>>>,
    pub(super) is_vjp: bool,
    pub(super) fallback_num: NumericKind,
}

impl DerivedFnUnits {
    pub(super) fn has_any_unit(&self) -> bool {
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
    if sh.typed.linalg_ad.ad_calls.is_empty()
        && sh.typed.linalg_ad.local_fn_bindings.is_empty()
        && sh.top_fn_bindings.is_empty()
    {
        return;
    }
    let order = topo_order_ad_calls(&sh.typed.linalg_ad.ad_calls);
    let mut derived: FastHashMap<ExprId, DerivedFnUnits> = FastHashMap::default();
    let mut lambda_cache: FastHashMap<ExprId, DerivedFnUnits> = FastHashMap::default();
    let mut bindings: Vec<_> = sh
        .typed
        .linalg_ad
        .local_fn_bindings
        .iter()
        .map(|(&d, &e)| (d, e))
        .collect();
    bindings.extend(sh.top_fn_bindings.iter().copied());

    // Register bound lambdas first so AD calls targeting top-level or local lambda
    // bindings (e.g. `pos_top = (t: f64 with units("s")) -> ...; derivative(pos_top)`)
    // resolve their primal parameter and return units cleanly.
    register_bound_lambdas(sh, env, ctx, &bindings, &mut lambda_cache);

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
                let callee = build_derived_callee(
                    sym,
                    &sig.params,
                    sig.ret_scalar.clone(),
                    sig.ret_tuple.clone(),
                    sig.is_vjp,
                );
                ctx.fns.insert(sym, callee_sig(&callee));
                sh.ad_expr_callees.insert(call_id, callee);
                derived.insert(call_id, sig);
            }
            Ok(None) => {}
            Err(d) => diags.push(*d),
        }
    }

    for (def_id, rhs) in bindings {
        if let Some(callee) = sh.ad_expr_callees.get(&rhs).cloned() {
            sh.callees.insert(def_id, callee);
        }
    }
}

fn register_bound_lambdas(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    bindings: &[(zed_resolve::DefId, ExprId)],
    lambda_cache: &mut FastHashMap<ExprId, DerivedFnUnits>,
) {
    for &(def_id, rhs) in bindings {
        if matches!(sh.ast.expr(rhs), Some(Expr::Lambda { .. })) {
            let sig = lambda_cache
                .get(&rhs)
                .cloned()
                .or_else(|| extract_lambda_units(sh, env, ctx, rhs));
            if let Some(sig) = sig {
                lambda_cache.insert(rhs, sig.clone());
                if sig.has_any_unit() {
                    let sym = sh.def_sym(def_id);
                    let callee = build_derived_callee(
                        sym,
                        &sig.params,
                        sig.ret_scalar.clone(),
                        sig.ret_tuple.clone(),
                        sig.is_vjp,
                    );
                    ctx.fns.insert(sym, callee_sig(&callee));
                    sh.callees.insert(def_id, callee);
                }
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
            visited.insert(id);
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
                is_vjp: false,
                fallback_num,
            })
        }
    }
}

pub(super) fn extract_lambda_units(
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
        is_vjp: false,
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
