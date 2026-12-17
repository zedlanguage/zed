//! Higher-order function-parameter physical-unit checking (`design/04-04 §4.6`, line 498).
//!
//! Registers callable parameter signatures (including nested higher-order arrows), collects
//! single-name binding initializers for lexical capture and alias tracking, and validates every
//! higher-order call argument, indirect callee, expression join (`if`/`match`/`block`/`else`),
//! parameter default, and typed function binding.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Decl, DeclId, Expr, ExprId, Param, StmtId, TypeId};

use super::ad_units::extract_lambda_units;
use super::extract_arrow_units;
use super::ho_fn_sub::{
    callee_to_ho, check_ho_fn_subtype, peel_ret_fn, tuple_has_units, unannotated_fn_units,
};
use super::sigs::{Shared, TupleElemUnit, build_derived_callee, facet_texts};
use super::walk_build::bind_parts;
use crate::elab::{ArgSource, match_call_args};
use crate::unit_check::{QuantityType, UnitCheckContext, UnitCheckEnv};

/// One parameter slot in a normalized [`HoFnUnits`] signature.
#[derive(Clone, Debug)]
pub(super) enum HoParamUnit {
    /// Scalar numeric parameter (with optional unit; `None` = unitless/unannotated).
    Scalar(Option<QuantityType>),
    /// Function-typed parameter carrying its own arrow descriptor.
    Fn(Box<HoFnUnits>),
}

impl HoParamUnit {
    pub(super) fn has_units(&self) -> bool {
        match self {
            Self::Scalar(q) => q.is_some(),
            Self::Fn(ho) => ho.has_units,
        }
    }

    fn as_scalar(&self) -> Option<QuantityType> {
        match self {
            Self::Scalar(q) => q.clone(),
            Self::Fn(_) => None,
        }
    }
}

/// Normalized unit signature of a first-class function value or function-typed parameter.
#[derive(Clone, Debug)]
pub(super) struct HoFnUnits {
    pub(super) params: Vec<HoParamUnit>,
    pub(super) ret_scalar: Option<QuantityType>,
    pub(super) ret_tuple: Option<Vec<Option<TupleElemUnit>>>,
    pub(super) ret_fn: Option<Box<HoFnUnits>>,
    pub(super) has_units: bool,
    pub(super) has_numeric: bool,
}

/// Higher-order function-typed parameter slots on a declared function, method, or lambda.
#[derive(Clone, Debug)]
pub(super) struct HoCalleeSlots {
    pub(super) params: Vec<Param>,
    pub(super) is_method: bool,
    pub(super) fn_slots: Vec<(usize, HoFnUnits)>,
}

struct HoCheckCtx<'s, 'a> {
    sh: &'s mut Shared<'a>,
    env: &'s mut UnitCheckEnv,
    ctx: &'s mut UnitCheckContext,
    diags: &'s mut Vec<DiagDoc>,
}

/// Registers unit signatures for function-typed parameters on `fn_def`, populates `sh.callees`
/// and `sh.ho_fn_defs`, and queues any function-typed parameter defaults for checking.
pub(super) fn register_fn_ho_params(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    fn_def: Option<DefId>,
    params: &[Param],
    is_method: bool,
) {
    let fn_slots = collect_param_ho_slots(sh, env, params, usize::from(is_method));
    if let Some(def) = fn_def
        && !fn_slots.is_empty()
    {
        sh.ho_callees.insert(
            def,
            HoCalleeSlots {
                params: params.to_vec(),
                is_method,
                fn_slots,
            },
        );
    }
}

/// Registers unit signatures for function-typed parameters on an inline lambda.
pub(super) fn register_lambda_ho_params(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    lam_eid: ExprId,
    params: &[Param],
) {
    let fn_slots = collect_param_ho_slots(sh, env, params, 0);
    if !fn_slots.is_empty() {
        sh.ho_lambdas.insert(
            lam_eid,
            HoCalleeSlots {
                params: params.to_vec(),
                is_method: false,
                fn_slots,
            },
        );
    }
}

fn collect_param_ho_slots(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    params: &[Param],
    slot_offset: usize,
) -> Vec<(usize, HoFnUnits)> {
    let mut fn_slots = Vec::new();
    for (idx, p) in params.iter().enumerate() {
        let Some(p_def) = sh.binders.get(&(p.name, p.span)).copied() else {
            continue;
        };
        let (Some(p_ty), Some(sem_ty)) = (p.ty, sh.typed.def_type(p_def)) else {
            continue;
        };
        let Some(ho) = extract_arrow_units(sh, env, p_ty, sem_ty, p.span, 0) else {
            continue;
        };
        if ho.has_units {
            let sym = sh.def_sym(p_def);
            let scalar_params: Vec<Option<QuantityType>> =
                ho.params.iter().map(HoParamUnit::as_scalar).collect();
            let callee = build_derived_callee(
                sym,
                &scalar_params,
                ho.ret_scalar.clone(),
                ho.ret_tuple.clone(),
                false,
            );
            sh.callees.insert(p_def, callee);
        }
        sh.ho_fn_defs.insert(p_def, ho.clone());
        if let Some(def_eid) = p.default
            && (ho.has_units || ho.has_numeric)
        {
            sh.ho_expected_sites.push((def_eid, ho.clone()));
        }
        if ho.has_units || ho.has_numeric {
            fn_slots.push((slot_offset + idx, ho));
        }
    }
    fn_slots
}

/// Collects single-name top-level and block binding initializers for lexical capture and function
/// alias tracking, and queues typed function bindings for unit-subtyping checks.
pub(super) fn collect_binding_inits(sh: &mut Shared<'_>, env: &mut UnitCheckEnv) {
    for raw in 0..sh.ast.decl_count() {
        let did = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
        let Some(Decl::Bind {
            targets, ty, value, ..
        }) = sh.ast.decl(did).cloned()
        else {
            continue;
        };
        let span = sh.ast.decl_span(did).unwrap_or_else(Span::synthetic);
        let def = match targets.as_slice() {
            [BindTarget::Name(_)] => sh.resolved.decl_def(did),
            _ => None,
        };
        record_binding_init(sh, env, def, ty, value, span);
    }
    for raw in 0..sh.ast.stmt_count() {
        let sid = StmtId(u32::try_from(raw).unwrap_or(u32::MAX));
        let sp = sh.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        let Some((targets, ty, value, bspan)) = bind_parts(sh.ast, sid, sp) else {
            continue;
        };
        let def = match targets {
            [t] => sh.target_def(t, bspan),
            _ => None,
        };
        record_binding_init(sh, env, def, ty, value, bspan);
    }
}

fn record_binding_init(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    def: Option<DefId>,
    ty: Option<TypeId>,
    value: ExprId,
    span: Span,
) {
    let Some(def) = def else { return };
    let (units, assumed) = facet_texts(sh.ast, sh.interner, ty);
    if assumed.is_none() {
        sh.local_inits.entry(def).or_insert((value, units, span));
    }
    if let (Some(ast_ty), Some(sem_ty)) = (ty, sh.typed.def_type(def))
        && let Some(ho) = extract_arrow_units(sh, env, ast_ty, sem_ty, span, 0)
        && (ho.has_units || ho.has_numeric)
    {
        sh.ho_fn_defs.insert(def, ho.clone());
        sh.ho_expected_sites.push((value, ho));
    }
}

/// Checks parameter defaults, typed function bindings, and every direct or indirect call site
/// passing a function argument to a function-typed parameter in `ast`.
pub(super) fn check_ho_fn_call_sites(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    diags: &mut Vec<DiagDoc>,
) {
    let sites = std::mem::take(&mut sh.ho_expected_sites);
    let mut hc = HoCheckCtx {
        sh,
        env,
        ctx,
        diags,
    };
    for (expr_id, expected) in sites {
        check_expr_against_expected(&mut hc, expr_id, &expected);
    }
    if hc.sh.ho_callees.is_empty() && hc.sh.ho_lambdas.is_empty() && hc.sh.ho_fn_defs.is_empty() {
        return;
    }
    for raw in 0..hc.sh.ast.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        let (targets, recv, args) = match hc.sh.ast.expr(eid).cloned() {
            Some(Expr::Call { callee, args }) => (
                collect_callee_targets(hc.sh, eid, callee, false),
                None,
                args,
            ),
            Some(Expr::MethodCall { receiver, args, .. }) => (
                collect_callee_targets(hc.sh, eid, eid, true),
                Some(receiver),
                args,
            ),
            _ => continue,
        };
        for ho_callee in targets {
            check_one_ho_call(&mut hc, &ho_callee, recv, &args);
        }
    }
}

fn check_one_ho_call(
    hc: &mut HoCheckCtx<'_, '_>,
    ho_callee: &HoCalleeSlots,
    recv: Option<ExprId>,
    args: &[CallArg],
) {
    let slots = match_call_args(&ho_callee.params, ho_callee.is_method, recv, args);
    for (slot_idx, expected) in &ho_callee.fn_slots {
        if let Some(ArgSource::Expr(arg_eid)) = slots.get(*slot_idx) {
            check_expr_against_expected(hc, *arg_eid, expected);
        }
    }
}

fn check_expr_against_expected(hc: &mut HoCheckCtx<'_, '_>, expr_id: ExprId, expected: &HoFnUnits) {
    let actuals = collect_actual_fn_units(hc.sh, hc.env, hc.ctx, expr_id);
    for (actual, span) in actuals {
        if !expected.has_units && !actual.has_units {
            continue;
        }
        if let Err(d) = check_ho_fn_subtype(hc.env, &actual, expected, hc.sh.interner, span) {
            hc.diags.push(*d);
            break;
        }
    }
}

/// Pushes the branch/tail child expressions of expression joins (`@annot`, `block`, `if`,
/// `match`, `else`) onto `stack`, returning `true` when `expr` was a join wrapper.
pub(super) fn push_join_children(expr: &Expr, stack: &mut Vec<ExprId>) -> bool {
    match expr {
        Expr::Annotated { expr, .. } => stack.push(*expr),
        Expr::Block { tail: Some(t), .. } => stack.push(*t),
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => {
            if let Some(eb) = else_branch {
                stack.push(*eb);
            }
            stack.push(*then_branch);
        }
        Expr::Match { arms, .. } => {
            for a in arms.iter().rev() {
                stack.push(a.body);
            }
        }
        Expr::Else { expr: base, arms } => {
            for a in arms.iter().rev() {
                stack.push(a.body);
            }
            stack.push(*base);
        }
        _ => return false,
    }
    true
}

/// Collects every reachable higher-order callee slot descriptor for `callee`.
fn collect_callee_targets(
    sh: &Shared<'_>,
    call: ExprId,
    callee: ExprId,
    is_method: bool,
) -> Vec<HoCalleeSlots> {
    if let Some(def) = sh.typed.selected_call(call) {
        return callee_slots_for_def(sh, def).into_iter().collect();
    }
    if is_method {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut visited_defs: FastHashSet<DefId> = FastHashSet::default();
    let mut stack = vec![callee];
    while let Some(eid) = stack.pop() {
        let Some(expr) = sh.ast.expr(eid) else {
            continue;
        };
        if push_join_children(expr, &mut stack) {
            continue;
        }
        match expr {
            Expr::Name(_) => {
                if let Some(Resolution::Single(def)) = sh.resolved.expr_resolution(eid) {
                    if let Some(slots) = callee_slots_for_def(sh, *def) {
                        out.push(slots);
                    } else if visited_defs.insert(*def)
                        && let Some((init, _, _)) = sh.local_inits.get(def)
                    {
                        stack.push(*init);
                    }
                }
            }
            Expr::Lambda { .. } => {
                if let Some(slots) = sh.ho_lambdas.get(&eid) {
                    out.push(slots.clone());
                }
            }
            _ => {}
        }
    }
    out
}

fn callee_slots_for_def(sh: &Shared<'_>, def: DefId) -> Option<HoCalleeSlots> {
    if let Some(slots) = sh.ho_callees.get(&def) {
        return Some(slots.clone());
    }
    let ho = sh.ho_fn_defs.get(&def)?;
    let fn_slots: Vec<(usize, HoFnUnits)> = ho
        .params
        .iter()
        .enumerate()
        .filter_map(|(i, p)| match p {
            HoParamUnit::Fn(inner) if inner.has_units || inner.has_numeric => {
                Some((i, (**inner).clone()))
            }
            _ => None,
        })
        .collect();
    if fn_slots.is_empty() {
        return None;
    }
    let params = (0..ho.params.len())
        .map(|_| Param {
            name: sh.hole_sym,
            ty: None,
            default: None,
            span: Span::synthetic(),
        })
        .collect();
    Some(HoCalleeSlots {
        params,
        is_method: false,
        fn_slots,
    })
}

/// Collects every reachable actual [`HoFnUnits`] alternative produced by `arg_eid`.
fn collect_actual_fn_units(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    arg_eid: ExprId,
) -> Vec<(HoFnUnits, Span)> {
    let mut out = Vec::new();
    let mut visited_defs: FastHashSet<(DefId, u8)> = FastHashSet::default();
    let mut stack = vec![(arg_eid, 0u8)];
    let mut children = Vec::new();
    let mut push_ho = |ho: HoFnUnits, depth: u8, sp: Span| {
        if let Some(h) = peel_ret_fn(ho, depth) {
            out.push((h, sp));
        }
    };
    while let Some((eid, unwraps)) = stack.pop() {
        let sp = sh.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        if let Some(c) = sh.ad_expr_callees.get(&eid) {
            push_ho(callee_to_ho(c), unwraps, sp);
            continue;
        }
        let Some(expr) = sh.ast.expr(eid).cloned() else {
            continue;
        };
        children.clear();
        if push_join_children(&expr, &mut children) {
            stack.extend(children.drain(..).map(|c| (c, unwraps)));
            continue;
        }
        match expr {
            Expr::Name(_) => {
                let Some(Resolution::Single(def)) = sh.resolved.expr_resolution(eid).copied()
                else {
                    continue;
                };
                if let Some(ho) = sh.ho_fn_defs.get(&def) {
                    push_ho(ho.clone(), unwraps, sp);
                } else if let Some(c) = sh.callees.get(&def) {
                    push_ho(callee_to_ho(c), unwraps, sp);
                } else if visited_defs.insert((def, unwraps))
                    && let Some((init, _, _)) = sh.local_inits.get(&def)
                {
                    stack.push((*init, unwraps));
                } else if let Some(ho) = unannotated_fn_units(sh, def) {
                    push_ho(ho, unwraps, sp);
                }
            }
            Expr::Lambda { params, .. } => {
                if let Some(ho) = lambda_actual_ho(sh, env, ctx, eid, &params) {
                    push_ho(ho, unwraps, sp);
                }
            }
            Expr::Call { callee, .. } if unwraps < 8 => {
                if let Some(d) = sh.typed.selected_call(eid)
                    && let Some(ho) = sh.ho_fn_defs.get(&d)
                {
                    push_ho(ho.clone(), unwraps + 1, sp);
                } else {
                    stack.push((callee, unwraps + 1));
                }
            }
            _ => {}
        }
    }
    out
}

fn lambda_actual_ho(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    eid: ExprId,
    params: &[Param],
) -> Option<HoFnUnits> {
    let sig = extract_lambda_units(sh, env, ctx, eid)?;
    let ho_params: Vec<HoParamUnit> = params
        .iter()
        .zip(sig.params)
        .map(|(p, q)| {
            sh.binders
                .get(&(p.name, p.span))
                .and_then(|d| sh.ho_fn_defs.get(d))
                .map_or(HoParamUnit::Scalar(q), |h| {
                    HoParamUnit::Fn(Box::new(h.clone()))
                })
        })
        .collect();
    let has_units = ho_params.iter().any(HoParamUnit::has_units)
        || sig.ret_scalar.is_some()
        || sig.ret_tuple.as_ref().is_some_and(|ts| tuple_has_units(ts));
    Some(HoFnUnits {
        params: ho_params,
        ret_scalar: sig.ret_scalar,
        ret_tuple: sig.ret_tuple,
        ret_fn: None,
        has_units,
        has_numeric: true,
    })
}
