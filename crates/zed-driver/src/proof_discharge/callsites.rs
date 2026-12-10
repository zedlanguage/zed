//! Relational linear `@require(...)` admission (exact integer satisfiability)
//! and single-pass iterative call-site / first-class escape verification.

#![forbid(unsafe_code)]

use zed_check::TypedUnit;
use zed_check::contracts::target_requirement;
use zed_check::lit::eval_const_int;
use zed_check::obligations::E_OBLIGATION_UNPROVED;
use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, CallArg, Decl, DeclId, Expr, ExprId, Param};
use zed_verify::{
    LinearIneq, LinearProblem, OmegaVerdict, OmegaWorkBudget, ProofExpr, ProofVal, VarDomain,
    prove_presburger_linear, verify_integer_assignment,
};

use crate::agent_ast_walk::{WalkItem, push_decl_children, push_expr_children, push_stmt_children};

use super::ProofDischargeReport;
use super::linear_ast::{
    DefGuard, ast_conj_to_linear_rows, int_param_domains, peel_decl_annots, peel_expr,
};
use super::solver::{ast_to_proof_expr, prove_entailment_with_farkas, subst_proof_expr};

/// Admitted callable carrying one or more relational linear `@require` predicates.
pub(crate) struct RelationalCallee {
    pub(crate) name: SymId,
    pub(crate) is_method: bool,
    pub(crate) params: Vec<Param>,
    pub(crate) relational_requires: Vec<(Span, ProofExpr)>,
}

/// Summary of Phase-1 relational `@require` admission across a compilation unit.
pub(crate) struct RelationalAdmission {
    pub(crate) callees: FastHashMap<DefId, RelationalCallee>,
    pub(crate) admitted_spans: FastHashSet<Span>,
    pub(crate) rejected_defs: FastHashSet<DefId>,
}

/// Extracts the single unlabeled predicate argument from a `@require(...)` annotation.
pub(crate) fn require_predicate(annot: &Annot) -> Option<ExprId> {
    let [arg] = annot.args.as_slice() else {
        return None;
    };
    arg.label.is_none().then_some(arg.value).flatten()
}

/// Admits satisfiable relational linear `@require` predicates on top-level callables.
pub(crate) fn collect_admitted_relational_callees(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    unproved_spans: &FastHashSet<Span>,
    budget: OmegaWorkBudget,
) -> RelationalAdmission {
    let mut out = RelationalAdmission {
        callees: FastHashMap::default(),
        admitted_spans: FastHashSet::default(),
        rejected_defs: FastHashSet::default(),
    };
    for &raw in top_decls {
        let (annots, inner) = peel_decl_annots(ast, raw);
        let Some((name, is_method, params)) = callable_header(ast, inner) else {
            continue;
        };
        let Some(def_id) = resolved.decl_def(inner) else {
            continue;
        };
        let reqs: Vec<&Annot> = annots
            .iter()
            .filter(|a| {
                interner.resolve(a.name) == Some("require")
                    && target_requirement(ast, interner, a).is_none()
            })
            .collect();
        if !reqs.iter().any(|a| unproved_spans.contains(&a.span)) {
            continue;
        }
        let header = (name, is_method, params);
        match admit_single_callable(ast, interner, header, &reqs, unproved_spans, budget) {
            Some((callee, spans)) => {
                out.admitted_spans.extend(spans);
                out.callees.insert(def_id, callee);
            }
            None => {
                out.rejected_defs.insert(def_id);
            }
        }
    }
    out
}

fn callable_header(ast: &AstArena, id: DeclId) -> Option<(SymId, bool, &[Param])> {
    match ast.decl(id) {
        Some(Decl::Function { name, params, .. }) => Some((*name, false, params.as_slice())),
        Some(Decl::Method { name, params, .. }) => Some((*name, true, params.as_slice())),
        _ => None,
    }
}

fn admit_single_callable(
    ast: &AstArena,
    interner: &Interner,
    (name, is_method, params): (SymId, bool, &[Param]),
    reqs: &[&Annot],
    unproved_spans: &FastHashSet<Span>,
    budget: OmegaWorkBudget,
) -> Option<(RelationalCallee, Vec<Span>)> {
    let (vars, _, mut all_rows) = int_param_domains(ast, interner, params, None);
    if vars.is_empty() {
        return None;
    }
    let var_idx: FastHashMap<SymId, u32> = vars
        .iter()
        .enumerate()
        .map(|(i, &s)| (s, i as u32))
        .collect();
    let var_set: FastHashSet<SymId> = vars.iter().copied().collect();
    let mut relational_requires = Vec::new();
    let mut admitted_spans = Vec::new();

    for &annot in reqs {
        let pred = require_predicate(annot)?;
        let is_residual = unproved_spans.contains(&annot.span);
        if !is_residual && matches!(ast.expr(peel_expr(ast, pred)), Some(Expr::Bool(true))) {
            continue;
        }
        let (rows, used_var) = ast_conj_to_linear_rows(ast, interner, pred, &var_idx)?;
        let (pexpr, pused) = ast_to_proof_expr(ast, interner, pred, &var_set, None)?;
        if is_residual && (!used_var || !pused) {
            return None;
        }
        all_rows.extend(rows);
        if is_residual {
            admitted_spans.push(annot.span);
            relational_requires.push((annot.span, pexpr));
        }
    }
    if relational_requires.is_empty() || !is_linear_system_satisfiable(vars.len(), all_rows, budget)
    {
        return None;
    }
    Some((
        RelationalCallee {
            name,
            is_method,
            params: params.to_vec(),
            relational_requires,
        },
        admitted_spans,
    ))
}

fn is_linear_system_satisfiable(
    var_count: usize,
    premises: Vec<LinearIneq>,
    budget: OmegaWorkBudget,
) -> bool {
    let problem = LinearProblem {
        domains: vec![VarDomain::Int; var_count],
        premises,
        goal: None,
    };
    matches!(
        prove_presburger_linear(&problem, budget),
        OmegaVerdict::Counterexample { ref assignment }
            if verify_integer_assignment(&problem, assignment)
    )
}

#[derive(Default)]
struct CallerCtx {
    vars: Vec<SymId>,
    var_set: FastHashSet<SymId>,
    param_defs: FastHashMap<DefId, SymId>,
    premises: Vec<ProofExpr>,
}

pub(crate) struct CallAuditEnv<'a> {
    pub(crate) ast: &'a AstArena,
    pub(crate) resolved: &'a ResolvedUnit,
    pub(crate) interner: &'a Interner,
    pub(crate) admission: &'a RelationalAdmission,
    pub(crate) budget: OmegaWorkBudget,
}

/// Checks every call site and potential first-class escape of every admitted
/// relational-`@require` callable in one `O(|AST|)` iterative sweep.
pub(crate) fn verify_all_relational_callsites(
    env: &CallAuditEnv<'_>,
    top_decls: &[DeclId],
    typed: &mut TypedUnit,
    report: &mut ProofDischargeReport,
) {
    if env.admission.callees.is_empty() {
        return;
    }
    let param_lookup = index_param_defs(env.resolved);
    let mut exprs = Vec::new();
    let mut direct_callees: FastHashSet<ExprId> = FastHashSet::default();

    for &raw in top_decls {
        let caller = build_caller_ctx(env, raw, &param_lookup);
        exprs.clear();
        direct_callees.clear();
        collect_all_decl_exprs(env.ast, raw, &mut exprs);
        for &eid in &exprs {
            if let Some(Expr::Call { callee, .. }) = env.ast.expr(eid) {
                direct_callees.insert(peel_expr(env.ast, *callee));
            }
        }
        for &eid in &exprs {
            check_expr_for_relational_use(env, typed, eid, &caller, &direct_callees, report);
        }
    }
}

fn index_param_defs(resolved: &ResolvedUnit) -> FastHashMap<(SymId, Span), DefId> {
    resolved
        .defs
        .iter_enumerated()
        .filter(|(_, info)| info.kind == DefKind::Param)
        .map(|(def_id, info)| ((info.name, info.span), def_id))
        .collect()
}

fn build_caller_ctx(
    env: &CallAuditEnv<'_>,
    raw: DeclId,
    param_lookup: &FastHashMap<(SymId, Span), DefId>,
) -> CallerCtx {
    let (annots, inner) = peel_decl_annots(env.ast, raw);
    let Some((_, _, params)) = callable_header(env.ast, inner) else {
        return CallerCtx::default();
    };
    if env
        .resolved
        .decl_def(inner)
        .is_some_and(|d| env.admission.rejected_defs.contains(&d))
    {
        return CallerCtx::default();
    }
    let (vars, domain_premises, _) = int_param_domains(env.ast, env.interner, params, None);
    let var_set: FastHashSet<SymId> = vars.iter().copied().collect();
    let mut param_defs = FastHashMap::default();
    for p in params {
        if var_set.contains(&p.name)
            && let Some(&def) = param_lookup.get(&(p.name, p.span))
        {
            param_defs.insert(def, p.name);
        }
    }
    let mut premises = Vec::new();
    for annot in &annots {
        if env.interner.resolve(annot.name) == Some("require")
            && target_requirement(env.ast, env.interner, annot).is_none()
            && let Some(pred) = require_predicate(annot)
            && !matches!(
                env.ast.expr(peel_expr(env.ast, pred)),
                Some(Expr::Bool(true))
            )
            && let Some((pexpr, _)) = ast_to_proof_expr(env.ast, env.interner, pred, &var_set, None)
        {
            premises.push(pexpr);
        }
    }
    premises.extend(domain_premises);
    CallerCtx {
        vars,
        var_set,
        param_defs,
        premises,
    }
}

fn collect_all_decl_exprs(ast: &AstArena, root: DeclId, out: &mut Vec<ExprId>) {
    let mut stack = vec![WalkItem::Decl(root)];
    while let Some(item) = stack.pop() {
        match item {
            WalkItem::Decl(did) => push_decl_children(ast, did, &mut stack),
            WalkItem::Stmt(sid) => push_stmt_children(ast, sid, &mut stack),
            WalkItem::Expr(eid) => {
                out.push(eid);
                match ast.expr(eid) {
                    Some(Expr::Annotated { expr, .. }) => stack.push(WalkItem::Expr(*expr)),
                    Some(Expr::ParBool { operands, .. }) => {
                        stack.extend(operands.iter().copied().map(WalkItem::Expr));
                    }
                    _ => push_expr_children(ast, eid, &mut stack),
                }
            }
        }
    }
}

fn check_expr_for_relational_use(
    env: &CallAuditEnv<'_>,
    typed: &mut TypedUnit,
    eid: ExprId,
    caller: &CallerCtx,
    direct_callees: &FastHashSet<ExprId>,
    report: &mut ProofDischargeReport,
) {
    let callees = &env.admission.callees;
    match env.ast.expr(eid) {
        Some(Expr::Call { callee, args }) => {
            let def = typed.selected_call(eid).or_else(|| {
                match env.resolved.expr_resolution(peel_expr(env.ast, *callee)) {
                    Some(Resolution::Single(d)) => Some(*d),
                    _ => None,
                }
            });
            if let Some(rc) = def.and_then(|d| callees.get(&d)) {
                verify_call_site(env, typed, eid, args, caller, rc, report);
            }
        }
        Some(
            Expr::MethodCall { receiver, args, .. } | Expr::MutMethodCall { receiver, args, .. },
        ) => {
            if let Some(rc) = typed.selected_call(eid).and_then(|d| callees.get(&d)) {
                if rc.is_method {
                    verify_call_site(env, typed, eid, args, caller, rc, report);
                } else {
                    let mut ufcs = Vec::with_capacity(args.len() + 1);
                    ufcs.push(synth_arg(env.ast, *receiver));
                    ufcs.extend_from_slice(args);
                    verify_call_site(env, typed, eid, &ufcs, caller, rc, report);
                }
            }
        }
        Some(Expr::InfixCall { lhs, rhs, .. }) => {
            if let Some(rc) = typed.selected_call(eid).and_then(|d| callees.get(&d)) {
                let synth = [synth_arg(env.ast, *lhs), synth_arg(env.ast, *rhs)];
                verify_call_site(env, typed, eid, &synth, caller, rc, report);
            }
        }
        Some(Expr::Name(_)) if !direct_callees.contains(&eid) => {
            let escaped = match env.resolved.expr_resolution(eid) {
                Some(Resolution::Single(d)) => callees.get(d),
                Some(Resolution::Overload(set_id)) => env
                    .resolved
                    .overloads
                    .candidates_of(*set_id)
                    .iter()
                    .find_map(|d| callees.get(d)),
                _ => None,
            };
            if let Some(rc) = escaped {
                let span = env.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
                let name = env.interner.resolve(rc.name).unwrap_or("_");
                typed.diags.push(DiagDoc::error(
                    E_OBLIGATION_UNPROVED,
                    span,
                    format!(
                        "callable `{name}` with relational `@require` cannot escape as an unverified first-class value"
                    ),
                ));
                report.residual_rejected += 1;
            }
        }
        _ => {}
    }
}

fn synth_arg(ast: &AstArena, expr: ExprId) -> CallArg {
    CallArg {
        label: None,
        value: Some(expr),
        span: ast.expr_span(expr).unwrap_or_else(Span::synthetic),
    }
}

fn verify_call_site(
    env: &CallAuditEnv<'_>,
    typed: &mut TypedUnit,
    call_eid: ExprId,
    args: &[CallArg],
    caller: &CallerCtx,
    callee: &RelationalCallee,
    report: &mut ProofDischargeReport,
) {
    let span = env.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
    let fn_name = env.interner.resolve(callee.name).unwrap_or("_");
    let Some(subst) = build_arg_subst(env, call_eid, args, caller, callee) else {
        typed.diags.push(DiagDoc::error(
            E_OBLIGATION_UNPROVED,
            span,
            format!("call to `{fn_name}` could not establish linear `@require` arguments"),
        ));
        report.residual_rejected += 1;
        return;
    };
    for (idx, (_, req_expr)) in callee.relational_requires.iter().enumerate() {
        let instantiated = subst_proof_expr(req_expr, &subst);
        let label = format!("{fn_name}::call_require#{idx}");
        report.residual_checked += 1;
        match prove_entailment_with_farkas(
            &label,
            span,
            &caller.vars,
            &caller.premises,
            instantiated,
            env.budget,
        ) {
            Ok(certs) => {
                for ob in certs {
                    report.omega_proved += 1;
                    report.farkas_verified += 1;
                    report.certificates.push(ob);
                }
            }
            Err(reason) => {
                typed.diags.push(DiagDoc::error(
                    E_OBLIGATION_UNPROVED,
                    span,
                    format!("call to `{fn_name}` violates `@require` precondition: {reason}"),
                ));
                report.residual_rejected += 1;
            }
        }
    }
}

fn build_arg_subst(
    env: &CallAuditEnv<'_>,
    call_eid: ExprId,
    args: &[CallArg],
    caller: &CallerCtx,
    callee: &RelationalCallee,
) -> Option<FastHashMap<SymId, ProofExpr>> {
    let guard = DefGuard {
        allowed_defs: &caller.param_defs,
        resolved: env.resolved,
    };
    let mut subst = FastHashMap::default();
    let mut pos = 0usize;
    for (arg_idx, arg) in args.iter().enumerate() {
        let param_name = match arg.label {
            Some(lbl) => {
                callee.params.iter().find(|p| p.name == lbl)?;
                lbl
            }
            None => {
                let p = callee.params.get(pos)?;
                pos += 1;
                p.name
            }
        };
        let val = match arg.value {
            Some(expr) => {
                ast_to_proof_expr(env.ast, env.interner, expr, &caller.var_set, Some(&guard))?.0
            }
            None => {
                let Some(Resolution::Single(def)) =
                    env.resolved.call_arg_pun_resolution(call_eid, arg_idx)
                else {
                    return None;
                };
                ProofExpr::var(*caller.param_defs.get(def)?)
            }
        };
        if subst.insert(param_name, val).is_some() {
            return None;
        }
    }
    for p in &callee.params {
        if subst.contains_key(&p.name) {
            continue;
        }
        let def_expr = p.default?;
        let n = eval_const_int(env.ast, env.interner, def_expr)?;
        subst.insert(p.name, ProofExpr::Val(ProofVal::Int(n)));
    }
    Some(subst)
}
