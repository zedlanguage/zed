//! Unit-level driver, fixpoint type-alias & signature collection, and declaration
//! dispatch for `zed-check::quant` (`R6-01b/fixed-quant`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, ExprId, Param, TypeId as AstTyId};
use zed_types::TypeNode;

use crate::env::TypedUnit;
use crate::inexact::DeadBranchOracle;

use super::QuantCheckReport;
use super::ast_call::{FnQuantSig, QuantWalkCtx, quant_spec_of};
use super::ast_walk::check_quant_expr_tree;
use super::fixed_lower::lower_fixed_body_dag;
use super::fixed_site::{check_fixed_site, collect_unit_and_nested_decls, unwrap_annots};
use super::guard::check_quant_assign_or_call_compat;
use super::parse_ty::{QuantCarrierType, parse_ast_quant_or_fixed_type};

struct UnitQuantEnv<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    typed: &'a TypedUnit,
    interner: &'a Interner,
    fn_sigs: FastHashMap<DefId, FnQuantSig>,
    fn_by_name: FastHashMap<SymId, Vec<DefId>>,
    global_env: FastHashMap<SymId, QuantCarrierType>,
    global_by_def: FastHashMap<DefId, QuantCarrierType>,
}

/// Checks all `Fixed`/`UFixed` and `Quant` declarations and expressions in `top_decls`,
/// skipping statically dead branches recorded in `typed.dead_branches()`.
#[must_use]
pub fn check_unit_fixed_quant(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> QuantCheckReport {
    check_unit_fixed_quant_with_dead(
        ast,
        top_decls,
        resolved,
        typed,
        interner,
        typed.dead_branches(),
    )
}

/// Checks all `Fixed`/`UFixed` and `Quant` declarations and expressions in `top_decls`
/// with an explicit [`DeadBranchOracle`].
#[must_use]
pub fn check_unit_fixed_quant_with_dead<D: DeadBranchOracle>(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    dead: &D,
) -> QuantCheckReport {
    let mut report = QuantCheckReport::default();
    let all_decl_ids = collect_unit_and_nested_decls(ast, top_decls);
    collect_type_aliases_fixpoint(ast, &all_decl_ids, interner, &mut report);
    let (fn_sigs, fn_by_name) =
        collect_fn_quant_sigs(ast, &all_decl_ids, resolved, interner, &mut report);
    let (global_env, global_by_def) =
        collect_top_bind_carriers(ast, top_decls, resolved, interner, &mut report);
    let mut uenv = UnitQuantEnv {
        ast,
        resolved,
        typed,
        interner,
        fn_sigs,
        fn_by_name,
        global_env,
        global_by_def,
    };

    let mut pending: Vec<DeclId> = Vec::new();
    let mut visited: FastHashSet<DeclId> = FastHashSet::default();
    for &raw_did in top_decls {
        let did = unwrap_annots(uenv.ast, raw_did);
        if matches!(uenv.ast.decl(did), Some(Decl::Bind { .. })) && visited.insert(did) {
            check_top_decl(&mut uenv, dead, raw_did, &mut pending, &mut report);
        }
    }
    for &raw_did in top_decls {
        let did = unwrap_annots(uenv.ast, raw_did);
        if !matches!(uenv.ast.decl(did), Some(Decl::Bind { .. })) && visited.insert(did) {
            check_top_decl(&mut uenv, dead, raw_did, &mut pending, &mut report);
        }
    }
    while let Some(raw_did) = pending.pop() {
        let did = unwrap_annots(uenv.ast, raw_did);
        if visited.insert(did) {
            check_top_decl(&mut uenv, dead, raw_did, &mut pending, &mut report);
        }
    }
    report
}

fn check_top_decl<D: DeadBranchOracle>(
    uenv: &mut UnitQuantEnv<'_>,
    dead: &D,
    raw_did: DeclId,
    pending: &mut Vec<DeclId>,
    report: &mut QuantCheckReport,
) {
    let did = unwrap_annots(uenv.ast, raw_did);
    let span = uenv.ast.decl_span(did).unwrap_or_else(Span::synthetic);
    let def_id = uenv.resolved.decl_def(did);
    match uenv.ast.decl(did) {
        Some(Decl::Function {
            params,
            ret_ty,
            body,
            ..
        }) => check_fn_body(
            uenv, dead, def_id, None, params, *ret_ty, *body, span, pending, report,
        ),
        Some(Decl::Method {
            receiver,
            params,
            ret_ty,
            body,
            ..
        }) => check_fn_body(
            uenv,
            dead,
            def_id,
            Some(*receiver),
            params,
            *ret_ty,
            *body,
            span,
            pending,
            report,
        ),
        Some(Decl::Bind {
            targets, ty, value, ..
        }) => check_top_bind(
            uenv, dead, def_id, targets, *ty, *value, span, pending, report,
        ),
        _ => {}
    }
}

fn collect_type_aliases_fixpoint(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    report: &mut QuantCheckReport,
) {
    let mut pending: Vec<(SymId, AstTyId)> = Vec::new();
    for &raw_did in top_decls {
        let did = unwrap_annots(ast, raw_did);
        if let Some(Decl::TypeAlias { name, ty, .. }) = ast.decl(did) {
            pending.push((*name, *ty));
        }
    }
    let mut resolved_flags = vec![false; pending.len()];
    loop {
        let mut changed = false;
        for (i, &(name, ty_id)) in pending.iter().enumerate() {
            if resolved_flags[i] {
                continue;
            }
            if let Ok(Some(ct)) = parse_ast_quant_or_fixed_type(
                ast,
                ty_id,
                interner,
                &report.fixed_aliases,
                &report.quant_aliases,
            ) {
                match ct {
                    QuantCarrierType::Fixed(fs) => {
                        report.fixed_aliases.insert(name, fs);
                        report.checked_fixed_sites += 1;
                    }
                    QuantCarrierType::Quant(qs) | QuantCarrierType::QuantTensor(qs) => {
                        report.quant_aliases.insert(name, qs);
                        report.checked_quant_sites += 1;
                    }
                }
                resolved_flags[i] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for (i, &(_, ty_id)) in pending.iter().enumerate() {
        if !resolved_flags[i]
            && let Err(doc) = parse_ast_quant_or_fixed_type(
                ast,
                ty_id,
                interner,
                &report.fixed_aliases,
                &report.quant_aliases,
            )
        {
            report.diagnostics.push(*doc);
        }
    }
}

fn collect_fn_quant_sigs(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    report: &mut QuantCheckReport,
) -> (
    FastHashMap<DefId, FnQuantSig>,
    FastHashMap<SymId, Vec<DefId>>,
) {
    let mut sigs = FastHashMap::default();
    let mut fn_by_name: FastHashMap<SymId, Vec<DefId>> = FastHashMap::default();
    for &raw_did in top_decls {
        let did = unwrap_annots(ast, raw_did);
        let Some(def_id) = resolved.decl_def(did) else {
            continue;
        };
        let (name, receiver, params, ret_ty) = match ast.decl(did) {
            Some(Decl::Function {
                name,
                params,
                ret_ty,
                ..
            }) => (*name, None, params.as_slice(), *ret_ty),
            Some(Decl::Method {
                receiver,
                name,
                params,
                ret_ty,
                ..
            }) => (*name, Some(*receiver), params.as_slice(), *ret_ty),
            _ => continue,
        };
        fn_by_name.entry(name).or_default().push(def_id);
        let slot_count = params.len() + usize::from(receiver.is_some());
        let mut param_names = Vec::with_capacity(slot_count);
        let mut p_tys = Vec::with_capacity(slot_count);
        if let Some(recv) = receiver {
            param_names.push(None);
            p_tys.push(resolve_receiver_carrier(recv, report));
        }
        for p in params {
            param_names.push(Some(p.name));
            p_tys.push(p.ty.and_then(|tid| parse_or_record(ast, tid, interner, report)));
        }
        let ret = ret_ty.and_then(|tid| parse_or_record(ast, tid, interner, report));
        sigs.insert(
            def_id,
            FnQuantSig {
                param_names,
                params: p_tys,
                ret,
            },
        );
    }
    (sigs, fn_by_name)
}

fn collect_top_bind_carriers(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    report: &mut QuantCheckReport,
) -> (
    FastHashMap<SymId, QuantCarrierType>,
    FastHashMap<DefId, QuantCarrierType>,
) {
    let mut by_sym = FastHashMap::default();
    let mut by_def = FastHashMap::default();
    for &raw_did in top_decls {
        let did = unwrap_annots(ast, raw_did);
        if let Some(Decl::Bind { targets, ty, .. }) = ast.decl(did)
            && let Some(tid) = ty
            && let Some(ct) = parse_or_record(ast, *tid, interner, report)
        {
            if let [BindTarget::Name(sym)] = targets.as_slice() {
                by_sym.insert(*sym, ct);
            }
            if let Some(def_id) = resolved.decl_def(did) {
                by_def.insert(def_id, ct);
            }
        }
    }
    (by_sym, by_def)
}

fn resolve_receiver_carrier(recv: SymId, report: &QuantCheckReport) -> Option<QuantCarrierType> {
    if let Some(&fs) = report.fixed_aliases.get(&recv) {
        Some(QuantCarrierType::Fixed(fs))
    } else {
        report
            .quant_aliases
            .get(&recv)
            .copied()
            .map(QuantCarrierType::Quant)
    }
}

fn parse_or_record(
    ast: &AstArena,
    tid: AstTyId,
    interner: &Interner,
    report: &mut QuantCheckReport,
) -> Option<QuantCarrierType> {
    match parse_ast_quant_or_fixed_type(
        ast,
        tid,
        interner,
        &report.fixed_aliases,
        &report.quant_aliases,
    ) {
        Ok(v) => v,
        Err(doc) => {
            report.diagnostics.push(*doc);
            None
        }
    }
}

fn parse_opt_carrier(
    uenv: &UnitQuantEnv<'_>,
    ty: Option<AstTyId>,
    report: &QuantCheckReport,
) -> Option<QuantCarrierType> {
    ty.and_then(|tid| {
        parse_ast_quant_or_fixed_type(
            uenv.ast,
            tid,
            uenv.interner,
            &report.fixed_aliases,
            &report.quant_aliases,
        )
        .ok()
        .flatten()
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks one top-level binding for Quant format compat and Fixed overflow"
)]
fn check_top_bind<D: DeadBranchOracle>(
    uenv: &mut UnitQuantEnv<'_>,
    dead: &D,
    def_id: Option<DefId>,
    targets: &[BindTarget],
    ty: Option<AstTyId>,
    value: ExprId,
    span: Span,
    pending: &mut Vec<DeclId>,
    report: &mut QuantCheckReport,
) {
    let decl_carrier = parse_opt_carrier(uenv, ty, report);
    let ctx = QuantWalkCtx {
        ast: uenv.ast,
        resolved: uenv.resolved,
        typed: uenv.typed,
        interner: uenv.interner,
        fn_sigs: &uenv.fn_sigs,
        fn_by_name: &uenv.fn_by_name,
        global_by_def: &uenv.global_by_def,
        fn_params: &[],
        fn_param_tys: &[],
        this_carrier: None,
    };
    let val_ty = check_quant_expr_tree(
        &ctx,
        dead,
        &uenv.global_env,
        decl_carrier,
        value,
        pending,
        report,
    );
    check_quant_compat_opt(decl_carrier, val_ty, span, report);
    if let Some(QuantCarrierType::Fixed(target)) = decl_carrier {
        let nodes = lower_fixed_body_dag(&ctx, dead, &uenv.global_env, value);
        check_fixed_site(nodes, target, span, report);
    }
    if let Some(ct) = decl_carrier.or(val_ty) {
        if let [BindTarget::Name(sym)] = targets {
            uenv.global_env.insert(*sym, ct);
        }
        if let Some(did) = def_id {
            uenv.global_by_def.insert(did, ct);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks one function or method body for Quant guards and Fixed overflow"
)]
fn check_fn_body<D: DeadBranchOracle>(
    uenv: &UnitQuantEnv<'_>,
    dead: &D,
    def_id: Option<DefId>,
    receiver: Option<SymId>,
    params: &[Param],
    ret_ty: Option<AstTyId>,
    body: ExprId,
    span: Span,
    pending: &mut Vec<DeclId>,
    report: &mut QuantCheckReport,
) {
    let mut env = uenv.global_env.clone();
    for p in params {
        if let Some(ct) = parse_opt_carrier(uenv, p.ty, report) {
            env.insert(p.name, ct);
        }
    }
    let this_carrier = receiver.and_then(|r| resolve_receiver_carrier(r, report));
    let ret_carrier = parse_opt_carrier(uenv, ret_ty, report);
    let param_tys = def_id
        .and_then(|d| uenv.typed.def_type(d))
        .and_then(|tid| match uenv.typed.arena.get(tid) {
            Some(TypeNode::Fn { params, .. }) => Some(params.as_ref()),
            _ => None,
        })
        .unwrap_or(&[]);
    let ctx = QuantWalkCtx {
        ast: uenv.ast,
        resolved: uenv.resolved,
        typed: uenv.typed,
        interner: uenv.interner,
        fn_sigs: &uenv.fn_sigs,
        fn_by_name: &uenv.fn_by_name,
        global_by_def: &uenv.global_by_def,
        fn_params: params,
        fn_param_tys: param_tys,
        this_carrier,
    };
    let body_ty = check_quant_expr_tree(&ctx, dead, &env, ret_carrier, body, pending, report);
    check_quant_compat_opt(ret_carrier, body_ty, span, report);
    if let Some(QuantCarrierType::Fixed(target)) = ret_carrier {
        let nodes = lower_fixed_body_dag(&ctx, dead, &env, body);
        check_fixed_site(nodes, target, span, report);
    }
}

fn check_quant_compat_opt(
    expected: Option<QuantCarrierType>,
    actual: Option<QuantCarrierType>,
    span: Span,
    report: &mut QuantCheckReport,
) {
    if let (Some(exp), Some(act)) = (quant_spec_of(expected), quant_spec_of(actual)) {
        report.checked_quant_sites += 1;
        if let Err(doc) = check_quant_assign_or_call_compat(act, exp, span) {
            report.diagnostics.push(*doc);
        }
    }
}
