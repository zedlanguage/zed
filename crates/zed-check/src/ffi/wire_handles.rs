//! AST-level linear `mustConsume` handle contract and control-flow wiring
//! bridging parsed `@foreign` declarations into [`super::handles`] and
//! [`super::handle_flow`] (`R7-03a/c-layout`, `design/05-06 §§3, 4.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, Decl, DeclId, Expr, ExprId, Type as AstType, TypeFacet, TypeId as AstTypeId,
};

use crate::ports_consume::MustConsumeDecl;

use super::handles::{
    FfiFinalizerSpec, FfiHandleContract, verify_ffi_handle_contract, verify_handle_flow,
};
use super::model::FfiViolation;
use super::unit_helpers::ast_type_has_atom;
use super::wire_handles_flow::build_expr_handle_flow;

pub(super) struct HandleContractTable {
    pub(super) contracts: Vec<FfiHandleContract>,
    pub(super) by_handle_name: FastHashMap<SymId, usize>,
    pub(super) acquirers: FastHashMap<SymId, usize>,
    pub(super) finalizers: FastHashMap<SymId, (usize, Option<SymId>)>,
}

/// Extracts `@foreign` linear handle contracts (`mustConsume`, `release`,
/// `consumes()`, fallible finalizers) and audits both contract validity and
/// per-function handle lifecycle flows across `top_decls`.
pub(super) fn audit_unit_ffi_handles(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> Vec<FfiViolation> {
    let table = collect_handle_contracts(ast, top_decls, interner);
    if table.contracts.is_empty() {
        return Vec::new();
    }
    let mut violations = Vec::new();
    for contract in &table.contracts {
        violations.extend(verify_ffi_handle_contract(contract, interner));
    }
    for &raw_id in top_decls {
        let (_, inner_id) = unwrap_annots(ast, raw_id);
        let root_expr = match ast.decl(inner_id) {
            Some(Decl::Function { body, .. } | Decl::Method { body, .. }) => Some(*body),
            Some(Decl::Expr(eid) | Decl::Bind { value: eid, .. }) => Some(*eid),
            _ => None,
        };
        if let Some(eid) = root_expr {
            let ops = build_expr_handle_flow(ast, eid, &table);
            if !ops.is_empty() {
                violations.extend(verify_handle_flow(&table.contracts, &ops, interner));
            }
        }
    }
    violations
}

pub(super) fn unwrap_annots(ast: &AstArena, mut did: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(did) {
        annots.extend(a.iter().cloned());
        did = *decl;
    }
    (annots, did)
}

fn collect_handle_contracts(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> HandleContractTable {
    let mut table = HandleContractTable {
        contracts: Vec::new(),
        by_handle_name: FastHashMap::default(),
        acquirers: FastHashMap::default(),
        finalizers: FastHashMap::default(),
    };
    let mut opaque_spans: FastHashMap<SymId, Span> = FastHashMap::default();
    for &raw_id in top_decls {
        let (annots, inner_id) = unwrap_annots(ast, raw_id);
        let is_foreign = annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("foreign"));
        if is_foreign
            && let Some(Decl::Struct { name, fields, .. }) = ast.decl(inner_id)
            && fields.is_empty()
        {
            let span = ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
            opaque_spans.insert(*name, span);
        }
    }
    for &raw_id in top_decls {
        let (annots, inner_id) = unwrap_annots(ast, raw_id);
        if !annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("foreign"))
        {
            continue;
        }
        let Some(Decl::Signature { name, ty, .. }) = ast.decl(inner_id) else {
            continue;
        };
        let Some(AstType::Arrow { params, ret, .. }) = ast.ty(*ty) else {
            continue;
        };
        let fn_span = ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
        scan_foreign_ret_handle(
            ast,
            *name,
            *ret,
            fn_span,
            &opaque_spans,
            interner,
            &mut table,
        );
        scan_foreign_param_finalizer(
            ast,
            *name,
            params,
            *ret,
            fn_span,
            &opaque_spans,
            interner,
            &mut table,
        );
    }
    table
}

fn ensure_contract(table: &mut HandleContractTable, handle_name: SymId, decl_span: Span) -> usize {
    if let Some(&idx) = table.by_handle_name.get(&handle_name) {
        return idx;
    }
    let idx = table.contracts.len();
    table.contracts.push(FfiHandleContract {
        handle_name,
        must_consume: None,
        release_fn: None,
        finalizers: Vec::new(),
        decl_span,
    });
    table.by_handle_name.insert(handle_name, idx);
    idx
}

fn scan_foreign_ret_handle(
    ast: &AstArena,
    fn_name: SymId,
    ret: AstTypeId,
    fn_span: Span,
    opaque_spans: &FastHashMap<SymId, Span>,
    interner: &Interner,
    table: &mut HandleContractTable,
) {
    let Some((handle_name, handle_tid)) = extract_handle_type(ast, ret, opaque_spans, interner)
    else {
        return;
    };
    let facets = collect_handle_facets(ast, ret, handle_tid);
    let mc = parse_type_must_consume(ast, &facets, handle_name, interner);
    let rel = parse_type_release(ast, &facets, interner);
    if mc.is_none() && rel.is_none() {
        return;
    }
    let dspan = opaque_spans.get(&handle_name).copied().unwrap_or(fn_span);
    let cidx = ensure_contract(table, handle_name, dspan);
    let contract = &mut table.contracts[cidx];
    if let Some(m) = mc {
        contract.must_consume = Some(m);
    }
    if let Some(r) = rel {
        contract.release_fn = Some(r);
    }
    table.acquirers.insert(fn_name, cidx);
}

#[expect(
    clippy::too_many_arguments,
    reason = "finalizer scan threads AST, signature parts, opaque table, interner, and contract table"
)]
fn scan_foreign_param_finalizer(
    ast: &AstArena,
    fn_name: SymId,
    params: &[zed_syntax::ast::ArrowParam],
    ret: AstTypeId,
    fn_span: Span,
    opaque_spans: &FastHashMap<SymId, Span>,
    interner: &Interner,
    table: &mut HandleContractTable,
) {
    let has_lost = ast_type_has_atom(ast, ret, interner, "lost");
    let fail_atoms = collect_non_lost_atoms(ast, ret, interner);
    for p in params {
        let Some((handle_name, handle_tid)) =
            extract_handle_type(ast, p.ty, opaque_spans, interner)
        else {
            continue;
        };
        let facets = collect_handle_facets(ast, p.ty, handle_tid);
        let consumes_info = parse_type_consumes(ast, &facets, interner);
        let is_registered_consumer = table
            .by_handle_name
            .get(&handle_name)
            .and_then(|&idx| table.contracts[idx].must_consume.as_ref())
            .is_some_and(|mc| mc.consumers.contains(&fn_name));
        let Some((has_consumes, unless)) = consumes_info
            .map(|u| (true, u))
            .or_else(|| is_registered_consumer.then_some((false, None)))
        else {
            continue;
        };
        let dspan = opaque_spans.get(&handle_name).copied().unwrap_or(fn_span);
        let cidx = ensure_contract(table, handle_name, dspan);
        table.contracts[cidx].finalizers.push(FfiFinalizerSpec {
            name: fn_name,
            handle_param_consumes: has_consumes,
            consumes_unless: unless,
            failure_atoms: fail_atoms.clone(),
            has_lost_atom: has_lost,
            span: fn_span,
        });
        table.finalizers.insert(fn_name, (cidx, unless));
    }
}

fn extract_handle_type(
    ast: &AstArena,
    root: AstTypeId,
    opaque_spans: &FastHashMap<SymId, Span>,
    interner: &Interner,
) -> Option<(SymId, AstTypeId)> {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match ast.ty(tid) {
            Some(AstType::Or(arms)) => stack.extend(arms.iter().rev().copied()),
            Some(AstType::Apply { path, args })
                if path.last().and_then(|&s| interner.resolve(s)) == Some("Ptr") =>
            {
                if let Some(a0) = args.first()
                    && let Some(AstType::Name(ppath)) = ast.ty(a0.ty)
                    && let Some(&sym) = ppath.last()
                    && opaque_spans.contains_key(&sym)
                {
                    return Some((sym, tid));
                }
            }
            Some(AstType::Name(path))
                if path.last().and_then(|&s| interner.resolve(s)) == Some("Fd") =>
            {
                return path.last().copied().map(|sym| (sym, tid));
            }
            _ => {}
        }
    }
    None
}

fn collect_handle_facets(ast: &AstArena, root: AstTypeId, leaf: AstTypeId) -> Vec<&TypeFacet> {
    let mut out = Vec::new();
    if let Some(fs) = ast.type_facets(root) {
        out.extend(fs.iter());
    }
    if leaf != root
        && let Some(fs) = ast.type_facets(leaf)
    {
        out.extend(fs.iter());
    }
    out
}

fn parse_type_must_consume(
    ast: &AstArena,
    facets: &[&TypeFacet],
    handle_name: SymId,
    interner: &Interner,
) -> Option<MustConsumeDecl> {
    let mut consumers: Option<Vec<SymId>> = None;
    let mut else_msg: Option<String> = None;
    let mut on_abort: Option<SymId> = None;
    let mut decl_span: Option<Span> = None;
    for f in facets {
        match interner.resolve(f.facet).unwrap_or("") {
            "mustConsume" => {
                decl_span = Some(f.span);
                for arg in &f.args {
                    let label = arg.label.and_then(|s| interner.resolve(s)).unwrap_or("");
                    let Some(val) = arg.value else { continue };
                    match label {
                        "by" => consumers = extract_sym_list(ast, val),
                        "else" => else_msg = extract_str_lit(ast, val, interner),
                        _ => {}
                    }
                }
            }
            "onAbort" => {
                on_abort = f
                    .args
                    .first()
                    .and_then(|a| a.value)
                    .and_then(|v| match ast.expr(v) {
                        Some(Expr::Name(sym)) => Some(*sym),
                        _ => None,
                    });
            }
            _ => {}
        }
    }
    Some(MustConsumeDecl {
        resource_tag: handle_name,
        consumers: consumers?,
        else_msg: else_msg.unwrap_or_default(),
        on_abort,
        decl_span: decl_span?,
    })
}

fn parse_type_release(ast: &AstArena, facets: &[&TypeFacet], interner: &Interner) -> Option<SymId> {
    for f in facets {
        if interner.resolve(f.facet) == Some("release")
            && let Some(val) = f.args.first().and_then(|a| a.value)
            && let Some(Expr::Name(sym)) = ast.expr(val)
        {
            return Some(*sym);
        }
    }
    None
}

fn parse_type_consumes(
    ast: &AstArena,
    facets: &[&TypeFacet],
    interner: &Interner,
) -> Option<Option<SymId>> {
    for f in facets {
        if interner.resolve(f.facet) == Some("consumes") {
            let unless = f.args.iter().find_map(|arg| {
                let lbl = arg.label.and_then(|s| interner.resolve(s)).unwrap_or("");
                if lbl == "unless"
                    && let Some(val) = arg.value
                    && let Some(Expr::Atom(sym)) = ast.expr(val)
                {
                    return Some(*sym);
                }
                None
            });
            return Some(unless);
        }
    }
    None
}

fn extract_sym_list(ast: &AstArena, eid: ExprId) -> Option<Vec<SymId>> {
    let Some(Expr::Array(elems)) = ast.expr(eid) else {
        return None;
    };
    let mut out = Vec::with_capacity(elems.len());
    for &e in elems {
        if let Some(Expr::Name(sym)) = ast.expr(e) {
            out.push(*sym);
        }
    }
    Some(out)
}

fn extract_str_lit(ast: &AstArena, eid: ExprId, interner: &Interner) -> Option<String> {
    let Some(Expr::String(sym)) = ast.expr(eid) else {
        return None;
    };
    let raw = interner.resolve(*sym)?;
    Some(raw.trim_matches('"').to_owned())
}

fn collect_non_lost_atoms(ast: &AstArena, root: AstTypeId, interner: &Interner) -> Vec<SymId> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match ast.ty(tid) {
            Some(AstType::Or(arms)) => stack.extend(arms.iter().rev().copied()),
            Some(AstType::Atom(sym))
                if !matches!(
                    interner.resolve(*sym),
                    Some("lost" | "none" | "signal" | "exit")
                ) && !out.contains(sym) =>
            {
                out.push(*sym);
            }
            _ => {}
        }
    }
    out
}
