//! Shared fail-closed `Fixed`/`UFixed` site verification, parameter-bound collection,
//! and iterative nested-declaration discovery (`PB22 NEW-P0-1`, `NEW-P0-2`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Rat;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Param, Stmt};
use zed_types::quant::FixedSpec;
use zed_types::{TypeId, TypeNode};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::env::TypedUnit;

use super::fixed_check::{
    FixedExpr, check_fixed_overflow, float_domain_to_fixed_bounds, int_interval_to_fixed_bounds,
};
use super::parse_ty::QuantCarrierType;
use super::{E_FIXED_UNVERIFIED, QuantCheckReport};

/// Statically bounded input descriptor used by [`super::fixed_lower`].
pub(super) struct ParamBound {
    pub(super) name: String,
    pub(super) lo: Rat,
    pub(super) hi: Rat,
    pub(super) spec: Option<FixedSpec>,
}

/// Verifies a lowered `Fixed`/`UFixed` expression DAG or emits [`E_FIXED_UNVERIFIED`]
/// when lowering fails (fail closed instead of silently skipping overflow checking).
pub(super) fn check_fixed_site(
    nodes: Option<Vec<FixedExpr>>,
    target: FixedSpec,
    span: Span,
    report: &mut QuantCheckReport,
) {
    report.checked_fixed_sites += 1;
    match nodes {
        Some(dag) => {
            if let Err(doc) = check_fixed_overflow(&dag, target, span) {
                report.diagnostics.push(*doc);
            }
        }
        None => {
            report.diagnostics.push(
                DiagDoc::error(
                    E_FIXED_UNVERIFIED,
                    span,
                    format!("cannot statically verify overflow bounds for `{target}` expression"),
                )
                .with_note("`Fixed`/`UFixed` expressions must lower to bounded arithmetic over statically bounded inputs (`design/04-05 §5`)")
                .with_repair(
                    RepairOption::single(
                        span,
                        "/* bind bounded inputs or extract a typed Fixed helper */",
                        "constrain input ranges or factor subexpressions into typed `Fixed` helpers",
                    )
                    .with_safety(RepairSafety::ApiChanging),
                ),
            );
        }
    }
}

/// Peels any `Decl::Annotated` wrappers iteratively to reach the inner declaration.
pub(super) fn unwrap_annots(ast: &AstArena, mut did: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    did
}

/// Iteratively collects `top_decls` plus every nested `Stmt::Decl` inside live/nested bodies.
pub(super) fn collect_unit_and_nested_decls(ast: &AstArena, top_decls: &[DeclId]) -> Vec<DeclId> {
    let mut out: Vec<DeclId> = top_decls.to_vec();
    let mut expr_work: Vec<ExprId> = Vec::new();
    let mut kids: Vec<ExprId> = Vec::new();
    let mut scan_idx = 0usize;
    while scan_idx < out.len() || !expr_work.is_empty() {
        while scan_idx < out.len() {
            let did = unwrap_annots(ast, out[scan_idx]);
            scan_idx += 1;
            match ast.decl(did) {
                Some(
                    Decl::Function { body, .. }
                    | Decl::Method { body, .. }
                    | Decl::Bind { value: body, .. }
                    | Decl::Expr(body)
                    | Decl::IndexedDef { value: body, .. },
                ) => expr_work.push(*body),
                Some(Decl::Push { target, value }) => {
                    expr_work.push(*value);
                    expr_work.extend(target.keys.iter().copied());
                }
                _ => {}
            }
        }
        while let Some(eid) = expr_work.pop() {
            let Some(expr) = ast.expr(eid) else {
                continue;
            };
            if let Expr::Block { stmts, tail } = expr {
                if let Some(t) = tail {
                    expr_work.push(*t);
                }
                for &sid in stmts {
                    if let Some(&Stmt::Decl(nested)) = ast.stmt(sid) {
                        out.push(nested);
                    } else {
                        kids.clear();
                        push_stmt_body_exprs(ast, sid, &mut kids);
                        expr_work.extend(kids.iter().copied());
                    }
                }
            } else {
                kids.clear();
                push_non_block_children(expr, &mut kids);
                expr_work.extend(kids.iter().copied());
            }
        }
    }
    out
}

/// Collects statically known rational intervals for `Fixed` env bindings and bounded params.
pub(super) fn collect_param_bounds(
    typed: &TypedUnit,
    interner: &Interner,
    params: &[Param],
    param_tys: &[TypeId],
    env: &FastHashMap<SymId, QuantCarrierType>,
) -> FastHashMap<SymId, ParamBound> {
    let mut out = FastHashMap::default();
    for (&sym, ct) in env {
        if let QuantCarrierType::Fixed(fs) = ct {
            let name = interner.resolve(sym).unwrap_or("v").to_owned();
            out.insert(
                sym,
                ParamBound {
                    name,
                    lo: fs.min_rat(),
                    hi: fs.max_rat(),
                    spec: Some(*fs),
                },
            );
        }
    }
    let offset = param_tys.len().saturating_sub(params.len());
    for (i, p) in params.iter().enumerate() {
        if out.contains_key(&p.name) {
            continue;
        }
        let Some(&p_ty) = param_tys.get(i + offset) else {
            continue;
        };
        let bounds = match typed.arena.get(p_ty) {
            Some(TypeNode::Int(id)) => int_interval_to_fixed_bounds(id.interval()),
            Some(TypeNode::Float(fd)) => float_domain_to_fixed_bounds(*fd),
            _ => None,
        };
        if let Some((lo, hi)) = bounds {
            let name = interner.resolve(p.name).unwrap_or("p").to_owned();
            out.insert(
                p.name,
                ParamBound {
                    name,
                    lo,
                    hi,
                    spec: None,
                },
            );
        }
    }
    out
}
