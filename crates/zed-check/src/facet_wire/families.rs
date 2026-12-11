//! Dispatch of the remaining facet families (`docs/plan_dag.md` R6-01b):
//! `order` with capabilities and `@nonblocking`, `inexact`/`precision`,
//! `@approx` with its error bounds, `Fixed`/`Quant`, `layout`, linear algebra
//! over sized arrays, and the division algebras `complex`/`quat`/`oct`.
//!
//! Each checker runs only when [`FacetUse`] shows the unit mentions its
//! family, so a unit that uses none of them pays one linear prescan.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_syntax::ast::{AstArena, DeclId, Expr, ExprId};

use super::{FacetUse, extend_new};
use crate::algebras::check_ast_algebras;
use crate::approx::check_unit_approx;
use crate::env::TypedUnit;
use crate::error_bounds::check_unit_approx_bounds;
use crate::inexact::{PrecisionLevel, PrecisionTable, analyze_unit_precision};
use crate::layout::check_ast_layouts;
use crate::linalg::check_ast_linalg;
use crate::order_facet::{
    OrderCapConfig, check_typed_unit_order_cap, publish_capability_summaries_into_effects,
};
use crate::quant::check_unit_fixed_quant;
use crate::unit_check::UnitCheckEnv;
use crate::unit_rewrite::{RwConst, RwProgram, UnitRewrite};

/// Runs the linear-algebra and division-algebra checkers, which share the
/// unit environment with unit and shape checking.
pub(super) fn check_env_families(
    used: FacetUse,
    env: &mut UnitCheckEnv,
    typed: &mut TypedUnit,
    (ast, top_decls): (&AstArena, &[DeclId]),
    interner: &mut Interner,
) {
    if used.shapes {
        let report = check_ast_linalg(env, ast, top_decls, interner);
        crate::ad::wire_post::harvest_linalg_shapes(ast, &report, interner, typed);
        extend_new(typed, report.diagnostics);
    }
    if used.algebras {
        let report = check_ast_algebras(env, ast, top_decls, interner);
        extend_new(typed, report.diagnostics);
    }
}

/// Runs the checkers that read the typed unit: order and capabilities,
/// precision, approximation, `Fixed`/`Quant`, and layout.
pub(super) fn check_typed_families(
    used: FacetUse,
    typed: &mut TypedUnit,
    (ast, top_decls): (&AstArena, &[DeclId]),
    resolved: &ResolvedUnit,
    interner: &mut Interner,
) {
    if used.order {
        let config = OrderCapConfig::default();
        let table = check_typed_unit_order_cap(ast, top_decls, resolved, typed, interner, &config);
        extend_new(typed, table.diags.as_slice().iter().cloned());
        publish_capability_summaries_into_effects(&table, &mut typed.effects, interner);
    }
    if used.precision {
        let table = analyze_unit_precision(ast, top_decls, resolved, typed, interner);
        record_precision_reads(ast, &table, typed, interner);
        extend_new(typed, table.diagnostics);
    }
    if used.approx {
        let report = check_unit_approx(ast, top_decls, resolved, typed, interner);
        extend_new(typed, report.diags.as_slice().iter().cloned());
        let bounds = check_unit_approx_bounds(ast, top_decls, resolved, typed, interner);
        extend_new(typed, bounds.diagnostics);
    }
    if used.quant {
        let report = check_unit_fixed_quant(ast, top_decls, resolved, typed, interner);
        extend_new(typed, report.diagnostics);
    }
    if used.layout {
        let report = check_ast_layouts(ast, top_decls, interner);
        crate::ad::wire_post::harvest_linalg_layouts(
            ast, top_decls, resolved, &report, interner, typed,
        );
        extend_new(typed, report.diagnostics);
    }
}

/// Lowers static `x::inexact` and `x::precision` reads into constant rewrites.
fn record_precision_reads(
    ast: &AstArena,
    table: &PrecisionTable,
    typed: &mut TypedUnit,
    interner: &mut Interner,
) {
    for raw in 0..ast.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        let Some(Expr::ReadFacet { receiver, facet }) = ast.expr(eid) else {
            continue;
        };
        let mut prog = RwProgram::default();
        let carrier = match interner.resolve(*facet) {
            Some("inexact") => {
                prog.konst(RwConst::Bool(!matches!(
                    table.expr_level(*receiver),
                    PrecisionLevel::Exact
                )));
                typed.arena.bool_ty
            }
            Some("precision") => {
                let tag = match table.expr_level(*receiver) {
                    PrecisionLevel::Exact => "exact",
                    PrecisionLevel::Ieee => "ieee",
                    PrecisionLevel::Approx(_) => "approx",
                    PrecisionLevel::Quantized => "quantized",
                };
                prog.konst(RwConst::Atom(interner.intern(tag)));
                typed.arena.any_atom
            }
            _ => continue,
        };
        typed
            .unit_rewrites
            .insert(eid, UnitRewrite::Static { carrier, prog });
    }
}
