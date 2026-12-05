//! Strictly iterative `O(|AST|)` walker auditing `#hint layout(...)` facets,
//! `::layout` runtime-read violations, and hierarchical/swizzled layout specs
//! across parsed Zed modules (`R6-02a/layout-facet`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::ShapeUnifier;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, DeclId, Expr, TypeFacet, TypeId as AstTypeId};
use zed_zir::layout::{LayoutDim, LayoutDimVar, LayoutMode, ZirLayout};

use crate::tensor::lower::{SizeVarScope, lower_shape_dims};

use super::ast_parse::{ParsedLayoutArgs, parse_layout_facet_args};
use super::ast_walk::{
    WalkQueues, push_call, push_decl_children, push_expr_children, push_type_children,
};
use super::facet_check::{
    LayoutHintInfo, check_flat_axis_layout, check_hierarchical_layout,
    check_no_runtime_layout_branch, check_standalone_layout, map_layout_err,
    tensor_shape_to_layout_dims,
};
use super::{E_LAYOUT_INVALID_AXIS, E_LAYOUT_INVALID_SPEC};

/// One verified `#hint layout(...)` site discovered by [`check_ast_layouts`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedLayoutSite {
    /// Span of the `with layout(...)` facet.
    pub span: Span,
    /// Verified layout hint descriptor + Witness Catalog certificate.
    pub info: LayoutHintInfo,
}

/// Summary report emitted by [`check_ast_layouts`] over a parsed Zed module.
#[derive(Clone, Debug, Default)]
pub struct AstLayoutCheckReport {
    /// Verified `#hint layout(...)` sites across all declarations, types, and expressions.
    pub layouts: Vec<CheckedLayoutSite>,
    /// Diagnostics emitted for invalid axes, non-injective strides, invalid swizzles, or `#hint` violations.
    pub diagnostics: Vec<DiagDoc>,
}

/// Strictly iterative `O(|AST|)` audit of all `#hint layout(...)` facets and
/// runtime `::layout` violations in a parsed Zed module.
#[must_use]
pub fn check_ast_layouts(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> AstLayoutCheckReport {
    let mut walker = AstLayoutWalker {
        ast,
        interner,
        report: AstLayoutCheckReport::default(),
        queues: WalkQueues {
            decl_work: top_decls.iter().rev().copied().collect(),
            type_work: Vec::new(),
            expr_work: Vec::new(),
        },
    };
    walker.drain_all();
    walker.report
}

struct AstLayoutWalker<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    report: AstLayoutCheckReport,
    queues: WalkQueues,
}

impl<'a> AstLayoutWalker<'a> {
    fn drain_all(&mut self) {
        let ast = self.ast;
        while !self.queues.decl_work.is_empty()
            || !self.queues.type_work.is_empty()
            || !self.queues.expr_work.is_empty()
        {
            while let Some(did) = self.queues.decl_work.pop() {
                if let Some(decl) = ast.decl(did) {
                    push_decl_children(decl, &mut self.queues);
                }
            }
            while let Some(tid) = self.queues.type_work.pop() {
                self.visit_type(tid);
            }
            while let Some(eid) = self.queues.expr_work.pop() {
                if let Some(expr) = ast.expr(eid) {
                    let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
                    self.visit_expr(expr, span);
                }
            }
        }
    }

    fn visit_type(&mut self, tid: AstTypeId) {
        if let Some(facets) = self.ast.type_facets(tid) {
            self.check_type_layout_facets(tid, facets);
        }
        push_type_children(self.ast, tid, &mut self.queues);
    }

    fn check_type_layout_facets(&mut self, tid: AstTypeId, facets: &[TypeFacet]) {
        for f in facets {
            if self.interner.resolve(f.facet).unwrap_or("") != "layout" {
                continue;
            }
            let parsed = match parse_layout_facet_args(self.ast, &f.args, self.interner, f.span) {
                Ok(p) => p,
                Err(d) => {
                    self.report.diagnostics.push(*d);
                    continue;
                }
            };
            self.validate_type_layout(tid, parsed, f.span);
        }
    }

    fn validate_type_layout(&mut self, tid: AstTypeId, parsed: ParsedLayoutArgs, span: Span) {
        let Some(dims) = self.ast.array_type_dims(tid) else {
            match parsed {
                ParsedLayoutArgs::Hierarchical { layout } => {
                    self.record_check_result(check_standalone_layout(&layout, span), span);
                }
                ParsedLayoutArgs::AxisOrder { .. } | ParsedLayoutArgs::SwizzleOnly { .. } => {
                    self.report.diagnostics.push(DiagDoc::error(
                        E_LAYOUT_INVALID_SPEC,
                        span,
                        "`with layout(...)` axis permutation or swizzle requires a sized tensor `[T; d1, ..., dk]`",
                    ));
                }
            }
            return;
        };
        let mut unif = ShapeUnifier::new();
        let mut scope = SizeVarScope::new();
        let shape = match lower_shape_dims(dims, self.ast, self.interner, &mut unif, &mut scope) {
            Ok(s) => s,
            Err(ds) => {
                self.report.diagnostics.extend(ds);
                return;
            }
        };
        let res = match parsed {
            ParsedLayoutArgs::AxisOrder { axes, swizzle } => {
                check_flat_axis_layout(&shape, &axes, swizzle, self.interner, span)
            }
            ParsedLayoutArgs::Hierarchical { layout } => {
                check_hierarchical_layout(&shape, &layout, span)
            }
            ParsedLayoutArgs::SwizzleOnly { swizzle } => tensor_shape_to_layout_dims(&shape, span)
                .and_then(|(ldims, lnames)| {
                    let base = map_layout_err(ZirLayout::row_major(&ldims, &lnames), span)?
                        .with_swizzle(swizzle);
                    check_hierarchical_layout(&shape, &base, span)
                }),
        };
        self.record_check_result(res, span);
    }

    fn visit_expr(&mut self, expr: &'a Expr, span: Span) {
        match expr {
            Expr::ReadFacet { receiver, facet } => {
                if self.interner.resolve(*facet).unwrap_or("") == "layout"
                    && let Err(d) = check_no_runtime_layout_branch(true, span)
                {
                    self.report.diagnostics.push(*d);
                }
                self.queues.expr_work.push(*receiver);
            }
            Expr::WithFacet { base, facet, args } => {
                if self.interner.resolve(*facet).unwrap_or("") == "layout" {
                    self.validate_expr_layout_facet(args, span);
                }
                push_call(*base, args, &mut self.queues.expr_work);
            }
            _ => push_expr_children(self.ast, expr, &mut self.queues),
        }
    }

    fn validate_expr_layout_facet(&mut self, args: &[CallArg], span: Span) {
        let parsed = match parse_layout_facet_args(self.ast, args, self.interner, span) {
            Ok(p) => p,
            Err(d) => {
                self.report.diagnostics.push(*d);
                return;
            }
        };
        match parsed {
            ParsedLayoutArgs::Hierarchical { layout } => {
                self.record_check_result(check_standalone_layout(&layout, span), span);
            }
            ParsedLayoutArgs::AxisOrder { axes, swizzle } => {
                let mut seen = FastHashSet::default();
                for sym in &axes {
                    if !seen.insert(*sym) {
                        self.report.diagnostics.push(DiagDoc::error(
                            E_LAYOUT_INVALID_AXIS,
                            span,
                            format!(
                                "duplicate axis `{}` in expression `with layout(...)`",
                                self.interner.resolve(*sym).unwrap_or("?")
                            ),
                        ));
                        return;
                    }
                }
                let sym_dims: Vec<LayoutDim> = (0..axes.len())
                    .map(|i| LayoutDim::var(LayoutDimVar(u32::try_from(i).unwrap_or(u32::MAX))))
                    .collect();
                let opt_names: Vec<Option<_>> = axes.into_iter().map(Some).collect();
                let res = match map_layout_err(ZirLayout::row_major(&sym_dims, &opt_names), span) {
                    Ok(base) => {
                        let lay = match swizzle {
                            Some(sw) => base.with_swizzle(sw),
                            None => base,
                        };
                        check_standalone_layout(&lay, span)
                    }
                    Err(d) => Err(d),
                };
                self.record_check_result(res, span);
            }
            ParsedLayoutArgs::SwizzleOnly { swizzle } => {
                let probe = ZirLayout::new(LayoutMode::leaf(
                    LayoutDim::from_usize(1),
                    LayoutDim::from_usize(1),
                ))
                .with_swizzle(swizzle);
                self.record_check_result(check_standalone_layout(&probe, span), span);
            }
        }
    }

    fn record_check_result(&mut self, res: Result<LayoutHintInfo, Box<DiagDoc>>, span: Span) {
        match res {
            Ok(info) => self.report.layouts.push(CheckedLayoutSite { span, info }),
            Err(d) => self.report.diagnostics.push(*d),
        }
    }
}
