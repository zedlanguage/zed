//! Surface Zed AST unit-facet bridge (`zed_syntax::ast::AstArena`), auditing
//! `with units(...)`, `with assumedUnits(...)`, `@units(...)`, and `@assumedUnits(...)`
//! across every declaration, type, statement, and expression node (`§2.3`, `§4.2`, `§4.6`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::Unit;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, CallArg, Decl, DeclId, Expr, TypeFacet};
use zed_types::{FacetTarget, TypeArena};

use crate::facet::validate_and_resolve_attachment;

use super::ast_bridge_walk::{
    AstWorkQueues, push_decl_children, push_expr_children, push_type_children,
};
use super::attach::{UnitDeclAnnotation, check_decl_unit_spec, check_without_units};
use super::model::{AssumedUnitPosition, QuantityType, UnitOrigin};
use super::{E_UNIT_DUPLICATE_CONFLICT, E_UNIT_INVALID_TEXT, UnitCheckEnv};

/// Summary produced by [`check_ast_unit_annotations`] over a parsed Zed module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AstUnitCheckReport {
    /// Total `units(...)` and `assumedUnits(...)` facets validated across the AST.
    pub checked_facets: usize,
    /// Number of `@units(...)` annotations forwarded to function results (`§2.3.2`).
    pub forwarded_result_units: usize,
    /// Resolved canonical units encountered in declaration order.
    pub resolved_units: Vec<Unit>,
    /// Diagnostics collected (empty when the module's unit facets are valid).
    pub diagnostics: Vec<DiagDoc>,
}

/// Audits every `with units(...)`, `with assumedUnits(...)`, `@units(...)`, and
/// `@assumedUnits(...)` clause across an entire parsed `zed_syntax::ast::AstArena`
/// (`§2.3`, `§4.2`, `§4.6`) using strictly iterative queues (`O(|AST|)`).
pub fn check_ast_unit_annotations(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &mut Interner,
) -> AstUnitCheckReport {
    let mut walker = AstUnitWalker {
        env,
        ast,
        interner,
        report: AstUnitCheckReport::default(),
        queues: AstWorkQueues {
            decls: top_decls.iter().copied().rev().collect(),
            types: Vec::new(),
            exprs: Vec::new(),
        },
    };
    let ty_arena = TypeArena::new();
    walker.drain_all(&ty_arena);
    walker.report
}

struct AstUnitWalker<'a> {
    env: &'a mut UnitCheckEnv,
    ast: &'a AstArena,
    interner: &'a mut Interner,
    report: AstUnitCheckReport,
    queues: AstWorkQueues,
}

impl<'a> AstUnitWalker<'a> {
    fn drain_all(&mut self, ty_arena: &TypeArena) {
        let ast = self.ast;
        while !self.queues.is_empty() {
            while let Some(did) = self.queues.decls.pop() {
                if let Some(decl) = ast.decl(did) {
                    if let Decl::Annotated {
                        annots,
                        decl: inner,
                    } = decl
                    {
                        self.check_decl_annots(annots, *inner, ty_arena);
                    }
                    push_decl_children(decl, &mut self.queues);
                }
            }
            while let Some((tid, pos)) = self.queues.types.pop() {
                if let Some(facets) = ast.type_facets(tid) {
                    self.check_type_facets_slice(facets, pos);
                }
                if let Some(ty) = ast.ty(tid) {
                    push_type_children(ty, &mut self.queues);
                }
            }
            while let Some(eid) = self.queues.exprs.pop() {
                if let Some(expr) = ast.expr(eid) {
                    let sp = ast.expr_span(eid).unwrap_or(Span::synthetic());
                    match expr {
                        Expr::WithFacet { facet, args, .. } => {
                            self.check_expr_with_facet(*facet, args, sp);
                        }
                        Expr::Without { base, facet, args } => {
                            self.check_expr_without(*base, *facet, args.as_deref(), sp);
                        }
                        _ => {}
                    }
                    push_expr_children(expr, ast, &mut self.queues);
                }
            }
        }
    }

    fn check_decl_annots(&mut self, annots: &[Annot], inner: DeclId, ty_arena: &TypeArena) {
        let is_fn = matches!(
            self.ast.decl(inner),
            Some(Decl::Function { .. } | Decl::Method { .. })
        );
        let mut u_txt: Option<String> = None;
        let mut a_txt: Option<String> = None;
        let mut first_span = self.ast.decl_span(inner).unwrap_or(Span::synthetic());
        for a in annots {
            let name = self.interner.resolve(a.name).unwrap_or("");
            if name != "units" && name != "assumedUnits" {
                continue;
            }
            first_span = a.span;
            self.report.checked_facets += 1;
            let Some(txt) = extract_single_str_arg(self.ast, &a.args, self.interner) else {
                self.report.diagnostics.push(DiagDoc::error(
                    E_UNIT_INVALID_TEXT,
                    a.span,
                    format!(
                        "`@{name}(...)` requires a single compile-time string literal `UnitText`"
                    ),
                ));
                continue;
            };
            if name == "units" {
                if is_fn && self.can_forward_units_to_fn_result(ty_arena, a.span) {
                    self.report.forwarded_result_units += 1;
                }
                record_facet_slot(&mut u_txt, txt, "units", a.span, &mut self.report);
            } else {
                record_facet_slot(&mut a_txt, txt, "assumedUnits", a.span, &mut self.report);
            }
        }
        let pos = if is_fn {
            AssumedUnitPosition::ResultType
        } else {
            AssumedUnitPosition::LocalBinding
        };
        self.record_decl_unit_pair(u_txt.as_deref(), a_txt.as_deref(), pos, first_span);
    }

    fn can_forward_units_to_fn_result(&self, ty_arena: &TypeArena, span: Span) -> bool {
        self.env.facets().id_by_name("units").is_some_and(|fid| {
            let mut tmp_arena = ty_arena.clone();
            let fn_ty = tmp_arena.func([tmp_arena.f64_ty], tmp_arena.f64_ty);
            validate_and_resolve_attachment(
                self.env.facets(),
                &tmp_arena,
                fid,
                FacetTarget::FUNCTION,
                Some(fn_ty),
                span,
            )
            .is_ok()
        })
    }

    fn check_type_facets_slice(&mut self, facets: &[TypeFacet], pos: AssumedUnitPosition) {
        let mut u_txt: Option<String> = None;
        let mut a_txt: Option<String> = None;
        let mut span = Span::synthetic();
        for f in facets {
            let name = self.interner.resolve(f.facet).unwrap_or("");
            if name != "units" && name != "assumedUnits" {
                continue;
            }
            span = f.span;
            self.report.checked_facets += 1;
            let Some(txt) = extract_single_str_arg(self.ast, &f.args, self.interner) else {
                self.report.diagnostics.push(DiagDoc::error(
                    E_UNIT_INVALID_TEXT,
                    f.span,
                    format!(
                        "`with {name}(...)` requires a single compile-time string literal `UnitText`"
                    ),
                ));
                continue;
            };
            if name == "units" {
                record_facet_slot(&mut u_txt, txt, "units", f.span, &mut self.report);
            } else {
                record_facet_slot(&mut a_txt, txt, "assumedUnits", f.span, &mut self.report);
            }
        }
        self.record_decl_unit_pair(u_txt.as_deref(), a_txt.as_deref(), pos, span);
    }

    fn check_expr_with_facet(&mut self, facet: zed_intern::SymId, args: &[CallArg], span: Span) {
        let name = self.interner.resolve(facet).unwrap_or("");
        if name != "units" && name != "assumedUnits" {
            return;
        }
        self.report.checked_facets += 1;
        let Some(txt) = extract_single_str_arg(self.ast, args, self.interner) else {
            self.report.diagnostics.push(DiagDoc::error(
                E_UNIT_INVALID_TEXT,
                span,
                format!("`with {name}(...)` requires a compile-time `UnitText` string"),
            ));
            return;
        };
        let (u_txt, a_txt) = if name == "units" {
            (Some(txt.as_str()), None)
        } else {
            (None, Some(txt.as_str()))
        };
        self.record_decl_unit_pair(u_txt, a_txt, AssumedUnitPosition::ValueExpr, span);
    }

    fn check_expr_without(
        &mut self,
        base: zed_syntax::ast::ExprId,
        facet: zed_intern::SymId,
        args: Option<&[CallArg]>,
        span: Span,
    ) {
        let name = self.interner.resolve(facet).unwrap_or("").to_owned();
        if name == "units" {
            self.report.checked_facets += 1;
            let Some(txt) = args.and_then(|a| extract_single_str_arg(self.ast, a, self.interner))
            else {
                self.report.diagnostics.push(DiagDoc::error(
                    E_UNIT_INVALID_TEXT,
                    span,
                    "`without units(...)` requires a compile-time `UnitText` string",
                ));
                return;
            };
            match self.env.resolve_unit_text(&txt, self.interner, span) {
                Ok(u) => self.report.resolved_units.push(u),
                Err(d) => {
                    self.report.diagnostics.push(*d);
                    return;
                }
            }
            if let Some(Expr::WithFacet {
                facet: bf,
                args: ba,
                ..
            }) = self.ast.expr(base)
                && self.interner.resolve(*bf) == Some("units")
                && let Some(btxt) = extract_single_str_arg(self.ast, ba, self.interner)
                && let Ok(bunit) = self.env.resolve_unit_text(&btxt, self.interner, span)
            {
                let base_qty = QuantityType::strict(
                    zed_domains::units_affine::NumericKind::F64,
                    bunit,
                    UnitOrigin::Written,
                )
                .with_written(btxt);
                if let Err(d) =
                    check_without_units(self.env, &base_qty, &txt, false, self.interner, span)
                {
                    self.report.diagnostics.push(*d);
                }
            }
            return;
        }
        let removable = self
            .env
            .facets()
            .id_by_name(&name)
            .and_then(|fid| self.env.facets().get_by_id(fid))
            .is_some_and(|decl| decl.removable);
        if !removable {
            self.report.diagnostics.push(DiagDoc::error(
                crate::facet::E_FACET_INVALID_WITHOUT,
                span,
                format!("facet `{name}` is not removable with `without`"),
            ));
        }
    }

    fn record_decl_unit_pair(
        &mut self,
        units_text: Option<&str>,
        assumed_units_text: Option<&str>,
        position: AssumedUnitPosition,
        span: Span,
    ) {
        let spec = UnitDeclAnnotation {
            units_text,
            assumed_units_text,
            position,
            span,
        };
        match check_decl_unit_spec(self.env, &spec, self.interner) {
            Ok(Some(g)) => self.report.resolved_units.push(g.unit),
            Err(d) => self.report.diagnostics.push(*d),
            Ok(None) => {}
        }
    }
}

fn record_facet_slot(
    slot: &mut Option<String>,
    txt: String,
    facet_name: &str,
    span: Span,
    report: &mut AstUnitCheckReport,
) {
    if let Some(prev) = slot.as_deref()
        && prev != txt
    {
        report.diagnostics.push(DiagDoc::error(
            E_UNIT_DUPLICATE_CONFLICT,
            span,
            format!("conflicting `{facet_name}` facts: `{prev}` vs `{txt}`"),
        ));
    }
    *slot = Some(txt);
}

pub(crate) fn extract_single_str_arg(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
) -> Option<String> {
    if args.len() != 1 {
        return None;
    }
    let val_id = args[0].value?;
    match ast.expr(val_id)? {
        Expr::String(sym) => {
            let raw = interner.resolve(*sym)?;
            let inner = raw
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .unwrap_or(raw);
            Some(inner.replace("\\\"", "\"").replace("\\\\", "\\"))
        }
        _ => None,
    }
}
