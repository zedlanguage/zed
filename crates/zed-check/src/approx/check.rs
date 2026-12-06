//! Strictly iterative unit walker for `@approx` checking (`O(V + E)`).
//! Tracks lexical `@cryptosafe` scopes, enclosing function owners, dead-branch
//! exclusion, and enclosing branch condition expressions for secret-control
//! checks. Per-site validation lives in [`super::check_site`].

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BinOp, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, InitTarget, Param,
    Stmt, TypeId as AstTypeId,
};

use crate::env::TypedUnit;
use crate::error_bounds::NumericCarrier;
use crate::taint::TaintTable;

use super::budget::BudgetCache;
use super::compat::{self, TargetAliases};
use super::{
    ApproxAnnotSpec, ApproxConfig, ApproxReport, ApproxSite, ApproxSiteKind, BudgetVerdict,
    E_APPROX_DUPLICATE_PARAM, E_APPROX_NON_NUMERIC,
};

#[derive(Clone, Copy)]
pub(super) struct Ctx {
    pub(super) in_cs: bool,
    pub(super) owner: Option<usize>,
}

pub(super) struct Owner {
    pub(super) name: String,
    pub(super) decl: DeclId,
    pub(super) is_method: bool,
    pub(super) is_callable: bool,
    pub(super) params: Vec<Param>,
    pub(super) ret_ty: Option<AstTypeId>,
    pub(super) body: ExprId,
    pub(super) def: Option<DefId>,
    pub(super) decl_span: Span,
}

#[derive(Clone, Copy)]
pub(super) enum CtrlCond {
    Expr(ExprId),
    ParSibling { par: ExprId, own: usize },
}

enum Work {
    Decl(DeclId, Ctx),
    Expr(ExprId, Ctx),
    PushCtrl(CtrlCond),
    PopCtrl,
}

pub(super) struct Checker<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) top_decls: &'a [DeclId],
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) typed: &'a TypedUnit,
    pub(super) interner: &'a Interner,
    pub(super) config: ApproxConfig,
    pub(super) aliases: TargetAliases,
    pub(super) owners: Vec<Owner>,
    pub(super) taint: Option<TaintTable>,
    pub(super) budgets: Option<BudgetCache>,
    pub(super) ctrl_conds: Vec<CtrlCond>,
    pub(super) par_secret_cache: FastHashMap<ExprId, (usize, Option<usize>)>,
    pub(super) report: ApproxReport,
    stack: Vec<Work>,
    scratch: Vec<ExprId>,
}

/// Checks every live `@approx` site in a unit with [`ApproxConfig::default`].
#[must_use]
pub fn check_unit_approx(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> ApproxReport {
    let cfg = ApproxConfig::default();
    check_unit_approx_with_config(ast, top_decls, resolved, typed, interner, cfg)
}

/// Checks every live `@approx` site in a unit (`O(V + E)`, strictly iterative).
#[must_use]
pub fn check_unit_approx_with_config(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    config: ApproxConfig,
) -> ApproxReport {
    let root = Ctx {
        in_cs: false,
        owner: None,
    };
    let aliases = compat::collect_target_aliases(ast, top_decls, interner);
    let mut c = Checker {
        ast,
        top_decls,
        resolved,
        typed,
        interner,
        config,
        aliases,
        owners: Vec::new(),
        taint: None,
        budgets: None,
        ctrl_conds: Vec::new(),
        par_secret_cache: FastHashMap::default(),
        report: ApproxReport::default(),
        stack: top_decls
            .iter()
            .rev()
            .map(|&d| Work::Decl(d, root))
            .collect(),
        scratch: Vec::new(),
    };
    while let Some(w) = c.stack.pop() {
        match w {
            Work::Decl(d, ctx) => c.visit_decl(d, ctx),
            Work::Expr(e, ctx) => c.visit_expr(e, ctx),
            Work::PushCtrl(cond) => c.ctrl_conds.push(cond),
            Work::PopCtrl => {
                let _ = c.ctrl_conds.pop();
            }
        }
    }
    c.report
}

impl Checker<'_> {
    fn visit_decl(&mut self, outer: DeclId, ctx: Ctx) {
        let mut did = outer;
        let mut approx: Vec<&Annot> = Vec::new();
        let mut cs = ctx.in_cs;
        while let Some(Decl::Annotated { annots, decl }) = self.ast.decl(did) {
            for a in annots {
                match self.interner.resolve(a.name) {
                    Some("approx") => approx.push(a),
                    Some("cryptosafe") => cs = true,
                    _ => {}
                }
            }
            did = *decl;
        }
        let ctx = Ctx { in_cs: cs, ..ctx };
        let kind = ApproxSiteKind::Decl(outer);
        match self.ast.decl(did) {
            Some(
                Decl::Function {
                    name,
                    params,
                    ret_ty,
                    body,
                    ..
                }
                | Decl::Method {
                    name,
                    params,
                    ret_ty,
                    body,
                    ..
                },
            ) => {
                self.owners.push(Owner {
                    name: self.interner.resolve(*name).unwrap_or("fn").to_owned(),
                    decl: outer,
                    is_method: matches!(self.ast.decl(did), Some(Decl::Method { .. })),
                    is_callable: true,
                    params: params.clone(),
                    ret_ty: *ret_ty,
                    body: *body,
                    def: self.resolved.decl_def(did),
                    decl_span: self.ast.decl_span(outer).unwrap_or_else(Span::synthetic),
                });
                let fctx = Ctx {
                    in_cs: cs,
                    owner: Some(self.owners.len() - 1),
                };
                self.process_annot_list(kind, &approx, fctx, *body);
                self.stack.push(Work::Expr(*body, fctx));
                for p in params.iter().rev() {
                    self.stack.extend(p.default.map(|d| Work::Expr(d, fctx)));
                }
            }
            Some(
                Decl::Bind { value, .. }
                | Decl::Expr(value)
                | Decl::IndexedDef { value, .. }
                | Decl::Push { value, .. },
            ) => {
                let ty = match self.ast.decl(did) {
                    Some(Decl::Bind { ty, .. }) => *ty,
                    _ => None,
                };
                let dctx = self.top_owner_ctx(outer, did, *value, ty, ctx);
                self.process_annot_list(kind, &approx, dctx, *value);
                self.push_value_decl_exprs(did, *value, dctx);
            }
            _ => approx.iter().for_each(|a| self.reject_target(kind, a, ctx)),
        }
    }

    fn top_owner_ctx(
        &mut self,
        outer: DeclId,
        did: DeclId,
        value: ExprId,
        ret_ty: Option<AstTypeId>,
        ctx: Ctx,
    ) -> Ctx {
        if ctx.owner.is_some() {
            return ctx;
        }
        self.owners.push(Owner {
            name: "<top>".to_owned(),
            decl: outer,
            is_method: false,
            is_callable: false,
            params: Vec::new(),
            ret_ty,
            body: value,
            def: self.resolved.decl_def(did),
            decl_span: self.ast.decl_span(outer).unwrap_or_else(Span::synthetic),
        });
        Ctx {
            in_cs: ctx.in_cs,
            owner: Some(self.owners.len() - 1),
        }
    }

    fn process_annot_list(
        &mut self,
        kind: ApproxSiteKind,
        annots: &[&Annot],
        ctx: Ctx,
        target: ExprId,
    ) {
        let Some((first, rest)) = annots.split_first() else {
            return;
        };
        for dup in rest {
            self.report.diags.push(
                DiagDoc::error(
                    E_APPROX_DUPLICATE_PARAM,
                    dup.span,
                    "duplicate `@approx` annotation on the same target",
                )
                .with_secondary_label(first.span, "first `@approx` annotation here")
                .with_repair(RepairOption::single(
                    dup.span,
                    "",
                    "remove the duplicate `@approx`",
                )),
            );
        }
        self.process_site(kind, first, ctx, target, !rest.is_empty());
    }

    fn visit_expr(&mut self, eid: ExprId, ctx: Ctx) {
        if self.typed.effects.is_branch_dead(eid) {
            return;
        }
        let Some(expr) = self.ast.expr(eid) else {
            return;
        };
        let mut child = ctx;
        match expr {
            Expr::Annotated {
                annots,
                expr: inner,
            } => {
                child.in_cs |= annots
                    .iter()
                    .any(|a| self.interner.resolve(a.name) == Some("cryptosafe"));
                let approx: Vec<&Annot> = annots
                    .iter()
                    .filter(|a| self.interner.resolve(a.name) == Some("approx"))
                    .collect();
                self.process_annot_list(ApproxSiteKind::Expr(eid), &approx, child, *inner);
            }
            Expr::WithFacet { facet, .. } => {
                child.in_cs |= self.interner.resolve(*facet) == Some("cryptosafe");
            }
            Expr::Block { stmts, tail } => {
                self.push_block_work(stmts, *tail, child);
                return;
            }
            _ if self.push_ctrl_work(eid, expr, child) => return,
            _ => {}
        }
        let mut kids = Vec::new();
        compat::push_expr_children(self.ast, expr, &mut kids, &mut self.scratch);
        self.stack
            .extend(kids.into_iter().map(|e| Work::Expr(e, child)));
    }

    fn push_ctrl_work(&mut self, eid: ExprId, expr: &Expr, child: Ctx) -> bool {
        match expr {
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.stack.push(Work::PopCtrl);
                self.stack.extend(else_branch.map(|e| Work::Expr(e, child)));
                self.stack.push(Work::Expr(*then_branch, child));
                self.stack.push(Work::PushCtrl(CtrlCond::Expr(*cond)));
                self.stack.push(Work::Expr(*cond, child));
            }
            Expr::Match { scrutinee, arms } => {
                self.stack.push(Work::PopCtrl);
                for arm in arms.iter().rev() {
                    if let Some(g) = arm.guard {
                        self.stack.push(Work::PopCtrl);
                        self.stack.push(Work::Expr(arm.body, child));
                        self.stack.push(Work::PushCtrl(CtrlCond::Expr(g)));
                        self.stack.push(Work::Expr(g, child));
                    } else {
                        self.stack.push(Work::Expr(arm.body, child));
                    }
                }
                self.stack.push(Work::PushCtrl(CtrlCond::Expr(*scrutinee)));
                self.stack.push(Work::Expr(*scrutinee, child));
            }
            Expr::Binary {
                op: BinOp::And | BinOp::Or,
                lhs,
                rhs,
            } => {
                self.stack.push(Work::PopCtrl);
                self.stack.push(Work::Expr(*rhs, child));
                self.stack.push(Work::PushCtrl(CtrlCond::Expr(*lhs)));
                self.stack.push(Work::Expr(*lhs, child));
            }
            Expr::ParBool { operands, .. } if operands.len() >= 2 => {
                for (own, &op_e) in operands.iter().enumerate().rev() {
                    self.stack.push(Work::PopCtrl);
                    self.stack.push(Work::Expr(op_e, child));
                    self.stack
                        .push(Work::PushCtrl(CtrlCond::ParSibling { par: eid, own }));
                }
            }
            Expr::For { gens, guard, body } => {
                let pops = gens.len() + usize::from(guard.is_some());
                self.stack.extend((0..pops).map(|_| Work::PopCtrl));
                self.stack.push(Work::Expr(*body, child));
                if let Some(g) = guard {
                    self.stack.push(Work::PushCtrl(CtrlCond::Expr(*g)));
                    self.stack.push(Work::Expr(*g, child));
                }
                for g in gens.iter().rev() {
                    self.stack.push(Work::PushCtrl(CtrlCond::Expr(g.iter)));
                    self.stack.push(Work::Expr(g.iter, child));
                }
            }
            Expr::Else { expr: base, arms } => {
                self.stack.push(Work::PopCtrl);
                self.stack
                    .extend(arms.iter().rev().map(|a| Work::Expr(a.body, child)));
                self.stack.push(Work::PushCtrl(CtrlCond::Expr(*base)));
                self.stack.push(Work::Expr(*base, child));
            }
            _ => return false,
        }
        true
    }

    fn push_block_work(
        &mut self,
        stmts: &[zed_syntax::ast::StmtId],
        tail: Option<ExprId>,
        child: Ctx,
    ) {
        let mut guards = Vec::new();
        for &sid in stmts {
            if let Some(&Stmt::While(c) | &Stmt::Until(c)) = self.ast.stmt(sid) {
                guards.push(c);
            }
        }
        self.stack.extend((0..guards.len()).map(|_| Work::PopCtrl));
        self.stack.extend(tail.map(|t| Work::Expr(t, child)));
        for &sid in stmts.iter().rev() {
            match self.ast.stmt(sid) {
                Some(&Stmt::Decl(d)) => self.stack.push(Work::Decl(d, child)),
                Some(&Stmt::While(c) | &Stmt::Until(c)) => self.stack.push(Work::Expr(c, child)),
                Some(Stmt::IndexedDef {
                    keys,
                    value,
                    boundaries,
                    ..
                }) => {
                    self.push_indexed(keys, *value, boundaries, child);
                }
                Some(Stmt::Initial {
                    target:
                        InitTarget::Indexed { keys, .. } | InitTarget::FrameBoundary { keys, .. },
                    value,
                    ..
                }) => {
                    self.stack.push(Work::Expr(*value, child));
                    self.push_keys(keys, child);
                }
                _ => {
                    self.scratch.clear();
                    crate::effects::push_stmt_body_exprs(self.ast, sid, &mut self.scratch);
                    self.stack
                        .extend(self.scratch.iter().rev().map(|&e| Work::Expr(e, child)));
                }
            }
        }
        self.stack.extend(
            guards
                .into_iter()
                .map(|c| Work::PushCtrl(CtrlCond::Expr(c))),
        );
    }

    fn push_value_decl_exprs(&mut self, did: DeclId, value: ExprId, dctx: Ctx) {
        match self.ast.decl(did) {
            Some(Decl::IndexedDef {
                keys, boundaries, ..
            }) => {
                self.push_indexed(keys, value, boundaries, dctx);
            }
            Some(Decl::Push { target, .. }) => {
                self.stack.push(Work::Expr(value, dctx));
                self.stack
                    .extend(target.keys.iter().map(|&k| Work::Expr(k, dctx)));
            }
            _ => self.stack.push(Work::Expr(value, dctx)),
        }
    }

    fn push_indexed(&mut self, keys: &[IndexKey], val: ExprId, bounds: &[BoundaryItem], ctx: Ctx) {
        for b in bounds.iter().rev() {
            self.stack.push(Work::Expr(b.value, ctx));
            self.push_keys(&b.keys, ctx);
        }
        self.stack.push(Work::Expr(val, ctx));
        self.push_keys(keys, ctx);
    }

    fn push_keys(&mut self, keys: &[IndexKey], ctx: Ctx) {
        self.stack.extend(keys.iter().rev().map(|k| match k {
            IndexKey::Bound { iter, .. } => Work::Expr(*iter, ctx),
            IndexKey::Expr { expr, .. } => Work::Expr(*expr, ctx),
        }));
    }

    fn reject_target(&mut self, kind: ApproxSiteKind, annot: &Annot, ctx: Ctx) {
        self.report.diags.push(DiagDoc::error(
            E_APPROX_NON_NUMERIC,
            annot.span,
            "`@approx` applies only to numeric functions, bindings, and expressions",
        ));
        self.push_site(kind, None, None, ctx, BudgetVerdict::NotChecked, false);
    }

    pub(super) fn push_site(
        &mut self,
        kind: ApproxSiteKind,
        spec: Option<ApproxAnnotSpec>,
        carrier: Option<NumericCarrier>,
        ctx: Ctx,
        budget: BudgetVerdict,
        accepted: bool,
    ) {
        let owner = ctx
            .owner
            .and_then(|i| self.owners.get(i))
            .map_or_else(|| "<top>".to_owned(), |o| o.name.clone());
        self.report.push_site(ApproxSite {
            kind,
            owner,
            spec,
            carrier,
            in_cryptosafe: ctx.in_cs,
            budget,
            accepted,
        });
    }

    pub(super) fn error(&mut self, doc: DiagDoc) -> usize {
        self.report.diags.push(doc);
        1
    }
}
