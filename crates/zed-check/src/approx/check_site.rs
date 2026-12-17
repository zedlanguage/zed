//! Per-site `@approx` context, secret/cryptosafe, specification, strategy, and
//! static error-budget checks invoked by the iterative unit walker.

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_intern::Interner;
use zed_syntax::ast::{Annot, AstArena, Decl, Expr, ExprId, Stmt};

use crate::effects::{EffectTable, push_stmt_body_exprs};
use crate::error_bounds::{ErrorBoundRefusal, NumericCarrier};
use crate::taint::{TaintSummary, check_typed_unit_taint};

use super::budget::{BudgetCache, classify_refusal, verify_expr_direct};
use super::check::{Checker, CtrlCond, Ctx, Owner};
use super::compat::{self, DeclaredTarget};
use super::spec::parse_approx_args;
use super::{
    ApproxAnnotSpec, ApproxPreferHint, ApproxSiteKind, BudgetVerdict, E_APPROX_BELOW_ROUNDOFF,
    E_APPROX_CRYPTOSAFE, E_APPROX_IMPURE, E_APPROX_MISSING_TOLERANCE, E_APPROX_NON_NUMERIC,
    E_APPROX_SECRET_DEPENDENT, E_APPROX_STRATEGY_MISMATCH, E_APPROX_STRICT_CONFLICT,
    E_APPROX_TARGET_CONFLICT, E_APPROX_UNVERIFIED_BUDGET, W_APPROX_PREFER_UNSATISFIABLE,
};

impl Checker<'_> {
    pub(super) fn process_site(
        &mut self,
        kind: ApproxSiteKind,
        annot: &Annot,
        ctx: Ctx,
        target: ExprId,
        had_dup: bool,
    ) {
        let (spec, diags) = parse_approx_args(self.ast, self.interner, annot);
        let mut errors = diags.len() + usize::from(had_dup);
        for d in diags {
            self.report.diags.push(d);
        }
        let owner = ctx.owner.and_then(|i| self.owners.get(i));
        let ret_def = owner
            .filter(|o| is_whole_body(kind, target, o))
            .and_then(|o| o.def);
        let carrier = compat::site_carrier(self.typed, target)
            .or_else(|| ret_def.and_then(|d| compat::def_ret_carrier(self.typed, d)));
        errors += self.check_context(kind, annot, ctx, target);
        let mut budget = BudgetVerdict::NotChecked;
        if let Some(s) = &spec {
            errors += self.check_spec(kind, s, ctx, target, carrier);
            if errors == 0 {
                budget = self.bridge_budget(kind, s, ctx, target, carrier);
                if matches!(budget, BudgetVerdict::Refused(_)) {
                    errors += 1;
                } else if self.config.verify_budgets && matches!(budget, BudgetVerdict::NotChecked)
                {
                    errors += self.error(
                        DiagDoc::error(
                            E_APPROX_UNVERIFIED_BUDGET,
                            s.span,
                            "`@approx` error budget could not be statically verified",
                        )
                        .with_note(
                            "narrow input domains, simplify the expression to verifiable pure \
                                arithmetic, or remove `@approx`",
                        )
                        .with_repair(RepairOption::single(
                            s.span,
                            "",
                            "remove `@approx` to keep strict IEEE semantics",
                        )),
                    );
                }
            }
        }
        self.push_site(kind, spec, carrier, ctx, budget, errors == 0);
    }

    fn check_context(
        &mut self,
        kind: ApproxSiteKind,
        annot: &Annot,
        ctx: Ctx,
        target: ExprId,
    ) -> usize {
        let mut errors = 0;
        let remove = || {
            RepairOption::single(
                annot.span,
                "",
                "remove `@approx` to keep strict IEEE semantics",
            )
        };
        if ctx.in_cs
            || target_enters_cryptosafe(self.ast, &self.typed.effects, self.interner, target)
        {
            errors += self.error(
                DiagDoc::error(
                    E_APPROX_CRYPTOSAFE,
                    annot.span,
                    "`@approx` is forbidden inside `@cryptosafe` scopes",
                )
                .with_note(
                    "approximate lowerings may select data-dependent sequences that leak timing",
                )
                .with_repair(remove()),
            );
        }
        if self.config.check_secret_flows && self.depends_on_secret(kind, ctx, target) {
            errors += self.error(
                DiagDoc::error(
                    E_APPROX_SECRET_DEPENDENT,
                    annot.span,
                    "`@approx` value depends on `#secret` data",
                )
                .with_note(
                    "approximate lowerings on secret-dependent paths may leak through timing or result \
                        variance",
                )
                .with_repair(remove()),
            );
        }
        if compat::is_clearly_non_numeric(self.typed, target) {
            errors += self.error(DiagDoc::error(
                E_APPROX_NON_NUMERIC,
                annot.span,
                "`@approx` requires a numeric (float, integer, rational, or tensor) value",
            ));
        }
        let eff = self.typed.effects.expr_effects(target);
        if eff.reads_external || eff.writes_external {
            errors += self.error(
                DiagDoc::error(
                    E_APPROX_IMPURE,
                    annot.span,
                    "`@approx` applies only to pure numeric computations",
                )
                .with_note("hoist port reads and writes out of the approximated expression"),
            );
        }
        errors
    }

    fn depends_on_secret(&mut self, kind: ApproxSiteKind, ctx: Ctx, target: ExprId) -> bool {
        let def = ctx
            .owner
            .and_then(|i| self.owners.get(i))
            .filter(|o| is_whole_body(kind, target, o))
            .and_then(|o| o.def);
        let (ast, top, resolved, typed, interner) = (
            self.ast,
            self.top_decls,
            self.resolved,
            self.typed,
            self.interner,
        );
        let table = self
            .taint
            .get_or_insert_with(|| check_typed_unit_taint(ast, top, resolved, typed, interner));
        let secret = table.lattice.lookup_name("secret");
        let is_sec = |s: &TaintSummary| {
            !s.secret_taint.is_clean() || secret.is_some_and(|id| s.has_label(&table.lattice, id))
        };
        if is_sec(table.expr_summary(target)) || def.is_some_and(|d| is_sec(table.def_summary(d))) {
            return true;
        }
        let cache = &mut self.par_secret_cache;
        self.ctrl_conds.iter().any(|&cond| match cond {
            CtrlCond::Expr(c) => is_sec(table.expr_summary(c)),
            CtrlCond::ParSibling { par, own } => {
                let (count, lone) = *cache.entry(par).or_insert_with(|| {
                    let mut count = 0usize;
                    let mut lone = None;
                    if let Some(Expr::ParBool { operands, .. }) = ast.expr(par) {
                        for (idx, &op_e) in operands.iter().enumerate() {
                            if is_sec(table.expr_summary(op_e)) {
                                count += 1;
                                lone = if count == 1 { Some(idx) } else { None };
                            }
                        }
                    }
                    (count, lone)
                });
                count >= 2 || (count == 1 && lone != Some(own))
            }
        })
    }

    fn check_spec(
        &mut self,
        kind: ApproxSiteKind,
        spec: &ApproxAnnotSpec,
        ctx: Ctx,
        target: ExprId,
        carrier: Option<NumericCarrier>,
    ) -> usize {
        let mut errors = 0;
        if let Some(c) = carrier
            && let Some(why) = compat::below_roundoff(spec, c)
        {
            let u = c.unit_roundoff();
            errors += self.error(
                DiagDoc::error(E_APPROX_BELOW_ROUNDOFF, spec.span, why).with_repair(
                    RepairOption::single(
                        spec.span,
                        format!("@approx(relErr: {u})"),
                        "raise the budget to the carrier unit roundoff",
                    )
                    .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
                ),
            );
        }
        if spec.prefer == Some(ApproxPreferHint::Fixed) && spec.abs_err.is_none() {
            errors += self.error(DiagDoc::error(
                E_APPROX_MISSING_TOLERANCE,
                spec.span,
                "`@approx(..., prefer: #fixed)` requires a strictly positive `absErr:` budget",
            ));
        }
        let owner = ctx.owner.and_then(|i| self.owners.get(i));
        let whole_body = owner.is_some_and(|o| is_whole_body(kind, target, o));
        let ret_ty = owner.and_then(|o| o.ret_ty).filter(|_| whole_body);
        let target_kind = compat::declared_target(self.ast, self.interner, ret_ty, &self.aliases);
        if let Some(why) = compat::target_conflict(spec.prefer, target_kind) {
            errors += self.error(DiagDoc::error(E_APPROX_TARGET_CONFLICT, spec.span, why));
        }
        if compat::return_precision_conflict(self.ast, self.interner, ret_ty, spec) {
            errors += self.error(
                DiagDoc::error(
                    E_APPROX_STRICT_CONFLICT,
                    spec.span,
                    "`@approx` result cannot satisfy the stricter declared return precision facet",
                )
                .with_note("results carry `#approx(relErr, absErr)`, which stricter precision bounds refuse"),
            );
        }
        errors += self.check_strategy(spec, target, carrier, target_kind);
        if let Some(why) = compat::prefer_unsatisfiable(spec) {
            self.report.diags.push(DiagDoc::warning(
                W_APPROX_PREFER_UNSATISFIABLE,
                spec.span,
                why,
            ));
        }
        errors
    }

    fn check_strategy(
        &mut self,
        spec: &ApproxAnnotSpec,
        target: ExprId,
        carrier: Option<NumericCarrier>,
        target_kind: DeclaredTarget,
    ) -> usize {
        let Some(strategy) = spec.strategy else {
            return 0;
        };
        let ops = compat::scan_op_families(self.ast, &self.typed.effects, self.interner, target);
        match compat::strategy_mismatch(strategy, ops, carrier, spec.prefer, target_kind) {
            Some(why) => self.error(
                DiagDoc::error(E_APPROX_STRATEGY_MISMATCH, spec.span, why)
                    .with_note("`strategy: #auto` lets the compiler select a compliant lowering"),
            ),
            None => 0,
        }
    }

    fn bridge_budget(
        &mut self,
        kind: ApproxSiteKind,
        spec: &ApproxAnnotSpec,
        ctx: Ctx,
        target: ExprId,
        carrier: Option<NumericCarrier>,
    ) -> BudgetVerdict {
        if !self.config.verify_budgets {
            return BudgetVerdict::NotChecked;
        }
        let Some(owner_idx) = ctx.owner else {
            return BudgetVerdict::NotChecked;
        };
        let whole_body = is_whole_body(kind, target, &self.owners[owner_idx]);
        if matches!(kind, ApproxSiteKind::Decl(_))
            && whole_body
            && self.owners[owner_idx].is_callable
        {
            let owner_span = self.owners[owner_idx].decl_span;
            let (ast, top, resolved, typed, interner) = (
                self.ast,
                self.top_decls,
                self.resolved,
                self.typed,
                self.interner,
            );
            let cache = self
                .budgets
                .get_or_insert_with(|| BudgetCache::build(ast, top, resolved, typed, interner));
            if let Some(site) = cache.lookup_verified(spec.span) {
                return self.report.record_verified(site.clone());
            }
            if let Some(refusal) = cache.lookup_refusal(owner_span).cloned()
                && !matches!(refusal, ErrorBoundRefusal::InvalidBudget { .. })
            {
                return classify_refusal(&refusal, &mut self.report.diags);
            }
        }
        let Some(c) = carrier else {
            return BudgetVerdict::NotChecked;
        };
        let def = self.owners[owner_idx].def;
        let owner_name = self.owners[owner_idx].name.clone();
        let is_method = self.owners[owner_idx].is_method;
        let params = self.owners[owner_idx].params.clone();
        verify_expr_direct(
            self.ast,
            self.resolved,
            self.typed,
            self.interner,
            &owner_name,
            def,
            is_method,
            &params,
            target,
            c,
            spec,
            &mut self.report,
        )
    }
}

fn is_whole_body(kind: ApproxSiteKind, target: ExprId, owner: &Owner) -> bool {
    match kind {
        ApproxSiteKind::Decl(d) => owner.decl == d,
        ApproxSiteKind::Expr(e) => owner.body == e || owner.body == target,
    }
}

/// `true` when any live subexpression or inner declaration inside `root` enters
/// `@cryptosafe` (via `@cryptosafe` annotation or `with cryptosafe()` facet).
fn target_enters_cryptosafe(
    ast: &AstArena,
    effects: &EffectTable,
    interner: &Interner,
    root: ExprId,
) -> bool {
    let mut stack = vec![root];
    let mut scratch = Vec::new();
    while let Some(eid) = stack.pop() {
        if effects.is_branch_dead(eid) {
            continue;
        }
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Annotated { annots, .. }
                if annots
                    .iter()
                    .any(|a| interner.resolve(a.name) == Some("cryptosafe")) =>
            {
                return true;
            }
            Expr::WithFacet { facet, .. } if interner.resolve(*facet) == Some("cryptosafe") => {
                return true;
            }
            Expr::Block { stmts, tail } => {
                stack.extend(*tail);
                for &sid in stmts.iter().rev() {
                    if let Some(&Stmt::Decl(mut did)) = ast.stmt(sid) {
                        while let Some(Decl::Annotated { annots, decl }) = ast.decl(did) {
                            if annots
                                .iter()
                                .any(|a| interner.resolve(a.name) == Some("cryptosafe"))
                            {
                                return true;
                            }
                            did = *decl;
                        }
                        if let Some(
                            Decl::Function { params, body, .. } | Decl::Method { params, body, .. },
                        ) = ast.decl(did)
                        {
                            stack.push(*body);
                            stack.extend(params.iter().rev().filter_map(|p| p.default));
                        }
                    }
                    push_stmt_body_exprs(ast, sid, &mut stack);
                }
                continue;
            }
            _ => {}
        }
        compat::push_expr_children(ast, expr, &mut stack, &mut scratch);
    }
    false
}
