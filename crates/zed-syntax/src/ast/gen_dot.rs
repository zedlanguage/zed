//! Extended iterative loop syntax analysis recording dot-exposed generation
//! variables (`exposed_gen_vars`) and descending into nested `Expr::Loop` bodies
//! to surface unshadowed outer-state updates (`outer_loop_updates`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId, SymSet};
use zed_span::Span;

use super::gen_ast::{
    GenVarUpdate, GenVarUpdateKind, InitTarget, LoopSyntaxSummary, analyze_loop_syntax,
    extract_mut_root_var, is_primed_name, primed_base_name,
};
use super::{
    AstArena, BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, PushTarget, Stmt,
    StmtId, StringPart,
};

/// Extended loop syntax summary combining [`LoopSyntaxSummary`] with
/// dot-exposed generation variables and nested-loop outer-state updates.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DotLoopSyntaxSummary {
    /// Base structural loop summary produced by [`analyze_loop_syntax`].
    pub summary: LoopSyntaxSummary,
    /// Generation variables explicitly exposed via `initial .x` or top-level `.x' = ...;`.
    pub exposed_gen_vars: Vec<SymId>,
    /// Unshadowed writes to outer generation variables discovered inside nested `Expr::Loop` bodies.
    pub outer_loop_updates: Vec<GenVarUpdate>,
}

/// Iteratively analyzes a `loop` or `for` expression, collecting the base
/// [`LoopSyntaxSummary`], all dot-exposed generation variables, and unshadowed
/// writes to outer generation variables inside nested `loop` bodies.
#[must_use]
pub fn analyze_loop_syntax_ext(
    arena: &AstArena,
    interner: &Interner,
    loop_expr: ExprId,
) -> DotLoopSyntaxSummary {
    let summary = analyze_loop_syntax(arena, interner, loop_expr);
    let exposed_gen_vars = collect_exposed_gen_vars(arena, &summary);
    let mut outer_vars = SymSet::new();
    for &gv in &summary.gen_vars {
        outer_vars.insert(gv);
    }
    for init in &summary.initials {
        if let Some(Stmt::Initial { target, .. }) = arena.stmt(init.stmt) {
            insert_init_target_names(target, &mut outer_vars);
        }
    }
    let mut outer_loop_updates = Vec::new();
    if !outer_vars.is_empty()
        && let Some(Expr::Loop { body, .. } | Expr::For { body, .. }) = arena.expr(loop_expr)
    {
        let mut scanner = NestedLoopScanner {
            arena,
            interner,
            outer_vars: &outer_vars,
            shadow_stack: Vec::new(),
            work: vec![ScanItem::Expr(*body, false)],
            out: &mut outer_loop_updates,
        };
        scanner.run();
    }
    DotLoopSyntaxSummary {
        summary,
        exposed_gen_vars,
        outer_loop_updates,
    }
}

fn collect_exposed_gen_vars(arena: &AstArena, summary: &LoopSyntaxSummary) -> Vec<SymId> {
    let mut exposed = Vec::new();
    let mut seen = SymSet::new();
    for init in &summary.initials {
        for sym in arena.stmt_exposed_names(init.stmt) {
            if seen.insert(sym) {
                exposed.push(sym);
            }
        }
    }
    for upd in &summary.gen_updates {
        if upd.top_level
            && upd.kind == GenVarUpdateKind::PrimedBind
            && let Some(stmt_id) = upd.stmt
            && arena.stmt_exposed_names(stmt_id).contains(&upd.sym)
        {
            let base = upd.base_sym.unwrap_or(upd.sym);
            if seen.insert(base) {
                exposed.push(base);
            }
        }
    }
    exposed
}

enum ScanItem {
    Expr(ExprId, bool),
    Stmt(StmtId, bool),
    PushShadow(SymSet),
    PopShadow,
}

struct NestedLoopScanner<'a> {
    arena: &'a AstArena,
    interner: &'a Interner,
    outer_vars: &'a SymSet,
    shadow_stack: Vec<SymSet>,
    work: Vec<ScanItem>,
    out: &'a mut Vec<GenVarUpdate>,
}

impl NestedLoopScanner<'_> {
    fn run(&mut self) {
        while let Some(item) = self.work.pop() {
            match item {
                ScanItem::PushShadow(s) => self.shadow_stack.push(s),
                ScanItem::PopShadow => {
                    self.shadow_stack.pop();
                }
                ScanItem::Stmt(id, nested) => self.scan_stmt(id, nested),
                ScanItem::Expr(id, nested) => self.scan_expr(id, nested),
            }
        }
    }

    fn is_shadowed(&self, sym: SymId) -> bool {
        self.shadow_stack.iter().any(|s| s.contains(sym))
    }

    fn push_expr(&mut self, id: ExprId, nested: bool) {
        self.work.push(ScanItem::Expr(id, nested));
    }

    fn push_opt(&mut self, id: Option<ExprId>, nested: bool) {
        if let Some(e) = id {
            self.push_expr(e, nested);
        }
    }

    fn push_call_args(&mut self, args: &[CallArg], nested: bool) {
        for a in args {
            self.push_opt(a.value, nested);
        }
    }

    fn scan_stmt(&mut self, id: StmtId, nested: bool) {
        let Some(stmt) = self.arena.stmt(id) else {
            return;
        };
        let span = self.arena.stmt_span(id).unwrap_or_else(Span::synthetic);
        let base = self.work.len();
        match stmt {
            Stmt::Bind {
                local,
                targets,
                value,
                ..
            } => {
                if nested {
                    self.record_primed_bind_targets(targets, *local, id, span);
                }
                self.push_expr(*value, nested);
            }
            Stmt::Push { target, value } => self.scan_push_items(target, *value, id, span, nested),
            Stmt::Emit {
                target: Some(t),
                value,
            } => self.scan_push_items(t, *value, id, span, nested),
            Stmt::Initial { value, .. }
            | Stmt::While(value)
            | Stmt::Until(value)
            | Stmt::Emit {
                target: None,
                value,
            }
            | Stmt::Expr(value) => self.push_expr(*value, nested),
            Stmt::Return(vals) => vals.iter().for_each(|&v| self.push_expr(v, nested)),
            Stmt::IndexedDef {
                name,
                value,
                boundaries,
                ..
            } => self.scan_indexed_def(*name, *value, boundaries, id, span, nested),
            Stmt::Decl(d) => self.scan_stmt_decl(*d, id, span, nested),
            Stmt::Break | Stmt::Error => {}
        }
        self.work[base..].reverse();
    }

    fn scan_push_items(&mut self, t: &PushTarget, val: ExprId, id: StmtId, span: Span, n: bool) {
        if n {
            self.record_primed_push(t, id, span);
        }
        t.keys.iter().for_each(|&k| self.push_expr(k, n));
        self.push_expr(val, n);
    }

    fn scan_stmt_decl(&mut self, mut cur: DeclId, id: StmtId, span: Span, nested: bool) {
        while let Some(Decl::Annotated { decl, .. }) = self.arena.decl(cur) {
            cur = *decl;
        }
        match self.arena.decl(cur) {
            Some(Decl::Bind {
                local,
                targets,
                value,
                ..
            }) => {
                if nested {
                    self.record_primed_bind_targets(targets, *local, id, span);
                }
                self.push_expr(*value, nested);
            }
            Some(Decl::Push { target, value }) => {
                self.scan_push_items(target, *value, id, span, nested);
            }
            Some(Decl::IndexedDef {
                name,
                value,
                boundaries,
                ..
            }) => self.scan_indexed_def(*name, *value, boundaries, id, span, nested),
            Some(Decl::Expr(e)) => self.push_expr(*e, nested),
            _ => {}
        }
    }

    fn scan_indexed_def(
        &mut self,
        name: SymId,
        val: ExprId,
        bounds: &[super::BoundaryItem],
        id: StmtId,
        span: Span,
        n: bool,
    ) {
        if n {
            self.record_primed_bind_targets(&[BindTarget::Name(name)], false, id, span);
        }
        self.push_expr(val, n);
        bounds.iter().for_each(|b| self.push_expr(b.value, n));
    }

    fn push_update(
        &mut self,
        sym: SymId,
        base: SymId,
        kind: GenVarUpdateKind,
        span: Span,
        site: (Option<StmtId>, Option<ExprId>, bool),
    ) {
        self.out.push(GenVarUpdate {
            sym,
            base_sym: Some(base),
            kind,
            local: site.2,
            top_level: false,
            span,
            stmt: site.0,
            expr: site.1,
        });
    }

    fn unshadowed_outer_base(&self, sym: SymId) -> Option<SymId> {
        let _ = primed_base_name(self.interner, sym)?;
        let base = is_primed_name(self.interner, sym)?;
        (self.outer_vars.contains(base) && !self.is_shadowed(base)).then_some(base)
    }

    fn record_primed_bind_targets(
        &mut self,
        targets: &[BindTarget],
        local: bool,
        id: StmtId,
        span: Span,
    ) {
        for t in targets {
            if let BindTarget::Name(sym) = *t
                && let Some(base) = self.unshadowed_outer_base(sym)
            {
                let k = GenVarUpdateKind::PrimedBind;
                self.push_update(sym, base, k, span, (Some(id), None, local));
            }
        }
    }

    fn record_primed_push(&mut self, target: &PushTarget, id: StmtId, span: Span) {
        if target.path.len() == 1
            && target.port.is_none()
            && let Some(base) = self.unshadowed_outer_base(target.path[0])
        {
            let k = if target.keys.is_empty() {
                GenVarUpdateKind::PrimedPush
            } else {
                GenVarUpdateKind::PrimedKeyedPush
            };
            self.push_update(target.path[0], base, k, span, (Some(id), None, false));
        }
    }

    fn scan_expr(&mut self, id: ExprId, in_nested_loop: bool) {
        let Some(expr) = self.arena.expr(id) else {
            return;
        };
        let span = self.arena.expr_span(id).unwrap_or_else(Span::synthetic);
        let base = self.work.len();
        match expr {
            Expr::Loop { body, .. } => {
                self.shadow_stack
                    .push(collect_loop_initial_shadows(self.arena, *body));
                self.work.push(ScanItem::PopShadow);
                self.push_expr(*body, true);
                return;
            }
            Expr::Lambda { .. } => return,
            Expr::Block { stmts, tail } => {
                for &s in stmts {
                    self.work.push(ScanItem::Stmt(s, in_nested_loop));
                }
                self.push_opt(*tail, in_nested_loop);
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.push_expr(*cond, in_nested_loop);
                self.push_expr(*then_branch, in_nested_loop);
                self.push_opt(*else_branch, in_nested_loop);
            }
            Expr::Match { scrutinee, arms } => {
                self.push_expr(*scrutinee, in_nested_loop);
                for arm in arms {
                    self.push_opt(arm.guard, in_nested_loop);
                    self.push_expr(arm.body, in_nested_loop);
                }
            }
            Expr::For { gens, guard, body } => {
                let mut shadows = SymSet::new();
                for g in gens {
                    self.push_expr(g.iter, in_nested_loop);
                    for b in &g.binders {
                        if let BindTarget::Name(sym) = *b {
                            shadows.insert(sym);
                        }
                    }
                }
                self.work.push(ScanItem::PushShadow(shadows));
                self.push_opt(*guard, in_nested_loop);
                self.push_expr(*body, in_nested_loop);
                self.work.push(ScanItem::PopShadow);
            }
            Expr::MutMethodCall { receiver, args, .. } => {
                self.scan_mut_method_call(id, *receiver, args, span, in_nested_loop);
            }
            _ => self.push_other_expr_children(expr, in_nested_loop),
        }
        self.work[base..].reverse();
    }

    fn scan_mut_method_call(
        &mut self,
        id: ExprId,
        receiver: ExprId,
        args: &[CallArg],
        span: Span,
        nested: bool,
    ) {
        if nested
            && let Some(root) = extract_mut_root_var(self.arena, receiver)
            && self.outer_vars.contains(root)
            && !self.is_shadowed(root)
        {
            self.push_update(
                root,
                root,
                GenVarUpdateKind::MutMethodCall,
                span,
                (None, Some(id), false),
            );
        }
        self.push_expr(receiver, nested);
        self.push_call_args(args, nested);
    }

    fn push_other_expr_children(&mut self, expr: &Expr, in_nested_loop: bool) {
        match expr {
            Expr::Unary { operand, .. }
            | Expr::Annotated { expr: operand, .. }
            | Expr::Is { expr: operand, .. }
            | Expr::Field {
                receiver: operand, ..
            }
            | Expr::SafeField {
                receiver: operand, ..
            }
            | Expr::ReadFacet {
                receiver: operand, ..
            } => self.push_expr(*operand, in_nested_loop),
            Expr::Binary { lhs, rhs, .. }
            | Expr::InfixCall { lhs, rhs, .. }
            | Expr::Index {
                receiver: lhs,
                index: rhs,
            } => {
                self.push_expr(*lhs, in_nested_loop);
                self.push_expr(*rhs, in_nested_loop);
            }
            Expr::Call { callee: recv, args }
            | Expr::MethodCall {
                receiver: recv,
                args,
                ..
            }
            | Expr::WithFacet {
                base: recv, args, ..
            } => {
                self.push_expr(*recv, in_nested_loop);
                self.push_call_args(args, in_nested_loop);
            }
            Expr::Without { base, args, .. } => {
                self.push_expr(*base, in_nested_loop);
                if let Some(a) = args {
                    self.push_call_args(a, in_nested_loop);
                }
            }
            Expr::Remap(r) => r.for_each_child_expr(|e| self.push_expr(e, in_nested_loop)),
            Expr::Else { expr: base, arms } => {
                self.push_expr(*base, in_nested_loop);
                for arm in arms {
                    self.push_expr(arm.body, in_nested_loop);
                }
            }
            Expr::Tuple(xs)
            | Expr::Array(xs)
            | Expr::ParBool { operands: xs, .. }
            | Expr::Display(DisplayExpr::Set(xs)) => {
                xs.iter().for_each(|&x| self.push_expr(x, in_nested_loop));
            }
            _ => self.push_extra_expr_children(expr, in_nested_loop),
        }
    }

    fn push_extra_expr_children(&mut self, expr: &Expr, n: bool) {
        match expr {
            Expr::Range { start, end, .. } => {
                self.push_expr(*start, n);
                self.push_opt(*end, n);
            }
            Expr::StringInterp { parts, .. } => parts.iter().for_each(|p| {
                if let StringPart::Hole(h) = *p {
                    self.push_expr(h, n);
                }
            }),
            Expr::Record(fields) => fields.iter().for_each(|f| self.push_opt(f.value, n)),
            Expr::With { base, updates } => {
                self.push_expr(*base, n);
                updates.iter().for_each(|u| self.push_expr(u.value, n));
            }
            Expr::Display(DisplayExpr::Map(entries) | DisplayExpr::BiMap(entries)) => {
                entries.iter().for_each(|&(k, v)| {
                    self.push_expr(k, n);
                    self.push_expr(v, n);
                });
            }
            _ => {}
        }
    }
}

fn insert_init_target_names(target: &InitTarget, set: &mut SymSet) {
    match target {
        InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => {
            set.insert(*name);
        }
        InitTarget::Names(names) => {
            for &n in names {
                set.insert(n);
            }
        }
        InitTarget::FrameBoundary { .. } => {}
    }
}

fn collect_loop_initial_shadows(arena: &AstArena, body: ExprId) -> SymSet {
    let mut shadows = SymSet::new();
    let Some(Expr::Block { stmts, .. }) = arena.expr(body) else {
        return shadows;
    };
    for &s in stmts {
        if let Some(Stmt::Initial { target, .. }) = arena.stmt(s) {
            insert_init_target_names(target, &mut shadows);
        }
    }
    shadows
}
