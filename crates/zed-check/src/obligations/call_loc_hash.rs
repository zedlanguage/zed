//! Canonical semantic AST hashing with diagnostic-only `callLocation` metadata
//! completely erased (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

pub(super) mod effect;
pub(super) mod effect_scope;
pub(super) mod env;
mod nested;
pub(super) mod scan;
mod scan_step;

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, Decl, DeclId, Expr, ExprId, InitTarget, Param, Stmt, StmtId,
};

use self::effect::{classify_local_rhs_callable, expr_has_non_diag_effect};
pub(super) use self::env::{
    ScopedDiagEnv, expr_is_tainted, is_diag_push_target, is_primed_loop_push, sym_str,
};
use self::nested::{plan_nested_decl_stmt, step_hash_nested_decl, step_hash_stmt_decl};
pub(super) use self::scan::collect_diag_fn_index;
pub(super) use super::call_loc_hash_ast::{has_annot, peel_annots};
use super::call_loc_hash_ast::{
    hash_expr_compound, hash_top_indexed_header, hash_top_push_header, hash_top_struct_header,
    step_hash_nested_fn,
};

pub(super) fn write_sym_lit(h: &mut Hasher, tag: u8, s: SymId, interner: &Interner) {
    h.write_tag(tag);
    h.write_str(sym_str(interner, s));
}

pub(super) enum HashTask {
    Expr(ExprId),
    NestedFn(DeclId),
    NestedDecl(DeclId),
    StmtDecl(StmtId),
    BindLocal(SymId, bool, bool, bool),
    BindNestedFn(SymId, bool, bool),
    EnterScope,
    EnterBlockScope(ExprId),
    PopScope,
}

pub(super) struct HashCtx<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) env: ScopedDiagEnv<'a>,
    effect_cache: FastHashMap<ExprId, (u64, bool)>,
}

impl<'a> HashCtx<'a> {
    fn new(ast: &'a AstArena, interner: &'a Interner, diag_index: &'a env::DiagFnIndex) -> Self {
        Self {
            ast,
            interner,
            env: ScopedDiagEnv::new(diag_index),
            effect_cache: FastHashMap::default(),
        }
    }

    pub(super) fn has_non_diag_effect(&mut self, expr_id: ExprId) -> bool {
        expr_has_non_diag_effect(
            self.ast,
            self.interner,
            &mut self.env,
            &mut self.effect_cache,
            expr_id,
        )
    }

    pub(super) fn collect_effectful_annot_args(&mut self, annots: &[Annot]) -> Vec<ExprId> {
        let mut out = Vec::new();
        for a in annots {
            for arg in &a.args {
                if let Some(v) = arg.value
                    && self.has_non_diag_effect(v)
                {
                    out.push(v);
                }
            }
        }
        out
    }

    pub(super) fn is_erased_stmt(&mut self, expr_id: ExprId) -> bool {
        if self.has_non_diag_effect(expr_id) {
            return false;
        }
        if expr_is_tainted(self.ast, expr_id, self.interner, &self.env.tainted) {
            return true;
        }
        match self.ast.expr(expr_id) {
            Some(Expr::Call { callee, .. }) => {
                matches!(
                    self.ast.expr(*callee),
                    Some(Expr::Name(s)) if self.env.is_erasable_diagnostic_sink(self.interner, *s)
                )
            }
            Some(Expr::MethodCall { method, .. }) => {
                self.env.is_erasable_diagnostic_sink(self.interner, *method)
            }
            Some(Expr::InfixCall { op, .. }) => {
                self.env.is_erasable_diagnostic_sink(self.interner, *op)
            }
            Some(Expr::Annotated { annots, .. }) => {
                has_annot(annots, self.interner, "log")
                    || has_annot(annots, self.interner, "diagnostic")
            }
            _ => false,
        }
    }
}

/// Computes a canonical `Domain::Zir` BLAKE3 semantic digest over `top_decls`
/// after erasing diagnostic-only `callLocation` parameters, local aliases, and
/// unshadowed pure diagnostic calls in discarded statement position
/// (`design/04-06 §1.1(6)`).
#[must_use]
pub fn semantic_ast_digest_erasing_call_location(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> Digest {
    let diag_index = collect_diag_fn_index(ast, top_decls, interner);
    let mut h = Hasher::new(Domain::Zir);
    h.write_str("zed.check.obligations.call_loc_erased.v1");
    for &did in top_decls {
        hash_top_decl(&mut h, ast, interner, &diag_index, did);
    }
    h.finish()
}

fn hash_top_decl(
    h: &mut Hasher,
    ast: &AstArena,
    interner: &Interner,
    diag_index: &env::DiagFnIndex,
    did: DeclId,
) {
    let (annots, inner) = peel_annots(ast, did);
    let is_diag = has_annot(&annots, interner, "diagnostic") || has_annot(&annots, interner, "log");
    let mut hctx = HashCtx::new(ast, interner, diag_index);
    let eff_annots = hctx.collect_effectful_annot_args(&annots);
    if !eff_annots.is_empty() {
        h.write_tag(6);
        h.write_u64(eff_annots.len() as u64);
        for ae in &eff_annots {
            hash_expr_erasing_call_loc(h, &mut hctx, *ae);
        }
    }
    match ast.decl(inner) {
        Some(
            Decl::Function {
                name, params, body, ..
            }
            | Decl::Method {
                name, params, body, ..
            },
        ) if !(is_diag && eff_annots.is_empty() && !diag_index.impure_diag_fns.contains(name)) => {
            h.write_tag(1);
            h.write_str(sym_str(interner, *name));
            hash_fn_params_and_body(h, &mut hctx, params, *body);
        }
        Some(Decl::Bind { value, .. }) if !is_diag || !eff_annots.is_empty() => {
            h.write_tag(2);
            hash_expr_erasing_call_loc(h, &mut hctx, *value);
        }
        Some(Decl::Struct { name, fields, .. }) => {
            let mut exprs = Vec::new();
            hash_top_struct_header(h, *name, fields, interner, &mut exprs);
            for e in exprs {
                hash_expr_erasing_call_loc(h, &mut hctx, e);
            }
        }
        Some(Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) if !is_diag => {
            let mut exprs = Vec::new();
            hash_top_indexed_header(h, *name, keys, *value, boundaries, interner, &mut exprs);
            for e in exprs {
                hash_expr_erasing_call_loc(h, &mut hctx, e);
            }
        }
        Some(Decl::Expr(e))
            if !eff_annots.is_empty()
                || hctx.has_non_diag_effect(*e)
                || (!is_diag && !hctx.is_erased_stmt(*e)) =>
        {
            h.write_tag(5);
            hash_expr_erasing_call_loc(h, &mut hctx, *e);
        }
        Some(Decl::Push { target, value })
            if !is_diag_push_target(target, &hctx.env, interner)
                || hctx.has_non_diag_effect(*value)
                || target.keys.iter().any(|&k| hctx.has_non_diag_effect(k)) =>
        {
            let mut exprs = Vec::new();
            hash_top_push_header(h, target, *value, interner, &mut exprs);
            for e in exprs {
                hash_expr_erasing_call_loc(h, &mut hctx, e);
            }
        }
        _ => {}
    }
}

fn hash_fn_params_and_body(h: &mut Hasher, hctx: &mut HashCtx<'_>, params: &[Param], body: ExprId) {
    let mut default_exprs = Vec::new();
    for p in params {
        if p.default
            .is_some_and(|d| expr_is_tainted(hctx.ast, d, hctx.interner, &hctx.env.tainted))
        {
            hctx.env.set_local_var(p.name, true, false, true);
            continue;
        }
        hctx.env.set_local_var(p.name, false, false, true);
        h.write_str(sym_str(hctx.interner, p.name));
        if let Some(def) = p.default {
            default_exprs.push(def);
        }
    }
    for def in default_exprs {
        hash_expr_erasing_call_loc(h, hctx, def);
    }
    hash_expr_erasing_call_loc(h, hctx, body);
}

fn hash_expr_erasing_call_loc(h: &mut Hasher, hctx: &mut HashCtx<'_>, root: ExprId) {
    let mut stack = vec![HashTask::Expr(root)];
    while let Some(task) = stack.pop() {
        match task {
            HashTask::EnterScope => hctx.env.push_scope(),
            HashTask::EnterBlockScope(eid) => {
                hctx.env.push_scope();
                if let Some(Expr::Block { stmts, .. }) = hctx.ast.expr(eid) {
                    hctx.env.bind_block_structs(hctx.ast, stmts);
                }
            }
            HashTask::PopScope => hctx.env.pop_scope(),
            HashTask::BindLocal(sym, is_tainted, is_impure, is_unk) => {
                hctx.env.set_local_var(sym, is_tainted, is_impure, is_unk);
            }
            HashTask::BindNestedFn(sym, is_diag, is_impure) => {
                hctx.env.set_local_diag(sym, is_diag, false, is_impure);
            }
            HashTask::NestedFn(inner_id) => step_hash_nested_fn(
                h,
                hctx.ast,
                hctx.interner,
                &hctx.env.tainted,
                inner_id,
                &mut stack,
            ),
            HashTask::NestedDecl(inner_id) => {
                step_hash_nested_decl(h, hctx.ast, hctx.interner, inner_id, &mut stack);
            }
            HashTask::StmtDecl(sid) => {
                step_hash_stmt_decl(h, hctx.ast, hctx.interner, sid, &mut stack);
            }
            HashTask::Expr(id) => step_hash_expr(h, hctx, id, &mut stack),
        }
    }
}

fn step_hash_expr(h: &mut Hasher, hctx: &mut HashCtx<'_>, id: ExprId, stack: &mut Vec<HashTask>) {
    let Some(expr) = hctx.ast.expr(id) else {
        return;
    };
    match expr {
        Expr::Int(s) => write_sym_lit(h, 10, *s, hctx.interner),
        Expr::Rat(s) => write_sym_lit(h, 11, *s, hctx.interner),
        Expr::Float(s) => write_sym_lit(h, 12, *s, hctx.interner),
        Expr::String(s) => write_sym_lit(h, 13, *s, hctx.interner),
        Expr::Atom(s) => write_sym_lit(h, 14, *s, hctx.interner),
        Expr::Bool(b) => {
            h.write_tag(15);
            h.write_tag(u8::from(*b));
        }
        Expr::This => h.write_tag(16),
        Expr::Name(s) => {
            if !hctx.env.is_call_location_sym(hctx.interner, *s) {
                write_sym_lit(h, 17, *s, hctx.interner);
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            h.write_tag(18);
            h.write_str(&format!("{op:?}"));
            stack.push(HashTask::Expr(*rhs));
            stack.push(HashTask::Expr(*lhs));
        }
        Expr::Unary { op, operand } => {
            h.write_tag(19);
            h.write_str(&format!("{op:?}"));
            stack.push(HashTask::Expr(*operand));
        }
        Expr::Call { callee, args } => {
            // Value-position calls are NEVER erased here; diagnostic erasure
            // occurs exclusively in discarded statement position (`plan_block_stmt`).
            h.write_tag(20);
            let kept: Vec<ExprId> = args
                .iter()
                .filter_map(|a| a.value)
                .filter(|&v| !expr_is_tainted(hctx.ast, v, hctx.interner, &hctx.env.tainted))
                .collect();
            h.write_u64(kept.len() as u64);
            for v in kept.into_iter().rev() {
                stack.push(HashTask::Expr(v));
            }
            stack.push(HashTask::Expr(*callee));
        }
        Expr::Block { stmts, tail } => hash_block_erased(h, hctx, id, stmts, *tail, stack),
        Expr::Annotated {
            annots,
            expr: inner,
        } => {
            let eff_annots = hctx.collect_effectful_annot_args(annots);
            stack.push(HashTask::Expr(*inner));
            if !eff_annots.is_empty() {
                h.write_tag(22);
                h.write_u64(eff_annots.len() as u64);
                for ae in eff_annots.into_iter().rev() {
                    stack.push(HashTask::Expr(ae));
                }
            }
        }
        _ => hash_expr_compound(h, hctx.ast, expr, hctx.interner, stack),
    }
}

#[derive(Default)]
pub(super) struct PlannedStmt {
    pub(super) tasks: Vec<HashTask>,
    pub(super) binds: Vec<HashTask>,
    pub(super) bind_first: bool,
}

impl PlannedStmt {
    pub(super) fn tasks(tasks: Vec<HashTask>) -> Self {
        Self {
            tasks,
            ..Self::default()
        }
    }
}

pub(super) fn plan_bind_stmt(
    hctx: &mut HashCtx<'_>,
    targets: &[BindTarget],
    value: ExprId,
) -> PlannedStmt {
    let rhs_tainted = expr_is_tainted(hctx.ast, value, hctx.interner, &hctx.env.tainted);
    let (is_impure, is_unk) =
        classify_local_rhs_callable(hctx.ast, hctx.interner, &mut hctx.env, value);
    let mut binds = Vec::new();
    for t in targets {
        if let BindTarget::Name(sym) = t {
            hctx.env.set_local_var(*sym, rhs_tainted, is_impure, is_unk);
            binds.push(HashTask::BindLocal(*sym, rhs_tainted, is_impure, is_unk));
        }
    }
    PlannedStmt {
        tasks: if rhs_tainted {
            Vec::new()
        } else {
            vec![HashTask::Expr(value)]
        },
        binds,
        bind_first: false,
    }
}

fn plan_block_stmt(hctx: &mut HashCtx<'_>, sid: StmtId) -> PlannedStmt {
    match hctx.ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => plan_bind_stmt(hctx, targets, *value),
        Some(Stmt::Decl(did)) => plan_nested_decl_stmt(hctx, *did),
        Some(Stmt::Expr(e)) => {
            if hctx.is_erased_stmt(*e) {
                PlannedStmt::default()
            } else {
                PlannedStmt::tasks(vec![HashTask::Expr(*e)])
            }
        }
        Some(Stmt::Initial { target, value, .. }) => {
            let rhs_tainted = expr_is_tainted(hctx.ast, *value, hctx.interner, &hctx.env.tainted);
            let (is_impure, is_unk) =
                classify_local_rhs_callable(hctx.ast, hctx.interner, &mut hctx.env, *value);
            let mut binds = Vec::new();
            match target {
                InitTarget::Typed { name, .. } => {
                    hctx.env
                        .set_local_var(*name, rhs_tainted, is_impure, is_unk);
                    binds.push(HashTask::BindLocal(*name, rhs_tainted, is_impure, is_unk));
                }
                InitTarget::Names(names) => {
                    for &n in names {
                        hctx.env.set_local_var(n, rhs_tainted, is_impure, is_unk);
                        binds.push(HashTask::BindLocal(n, rhs_tainted, is_impure, is_unk));
                    }
                }
                InitTarget::FrameBoundary { .. } | InitTarget::Indexed { .. } => {}
            }
            PlannedStmt {
                tasks: vec![HashTask::Expr(*value)],
                binds,
                bind_first: false,
            }
        }
        Some(Stmt::While(e) | Stmt::Until(e)) => PlannedStmt::tasks(vec![HashTask::Expr(*e)]),
        Some(Stmt::Push { target, value }) => {
            let diag_erasable = is_diag_push_target(target, &hctx.env, hctx.interner)
                && !hctx.has_non_diag_effect(*value)
                && target.keys.iter().all(|&k| !hctx.has_non_diag_effect(k));
            if diag_erasable {
                PlannedStmt::default()
            } else {
                PlannedStmt::tasks(vec![HashTask::StmtDecl(sid)])
            }
        }
        Some(Stmt::IndexedDef { name, .. }) => {
            hctx.env.set_local_var(*name, false, false, false);
            PlannedStmt {
                tasks: vec![HashTask::StmtDecl(sid)],
                binds: vec![HashTask::BindLocal(*name, false, false, false)],
                bind_first: false,
            }
        }
        Some(Stmt::Return(es)) => {
            PlannedStmt::tasks(es.iter().copied().map(HashTask::Expr).collect())
        }
        _ => PlannedStmt::default(),
    }
}

fn hash_block_erased(
    h: &mut Hasher,
    hctx: &mut HashCtx<'_>,
    block_id: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    stack: &mut Vec<HashTask>,
) {
    hctx.env.push_scope();
    hctx.env.bind_block_structs(hctx.ast, stmts);
    let mut planned: Vec<PlannedStmt> = Vec::with_capacity(stmts.len());
    let mut kept_count = 0usize;
    for &sid in stmts {
        let p = plan_block_stmt(hctx, sid);
        kept_count += p.tasks.len();
        planned.push(p);
    }
    hctx.env.pop_scope();
    if !(kept_count == 0 && tail.is_some()) {
        h.write_tag(21);
        h.write_u64(kept_count as u64);
        h.write_tag(u8::from(tail.is_some()));
    }
    stack.push(HashTask::PopScope);
    if let Some(t) = tail {
        stack.push(HashTask::Expr(t));
    }
    for p in planned.into_iter().rev() {
        let (first, second) = if p.bind_first {
            (p.tasks, p.binds)
        } else {
            (p.binds, p.tasks)
        };
        stack.extend(first.into_iter().rev());
        stack.extend(second.into_iter().rev());
    }
    stack.push(HashTask::EnterBlockScope(block_id));
}
