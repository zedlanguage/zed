//! Canonical semantic AST hashing with diagnostic-only `callLocation` metadata
//! completely erased (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

pub(super) mod effect;
pub(super) mod env;
pub(super) mod scan;
mod scan_step;

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, Expr, ExprId, InitTarget, Param, Stmt, StmtId,
};

use self::effect::expr_has_non_diag_effect;
pub(super) use self::env::{
    ScopedDiagEnv, expr_is_tainted, is_diag_push_target, is_primed_loop_push, sym_str,
};
pub(super) use self::scan::collect_diag_fn_index;
use super::call_loc_hash_ast::hash_expr_compound;
pub(super) use super::call_loc_hash_ast::{has_annot, peel_annots};

pub(super) fn write_sym_lit(h: &mut Hasher, tag: u8, s: SymId, interner: &Interner) {
    h.write_tag(tag);
    h.write_str(sym_str(interner, s));
}

pub(super) enum HashTask {
    Expr(ExprId),
    NestedFn(DeclId),
    BindLocal(SymId, bool),
    BindNestedFn(SymId, bool, bool),
    EnterScope,
    PopScope,
}

struct HashCtx<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    env: ScopedDiagEnv<'a>,
    effect_cache: FastHashMap<ExprId, (u64, bool)>,
}

impl HashCtx<'_> {
    fn has_non_diag_effect(&mut self, expr_id: ExprId) -> bool {
        expr_has_non_diag_effect(
            self.ast,
            self.interner,
            &self.env,
            &mut self.effect_cache,
            expr_id,
        )
    }

    fn is_erased_stmt(&mut self, expr_id: ExprId) -> bool {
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
    let empty = FastHashSet::default();
    for &did in top_decls {
        let (annots, inner) = peel_annots(ast, did);
        let is_diag =
            has_annot(&annots, interner, "diagnostic") || has_annot(&annots, interner, "log");
        match ast.decl(inner) {
            Some(
                Decl::Function {
                    name, params, body, ..
                }
                | Decl::Method {
                    name, params, body, ..
                },
            ) => {
                if is_diag && !diag_index.impure_diag_fns.contains(name) {
                    continue;
                }
                h.write_tag(1);
                h.write_str(sym_str(interner, *name));
                let mut hctx = HashCtx {
                    ast,
                    interner,
                    env: ScopedDiagEnv::new(&diag_index),
                    effect_cache: FastHashMap::default(),
                };
                hash_fn_params_and_body(&mut h, &mut hctx, params, *body, &empty);
            }
            Some(Decl::Bind { value, .. }) => {
                if is_diag {
                    continue;
                }
                h.write_tag(2);
                let mut hctx = HashCtx {
                    ast,
                    interner,
                    env: ScopedDiagEnv::new(&diag_index),
                    effect_cache: FastHashMap::default(),
                };
                hash_expr_erasing_call_loc(&mut h, &mut hctx, *value);
            }
            _ => {}
        }
    }
    h.finish()
}

fn hash_fn_params_and_body(
    h: &mut Hasher,
    hctx: &mut HashCtx<'_>,
    params: &[Param],
    body: ExprId,
    outer_tainted: &FastHashSet<SymId>,
) {
    let mut default_exprs = Vec::new();
    for p in params {
        if p.default
            .is_some_and(|d| expr_is_tainted(hctx.ast, d, hctx.interner, outer_tainted))
        {
            hctx.env.set_taint(p.name, true);
            continue;
        }
        hctx.env.set_taint(p.name, false);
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
            HashTask::PopScope => hctx.env.pop_scope(),
            HashTask::BindLocal(sym, is_tainted) => hctx.env.set_taint(sym, is_tainted),
            HashTask::BindNestedFn(sym, is_diag, is_impure) => {
                hctx.env.set_local_diag(sym, is_diag, false, is_impure);
            }
            HashTask::NestedFn(inner_id) => step_hash_nested_fn(h, hctx, inner_id, &mut stack),
            HashTask::Expr(id) => step_hash_expr(h, hctx, id, &mut stack),
        }
    }
}

fn step_hash_nested_fn(
    h: &mut Hasher,
    hctx: &mut HashCtx<'_>,
    inner_id: DeclId,
    stack: &mut Vec<HashTask>,
) {
    let Some(
        Decl::Function {
            name, params, body, ..
        }
        | Decl::Method {
            name, params, body, ..
        },
    ) = hctx.ast.decl(inner_id)
    else {
        return;
    };
    h.write_tag(46);
    h.write_str(sym_str(hctx.interner, *name));
    let mut kept_params: Vec<(SymId, Option<ExprId>)> = Vec::new();
    let mut tainted_params: Vec<SymId> = Vec::new();
    for p in params {
        if p.default
            .is_some_and(|d| expr_is_tainted(hctx.ast, d, hctx.interner, &hctx.env.tainted))
        {
            tainted_params.push(p.name);
        } else {
            kept_params.push((p.name, p.default));
        }
    }
    h.write_u64(kept_params.len() as u64);
    for &(pname, def) in &kept_params {
        h.write_str(sym_str(hctx.interner, pname));
        h.write_tag(u8::from(def.is_some()));
    }
    stack.push(HashTask::PopScope);
    stack.push(HashTask::Expr(*body));
    for &(pname, _) in &kept_params {
        stack.push(HashTask::BindLocal(pname, false));
    }
    for tname in tainted_params {
        stack.push(HashTask::BindLocal(tname, true));
    }
    stack.push(HashTask::EnterScope);
    for &(_, def) in kept_params.iter().rev() {
        if let Some(d) = def {
            stack.push(HashTask::Expr(d));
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
        Expr::Block { stmts, tail } => hash_block_erased(h, hctx, stmts, *tail, stack),
        Expr::Annotated { expr: inner, .. } => stack.push(HashTask::Expr(*inner)),
        _ => hash_expr_compound(h, hctx.ast, expr, hctx.interner, stack),
    }
}

struct PlannedStmt {
    tasks: Vec<HashTask>,
    binds: Vec<HashTask>,
    bind_first: bool,
}

fn plan_bind_stmt(hctx: &mut HashCtx<'_>, targets: &[BindTarget], value: ExprId) -> PlannedStmt {
    let rhs_tainted = expr_is_tainted(hctx.ast, value, hctx.interner, &hctx.env.tainted);
    let mut binds = Vec::new();
    for t in targets {
        if let BindTarget::Name(sym) = t {
            hctx.env.set_taint(*sym, rhs_tainted);
            binds.push(HashTask::BindLocal(*sym, rhs_tainted));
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
        Some(Stmt::Expr(e)) => PlannedStmt {
            tasks: if hctx.is_erased_stmt(*e) {
                Vec::new()
            } else {
                vec![HashTask::Expr(*e)]
            },
            binds: Vec::new(),
            bind_first: false,
        },
        Some(Stmt::Initial { target, value, .. }) => {
            let rhs_tainted = expr_is_tainted(hctx.ast, *value, hctx.interner, &hctx.env.tainted);
            let mut binds = Vec::new();
            match target {
                InitTarget::Typed { name, .. } => {
                    hctx.env.set_taint(*name, rhs_tainted);
                    binds.push(HashTask::BindLocal(*name, rhs_tainted));
                }
                InitTarget::Names(names) => {
                    for &n in names {
                        hctx.env.set_taint(n, rhs_tainted);
                        binds.push(HashTask::BindLocal(n, rhs_tainted));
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
        Some(Stmt::While(e) | Stmt::Until(e) | Stmt::Push { value: e, .. }) => PlannedStmt {
            tasks: vec![HashTask::Expr(*e)],
            binds: Vec::new(),
            bind_first: false,
        },
        Some(Stmt::Return(es)) => PlannedStmt {
            tasks: es.iter().copied().map(HashTask::Expr).collect(),
            binds: Vec::new(),
            bind_first: false,
        },
        _ => PlannedStmt {
            tasks: Vec::new(),
            binds: Vec::new(),
            bind_first: false,
        },
    }
}

fn plan_nested_decl_stmt(hctx: &mut HashCtx<'_>, did: DeclId) -> PlannedStmt {
    let (annots, inner) = peel_annots(hctx.ast, did);
    let is_annot_diag =
        has_annot(&annots, hctx.interner, "diagnostic") || has_annot(&annots, hctx.interner, "log");
    match hctx.ast.decl(inner) {
        Some(Decl::Bind { targets, value, .. }) => plan_bind_stmt(hctx, targets, *value),
        Some(Decl::Expr(e)) => PlannedStmt {
            tasks: if !hctx.has_non_diag_effect(*e) && (is_annot_diag || hctx.is_erased_stmt(*e)) {
                Vec::new()
            } else {
                vec![HashTask::Expr(*e)]
            },
            binds: Vec::new(),
            bind_first: false,
        },
        Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
            let (_, is_impure) = hctx.env.eval_nested_fn_flags(inner, is_annot_diag);
            let erasable_diag = is_annot_diag && !is_impure;
            hctx.env
                .set_local_diag(*name, is_annot_diag, false, is_impure);
            PlannedStmt {
                tasks: if erasable_diag {
                    Vec::new()
                } else {
                    vec![HashTask::NestedFn(inner)]
                },
                binds: vec![HashTask::BindNestedFn(*name, is_annot_diag, is_impure)],
                bind_first: true,
            }
        }
        _ => PlannedStmt {
            tasks: Vec::new(),
            binds: Vec::new(),
            bind_first: false,
        },
    }
}

fn hash_block_erased(
    h: &mut Hasher,
    hctx: &mut HashCtx<'_>,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    stack: &mut Vec<HashTask>,
) {
    hctx.env.push_scope();
    let mut planned: Vec<PlannedStmt> = Vec::with_capacity(stmts.len());
    let mut kept_count = 0usize;
    for &sid in stmts {
        let p = plan_block_stmt(hctx, sid);
        kept_count += p.tasks.len();
        planned.push(p);
    }
    hctx.env.pop_scope();

    let emit_header = !(kept_count == 0 && tail.is_some());
    if emit_header {
        h.write_tag(21);
        h.write_u64(kept_count as u64);
        h.write_tag(u8::from(tail.is_some()));
    }
    stack.push(HashTask::PopScope);
    if let Some(t) = tail {
        stack.push(HashTask::Expr(t));
    }
    for p in planned.into_iter().rev() {
        if p.bind_first {
            for t in p.tasks.into_iter().rev() {
                stack.push(t);
            }
            for b in p.binds.into_iter().rev() {
                stack.push(b);
            }
        } else {
            for b in p.binds.into_iter().rev() {
                stack.push(b);
            }
            for t in p.tasks.into_iter().rev() {
                stack.push(t);
            }
        }
    }
    stack.push(HashTask::EnterScope);
}
