//! Canonical semantic AST hashing with diagnostic-only `callLocation` metadata
//! completely erased (`design/04-06 §1.1(6)`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, InitTarget, Stmt, StmtId};

use super::call_loc_hash_ast::hash_expr_compound;
pub(super) use super::call_loc_hash_ast::{has_annot, is_diagnostic_name, peel_annots};

pub(super) const CALL_LOCATION_IDENT: &str = "callLocation";

/// Unit-wide index distinguishing `@diagnostic`/`@log` declarations from pure
/// top-level declarations that shadow built-in diagnostic names.
pub(super) struct DiagFnIndex {
    pub(super) diag_fns: FastHashSet<SymId>,
    pub(super) non_diag_top: FastHashSet<SymId>,
}

impl DiagFnIndex {
    /// Returns `true` iff `sym` resolves at unit level to a diagnostic sink
    /// (never shadowed by any non-diagnostic top-level declaration).
    pub(super) fn is_top_diagnostic(&self, interner: &Interner, sym: SymId) -> bool {
        if self.non_diag_top.contains(&sym) {
            return false;
        }
        self.diag_fns.contains(&sym) || is_diagnostic_name(interner, sym)
    }
}

/// Scans `top_decls` in `O(|top_decls|)` to classify `@diagnostic`/`@log`
/// declarations and pure top-level shadowers.
pub(super) fn collect_diag_fn_index(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> DiagFnIndex {
    let mut diag_fns = FastHashSet::default();
    let mut non_diag_top = FastHashSet::default();
    for &did in top_decls {
        let (annots, inner) = peel_annots(ast, did);
        let is_diag =
            has_annot(&annots, interner, "diagnostic") || has_annot(&annots, interner, "log");
        match ast.decl(inner) {
            Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
                if is_diag {
                    diag_fns.insert(*name);
                } else {
                    non_diag_top.insert(*name);
                }
            }
            Some(Decl::Bind { targets, .. }) if !is_diag => {
                for t in targets {
                    if let BindTarget::Name(sym) = t {
                        non_diag_top.insert(*sym);
                    }
                }
            }
            Some(
                Decl::Struct { name, .. }
                | Decl::IndexedDef { name, .. }
                | Decl::Signature { name, .. },
            ) if !is_diag => {
                non_diag_top.insert(*name);
            }
            _ => {}
        }
    }
    DiagFnIndex {
        diag_fns,
        non_diag_top,
    }
}

pub(super) fn expr_is_tainted(
    ast: &AstArena,
    root: ExprId,
    interner: &Interner,
    tainted: &FastHashSet<SymId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match ast.expr(id) {
            Some(Expr::Name(s))
                if sym_str(interner, *s) == CALL_LOCATION_IDENT || tainted.contains(s) =>
            {
                return true;
            }
            Some(
                Expr::Field { receiver, .. }
                | Expr::SafeField { receiver, .. }
                | Expr::Annotated { expr: receiver, .. },
            ) => stack.push(*receiver),
            Some(Expr::Tuple(es) | Expr::Array(es)) => stack.extend(es.iter().copied()),
            Some(Expr::Record(fs)) => {
                for f in fs {
                    if let Some(v) = f.value {
                        stack.push(v);
                    } else if sym_str(interner, f.name) == CALL_LOCATION_IDENT
                        || tainted.contains(&f.name)
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn sym_str(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("_")
}

pub(super) fn write_sym_lit(h: &mut Hasher, tag: u8, s: SymId, interner: &Interner) {
    h.write_tag(tag);
    h.write_str(sym_str(interner, s));
}

pub(super) enum HashTask {
    Expr(ExprId),
    BindLocal(SymId, bool),
    BindNestedFn(SymId, bool),
    EnterScope,
    PopScope,
}

struct HashCtx<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    diag_index: &'a DiagFnIndex,
    tainted: FastHashSet<SymId>,
    taint_undo: Vec<(SymId, bool)>,
    taint_marks: Vec<usize>,
    local_diag: FastHashMap<SymId, bool>,
    diag_undo: Vec<(SymId, Option<bool>)>,
    diag_marks: Vec<usize>,
}

impl HashCtx<'_> {
    fn push_scope(&mut self) {
        self.taint_marks.push(self.taint_undo.len());
        self.diag_marks.push(self.diag_undo.len());
    }

    fn pop_scope(&mut self) {
        if let Some(mark) = self.taint_marks.pop() {
            while self.taint_undo.len() > mark {
                if let Some((sym, prev)) = self.taint_undo.pop() {
                    if prev {
                        self.tainted.insert(sym);
                    } else {
                        self.tainted.remove(&sym);
                    }
                }
            }
        }
        if let Some(mark) = self.diag_marks.pop() {
            while self.diag_undo.len() > mark {
                if let Some((sym, prev)) = self.diag_undo.pop() {
                    match prev {
                        Some(v) => {
                            self.local_diag.insert(sym, v);
                        }
                        None => {
                            self.local_diag.remove(&sym);
                        }
                    }
                }
            }
        }
    }

    fn set_taint(&mut self, sym: SymId, is_tainted: bool) {
        let prev = self.tainted.contains(&sym);
        if is_tainted {
            self.tainted.insert(sym);
        } else {
            self.tainted.remove(&sym);
        }
        self.taint_undo.push((sym, prev));
    }

    fn set_local_diag(&mut self, sym: SymId, is_diag: bool) {
        let prev = self.local_diag.insert(sym, is_diag);
        self.diag_undo.push((sym, prev));
    }

    fn is_effective_diagnostic_sink(&self, sym: SymId) -> bool {
        if let Some(&ov) = self.local_diag.get(&sym) {
            return ov;
        }
        self.diag_index.is_top_diagnostic(self.interner, sym)
    }

    fn is_erased_stmt(&self, expr_id: ExprId) -> bool {
        if expr_is_tainted(self.ast, expr_id, self.interner, &self.tainted) {
            return true;
        }
        matches!(
            self.ast.expr(expr_id),
            Some(Expr::Call { callee, .. })
                if matches!(self.ast.expr(*callee), Some(Expr::Name(s)) if self.is_effective_diagnostic_sink(*s))
        )
    }
}

/// Computes a canonical `Domain::Zir` BLAKE3 semantic digest over `top_decls`
/// after erasing diagnostic-only `callLocation` parameters, local aliases, and
/// unshadowed diagnostic `@log`/`@diagnostic`/assertion provenance calls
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
        if has_annot(&annots, interner, "diagnostic") {
            continue;
        }
        match ast.decl(inner) {
            Some(
                Decl::Function {
                    name, params, body, ..
                }
                | Decl::Method {
                    name, params, body, ..
                },
            ) => {
                h.write_tag(1);
                h.write_str(sym_str(interner, *name));
                let mut hctx = new_hash_ctx(ast, interner, &diag_index);
                for p in params {
                    hctx.set_local_diag(p.name, false);
                    if p.default
                        .is_some_and(|d| expr_is_tainted(ast, d, interner, &empty))
                    {
                        hctx.set_taint(p.name, true);
                        continue;
                    }
                    h.write_str(sym_str(interner, p.name));
                }
                hash_expr_erasing_call_loc(&mut h, &mut hctx, *body);
            }
            Some(Decl::Bind { value, .. }) => {
                h.write_tag(2);
                let mut hctx = new_hash_ctx(ast, interner, &diag_index);
                hash_expr_erasing_call_loc(&mut h, &mut hctx, *value);
            }
            _ => {}
        }
    }
    h.finish()
}

fn new_hash_ctx<'a>(
    ast: &'a AstArena,
    interner: &'a Interner,
    diag_index: &'a DiagFnIndex,
) -> HashCtx<'a> {
    HashCtx {
        ast,
        interner,
        diag_index,
        tainted: FastHashSet::default(),
        taint_undo: Vec::new(),
        taint_marks: Vec::new(),
        local_diag: FastHashMap::default(),
        diag_undo: Vec::new(),
        diag_marks: Vec::new(),
    }
}

fn hash_expr_erasing_call_loc(h: &mut Hasher, hctx: &mut HashCtx<'_>, root: ExprId) {
    let mut stack = vec![HashTask::Expr(root)];
    while let Some(task) = stack.pop() {
        match task {
            HashTask::EnterScope => hctx.push_scope(),
            HashTask::PopScope => hctx.pop_scope(),
            HashTask::BindLocal(sym, is_tainted) => {
                hctx.set_taint(sym, is_tainted);
                hctx.set_local_diag(sym, false);
            }
            HashTask::BindNestedFn(sym, is_diag) => hctx.set_local_diag(sym, is_diag),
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
            if sym_str(hctx.interner, *s) != CALL_LOCATION_IDENT && !hctx.tainted.contains(s) {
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
            if let Some(Expr::Name(s)) = hctx.ast.expr(*callee)
                && hctx.is_effective_diagnostic_sink(*s)
            {
                return;
            }
            h.write_tag(20);
            let kept: Vec<ExprId> = args
                .iter()
                .filter_map(|a| a.value)
                .filter(|&v| !expr_is_tainted(hctx.ast, v, hctx.interner, &hctx.tainted))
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
    exprs: Vec<ExprId>,
    binds: Vec<HashTask>,
}

fn plan_bind_stmt(hctx: &mut HashCtx<'_>, targets: &[BindTarget], value: ExprId) -> PlannedStmt {
    let rhs_tainted = expr_is_tainted(hctx.ast, value, hctx.interner, &hctx.tainted);
    let erased = hctx.is_erased_stmt(value);
    let mut binds = Vec::new();
    for t in targets {
        if let BindTarget::Name(sym) = t {
            hctx.set_taint(*sym, rhs_tainted);
            hctx.set_local_diag(*sym, false);
            binds.push(HashTask::BindLocal(*sym, rhs_tainted));
        }
    }
    PlannedStmt {
        exprs: if erased { Vec::new() } else { vec![value] },
        binds,
    }
}

fn plan_block_stmt(hctx: &mut HashCtx<'_>, sid: StmtId) -> PlannedStmt {
    match hctx.ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => plan_bind_stmt(hctx, targets, *value),
        Some(Stmt::Decl(did)) => {
            let (annots, inner) = peel_annots(hctx.ast, *did);
            match hctx.ast.decl(inner) {
                Some(Decl::Bind { targets, value, .. }) => plan_bind_stmt(hctx, targets, *value),
                Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
                    let is_diag = has_annot(&annots, hctx.interner, "diagnostic")
                        || has_annot(&annots, hctx.interner, "log");
                    hctx.set_local_diag(*name, is_diag);
                    PlannedStmt {
                        exprs: Vec::new(),
                        binds: vec![HashTask::BindNestedFn(*name, is_diag)],
                    }
                }
                _ => PlannedStmt {
                    exprs: Vec::new(),
                    binds: Vec::new(),
                },
            }
        }
        Some(Stmt::Expr(e)) => PlannedStmt {
            exprs: if hctx.is_erased_stmt(*e) {
                Vec::new()
            } else {
                vec![*e]
            },
            binds: Vec::new(),
        },
        Some(Stmt::Initial { target, value, .. }) => {
            let rhs_tainted = expr_is_tainted(hctx.ast, *value, hctx.interner, &hctx.tainted);
            let mut binds = Vec::new();
            match target {
                InitTarget::Typed { name, .. } => {
                    hctx.set_taint(*name, rhs_tainted);
                    hctx.set_local_diag(*name, false);
                    binds.push(HashTask::BindLocal(*name, rhs_tainted));
                }
                InitTarget::Names(names) => {
                    for &n in names {
                        hctx.set_taint(n, rhs_tainted);
                        hctx.set_local_diag(n, false);
                        binds.push(HashTask::BindLocal(n, rhs_tainted));
                    }
                }
                InitTarget::FrameBoundary { .. } | InitTarget::Indexed { .. } => {}
            }
            PlannedStmt {
                exprs: vec![*value],
                binds,
            }
        }
        Some(Stmt::While(e) | Stmt::Until(e) | Stmt::Push { value: e, .. }) => PlannedStmt {
            exprs: vec![*e],
            binds: Vec::new(),
        },
        Some(Stmt::Return(es)) => PlannedStmt {
            exprs: es.clone(),
            binds: Vec::new(),
        },
        _ => PlannedStmt {
            exprs: Vec::new(),
            binds: Vec::new(),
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
    hctx.push_scope();
    let mut planned: Vec<PlannedStmt> = Vec::with_capacity(stmts.len());
    let mut kept_count = 0usize;
    for &sid in stmts {
        let p = plan_block_stmt(hctx, sid);
        kept_count += p.exprs.len();
        planned.push(p);
    }
    hctx.pop_scope();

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
        for b in p.binds.into_iter().rev() {
            stack.push(b);
        }
        for e in p.exprs.into_iter().rev() {
            stack.push(HashTask::Expr(e));
        }
    }
    stack.push(HashTask::EnterScope);
}
