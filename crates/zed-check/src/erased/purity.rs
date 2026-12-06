//! Strictly iterative `O(V + E)` lexically scoped transitive purity analysis
//! for `@erased` specification expressions (`design/04-06 §5`).
//!
//! Tracks top-level callables/bindings, nested functions/methods, and lambdas
//! while honoring lexical shadowing (`param`, `local`, `match`/`else`/`for`/`loop`
//! binders) so shadowed names never trigger false positives and first-class
//! references to impure user helpers or builtins fail closed transitively.

#![forbid(unsafe_code)]

mod scan;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, BoundaryItem, Decl, DeclId, ExprId, IndexKey, Param, PatId, PushTarget,
    StmtId,
};

use crate::effects::is_builtin_write_sink_name;

use self::scan::{step_scan_expr, step_scan_pat, step_scan_stmt};

/// Unit-wide purity and captured-variable index produced in a single `O(V + E)` pass.
#[derive(Default)]
pub(super) struct PuritySummary {
    pub(super) user_top_free_names: FastHashSet<SymId>,
    pub(super) impure_callables: FastHashSet<SymId>,
    pub(super) impure_exprs: FastHashSet<ExprId>,
    pub(super) impure_nested_decls: FastHashSet<DeclId>,
    pub(super) expr_captured_vars: FastHashMap<ExprId, Vec<SymId>>,
    pub(super) decl_captured_vars: FastHashMap<DeclId, Vec<SymId>>,
}

#[derive(Clone, Copy)]
enum OwnerRef {
    Top(SymId),
    Lambda(ExprId),
    NestedDecl(DeclId),
}

struct ActiveFrame {
    owners: Vec<OwnerRef>,
    bind_depth: usize,
}

enum ScanTask {
    Expr(ExprId),
    Stmt(StmtId),
    Pat(PatId),
    BindLocal(SymId),
    EnterScope,
    PopScope,
    PopFrame,
}

/// Returns `true` iff `sym` names an external-effect built-in (`readsExternal`
/// or `writesExternal`) forbidden inside `@erased` specification expressions.
pub(super) fn is_builtin_impure_name(interner: &Interner, sym: SymId) -> bool {
    let name = interner.resolve(sym).unwrap_or("");
    if is_builtin_write_sink_name(name) {
        return true;
    }
    matches!(
        name,
        "readPort"
            | "writePort"
            | "send"
            | "recv"
            | "randomBytes"
            | "rand"
            | "random"
            | "envVar"
            | "getEnv"
            | "now"
            | "wallTime"
            | "systemZone"
            | "clock"
            | "monoTime"
            | "instant"
            | "readFile"
            | "readDir"
            | "storeRead"
            | "storeGet"
            | "spawn"
            | "run"
            | "connect"
            | "listen"
    )
}

fn is_primed_loop_push(target: &PushTarget, interner: &Interner) -> bool {
    target.port.is_none()
        && target.path.len() == 1
        && target
            .path
            .first()
            .and_then(|&s| interner.resolve(s))
            .is_some_and(|n| n.ends_with('\''))
}

struct PurityScanner<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    user_top_free_names: &'a FastHashSet<SymId>,
    user_top_all_names: &'a FastHashSet<SymId>,
    summary: PuritySummary,
    callers_of: FastHashMap<SymId, Vec<OwnerRef>>,
    worklist: Vec<SymId>,
    frames: Vec<ActiveFrame>,
    local_depth: FastHashMap<SymId, usize>,
    undo: Vec<(SymId, Option<usize>)>,
    marks: Vec<usize>,
    scope_depth: usize,
}

impl PurityScanner<'_> {
    fn enter_scope(&mut self) {
        self.marks.push(self.undo.len());
        self.scope_depth += 1;
    }

    fn pop_scope(&mut self) {
        self.scope_depth = self.scope_depth.saturating_sub(1);
        let Some(mark) = self.marks.pop() else {
            return;
        };
        while self.undo.len() > mark {
            if let Some((sym, prev)) = self.undo.pop() {
                match prev {
                    Some(d) => {
                        self.local_depth.insert(sym, d);
                    }
                    None => {
                        self.local_depth.remove(&sym);
                    }
                }
            }
        }
    }

    fn bind_local(&mut self, sym: SymId) {
        let prev = self.local_depth.insert(sym, self.scope_depth);
        self.undo.push((sym, prev));
    }

    fn mark_active_impure(&mut self) {
        for frame in &self.frames {
            for &owner in &frame.owners {
                match owner {
                    OwnerRef::Top(sym) => {
                        if self.summary.impure_callables.insert(sym) {
                            self.worklist.push(sym);
                        }
                    }
                    OwnerRef::Lambda(eid) => {
                        self.summary.impure_exprs.insert(eid);
                    }
                    OwnerRef::NestedDecl(did) => {
                        self.summary.impure_nested_decls.insert(did);
                    }
                }
            }
        }
    }

    fn record_symbol_ref(&mut self, sym: SymId, allow_local_shadow: bool) {
        if allow_local_shadow && let Some(&depth) = self.local_depth.get(&sym) {
            for frame in &self.frames {
                if depth < frame.bind_depth {
                    for &owner in &frame.owners {
                        match owner {
                            OwnerRef::Lambda(eid) => {
                                self.summary
                                    .expr_captured_vars
                                    .entry(eid)
                                    .or_default()
                                    .push(sym);
                            }
                            OwnerRef::NestedDecl(did) => {
                                self.summary
                                    .decl_captured_vars
                                    .entry(did)
                                    .or_default()
                                    .push(sym);
                            }
                            OwnerRef::Top(_) => {}
                        }
                    }
                }
            }
            return;
        }
        if !self.user_top_free_names.contains(&sym) && is_builtin_impure_name(self.interner, sym) {
            self.mark_active_impure();
        }
        if self.user_top_all_names.contains(&sym) {
            let entry = self.callers_of.entry(sym).or_default();
            for frame in &self.frames {
                entry.extend(frame.owners.iter().copied());
            }
        }
    }
}

fn collect_top_name_sets(
    ast: &AstArena,
    top_decls: &[DeclId],
) -> (FastHashSet<SymId>, FastHashSet<SymId>) {
    let mut free_names = FastHashSet::default();
    let mut all_names = FastHashSet::default();
    for &raw_id in top_decls {
        let mut cur = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
            cur = *decl;
        }
        match ast.decl(cur) {
            Some(
                Decl::Function { name, .. }
                | Decl::IndexedDef { name, .. }
                | Decl::Struct { name, .. },
            ) => {
                free_names.insert(*name);
                all_names.insert(*name);
            }
            Some(Decl::Method { name, .. }) => {
                all_names.insert(*name);
            }
            Some(Decl::Bind { targets, .. }) => {
                for t in targets {
                    if let BindTarget::Name(sym) = t {
                        free_names.insert(*sym);
                        all_names.insert(*sym);
                    }
                }
            }
            _ => {}
        }
    }
    (free_names, all_names)
}

/// Computes the lexically scoped unit-wide [`PuritySummary`] in `O(V + E)` time.
pub(super) fn analyze_unit_purity(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> PuritySummary {
    let (user_top_free_names, user_top_all_names) = collect_top_name_sets(ast, top_decls);
    let mut scanner = PurityScanner {
        ast,
        interner,
        user_top_free_names: &user_top_free_names,
        user_top_all_names: &user_top_all_names,
        summary: PuritySummary {
            user_top_free_names: user_top_free_names.clone(),
            ..PuritySummary::default()
        },
        callers_of: FastHashMap::default(),
        worklist: Vec::new(),
        frames: Vec::new(),
        local_depth: FastHashMap::default(),
        undo: Vec::new(),
        marks: Vec::new(),
        scope_depth: 0,
    };

    let mut stack = Vec::new();
    let mut kids = Vec::new();
    for &raw_id in top_decls {
        scan_top_decl(&mut scanner, raw_id, &mut stack, &mut kids);
    }

    while let Some(callee) = scanner.worklist.pop() {
        let Some(callers) = scanner.callers_of.get(&callee) else {
            continue;
        };
        for &owner in callers {
            match owner {
                OwnerRef::Top(sym) => {
                    if scanner.summary.impure_callables.insert(sym) {
                        scanner.worklist.push(sym);
                    }
                }
                OwnerRef::Lambda(eid) => {
                    scanner.summary.impure_exprs.insert(eid);
                }
                OwnerRef::NestedDecl(did) => {
                    scanner.summary.impure_nested_decls.insert(did);
                }
            }
        }
    }
    scanner.summary
}

fn scan_top_decl(
    scanner: &mut PurityScanner<'_>,
    mut cur: DeclId,
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    while let Some(Decl::Annotated { decl, .. }) = scanner.ast.decl(cur) {
        cur = *decl;
    }
    let Some(decl) = scanner.ast.decl(cur) else {
        return;
    };
    stack.clear();
    let owners: Vec<OwnerRef> = match decl {
        Decl::Function {
            name, params, body, ..
        }
        | Decl::Method {
            name, params, body, ..
        } => {
            push_fn_scan_tasks(stack, params, *body);
            vec![OwnerRef::Top(*name)]
        }
        Decl::Bind { targets, value, .. } => {
            stack.push(ScanTask::Expr(*value));
            targets
                .iter()
                .filter_map(|t| match t {
                    BindTarget::Name(s) => Some(OwnerRef::Top(*s)),
                    _ => None,
                })
                .collect()
        }
        Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        } => {
            push_indexed_def_tasks(stack, keys, *value, boundaries);
            vec![OwnerRef::Top(*name)]
        }
        _ => return,
    };
    if owners.is_empty() {
        return;
    }
    scanner.frames.clear();
    scanner.frames.push(ActiveFrame {
        owners,
        bind_depth: 0,
    });
    run_scan(scanner, stack, kids);
    scanner.frames.clear();
}

fn push_fn_scan_tasks(stack: &mut Vec<ScanTask>, params: &[Param], body: ExprId) {
    stack.push(ScanTask::PopScope);
    stack.push(ScanTask::Expr(body));
    for p in params {
        stack.push(ScanTask::BindLocal(p.name));
    }
    stack.push(ScanTask::EnterScope);
    for p in params {
        if let Some(def) = p.default {
            stack.push(ScanTask::Expr(def));
        }
    }
}

fn push_index_key_tasks(stack: &mut Vec<ScanTask>, keys: &[IndexKey]) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => stack.push(ScanTask::Expr(iter)),
            IndexKey::Expr { expr, .. } => stack.push(ScanTask::Expr(expr)),
        }
    }
}

fn push_indexed_def_tasks(
    stack: &mut Vec<ScanTask>,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
) {
    for b in boundaries {
        push_index_key_tasks(stack, &b.keys);
        stack.push(ScanTask::Expr(b.value));
    }
    push_index_key_tasks(stack, keys);
    stack.push(ScanTask::Expr(value));
}

fn run_scan(scanner: &mut PurityScanner<'_>, stack: &mut Vec<ScanTask>, kids: &mut Vec<ExprId>) {
    while let Some(task) = stack.pop() {
        match task {
            ScanTask::EnterScope => scanner.enter_scope(),
            ScanTask::PopScope => scanner.pop_scope(),
            ScanTask::PopFrame => {
                scanner.frames.pop();
            }
            ScanTask::BindLocal(sym) => scanner.bind_local(sym),
            ScanTask::Pat(pid) => step_scan_pat(scanner, pid, stack),
            ScanTask::Stmt(sid) => step_scan_stmt(scanner, sid, stack, kids),
            ScanTask::Expr(eid) => step_scan_expr(scanner, eid, stack, kids),
        }
    }
}
