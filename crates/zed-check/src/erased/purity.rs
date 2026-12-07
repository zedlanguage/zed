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
    AstArena, BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, PatId, PushTarget,
    StmtId, StructField, Type, TypeId,
};

use super::{is_builtin_impure_name, supplied_struct_fields};

use self::scan::{
    collect_top_meta, push_fn_scan_tasks, push_indexed_def_tasks, step_scan_expr, step_scan_pat,
    step_scan_stmt,
};

/// Unit-wide purity and captured-variable index produced in a single `O(V + E)` pass.
#[derive(Default)]
pub(super) struct PuritySummary {
    pub(super) user_top_free_names: FastHashSet<SymId>,
    pub(super) impure_callables: FastHashSet<SymId>,
    pub(super) impure_exprs: FastHashSet<ExprId>,
    pub(super) impure_nested_decls: FastHashSet<DeclId>,
    pub(super) expr_captured_vars: FastHashMap<ExprId, Vec<SymId>>,
    pub(super) decl_captured_vars: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) struct_field_order: FastHashMap<SymId, Vec<SymId>>,
    pub(super) impure_struct_defaults: FastHashMap<SymId, FastHashSet<SymId>>,
}

#[derive(Clone, Copy)]
enum OwnerRef {
    Top(SymId),
    Lambda(ExprId),
    NestedDecl(DeclId),
    StructDefault(SymId, SymId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum WorkKey {
    Top(SymId),
    StructDefault(SymId, SymId),
}

struct ActiveFrame {
    owners: Vec<OwnerRef>,
    bind_depth: usize,
    ret_ty: Option<TypeId>,
}

enum ScanTask {
    Expr(ExprId),
    CheckStructLit(TypeId, ExprId),
    Stmt(StmtId),
    Pat(PatId),
    BindLocal(SymId),
    EnterScope,
    PopScope,
    PopFrame,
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
    struct_default_fields: &'a FastHashMap<SymId, Vec<SymId>>,
    type_aliases: &'a FastHashMap<SymId, TypeId>,
    summary: PuritySummary,
    callers_of: FastHashMap<WorkKey, Vec<OwnerRef>>,
    worklist: Vec<WorkKey>,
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

    fn mark_owner_impure(&mut self, owner: OwnerRef) {
        match owner {
            OwnerRef::Top(sym) => {
                if self.summary.impure_callables.insert(sym) {
                    self.worklist.push(WorkKey::Top(sym));
                }
            }
            OwnerRef::Lambda(eid) => {
                self.summary.impure_exprs.insert(eid);
            }
            OwnerRef::NestedDecl(did) => {
                self.summary.impure_nested_decls.insert(did);
            }
            OwnerRef::StructDefault(s, f) => {
                if self
                    .summary
                    .impure_struct_defaults
                    .entry(s)
                    .or_default()
                    .insert(f)
                {
                    self.worklist.push(WorkKey::StructDefault(s, f));
                }
            }
        }
    }

    fn mark_active_impure(&mut self) {
        let owners: Vec<OwnerRef> = self
            .frames
            .iter()
            .flat_map(|f| f.owners.iter().copied())
            .collect();
        for owner in owners {
            self.mark_owner_impure(owner);
        }
    }

    fn record_omitted_struct_defaults(&mut self, struct_sym: SymId, supplied: &FastHashSet<SymId>) {
        let Some(def_fields) = self.struct_default_fields.get(&struct_sym) else {
            return;
        };
        for &fname in def_fields {
            if !supplied.contains(&fname) {
                let entry = self
                    .callers_of
                    .entry(WorkKey::StructDefault(struct_sym, fname))
                    .or_default();
                for frame in &self.frames {
                    entry.extend(frame.owners.iter().copied());
                }
            }
        }
    }

    fn record_struct_ctor_call(&mut self, struct_sym: SymId, args: &[CallArg]) {
        if self.local_depth.contains_key(&struct_sym)
            || !self.struct_default_fields.contains_key(&struct_sym)
        {
            return;
        }
        let order = self
            .summary
            .struct_field_order
            .get(&struct_sym)
            .map_or(&[][..], Vec::as_slice);
        let supplied = supplied_struct_fields(order, args);
        self.record_omitted_struct_defaults(struct_sym, &supplied);
    }

    fn resolve_struct_type(&self, mut tid: TypeId) -> Option<SymId> {
        for _ in 0..32 {
            let sym = match self.ast.ty(tid)? {
                Type::Name(path) | Type::Apply { path, .. } => *path.last()?,
                _ => return None,
            };
            if self.struct_default_fields.contains_key(&sym) {
                return Some(sym);
            }
            tid = *self.type_aliases.get(&sym)?;
        }
        None
    }

    fn record_struct_record_lit(&mut self, ty: TypeId, value: ExprId) {
        let Some(struct_sym) = self.resolve_struct_type(ty) else {
            return;
        };
        let empty = FastHashSet::default();
        let mut pending = vec![value];
        while let Some(cur) = pending.pop() {
            match self.ast.expr(cur) {
                Some(Expr::Record(fields)) => {
                    let supplied: FastHashSet<SymId> = fields.iter().map(|f| f.name).collect();
                    self.record_omitted_struct_defaults(struct_sym, &supplied);
                }
                Some(Expr::Display(DisplayExpr::Empty)) => {
                    self.record_omitted_struct_defaults(struct_sym, &empty);
                }
                Some(Expr::Block { stmts, tail }) => {
                    if let Some(t) = tail {
                        pending.push(*t);
                    } else if stmts.is_empty() {
                        self.record_omitted_struct_defaults(struct_sym, &empty);
                    }
                }
                Some(Expr::If {
                    then_branch,
                    else_branch,
                    ..
                }) => {
                    pending.push(*then_branch);
                    if let Some(el) = else_branch {
                        pending.push(*el);
                    }
                }
                Some(Expr::Match { arms, .. }) => {
                    for arm in arms {
                        pending.push(arm.body);
                    }
                }
                Some(Expr::Else { expr, arms }) => {
                    pending.push(*expr);
                    for arm in arms {
                        pending.push(arm.body);
                    }
                }
                Some(Expr::Annotated { expr, .. }) => pending.push(*expr),
                _ => {}
            }
        }
    }

    fn record_symbol_ref(&mut self, sym: SymId, allow_local_shadow: bool) {
        if let Some(&depth) = self.local_depth.get(&sym) {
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
                            OwnerRef::Top(_) | OwnerRef::StructDefault(_, _) => {}
                        }
                    }
                }
            }
            if allow_local_shadow {
                return;
            }
        }
        if !self.user_top_free_names.contains(&sym) && is_builtin_impure_name(self.interner, sym) {
            self.mark_active_impure();
        }
        if self.user_top_all_names.contains(&sym) {
            let entry = self.callers_of.entry(WorkKey::Top(sym)).or_default();
            for frame in &self.frames {
                entry.extend(frame.owners.iter().copied());
            }
        }
    }
}

/// Computes the lexically scoped unit-wide [`PuritySummary`] in `O(V + E)` time.
pub(super) fn analyze_unit_purity(
    ast: &AstArena,
    top_decls: &[DeclId],
    nested_types: &[DeclId],
    interner: &Interner,
) -> PuritySummary {
    let meta = collect_top_meta(ast, top_decls, nested_types);
    let mut scanner = PurityScanner {
        ast,
        interner,
        user_top_free_names: &meta.free_names,
        user_top_all_names: &meta.all_names,
        struct_default_fields: &meta.struct_default_fields,
        type_aliases: &meta.type_aliases,
        summary: PuritySummary {
            user_top_free_names: meta.free_names.clone(),
            struct_field_order: meta.struct_field_order,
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

    for ((owner_s, owner_f), (sub_s, sub_f)) in meta.imported_default_edges {
        scanner
            .callers_of
            .entry(WorkKey::StructDefault(owner_s, owner_f))
            .or_default()
            .push(OwnerRef::StructDefault(sub_s, sub_f));
    }

    let mut stack = Vec::new();
    let mut kids = Vec::new();
    for &raw_id in top_decls.iter().chain(nested_types.iter()) {
        scan_top_decl(&mut scanner, raw_id, &mut stack, &mut kids);
    }

    while let Some(callee) = scanner.worklist.pop() {
        let Some(callers) = scanner.callers_of.get(&callee).cloned() else {
            continue;
        };
        for owner in callers {
            scanner.mark_owner_impure(owner);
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
    if let Decl::Struct { name, fields, .. } = decl {
        scan_struct_defaults(scanner, *name, fields, stack, kids);
        return;
    }
    stack.clear();
    let (owners, frame_ret_ty): (Vec<OwnerRef>, Option<TypeId>) = match decl {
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
        } => {
            push_fn_scan_tasks(stack, params, *ret_ty, *body);
            (vec![OwnerRef::Top(*name)], *ret_ty)
        }
        Decl::Bind {
            targets, ty, value, ..
        } => {
            if let Some(t) = *ty {
                stack.push(ScanTask::CheckStructLit(t, *value));
            }
            stack.push(ScanTask::Expr(*value));
            (
                targets
                    .iter()
                    .filter_map(|t| match t {
                        BindTarget::Name(s) => Some(OwnerRef::Top(*s)),
                        _ => None,
                    })
                    .collect(),
                None,
            )
        }
        Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        } => {
            push_indexed_def_tasks(stack, keys, *value, boundaries);
            (vec![OwnerRef::Top(*name)], None)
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
        ret_ty: frame_ret_ty,
    });
    run_scan(scanner, stack, kids);
    scanner.frames.clear();
}

fn scan_struct_defaults(
    scanner: &mut PurityScanner<'_>,
    struct_name: SymId,
    fields: &[StructField],
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    for f in fields {
        if let StructField::Typed {
            name: fname,
            ty,
            default: Some(def_expr),
            ..
        } = f
        {
            stack.clear();
            stack.push(ScanTask::CheckStructLit(*ty, *def_expr));
            stack.push(ScanTask::Expr(*def_expr));
            scanner.frames.clear();
            scanner.frames.push(ActiveFrame {
                owners: vec![OwnerRef::StructDefault(struct_name, *fname)],
                bind_depth: 0,
                ret_ty: None,
            });
            run_scan(scanner, stack, kids);
            scanner.frames.clear();
        }
    }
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
            ScanTask::CheckStructLit(ty, eid) => scanner.record_struct_record_lit(ty, eid),
        }
    }
}
