//! Strictly iterative `O(V + E)` lexically scoped transitive purity analysis
//! for `@erased` specification expressions (`design/04-06 §5`).
//!
//! Tracks top-level callables/bindings, nested functions/methods, and lambdas
//! while honoring lexical shadowing (`param`, `local`, `match`/`else`/`for`/`loop`
//! binders, and earlier sibling struct fields) so shadowed names never trigger
//! false positives and first-class references to impure user helpers or builtins
//! fail closed transitively.

#![forbid(unsafe_code)]

mod run;
mod scan;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, ExprId, PatId, PushTarget, StmtId, TypeId,
};

use crate::struct_import::{FlattenedStructField, ScopedStructMap, UnitStructTable};

use super::type_scope::{ScopedTypeAliasMap, UnitTypeAliasTable};
use super::{is_builtin_impure_name, supplied_struct_fields};

use self::run::{run_scan, scan_struct_defaults};
use self::scan::{collect_top_meta, push_fn_scan_tasks, push_indexed_def_tasks};

/// Unit-wide purity and captured-variable index produced in a single `O(V + E)` pass.
#[derive(Default)]
pub(super) struct PuritySummary {
    pub(super) user_top_free_names: FastHashSet<SymId>,
    pub(super) impure_callables: FastHashSet<SymId>,
    pub(super) impure_exprs: FastHashSet<ExprId>,
    pub(super) impure_nested_decls: FastHashSet<DeclId>,
    pub(super) expr_captured_vars: FastHashMap<ExprId, Vec<SymId>>,
    pub(super) decl_captured_vars: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) struct_field_order: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) impure_struct_defaults: FastHashMap<DeclId, FastHashSet<SymId>>,
    pub(super) struct_default_captured_vars: FastHashMap<(DeclId, SymId), Vec<SymId>>,
    pub(super) struct_default_has_call: FastHashSet<(DeclId, SymId)>,
}

type ImportedDefaultEdge = ((DeclId, SymId), (DeclId, SymId));

#[derive(Clone, Copy)]
enum OwnerRef {
    Top(SymId),
    Lambda(ExprId),
    NestedDecl(DeclId),
    StructDefault(DeclId, SymId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum WorkKey {
    Top(SymId),
    StructDefault(DeclId, SymId),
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
    PushStructDefaultFrame(DeclId, SymId),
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
    struct_default_fields: &'a FastHashMap<DeclId, Vec<SymId>>,
    struct_flat_fields: &'a FastHashMap<DeclId, Vec<FlattenedStructField>>,
    type_table: &'a UnitTypeAliasTable,
    struct_scope: ScopedStructMap<'a>,
    type_scope: ScopedTypeAliasMap<'a>,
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
        self.struct_scope.push_scope();
        self.type_scope.push_scope();
        self.scope_depth += 1;
    }

    fn pop_scope(&mut self) {
        self.scope_depth = self.scope_depth.saturating_sub(1);
        let _ = self.struct_scope.pop_scope();
        let _ = self.type_scope.pop_scope();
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

    fn bind_struct(&mut self, sym: SymId, decl_id: DeclId) {
        self.struct_scope.bind(sym, decl_id);
        self.type_scope.bind_struct(sym, decl_id);
        if let Some(prev) = self.local_depth.remove(&sym) {
            self.undo.push((sym, Some(prev)));
        }
    }

    fn bind_type_alias(&mut self, sym: SymId, decl_id: DeclId) {
        self.type_scope.bind_alias(sym, decl_id);
    }

    fn mark_active_struct_default_call(&mut self) {
        if let Some(frame) = self.frames.last() {
            for &owner in &frame.owners {
                if let OwnerRef::StructDefault(d, f) = owner {
                    self.summary.struct_default_has_call.insert((d, f));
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

    fn record_omitted_struct_defaults(
        &mut self,
        struct_decl: DeclId,
        supplied: &FastHashSet<SymId>,
    ) {
        let Some(def_fields) = self.struct_default_fields.get(&struct_decl) else {
            return;
        };
        for &fname in def_fields {
            if !supplied.contains(&fname) {
                let entry = self
                    .callers_of
                    .entry(WorkKey::StructDefault(struct_decl, fname))
                    .or_default();
                for frame in &self.frames {
                    entry.extend(frame.owners.iter().copied());
                }
            }
        }
    }

    fn record_struct_ctor_call(&mut self, struct_sym: SymId, args: &[CallArg]) {
        if self.local_depth.contains_key(&struct_sym) {
            return;
        }
        let Some(struct_decl) = self.struct_scope.get(struct_sym) else {
            return;
        };
        if !self.struct_default_fields.contains_key(&struct_decl) {
            return;
        }
        let order = self
            .summary
            .struct_field_order
            .get(&struct_decl)
            .map_or(&[][..], Vec::as_slice);
        let supplied = supplied_struct_fields(order, args);
        self.record_omitted_struct_defaults(struct_decl, &supplied);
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
                            OwnerRef::StructDefault(d, f) => {
                                self.summary
                                    .struct_default_captured_vars
                                    .entry((d, f))
                                    .or_default()
                                    .push(sym);
                            }
                            OwnerRef::Top(_) => {}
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
    struct_flat_fields: &FastHashMap<DeclId, Vec<FlattenedStructField>>,
    type_table: &UnitTypeAliasTable,
    struct_table: &UnitStructTable<'_>,
    interner: &Interner,
) -> PuritySummary {
    let meta = collect_top_meta(ast, top_decls, struct_flat_fields, struct_table);
    let mut scanner = PurityScanner {
        ast,
        interner,
        user_top_free_names: &meta.free_names,
        user_top_all_names: &meta.all_names,
        struct_default_fields: &meta.struct_default_fields,
        struct_flat_fields,
        type_table,
        struct_scope: ScopedStructMap::from_top(struct_table.top_by_name()),
        type_scope: ScopedTypeAliasMap::from_top(&type_table.top_targets),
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

    for &((owner_d, owner_f), (sub_d, sub_f)) in &meta.imported_default_edges {
        scanner
            .callers_of
            .entry(WorkKey::StructDefault(owner_d, owner_f))
            .or_default()
            .push(OwnerRef::StructDefault(sub_d, sub_f));
    }

    let mut stack = Vec::new();
    let mut kids = Vec::new();
    for &raw_id in top_decls {
        scan_top_decl(&mut scanner, raw_id, &mut stack, &mut kids);
    }

    propagate_imported_default_captures(&mut scanner.summary, &meta.imported_default_edges);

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

fn propagate_imported_default_captures(summary: &mut PuritySummary, edges: &[ImportedDefaultEdge]) {
    for &((owner_d, owner_f), (sub_d, sub_f)) in edges {
        if summary
            .struct_default_has_call
            .contains(&(owner_d, owner_f))
        {
            summary.struct_default_has_call.insert((sub_d, sub_f));
        }
        if let Some(vars) = summary
            .struct_default_captured_vars
            .get(&(owner_d, owner_f))
            .cloned()
        {
            summary
                .struct_default_captured_vars
                .entry((sub_d, sub_f))
                .or_default()
                .extend(vars);
        }
    }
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
    if matches!(decl, Decl::Struct { .. }) {
        scan_struct_defaults(scanner, cur, stack, kids);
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
