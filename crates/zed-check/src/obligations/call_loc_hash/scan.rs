//! Single-pass strictly iterative `O(V + E)` indexing of top-level and nested
//! functions for non-diagnostic external effects and `callLocation` observation.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, ExprId, PushTarget, StructField,
};

use crate::erased::{is_builtin_impure_name, supplied_struct_fields};
use crate::struct_import::{ScopedStructMap, UnitStructTable};

use super::super::call_loc_hash_ast::{has_annot, is_diagnostic_name, peel_annots};
use super::env::{CALL_LOCATION_IDENT, DiagFnIndex, sym_str};
use super::scan_step::{
    ScanTask, propagate_owner_set, push_annot_arg_tasks, push_fn_tasks, push_indexed_tasks,
    record_nested_capture, run_scan, scan_owned_expr,
};

type ImportedDefaultEdge = ((DeclId, SymId), (DeclId, SymId));

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum FnOwner {
    Top(SymId),
    Nested(DeclId),
    StructDefault(DeclId, SymId),
}

pub(super) struct OwnerFrame {
    pub(super) owner: FnOwner,
    pub(super) can_observe_loc: bool,
    pub(super) bind_depth: usize,
}

/// Scans `top_decls` in a single strictly iterative `O(V + E)` pass to index
/// top-level and nested `@diagnostic`/`@log`/`@law` declarations, external
/// effects, captured variables, and transitive `callLocation` observations.
pub(in super::super) fn collect_diag_fn_index(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> DiagFnIndex {
    let struct_table = UnitStructTable::from_unit(ast, top_decls);
    let mut top = TopClass {
        top_structs: struct_table.top_by_name().clone(),
        ..TopClass::default()
    };
    let mut imported_default_edges: Vec<ImportedDefaultEdge> = Vec::new();
    for &decl_id in struct_table.decl_order() {
        let flat = struct_table.expand_fields(decl_id);
        let mut order = Vec::with_capacity(flat.len());
        for ff in flat {
            order.push(ff.name);
            if ff.default.is_some() && ff.owner_decl != decl_id {
                imported_default_edges.push(((ff.owner_decl, ff.name), (decl_id, ff.name)));
            }
        }
        top.struct_field_order.insert(decl_id, order);
    }
    for &did in top_decls {
        classify_top_decl(ast, did, interner, &mut top);
    }

    let mut scanner = UnitScan::new(ast, interner, top);
    for ((owner_d, owner_f), (sub_d, sub_f)) in imported_default_edges {
        scanner
            .all_callers_of
            .entry(FnOwner::StructDefault(owner_d, owner_f))
            .or_default()
            .push(FnOwner::StructDefault(sub_d, sub_f));
    }
    let mut stack = Vec::new();
    let mut kids = Vec::new();
    for &did in top_decls {
        scan_top_decl(&mut scanner, did, &mut stack, &mut kids);
    }

    propagate_owner_set(&mut scanner.effectful_owners, &scanner.all_callers_of);
    propagate_owner_set(&mut scanner.loc_owners, &scanner.loc_callers_of);
    build_index(scanner)
}

#[derive(Default)]
struct TopClass {
    diag_fns: FastHashSet<SymId>,
    non_diag_top: FastHashSet<SymId>,
    plain_top: FastHashSet<SymId>,
    all_top_fns: FastHashSet<SymId>,
    all_top_callables: FastHashSet<SymId>,
    user_top_free_names: FastHashSet<SymId>,
    top_can_observe_loc: FastHashSet<SymId>,
    top_structs: FastHashMap<SymId, DeclId>,
    struct_field_order: FastHashMap<DeclId, Vec<SymId>>,
}

fn build_index(scanner: UnitScan<'_>) -> DiagFnIndex {
    let top = scanner.top;
    let mut effectful_fns = FastHashSet::default();
    let mut nested_effectful = FastHashSet::default();
    let mut impure_struct_defaults: FastHashMap<DeclId, FastHashSet<SymId>> =
        FastHashMap::default();
    for owner in scanner.effectful_owners {
        match owner {
            FnOwner::Top(s) => {
                effectful_fns.insert(s);
            }
            FnOwner::Nested(d) => {
                nested_effectful.insert(d);
            }
            FnOwner::StructDefault(d, f) => {
                impure_struct_defaults.entry(d).or_default().insert(f);
            }
        }
    }
    let (mut diag_observes_call_loc, mut nested_observes_call_loc) =
        (FastHashSet::default(), FastHashSet::default());
    for owner in scanner.loc_owners {
        match owner {
            FnOwner::Top(s) => {
                diag_observes_call_loc.insert(s);
            }
            FnOwner::Nested(d) => {
                nested_observes_call_loc.insert(d);
            }
            FnOwner::StructDefault(_, _) => {}
        }
    }
    let impure_diag_fns = top
        .diag_fns
        .iter()
        .copied()
        .filter(|s| effectful_fns.contains(s))
        .collect();

    DiagFnIndex {
        diag_fns: top.diag_fns,
        non_diag_top: top.non_diag_top,
        plain_top: top.plain_top,
        all_top_fns: top.all_top_fns,
        user_top_free_names: top.user_top_free_names,
        top_structs: top.top_structs,
        struct_field_order: top.struct_field_order,
        impure_struct_defaults,
        effectful_fns,
        impure_diag_fns,
        diag_observes_call_loc,
        nested_effectful,
        nested_observes_call_loc,
        nested_captured_vars: scanner.nested_captured_vars,
        nested_local_callees: scanner.nested_local_callees,
    }
}

fn classify_top_decl(ast: &AstArena, did: DeclId, interner: &Interner, top: &mut TopClass) {
    let (annots, inner) = peel_annots(ast, did);
    let is_diag = has_annot(&annots, interner, "diagnostic") || has_annot(&annots, interner, "log");
    let is_law = has_annot(&annots, interner, "law");
    match ast.decl(inner) {
        Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
            top.all_top_fns.insert(*name);
            top.all_top_callables.insert(*name);
            if matches!(ast.decl(inner), Some(Decl::Function { .. })) {
                top.user_top_free_names.insert(*name);
            }
            if is_diag {
                top.diag_fns.insert(*name);
                top.top_can_observe_loc.insert(*name);
            } else {
                top.non_diag_top.insert(*name);
                if is_law {
                    top.top_can_observe_loc.insert(*name);
                } else {
                    top.plain_top.insert(*name);
                }
            }
        }
        Some(Decl::Bind { targets, .. }) => {
            for t in targets {
                if let BindTarget::Name(sym) = t {
                    top.all_top_callables.insert(*sym);
                    top.user_top_free_names.insert(*sym);
                    if is_diag {
                        top.diag_fns.insert(*sym);
                    } else {
                        top.non_diag_top.insert(*sym);
                        top.plain_top.insert(*sym);
                    }
                }
            }
        }
        Some(Decl::Struct { name, .. }) => {
            top.user_top_free_names.insert(*name);
            if !is_diag {
                top.non_diag_top.insert(*name);
                top.plain_top.insert(*name);
            }
        }
        Some(Decl::IndexedDef { name, .. } | Decl::Signature { name, .. }) => {
            top.user_top_free_names.insert(*name);
            if !is_diag {
                top.non_diag_top.insert(*name);
                top.plain_top.insert(*name);
            }
        }
        _ => {}
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum LocalKind {
    NestedFn(DeclId),
    KnownLocal,
    UnknownCallable,
}

#[derive(Clone, Copy)]
pub(super) struct LocalEntry {
    depth: usize,
    kind: LocalKind,
}

pub(super) struct UnitScan<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    top: TopClass,
    pub(super) frames: Vec<OwnerFrame>,
    pub(super) local_depth: FastHashMap<SymId, LocalEntry>,
    undo: Vec<(SymId, Option<LocalEntry>)>,
    marks: Vec<usize>,
    pub(super) struct_scope: ScopedStructMap,
    pub(super) scope_depth: usize,
    pub(super) effectful_owners: FastHashSet<FnOwner>,
    pub(super) loc_owners: FastHashSet<FnOwner>,
    pub(super) all_callers_of: FastHashMap<FnOwner, Vec<FnOwner>>,
    pub(super) loc_callers_of: FastHashMap<FnOwner, Vec<FnOwner>>,
    pub(super) nested_captured_vars: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) nested_local_callees: FastHashMap<DeclId, Vec<SymId>>,
}

impl<'a> UnitScan<'a> {
    fn new(ast: &'a AstArena, interner: &'a Interner, top: TopClass) -> Self {
        let struct_scope = ScopedStructMap::from_top(&top.top_structs);
        Self {
            ast,
            interner,
            top,
            frames: Vec::new(),
            local_depth: FastHashMap::default(),
            undo: Vec::new(),
            marks: Vec::new(),
            struct_scope,
            scope_depth: 0,
            effectful_owners: FastHashSet::default(),
            loc_owners: FastHashSet::default(),
            all_callers_of: FastHashMap::default(),
            loc_callers_of: FastHashMap::default(),
            nested_captured_vars: FastHashMap::default(),
            nested_local_callees: FastHashMap::default(),
        }
    }

    pub(super) fn enter_scope(&mut self) {
        self.marks.push(self.undo.len());
        self.struct_scope.push_scope();
        self.scope_depth += 1;
    }

    pub(super) fn pop_scope(&mut self) {
        self.scope_depth = self.scope_depth.saturating_sub(1);
        let _ = self.struct_scope.pop_scope();
        if let Some(mark) = self.marks.pop() {
            for (sym, prev) in self.undo.drain(mark..).rev() {
                if let Some(v) = prev {
                    self.local_depth.insert(sym, v);
                } else {
                    self.local_depth.remove(&sym);
                }
            }
        }
    }

    pub(super) fn bind_struct(&mut self, sym: SymId, decl_id: DeclId) {
        self.struct_scope.bind(sym, decl_id);
        if let Some(prev) = self.local_depth.remove(&sym) {
            self.undo.push((sym, Some(prev)));
        }
    }

    pub(super) fn bind_local(&mut self, sym: SymId, kind: LocalKind) {
        let prev = self.local_depth.insert(
            sym,
            LocalEntry {
                depth: self.scope_depth,
                kind,
            },
        );
        self.undo.push((sym, prev));
    }

    pub(super) fn mark_current_effectful(&mut self) {
        if let Some(frame) = self.frames.last() {
            self.effectful_owners.insert(frame.owner);
        }
    }

    pub(super) fn is_local_unknown_callable(&self, sym: SymId) -> bool {
        matches!(
            self.local_depth.get(&sym),
            Some(LocalEntry {
                kind: LocalKind::UnknownCallable,
                ..
            })
        )
    }

    pub(super) fn resolve_struct_ctor(&self, sym: SymId) -> Option<DeclId> {
        (!self.local_depth.contains_key(&sym))
            .then(|| self.struct_scope.get(sym))
            .flatten()
    }

    pub(super) fn record_struct_ctor_call(&mut self, struct_decl: DeclId, args: &[CallArg]) {
        let Some(top_frame) = self.frames.last() else {
            return;
        };
        let owner = top_frame.owner;
        if let Some(order) = self.top.struct_field_order.get(&struct_decl) {
            let supplied = supplied_struct_fields(order, args);
            for &fname in order {
                if !supplied.contains(&fname) {
                    self.all_callers_of
                        .entry(FnOwner::StructDefault(struct_decl, fname))
                        .or_default()
                        .push(owner);
                }
            }
        }
    }

    pub(super) fn is_top_diag_port(&self, target: &PushTarget) -> bool {
        let ok = |s: SymId| {
            !self.top.non_diag_top.contains(&s)
                && (self.top.diag_fns.contains(&s) || is_diagnostic_name(self.interner, s))
        };
        target.path.iter().copied().any(ok) || target.port.is_some_and(ok)
    }

    pub(super) fn record_sym_ref(&mut self, sym: SymId, allow_local_var: bool) {
        let Some(top_frame) = self.frames.last() else {
            return;
        };
        let owner = top_frame.owner;
        let can_obs = top_frame.can_observe_loc;

        if let Some(&LocalEntry { depth, kind }) = self.local_depth.get(&sym) {
            if let LocalKind::NestedFn(target_did) = kind {
                let target = FnOwner::Nested(target_did);
                self.all_callers_of.entry(target).or_default().push(owner);
                if can_obs {
                    self.loc_callers_of.entry(target).or_default().push(owner);
                }
                record_nested_capture(&self.frames, depth, sym, &mut self.nested_local_callees);
                return;
            }
            record_nested_capture(&self.frames, depth, sym, &mut self.nested_captured_vars);
            if allow_local_var {
                return;
            }
        }
        if sym_str(self.interner, sym) == CALL_LOCATION_IDENT {
            if can_obs {
                self.loc_owners.insert(owner);
            }
            return;
        }
        if !self.top.user_top_free_names.contains(&sym)
            && is_builtin_impure_name(self.interner, sym)
            && !is_diagnostic_name(self.interner, sym)
        {
            self.mark_current_effectful();
        }
        if self.top.all_top_callables.contains(&sym) {
            let target = FnOwner::Top(sym);
            self.all_callers_of.entry(target).or_default().push(owner);
            if can_obs && self.top.top_can_observe_loc.contains(&sym) {
                self.loc_callers_of.entry(target).or_default().push(owner);
            }
        }
    }
    pub(super) fn push_owner(&mut self, owner: FnOwner, can_observe_loc: bool) {
        self.frames.push(OwnerFrame {
            owner,
            can_observe_loc,
            bind_depth: 1,
        });
    }
}

fn scan_top_decl(
    sc: &mut UnitScan<'_>,
    did: DeclId,
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    let (annots, inner) = peel_annots(sc.ast, did);
    let can_obs = has_annot(&annots, sc.interner, "diagnostic")
        || has_annot(&annots, sc.interner, "log")
        || has_annot(&annots, sc.interner, "law");
    stack.clear();
    sc.frames.clear();
    match sc.ast.decl(inner) {
        Some(
            Decl::Function {
                name, params, body, ..
            }
            | Decl::Method {
                name, params, body, ..
            },
        ) => {
            sc.push_owner(FnOwner::Top(*name), can_obs);
            push_annot_arg_tasks(stack, &annots);
            push_fn_tasks(sc, stack, params, *body);
        }
        Some(Decl::Bind { targets, value, .. }) => {
            for t in targets {
                if let BindTarget::Name(sym) = t {
                    scan_owned_expr(
                        sc,
                        FnOwner::Top(*sym),
                        can_obs,
                        &annots,
                        *value,
                        stack,
                        kids,
                    );
                }
            }
            return;
        }
        Some(Decl::Struct { fields, .. }) => {
            scan_top_struct_defaults(sc, inner, fields, stack, kids);
            return;
        }
        Some(Decl::Expr(value)) => {
            push_annot_arg_tasks(stack, &annots);
            stack.push(ScanTask::Expr(*value));
        }
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => {
            push_annot_arg_tasks(stack, &annots);
            push_indexed_tasks(stack, keys, *value, boundaries);
        }
        Some(Decl::Push { target, value }) => {
            push_annot_arg_tasks(stack, &annots);
            stack.extend(target.keys.iter().copied().map(ScanTask::Expr));
            stack.push(ScanTask::Expr(*value));
        }
        _ => return,
    }
    run_scan(sc, stack, kids);
    sc.frames.clear();
}

fn scan_top_struct_defaults(
    sc: &mut UnitScan<'_>,
    struct_decl: DeclId,
    fields: &[StructField],
    stack: &mut Vec<ScanTask>,
    kids: &mut Vec<ExprId>,
) {
    for f in fields {
        if let StructField::Typed {
            name: fname,
            default: Some(def),
            ..
        } = f
        {
            scan_owned_expr(
                sc,
                FnOwner::StructDefault(struct_decl, *fname),
                false,
                &[],
                *def,
                stack,
                kids,
            );
        }
    }
}
