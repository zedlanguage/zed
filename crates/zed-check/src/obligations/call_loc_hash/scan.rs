//! Single-pass strictly iterative `O(V + E)` indexing of top-level and nested
//! functions, struct defaults, and parameter defaults for non-diagnostic
//! external effects and `callLocation` observation.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, ExprId, Param, PushTarget, StructField};

use crate::struct_import::{ScopedStructMap, UnitStructTable};

use super::super::call_loc_hash_ast::{has_annot, is_diagnostic_name, peel_annots};
use super::defaults::{FlatStructFieldInfo, FnDefaultMeta};
use super::env::DiagFnIndex;
use super::scan_refs::{
    build_index, propagate_owner_set, push_annot_arg_tasks, push_indexed_tasks, scan_owned_expr,
};
use super::scan_step::{ScanTask, push_fn_tasks, push_struct_default_tasks, run_scan};

type ImportedDefaultEdge = ((DeclId, SymId), (DeclId, SymId));

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum FnOwner {
    Top(SymId),
    Nested(DeclId),
    StructDefault(DeclId, SymId),
    ParamDefault(DeclId, SymId),
}

pub(super) struct OwnerFrame {
    pub(super) owner: FnOwner,
    pub(super) can_observe_loc: bool,
    pub(super) bind_depth: usize,
}

/// Scans `top_decls` in a single strictly iterative `O(V + E)` pass to index
/// top-level and nested `@diagnostic`/`@log`/`@law` declarations, external
/// effects, captured variables, default expressions, and `callLocation` uses.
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
    let mut struct_default_deps: FastHashMap<DeclId, Vec<(SymId, DeclId, SymId)>> =
        FastHashMap::default();
    collect_struct_table_meta(
        &struct_table,
        &mut top,
        &mut imported_default_edges,
        &mut struct_default_deps,
    );
    for &did in top_decls {
        classify_top_decl(ast, did, interner, &mut top);
    }

    let mut scanner = UnitScan::new(ast, interner, top, struct_default_deps);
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

fn collect_struct_table_meta(
    struct_table: &UnitStructTable<'_>,
    top: &mut TopClass,
    imported_default_edges: &mut Vec<ImportedDefaultEdge>,
    struct_default_deps: &mut FastHashMap<DeclId, Vec<(SymId, DeclId, SymId)>>,
) {
    for &decl_id in struct_table.decl_order() {
        let flat = struct_table.expand_fields(decl_id);
        let mut order = Vec::with_capacity(flat.len());
        let mut infos = Vec::with_capacity(flat.len());
        for ff in flat {
            order.push(ff.name);
            let is_own = ff.owner_decl == decl_id;
            infos.push(FlatStructFieldInfo {
                name: ff.name,
                ty: ff.ty,
                default: ff.default,
                is_own,
            });
            if ff.default.is_some() && !is_own {
                imported_default_edges.push(((ff.owner_decl, ff.name), (decl_id, ff.name)));
                struct_default_deps.entry(decl_id).or_default().push((
                    ff.name,
                    ff.owner_decl,
                    ff.name,
                ));
            }
        }
        top.struct_field_order.insert(decl_id, order);
        top.struct_flat_fields.insert(decl_id, infos);
    }
}

#[derive(Default)]
pub(super) struct TopClass {
    pub(super) diag_fns: FastHashSet<SymId>,
    pub(super) non_diag_top: FastHashSet<SymId>,
    pub(super) plain_top: FastHashSet<SymId>,
    pub(super) all_top_fns: FastHashSet<SymId>,
    pub(super) all_top_callables: FastHashSet<SymId>,
    pub(super) user_top_free_names: FastHashSet<SymId>,
    pub(super) top_can_observe_loc: FastHashSet<SymId>,
    pub(super) top_structs: FastHashMap<SymId, DeclId>,
    pub(super) struct_field_order: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) struct_flat_fields: FastHashMap<DeclId, Vec<FlatStructFieldInfo>>,
    pub(super) fn_default_meta: FastHashMap<DeclId, FnDefaultMeta>,
    pub(super) top_fn_decls_with_defaults: FastHashMap<SymId, Vec<DeclId>>,
}

fn classify_top_decl(ast: &AstArena, did: DeclId, interner: &Interner, top: &mut TopClass) {
    let (annots, inner) = peel_annots(ast, did);
    let is_diag = has_annot(&annots, interner, "diagnostic") || has_annot(&annots, interner, "log");
    let is_law = has_annot(&annots, interner, "law");
    match ast.decl(inner) {
        Some(Decl::Function { name, params, .. } | Decl::Method { name, params, .. }) => {
            let is_method = matches!(ast.decl(inner), Some(Decl::Method { .. }));
            top.all_top_fns.insert(*name);
            top.all_top_callables.insert(*name);
            if !is_method {
                top.user_top_free_names.insert(*name);
            }
            if let Some(meta) = FnDefaultMeta::from_params(params, is_method) {
                top.fn_default_meta.insert(inner, meta);
                top.top_fn_decls_with_defaults
                    .entry(*name)
                    .or_default()
                    .push(inner);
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
        Some(
            Decl::Struct { name, .. }
            | Decl::IndexedDef { name, .. }
            | Decl::Signature { name, .. },
        ) => {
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
    pub(super) depth: usize,
    pub(super) kind: LocalKind,
}

pub(super) struct UnitScan<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) top: TopClass,
    pub(super) frames: Vec<OwnerFrame>,
    pub(super) local_depth: FastHashMap<SymId, LocalEntry>,
    undo: Vec<(SymId, Option<LocalEntry>)>,
    marks: Vec<usize>,
    pub(super) struct_scope: ScopedStructMap<'static>,
    pub(super) scope_depth: usize,
    pub(super) effectful_owners: FastHashSet<FnOwner>,
    pub(super) loc_owners: FastHashSet<FnOwner>,
    pub(super) all_callers_of: FastHashMap<FnOwner, Vec<FnOwner>>,
    pub(super) loc_callers_of: FastHashMap<FnOwner, Vec<FnOwner>>,
    pub(super) nested_captured_vars: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) nested_local_callees: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) struct_default_captured_vars: FastHashMap<DeclId, Vec<(SymId, SymId)>>,
    pub(super) struct_default_deps: FastHashMap<DeclId, Vec<(SymId, DeclId, SymId)>>,
    pub(super) param_default_captured_vars: FastHashMap<DeclId, Vec<(SymId, SymId)>>,
    pub(super) param_default_struct_deps: FastHashMap<DeclId, Vec<(SymId, DeclId, SymId)>>,
    pub(super) nested_struct_defaults: FastHashMap<DeclId, Vec<(DeclId, SymId)>>,
    pub(super) nested_param_defaults: FastHashMap<DeclId, Vec<(DeclId, SymId)>>,
}

impl<'a> UnitScan<'a> {
    fn new(
        ast: &'a AstArena,
        interner: &'a Interner,
        top: TopClass,
        struct_default_deps: FastHashMap<DeclId, Vec<(SymId, DeclId, SymId)>>,
    ) -> Self {
        let struct_scope = ScopedStructMap::from_owned(top.top_structs.clone());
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
            struct_default_captured_vars: FastHashMap::default(),
            struct_default_deps,
            param_default_captured_vars: FastHashMap::default(),
            param_default_struct_deps: FastHashMap::default(),
            nested_struct_defaults: FastHashMap::default(),
            nested_param_defaults: FastHashMap::default(),
        }
    }

    pub(super) fn struct_flat_fields(&self, decl_id: DeclId) -> Option<&[FlatStructFieldInfo]> {
        self.top.struct_flat_fields.get(&decl_id).map(Vec::as_slice)
    }

    pub(super) fn ensure_struct_fields_registered(
        &mut self,
        decl_id: DeclId,
        fields: &[StructField],
    ) {
        if self.top.struct_flat_fields.contains_key(&decl_id) {
            return;
        }
        let mut order = Vec::new();
        let mut infos = Vec::new();
        for f in fields {
            if let StructField::Typed {
                name, ty, default, ..
            } = f
            {
                order.push(*name);
                infos.push(FlatStructFieldInfo {
                    name: *name,
                    ty: *ty,
                    default: *default,
                    is_own: true,
                });
            }
        }
        self.top.struct_field_order.insert(decl_id, order);
        self.top.struct_flat_fields.insert(decl_id, infos);
    }

    pub(super) fn register_nested_fn_defaults(
        &mut self,
        decl_id: DeclId,
        params: &[Param],
        is_method: bool,
    ) {
        if let Some(meta) = FnDefaultMeta::from_params(params, is_method) {
            self.top.fn_default_meta.insert(decl_id, meta);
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

    pub(super) fn is_top_diag_port(&self, target: &PushTarget) -> bool {
        let ok = |s: SymId| {
            !self.top.non_diag_top.contains(&s)
                && (self.top.diag_fns.contains(&s) || is_diagnostic_name(self.interner, s))
        };
        target.path.iter().copied().any(ok) || target.port.is_some_and(ok)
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
            let body_owner = FnOwner::Top(*name);
            if !annots.is_empty() {
                stack.push(ScanTask::PopFrame);
                push_annot_arg_tasks(stack, &annots);
                stack.push(ScanTask::PushOwner(body_owner, can_obs));
            }
            push_fn_tasks(sc, stack, Some((inner, body_owner, can_obs)), params, *body);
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
        Some(Decl::Struct { .. }) => {
            push_struct_default_tasks(sc, stack, inner);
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
