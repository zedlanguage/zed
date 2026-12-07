//! Single-pass strictly iterative `O(V + E)` indexing of top-level and nested
//! functions for non-diagnostic external effects and `callLocation` observation.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, ExprId, Param, PushTarget, StructField,
};

use crate::erased::{is_builtin_impure_name, supplied_struct_fields};

use super::super::call_loc_hash_ast::{has_annot, is_diagnostic_name, peel_annots};
use super::env::{CALL_LOCATION_IDENT, DiagFnIndex, sym_str};
use super::scan_step::{ScanTask, push_fn_tasks, push_indexed_tasks, run_scan};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum FnOwner {
    Top(SymId),
    Nested(DeclId),
    StructDefault(SymId, SymId),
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
    let mut top = TopClass::default();
    for &did in top_decls {
        classify_top_decl(ast, did, interner, &mut top);
    }

    let mut scanner = UnitScan::new(ast, interner, top);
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
    struct_names: FastHashSet<SymId>,
    struct_field_order: FastHashMap<SymId, Vec<SymId>>,
}

fn build_index(scanner: UnitScan<'_>) -> DiagFnIndex {
    let top = scanner.top;
    let mut effectful_fns = FastHashSet::default();
    let mut nested_effectful = FastHashSet::default();
    let mut impure_struct_defaults: FastHashMap<SymId, FastHashSet<SymId>> = FastHashMap::default();
    for owner in scanner.effectful_owners {
        match owner {
            FnOwner::Top(sym) => {
                effectful_fns.insert(sym);
            }
            FnOwner::Nested(did) => {
                nested_effectful.insert(did);
            }
            FnOwner::StructDefault(s, f) => {
                impure_struct_defaults.entry(s).or_default().insert(f);
            }
        }
    }
    let mut diag_observes_call_loc = FastHashSet::default();
    let mut nested_observes_call_loc = FastHashSet::default();
    for owner in scanner.loc_owners {
        match owner {
            FnOwner::Top(sym) => {
                diag_observes_call_loc.insert(sym);
            }
            FnOwner::Nested(did) => {
                nested_observes_call_loc.insert(did);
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
        struct_names: top.struct_names,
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
                    if !is_diag {
                        top.non_diag_top.insert(*sym);
                        top.plain_top.insert(*sym);
                    }
                }
            }
        }
        Some(Decl::Struct { name, fields, .. }) => {
            top.user_top_free_names.insert(*name);
            top.struct_names.insert(*name);
            let order: Vec<SymId> = fields
                .iter()
                .filter_map(|f| match f {
                    StructField::Typed { name: fname, .. } => Some(*fname),
                    StructField::Import { .. } => None,
                })
                .collect();
            top.struct_field_order.insert(*name, order);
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

fn propagate_owner_set(
    set: &mut FastHashSet<FnOwner>,
    callers_of: &FastHashMap<FnOwner, Vec<FnOwner>>,
) {
    let mut work: Vec<FnOwner> = set.iter().copied().collect();
    while let Some(callee) = work.pop() {
        if let Some(callers) = callers_of.get(&callee) {
            for &caller in callers {
                if set.insert(caller) {
                    work.push(caller);
                }
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum LocalKind {
    NestedFn(DeclId),
    KnownLocal,
    UnknownCallable,
}

#[derive(Clone, Copy)]
struct LocalEntry {
    depth: usize,
    kind: LocalKind,
}

pub(super) struct UnitScan<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    top: TopClass,
    pub(super) frames: Vec<OwnerFrame>,
    local_depth: FastHashMap<SymId, LocalEntry>,
    undo: Vec<(SymId, Option<LocalEntry>)>,
    marks: Vec<usize>,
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
        Self {
            ast,
            interner,
            top,
            frames: Vec::new(),
            local_depth: FastHashMap::default(),
            undo: Vec::new(),
            marks: Vec::new(),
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
        self.scope_depth += 1;
    }

    pub(super) fn pop_scope(&mut self) {
        self.scope_depth = self.scope_depth.saturating_sub(1);
        if let Some(mark) = self.marks.pop() {
            for (sym, prev) in self.undo.drain(mark..).rev() {
                match prev {
                    Some(v) => {
                        self.local_depth.insert(sym, v);
                    }
                    None => {
                        self.local_depth.remove(&sym);
                    }
                }
            }
        }
    }

    pub(super) fn bind_local(&mut self, sym: SymId, kind: LocalKind) {
        let entry = LocalEntry {
            depth: self.scope_depth,
            kind,
        };
        let prev = self.local_depth.insert(sym, entry);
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

    pub(super) fn is_top_struct(&self, sym: SymId) -> bool {
        !self.local_depth.contains_key(&sym) && self.top.struct_names.contains(&sym)
    }

    pub(super) fn record_struct_ctor_call(&mut self, sym: SymId, args: &[CallArg]) {
        let Some(top_frame) = self.frames.last() else {
            return;
        };
        let owner = top_frame.owner;
        if let Some(order) = self.top.struct_field_order.get(&sym) {
            let supplied = supplied_struct_fields(order, args);
            for &fname in order {
                if !supplied.contains(&fname) {
                    self.all_callers_of
                        .entry(FnOwner::StructDefault(sym, fname))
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
                for frame in &self.frames {
                    if depth < frame.bind_depth
                        && let FnOwner::Nested(cur_did) = frame.owner
                    {
                        self.nested_local_callees
                            .entry(cur_did)
                            .or_default()
                            .push(sym);
                    }
                }
                return;
            }
            for frame in &self.frames {
                if depth < frame.bind_depth
                    && let FnOwner::Nested(cur_did) = frame.owner
                {
                    self.nested_captured_vars
                        .entry(cur_did)
                        .or_default()
                        .push(sym);
                }
            }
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
            sc.frames.push(OwnerFrame {
                owner: FnOwner::Top(*name),
                can_observe_loc: can_obs,
                bind_depth: 1,
            });
            push_fn_tasks(stack, params, *body);
        }
        Some(Decl::Bind { targets, value, .. }) => {
            for t in targets {
                if let BindTarget::Name(sym) = t {
                    stack.clear();
                    sc.frames.clear();
                    sc.frames.push(OwnerFrame {
                        owner: FnOwner::Top(*sym),
                        can_observe_loc: can_obs,
                        bind_depth: 1,
                    });
                    stack.push(ScanTask::Expr(*value));
                    run_scan(sc, stack, kids);
                    sc.frames.clear();
                }
            }
            return;
        }
        Some(Decl::Struct { name, fields, .. }) => {
            scan_struct_defaults(sc, *name, fields, stack, kids);
            return;
        }
        Some(Decl::Expr(value)) => stack.push(ScanTask::Expr(*value)),
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => push_indexed_tasks(stack, keys, *value, boundaries),
        _ => return,
    }
    run_scan(sc, stack, kids);
    sc.frames.clear();
}

fn scan_struct_defaults(
    sc: &mut UnitScan<'_>,
    name: SymId,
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
            stack.clear();
            sc.frames.clear();
            sc.frames.push(OwnerFrame {
                owner: FnOwner::StructDefault(name, *fname),
                can_observe_loc: false,
                bind_depth: 1,
            });
            stack.push(ScanTask::Expr(*def));
            run_scan(sc, stack, kids);
            sc.frames.clear();
        }
    }
}

pub(super) fn param_defaults_push(stack: &mut Vec<ScanTask>, params: &[Param]) {
    for p in params {
        if let Some(def) = p.default {
            stack.push(ScanTask::Expr(def));
        }
    }
}
