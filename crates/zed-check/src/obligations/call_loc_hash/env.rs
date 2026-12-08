//! Shared unit-wide diagnostic-function index and lexically scoped taint /
//! diagnostic-sink environment used by both [`super::super::call_loc`] and
//! [`super::super::call_loc_hash`].
//!
//! Sharing [`ScopedDiagEnv::is_effective_diagnostic_sink`] and [`DiagFnIndex`]
//! guarantees the escape checker and the `callLocation`-erasing semantic AST
//! digest always agree.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{CallArg, DeclId, PushTarget};

use crate::erased::is_builtin_impure_name;
use crate::struct_import::ScopedStructMap;

use super::super::call_loc_hash_ast::is_diagnostic_name;
use super::defaults::ScopedDefaultSnapshots;
pub(in super::super) use super::defaults::{
    CALL_LOCATION_IDENT, DefaultIndex, expr_is_tainted, is_hof_combinator_name,
    is_known_pure_builtin_name, sym_str,
};

/// Returns `true` iff `target` is a primed loop-state update (`x' = ...`),
/// which is a pure local loop update rather than an external port write.
pub(in super::super) fn is_primed_loop_push(target: &PushTarget, interner: &Interner) -> bool {
    target.port.is_none()
        && target.path.len() == 1
        && target
            .path
            .first()
            .and_then(|&s| interner.resolve(s))
            .is_some_and(|n| n.ends_with('\''))
}

/// Returns `true` iff `target` writes to a diagnostic log port.
pub(in super::super) fn is_diag_push_target(
    target: &PushTarget,
    env: &ScopedDiagEnv<'_>,
    interner: &Interner,
) -> bool {
    target
        .path
        .iter()
        .any(|&s| env.is_effective_diagnostic_sink(interner, s))
        || target
            .port
            .is_some_and(|p| env.is_effective_diagnostic_sink(interner, p))
}

/// Precomputed `O(V + E)` unit-wide index of top-level and nested
/// `@diagnostic`/`@log`/`@law` declarations, non-diagnostic external effects,
/// default-expression metadata, and `callLocation` observations.
pub(in super::super) struct DiagFnIndex {
    pub(in super::super) diag_fns: FastHashSet<SymId>,
    pub(in super::super) non_diag_top: FastHashSet<SymId>,
    pub(in super::super) plain_top: FastHashSet<SymId>,
    pub(in super::super) all_top_fns: FastHashSet<SymId>,
    pub(in super::super) user_top_free_names: FastHashSet<SymId>,
    pub(in super::super) top_structs: FastHashMap<SymId, DeclId>,
    pub(in super::super) defaults: DefaultIndex,
    pub(in super::super) effectful_fns: FastHashSet<SymId>,
    pub(in super::super) impure_diag_fns: FastHashSet<SymId>,
    pub(in super::super) diag_observes_call_loc: FastHashSet<SymId>,
    pub(in super::super) nested_effectful: FastHashSet<DeclId>,
    pub(in super::super) nested_observes_call_loc: FastHashSet<DeclId>,
    pub(in super::super) nested_captured_vars: FastHashMap<DeclId, Vec<SymId>>,
    pub(in super::super) nested_local_callees: FastHashMap<DeclId, Vec<SymId>>,
}

impl DiagFnIndex {
    /// Returns `true` iff `sym` resolves at unit level to a diagnostic sink
    /// (never shadowed by any non-diagnostic top-level declaration).
    pub(in super::super) fn is_top_diagnostic(&self, interner: &Interner, sym: SymId) -> bool {
        if self.non_diag_top.contains(&sym) {
            return false;
        }
        self.diag_fns.contains(&sym) || is_diagnostic_name(interner, sym)
    }

    /// Returns `true` iff `sym` is a top-level diagnostic sink whose body
    /// performs NO non-diagnostic external effects.
    pub(in super::super) fn is_top_erasable_diagnostic(
        &self,
        interner: &Interner,
        sym: SymId,
    ) -> bool {
        !self.impure_diag_fns.contains(&sym) && self.is_top_diagnostic(interner, sym)
    }

    /// Returns `true` iff `sym` names an unshadowed top-level `@diagnostic`,
    /// `@log`, or `@law` declaration that directly or transitively observes
    /// `callLocation`.
    pub(in super::super) fn is_top_leaking_diag(&self, sym: SymId) -> bool {
        !self.plain_top.contains(&sym) && self.diag_observes_call_loc.contains(&sym)
    }
}

#[derive(Clone, Copy, Debug)]
struct LocalDiagFlags {
    is_diag: bool,
    leaks_loc: bool,
    is_impure: bool,
    is_unknown_callee: bool,
    fn_decl: Option<DeclId>,
}

/// Lexically scoped taint and diagnostic-sink overlay shared by the escape
/// checker and the semantic AST hasher.
pub(in super::super) struct ScopedDiagEnv<'a> {
    pub(in super::super) diag_index: &'a DiagFnIndex,
    pub(in super::super) tainted: FastHashSet<SymId>,
    taint_undo: Vec<(SymId, bool)>,
    taint_marks: Vec<usize>,
    local_diag: FastHashMap<SymId, LocalDiagFlags>,
    diag_undo: Vec<(SymId, Option<LocalDiagFlags>)>,
    diag_marks: Vec<usize>,
    struct_scope: ScopedStructMap<'a>,
    snapshots: ScopedDefaultSnapshots,
    diag_epoch: u64,
}

impl<'a> ScopedDiagEnv<'a> {
    pub(in super::super) fn new(diag_index: &'a DiagFnIndex) -> Self {
        Self {
            diag_index,
            tainted: FastHashSet::default(),
            taint_undo: Vec::new(),
            taint_marks: Vec::new(),
            local_diag: FastHashMap::default(),
            diag_undo: Vec::new(),
            diag_marks: Vec::new(),
            struct_scope: ScopedStructMap::from_top(&diag_index.top_structs),
            snapshots: ScopedDefaultSnapshots::default(),
            diag_epoch: 0,
        }
    }

    pub(in super::super) const fn diag_epoch(&self) -> u64 {
        self.diag_epoch
    }

    pub(in super::super) fn scope_depth(&self) -> usize {
        self.diag_marks.len()
    }

    pub(in super::super) fn pop_scopes_to(&mut self, depth: usize) {
        while self.diag_marks.len() > depth {
            self.pop_scope();
        }
    }

    pub(in super::super) fn push_scope(&mut self) {
        self.taint_marks.push(self.taint_undo.len());
        self.diag_marks.push(self.diag_undo.len());
        self.struct_scope.push_scope();
        self.snapshots.push_scope();
    }

    pub(in super::super) fn bind_struct(
        &mut self,
        interner: &Interner,
        name: SymId,
        decl_id: DeclId,
    ) {
        let defs = &self.diag_index.defaults;
        let impure = self.snapshots.collect_impure_defaults(
            defs.struct_default_captured_vars.get(&decl_id),
            defs.struct_default_deps.get(&decl_id),
            |s| self.is_effectful_fn(interner, s),
        );
        self.snapshots.record_struct_impure(decl_id, impure);
        self.struct_scope.bind(name, decl_id);
        if self.tainted.remove(&name) {
            self.taint_undo.push((name, true));
        }
        if let Some(prev) = self.local_diag.remove(&name) {
            self.diag_undo.push((name, Some(prev)));
        }
        self.diag_epoch = self.diag_epoch.wrapping_add(1);
    }

    pub(in super::super) fn bind_nested_fn(
        &mut self,
        interner: &Interner,
        name: SymId,
        decl_id: DeclId,
        is_diag_sink: bool,
        can_observe_loc: bool,
    ) -> (bool, bool) {
        let (leaks_loc, is_impure) = self.eval_nested_fn_flags(interner, decl_id, can_observe_loc);
        let defs = &self.diag_index.defaults;
        let impure_params = self.snapshots.collect_impure_defaults(
            defs.param_default_captured_vars.get(&decl_id),
            defs.param_default_struct_deps.get(&decl_id),
            |s| self.is_effectful_fn(interner, s),
        );
        self.snapshots.record_param_impure(decl_id, impure_params);
        self.set_local_flags(
            name,
            is_diag_sink,
            leaks_loc,
            is_impure,
            false,
            Some(decl_id),
        );
        (leaks_loc, is_impure)
    }

    pub(in super::super) fn pop_scope(&mut self) {
        let mut changed = self.struct_scope.pop_scope();
        changed |= self.snapshots.pop_scope();
        if let Some(mark) = self.taint_marks.pop() {
            for (sym, prev) in self.taint_undo.drain(mark..).rev() {
                if prev {
                    self.tainted.insert(sym);
                } else {
                    self.tainted.remove(&sym);
                }
            }
        }
        if let Some(mark) = self.diag_marks.pop() {
            for (sym, prev) in self.diag_undo.drain(mark..).rev() {
                changed = true;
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
        if changed {
            self.diag_epoch = self.diag_epoch.wrapping_add(1);
        }
    }

    pub(in super::super) fn set_local_var(
        &mut self,
        sym: SymId,
        is_tainted: bool,
        is_impure: bool,
        is_unknown_callee: bool,
    ) {
        let prev = self.tainted.contains(&sym);
        if is_tainted {
            self.tainted.insert(sym);
        } else {
            self.tainted.remove(&sym);
        }
        self.taint_undo.push((sym, prev));
        self.set_local_flags(sym, false, false, is_impure, is_unknown_callee, None);
    }

    fn set_local_flags(
        &mut self,
        sym: SymId,
        is_diag: bool,
        leaks_loc: bool,
        is_impure: bool,
        is_unknown_callee: bool,
        fn_decl: Option<DeclId>,
    ) {
        let flags = LocalDiagFlags {
            is_diag,
            leaks_loc,
            is_impure,
            is_unknown_callee,
            fn_decl,
        };
        let prev = self.local_diag.insert(sym, flags);
        self.diag_undo.push((sym, prev));
        self.diag_epoch = self.diag_epoch.wrapping_add(1);
    }

    pub(in super::super) fn decl_has_any_impure_param_default(&self, decl_id: DeclId) -> bool {
        self.snapshots
            .decl_has_any_impure_param_default(&self.diag_index.defaults, decl_id)
    }

    /// Canonical resolver for whether `sym` is an effective diagnostic sink in
    /// the current lexical scope.
    pub(in super::super) fn is_effective_diagnostic_sink(
        &self,
        interner: &Interner,
        sym: SymId,
    ) -> bool {
        if let Some(&flags) = self.local_diag.get(&sym) {
            return flags.is_diag;
        }
        self.diag_index.is_top_diagnostic(interner, sym)
    }

    /// Returns `true` iff `sym` is a pure diagnostic sink eligible for erasure
    /// in discarded statement position (omitted call defaults are checked by
    /// `has_non_diag_effect`).
    pub(in super::super) fn is_erasable_diagnostic_sink(
        &self,
        interner: &Interner,
        sym: SymId,
    ) -> bool {
        if let Some(&flags) = self.local_diag.get(&sym) {
            return flags.is_diag && !flags.is_impure;
        }
        self.diag_index.is_top_erasable_diagnostic(interner, sym)
    }

    /// Returns `true` iff `sym` refers to a `@diagnostic`/`@log`/`@law`
    /// function that directly or transitively observes or captures `callLocation`.
    pub(in super::super) fn is_leaking_diag_fn(&self, sym: SymId) -> bool {
        if let Some(&flags) = self.local_diag.get(&sym) {
            return flags.leaks_loc;
        }
        self.diag_index.is_top_leaking_diag(sym)
    }

    /// Returns `true` iff `sym` refers to a local or top-level function (body
    /// or any parameter default) or unshadowed impure built-in that performs a
    /// non-diagnostic external effect.
    pub(in super::super) fn is_effectful_fn(&self, interner: &Interner, sym: SymId) -> bool {
        if let Some(&flags) = self.local_diag.get(&sym) {
            return flags.is_impure
                || flags
                    .fn_decl
                    .is_some_and(|d| self.decl_has_any_impure_param_default(d));
        }
        self.diag_index.effectful_fns.contains(&sym)
            || self
                .diag_index
                .defaults
                .top_fn_has_any_impure_param_default(sym)
            || self.is_unshadowed_impure_builtin(interner, sym)
    }

    fn is_effectful_fn_body(&self, interner: &Interner, sym: SymId) -> bool {
        if let Some(&flags) = self.local_diag.get(&sym) {
            return flags.is_impure;
        }
        self.diag_index.effectful_fns.contains(&sym)
            || self.is_unshadowed_impure_builtin(interner, sym)
    }

    /// Returns `true` iff invoking `sym` as a callee may perform a non-diagnostic
    /// effect (including effectful functions, impure defaults, impure builtins,
    /// parameters, and opaque local callable values).
    pub(in super::super) fn is_effectful_callee(
        &self,
        interner: &Interner,
        sym: SymId,
        strict_unknown: bool,
    ) -> bool {
        if let Some(&flags) = self.local_diag.get(&sym) {
            return flags.is_impure
                || flags.is_unknown_callee
                || flags
                    .fn_decl
                    .is_some_and(|d| self.decl_has_any_impure_param_default(d));
        }
        if self.diag_index.effectful_fns.contains(&sym)
            || self
                .diag_index
                .defaults
                .top_fn_has_any_impure_param_default(sym)
        {
            return true;
        }
        self.is_impure_or_unknown_top(interner, sym, strict_unknown)
    }

    /// Call-site effect query matching [`Self::is_effectful_callee`] while
    /// skipping explicitly supplied struct-field and function-parameter defaults.
    pub(in super::super) fn is_effectful_call(
        &self,
        interner: &Interner,
        sym: SymId,
        args: &[CallArg],
        allow_struct_ctor: bool,
        is_method_call: bool,
        strict_unknown: bool,
    ) -> bool {
        if allow_struct_ctor
            && !self.local_diag.contains_key(&sym)
            && let Some(struct_decl) = self.struct_scope.get(sym)
        {
            return self.snapshots.has_omitted_ctor_impure_default(
                &self.diag_index.defaults,
                struct_decl,
                args,
            );
        }
        if let Some(&flags) = self.local_diag.get(&sym) {
            return flags.is_impure
                || flags.is_unknown_callee
                || flags.fn_decl.is_some_and(|d| {
                    self.snapshots.has_omitted_fn_impure_default(
                        &self.diag_index.defaults,
                        d,
                        args,
                        is_method_call,
                    )
                });
        }
        if self.diag_index.effectful_fns.contains(&sym)
            || self
                .diag_index
                .defaults
                .has_omitted_top_fn_impure_default(sym, args, is_method_call)
        {
            return true;
        }
        self.is_impure_or_unknown_top(interner, sym, strict_unknown)
    }

    fn is_unshadowed_impure_builtin(&self, interner: &Interner, sym: SymId) -> bool {
        !self.diag_index.user_top_free_names.contains(&sym)
            && is_builtin_impure_name(interner, sym)
            && !is_diagnostic_name(interner, sym)
    }

    fn is_impure_or_unknown_top(
        &self,
        interner: &Interner,
        sym: SymId,
        strict_unknown: bool,
    ) -> bool {
        if self.is_unshadowed_impure_builtin(interner, sym) {
            return true;
        }
        if !strict_unknown {
            return false;
        }
        !(self.diag_index.all_top_fns.contains(&sym)
            || self.diag_index.is_top_diagnostic(interner, sym)
            || is_known_pure_builtin_name(sym_str(interner, sym))
            || is_hof_combinator_name(sym_str(interner, sym)))
    }

    /// Evaluates `(leaks_loc, is_impure)` for a pre-indexed nested function in
    /// `O(direct captures + direct local callees)` without rescanning its body.
    pub(in super::super) fn eval_nested_fn_flags(
        &self,
        interner: &Interner,
        inner_id: DeclId,
        can_observe_loc: bool,
    ) -> (bool, bool) {
        let mut is_impure = self.diag_index.nested_effectful.contains(&inner_id)
            || self
                .snapshots
                .nested_fn_uses_local_impure_default(&self.diag_index.defaults, inner_id);
        let mut leaks_loc =
            can_observe_loc && self.diag_index.nested_observes_call_loc.contains(&inner_id);
        if let Some(vars) = self.diag_index.nested_captured_vars.get(&inner_id) {
            for &v in vars {
                if can_observe_loc && self.tainted.contains(&v) {
                    leaks_loc = true;
                }
                if self.is_effectful_fn(interner, v) {
                    is_impure = true;
                }
            }
        }
        if let Some(callees) = self.diag_index.nested_local_callees.get(&inner_id) {
            for &c in callees {
                if can_observe_loc && self.is_leaking_diag_fn(c) {
                    leaks_loc = true;
                }
                if self.is_effectful_fn_body(interner, c) {
                    is_impure = true;
                }
            }
        }
        (leaks_loc, is_impure)
    }

    pub(in super::super) fn is_call_location_sym(&self, interner: &Interner, sym: SymId) -> bool {
        sym_str(interner, sym) == CALL_LOCATION_IDENT || self.tainted.contains(&sym)
    }
}

pub(super) use super::effect_scope::is_pure_non_callable_expr;
