//! Invariant 18 unused block/`local` binding tracking for [`WalkCtx`].

use std::collections::BTreeMap;

use zed_ds::DenseMap;
use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, ExprId, Param, TestCase, TypeId};

use crate::model::{DefId, OverloadSetId, Resolution, ResolveError, ScopeKind, UnitId};
use crate::scopes::LexicalEnv;
use crate::units::UnitGraph;
use crate::walk::{WalkCtx, Work};

/// Returns `true` when `sym` is explicitly exempt via a leading `_` prefix.
#[must_use]
pub(crate) fn is_underscore_exempt(interner: &StringInterner, sym: SymId) -> bool {
    interner.resolve(sym).is_some_and(|s| s.starts_with('_'))
}

fn is_active_decl(active_decl_counts: &[u32], base_def_idx: usize, id: DefId) -> bool {
    id.index()
        .checked_sub(base_def_idx)
        .and_then(|rel| active_decl_counts.get(rel))
        .is_some_and(|&count| count > 0)
}

fn mark_read_bit(
    read_defs: &mut Vec<bool>,
    base_def_idx: usize,
    active_decl_counts: &[u32],
    id: DefId,
) {
    let Some(rel) = id.index().checked_sub(base_def_idx) else {
        return;
    };
    if is_active_decl(active_decl_counts, base_def_idx, id) {
        return;
    }
    if rel >= read_defs.len() {
        read_defs.resize(rel + 1, false);
    }
    read_defs[rel] = true;
}

impl<'a> WalkCtx<'a> {
    /// Constructs a fresh resolution pass context for one compilation unit.
    pub(crate) fn new(
        arena: &'a AstArena,
        interner: &'a StringInterner,
        units: &'a UnitGraph,
        unit: UnitId,
        env: &'a mut LexicalEnv,
    ) -> Self {
        let base_def_idx = env.defs.len();
        Self {
            arena,
            interner,
            units,
            unit,
            env,
            expr_res: DenseMap::with_capacity(arena.expr_count()),
            type_res: DenseMap::with_capacity(arena.type_count()),
            pat_res: DenseMap::with_capacity(arena.pat_count()),
            decl_defs: DenseMap::with_capacity(arena.decl_count()),
            decl_all_defs: DenseMap::with_capacity(arena.decl_count()),
            recorded_decl_defs: Vec::new(),
            call_arg_pun_res: BTreeMap::new(),
            record_field_pun_res: BTreeMap::new(),
            struct_import_res: BTreeMap::new(),
            prelude_struct_defs: zed_hash::FastHashSet::default(),
            base_def_idx,
            read_defs: Vec::new(),
            marked_prefix: zed_hash::FastHashMap::default(),
            pending_active: zed_hash::FastHashMap::default(),
            must_read_defs: Vec::new(),
            scope_must_read_marks: Vec::new(),
            active_decl_counts: Vec::new(),
            ref_records: Vec::new(),
            errors: Vec::new(),
        }
    }

    pub(crate) fn record_scope_ref(
        &mut self,
        name: SymId,
        namespace: crate::model::Namespace,
        span: Span,
        resolution: Resolution,
    ) {
        self.ref_records.push(crate::scope_graph::ScopeRefRecord {
            scope: self.env.current_scope(),
            name,
            namespace,
            byte_offset: span.start.0,
            resolution,
        });
    }
}

impl WalkCtx<'_> {
    /// Marks `id` as actively being resolved (`O(1)` dense nesting counter).
    pub(crate) fn enter_active_decl(&mut self, id: DefId) {
        if let Some(rel) = id.index().checked_sub(self.base_def_idx) {
            if rel >= self.active_decl_counts.len() {
                self.active_decl_counts.resize(rel + 1, 0);
            }
            self.active_decl_counts[rel] = self.active_decl_counts[rel].saturating_add(1);
        }
    }

    /// Decrements the active-body nesting count for `id` in `O(1)` time.
    pub(crate) fn leave_active_decl(&mut self, id: DefId) {
        if let Some(rel) = id.index().checked_sub(self.base_def_idx)
            && let Some(slot) = self.active_decl_counts.get_mut(rel)
        {
            *slot = slot.saturating_sub(1);
        }
    }

    /// Enters a block scope and pre-binds all same-block `Decl::Function`
    /// declarations (keeping `Stmt::Bind`, `Decl::Bind`, `Struct`, and
    /// `TypeAlias` strictly sequential) so sibling local overloads see each
    /// other across forward calls.
    pub(crate) fn enter_block_with_local_fns(
        &mut self,
        stmts: &[zed_syntax::ast::StmtId],
        span: Span,
    ) {
        self.enter_tracked_scope(ScopeKind::Block, span);
        self.prebind_block_local_fns(stmts, span);
    }

    pub(crate) fn prebind_block_local_fns(
        &mut self,
        stmts: &[zed_syntax::ast::StmtId],
        span: Span,
    ) {
        for &stmt_id in stmts {
            let Some(zed_syntax::ast::Stmt::Decl(raw_decl)) = self.arena.stmt(stmt_id) else {
                continue;
            };
            let mut decl_id = *raw_decl;
            while let Some(zed_syntax::ast::Decl::Annotated { decl, .. }) = self.arena.decl(decl_id)
            {
                decl_id = *decl;
            }
            match self.arena.decl(decl_id) {
                Some(zed_syntax::ast::Decl::Function { local, name, .. }) => {
                    let dspan = self.arena.decl_span(decl_id).unwrap_or(span);
                    let _ = self.bind_nested_value(
                        *name,
                        crate::model::DefKind::Func,
                        *local,
                        dspan,
                        true,
                        decl_id,
                    );
                }
                Some(zed_syntax::ast::Decl::Method {
                    local,
                    receiver,
                    name,
                    ..
                }) => {
                    let dspan = self.arena.decl_span(decl_id).unwrap_or(span);
                    let _ = self.bind_nested_value(
                        *name,
                        crate::model::DefKind::Method {
                            receiver: *receiver,
                        },
                        *local,
                        dspan,
                        true,
                        decl_id,
                    );
                }
                _ => {}
            }
        }
    }

    /// Enters a lexical scope and snapshots the `must_read_defs` stack mark.
    pub(crate) fn enter_tracked_scope(&mut self, kind: ScopeKind, span: Span) {
        let _ = self.env.enter_scope(kind, self.unit, span);
        self.scope_must_read_marks.push(self.must_read_defs.len());
    }

    /// Checks unread `MustRead` bindings in the exiting scope and pops it.
    pub(crate) fn exit_tracked_scope(&mut self) {
        if let Some(mark) = self.scope_must_read_marks.pop() {
            self.check_unread_since(mark);
        }
        self.env.exit_scope();
    }

    /// Marks a single definition as read unless currently inside its own body.
    pub(crate) fn mark_def_read(&mut self, id: DefId) {
        mark_read_bit(
            &mut self.read_defs,
            self.base_def_idx,
            &self.active_decl_counts,
            id,
        );
    }

    /// Marks every candidate definition in `set_id` as read in `O(1)` amortized
    /// time along growing append-only overload and two-chain UFCS sets while
    /// preserving Invariant 18 self-recursion tracking for active declaration bodies.
    pub(crate) fn mark_overload_set_read(&mut self, set_id: OverloadSetId) {
        let Some(((l1, c1), second)) = self.env.overloads.entry_chains(set_id) else {
            return;
        };
        let len1 = u32::try_from(c1.len()).unwrap_or(u32::MAX);
        let second_info = second.map(|(l2, c2)| (l2, u32::try_from(c2.len()).unwrap_or(u32::MAX)));
        self.mark_chain_read(l1, len1);
        if let Some((l2, len2)) = second_info {
            self.mark_chain_read(l2, len2);
        }
    }

    fn mark_chain_read(&mut self, list_id: u32, chain_len: u32) {
        let len = chain_len as usize;
        let prev = self.marked_prefix.get(&list_id).copied().unwrap_or(0) as usize;
        if prev >= len {
            return;
        }
        if let Some(pending) = self.pending_active.get_mut(&list_id) {
            if pending.last().is_some_and(|&(idx, d)| {
                (idx as usize) < len
                    && is_active_decl(&self.active_decl_counts, self.base_def_idx, d)
            }) {
                return;
            }
            pending.clear();
        }
        let cands = self.env.overloads.list_slice(list_id, chain_len);
        // Advance `marked_prefix` up to (excluding) the first active `local`
        // candidate in `cands[prev..len]`: active non-local overloads are not
        // `MustRead` and may legitimately mark later `local` sibling helpers
        // read, while active `local` overloads halt prefix marking so uncalled
        // self-recursive local overload chains preserve Invariant 18 in `O(1)`
        // amortized time.
        let mut marked = prev;
        for &def_id in &cands[prev..len] {
            if is_active_decl(&self.active_decl_counts, self.base_def_idx, def_id) {
                let is_local = self
                    .env
                    .defs
                    .get(def_id)
                    .is_some_and(|info| info.visibility == crate::model::Visibility::Local);
                if is_local {
                    let idx = u32::try_from(marked).unwrap_or(u32::MAX);
                    self.pending_active
                        .entry(list_id)
                        .or_default()
                        .push((idx, def_id));
                    break;
                }
                marked += 1;
                continue;
            }
            mark_read_bit(
                &mut self.read_defs,
                self.base_def_idx,
                &self.active_decl_counts,
                def_id,
            );
            marked += 1;
        }
        if marked > prev {
            let _ = self
                .marked_prefix
                .insert(list_id, u32::try_from(marked).unwrap_or(u32::MAX));
        }
    }

    /// Marks every definition referenced by `res` as read.
    pub(crate) fn mark_resolution_read(&mut self, res: Resolution) {
        match res {
            Resolution::Single(def_id) => self.mark_def_read(def_id),
            Resolution::Overload(set_id)
            | Resolution::Ufcs {
                candidates: set_id, ..
            } => self.mark_overload_set_read(set_id),
            Resolution::UnitQual(_) | Resolution::Error => {}
        }
    }

    /// Registers `def_id` as requiring at least one read before its scope exits
    /// unless exempt via leading `_`.
    pub(crate) fn record_must_read(&mut self, def_id: DefId, name: SymId) {
        if !is_underscore_exempt(self.interner, name) {
            self.must_read_defs.push(def_id);
        }
    }

    /// Emits [`ResolveError::UnusedBinding`] for every `MustRead` definition
    /// pushed since `mark` that was never read, unwinding the stack to `mark`.
    pub(crate) fn check_unread_since(&mut self, mark: usize) {
        let start = mark.min(self.must_read_defs.len());
        let loop_span = self
            .env
            .scopes
            .get(self.env.current_scope())
            .filter(|sc| sc.kind == ScopeKind::ForLoop)
            .map(|sc| sc.span);
        for i in start..self.must_read_defs.len() {
            let def_id = self.must_read_defs[i];
            let was_read = self.is_def_marked_read(def_id)
                || loop_span.is_some_and(|ls| self.is_loop_primed_read(def_id, ls));
            if !was_read && let Some(info) = self.env.defs.get(def_id) {
                self.errors.push(ResolveError::UnusedBinding {
                    name: info.name,
                    span: info.span,
                });
            }
        }
        self.must_read_defs.truncate(start);
    }

    fn is_def_marked_read(&self, def_id: DefId) -> bool {
        def_id
            .index()
            .checked_sub(self.base_def_idx)
            .and_then(|rel| self.read_defs.get(rel))
            .copied()
            .unwrap_or(false)
    }

    fn is_loop_primed_read(&mut self, def_id: DefId, loop_span: Span) -> bool {
        let Some(info) = self.env.defs.get(def_id) else {
            return false;
        };
        let Some(name) = self.interner.resolve(info.name) else {
            return false;
        };
        let Some(psym) = self.interner.get(&format!("{name}'")) else {
            return false;
        };
        let Some(Resolution::Single(pdef)) = self.env.lookup_value(psym) else {
            return false;
        };
        self.env
            .defs
            .get(pdef)
            .is_some_and(|pinfo| pinfo.span == loop_span)
            && self.is_def_marked_read(pdef)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "shared callable worklist scheduler for Function and Method declarations"
    )]
    pub(crate) fn schedule_callable(
        &mut self,
        decl_id: DeclId,
        kind: ScopeKind,
        params: &[Param],
        ret_ty: Option<TypeId>,
        body: ExprId,
        tests: &[TestCase],
        annot_decls: &[DeclId],
        owner_def: Option<DefId>,
        span: Span,
        work: &mut Vec<Work>,
    ) {
        for tc in tests.iter().rev() {
            work.push(Work::Expr(tc.expected));
            work.push(Work::Expr(tc.input));
        }
        if let Some(def_id) = owner_def {
            work.push(Work::LeaveDeclBody(def_id));
        }
        work.push(Work::ExitScope);
        self.push_decl_proofs(decl_id, work);
        work.push(Work::Expr(body));
        for &ad in annot_decls.iter().rev() {
            work.push(Work::ResolveAnnots(ad));
        }
        if let Some(rt) = ret_ty {
            work.push(Work::Type(rt));
        }
        for (idx, p) in params.iter().enumerate().rev() {
            let pidx = u32::try_from(idx).unwrap_or(u32::MAX);
            if let Some(pat_id) = self.arena.decl_param_pat(decl_id, pidx) {
                work.push(Work::Pat {
                    id: pat_id,
                    allow_or_rebind: false,
                });
                if let Some(default) = p.default {
                    work.push(Work::Expr(default));
                }
                if let Some(ty) = p.ty {
                    work.push(Work::Type(ty));
                }
            } else {
                work.push(Work::BindParam(*p));
            }
        }
        work.push(Work::EnterScope { kind, span });
        if let Some(def_id) = owner_def {
            work.push(Work::EnterDeclBody(def_id));
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::StringInterner;
    use zed_syntax::ast::{AstArena, DeclId};

    use crate::model::{DefId, UnitId};
    use crate::prelude::PreludeConfig;
    use crate::scopes::LexicalEnv;
    use crate::units::UnitGraph;
    use crate::walk::WalkCtx;

    #[test]
    fn record_decl_def_and_active_decl_counts_handle_dedup_nesting_and_prelude_ids() {
        let mut interner = StringInterner::new();
        let prelude = PreludeConfig::standard(&mut interner);
        let mut env = LexicalEnv::with_prelude(&prelude);
        let arena = AstArena::new();
        let units = UnitGraph::new();
        let mut ctx = WalkCtx::new(&arena, &interner, &units, UnitId(0), &mut env);

        let local_a = DefId(u32::try_from(ctx.base_def_idx).unwrap_or(0));
        let local_b = DefId(u32::try_from(ctx.base_def_idx + 2).unwrap_or(0));
        let prelude_id = DefId(0);

        // O(1) dedup preserves first insertion order and skips duplicate recordings.
        ctx.record_decl_def(DeclId(0), local_a);
        ctx.record_decl_def(DeclId(0), local_b);
        ctx.record_decl_def(DeclId(0), local_a);
        ctx.record_decl_def(DeclId(0), prelude_id);
        assert_eq!(
            ctx.decl_all_defs.get(0).map(Vec::as_slice),
            Some(&[local_a, local_b, prelude_id][..])
        );

        // Dense active nesting counter handles nested enters, balanced leaves, and out-of-base IDs.
        ctx.enter_active_decl(local_b);
        ctx.enter_active_decl(local_b);
        ctx.enter_active_decl(prelude_id);
        ctx.mark_def_read(local_b);
        assert!(!ctx.read_defs.get(2).copied().unwrap_or(false));
        ctx.leave_active_decl(local_b);
        ctx.mark_def_read(local_b);
        assert!(!ctx.read_defs.get(2).copied().unwrap_or(false));
        ctx.leave_active_decl(local_b);
        ctx.leave_active_decl(local_b);
        ctx.leave_active_decl(prelude_id);
        ctx.mark_def_read(local_b);
        assert_eq!(ctx.read_defs.get(2).copied(), Some(true));
    }
}
