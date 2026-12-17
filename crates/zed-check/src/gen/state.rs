//! Internal iterative worklist frames and per-unit [`GenTable`] storage
//! backing [`crate::gen_check`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BoundaryItem, CallArg, ExprId, ForGen, IndexKey, LoopSyntaxSummary, StmtId};
use zed_types::{TypeArena, TypeId};

use crate::gen_check::boundary::Boundary1D;
use crate::gen_check::disjoint::PiecewiseDomain;
use crate::gen_check::{GenLoopPlan, IndexedDefKey, IndexedDefPlan};
use crate::tx::TxMark;

#[derive(Clone, Debug)]
pub(crate) struct ActiveLoopCtx {
    pub(crate) is_loop: bool,
    pub(crate) loop_name: Option<SymId>,
    pub(crate) callable_depth: usize,
    pub(crate) frame_ty: TypeId,
}

#[derive(Clone, Debug)]
pub(crate) enum GenFrame {
    AfterLoopInitials {
        resume_at: usize,
        state: Box<LoopInitState>,
    },
    AfterLoopBody {
        resume_at: usize,
        state: Box<LoopBodyState>,
    },
    AfterForIters {
        resume_at: usize,
        state: Box<ForInitState>,
    },
    AfterForBody {
        resume_at: usize,
        state: Box<ForBodyState>,
    },
    FinishReadFacet {
        resume_at: usize,
        id: ExprId,
        receiver: ExprId,
        facet: SymId,
        skip_recv_pop: bool,
        span: Span,
    },
    FinishWithFacet {
        resume_at: usize,
        id: ExprId,
        args: Vec<CallArg>,
    },
    FinishMutMethodCall {
        resume_at: usize,
        id: ExprId,
        method: SymId,
        arg_count: usize,
    },
    AfterIndexedBoundaries {
        resume_at: usize,
        state: Box<IndexedDefState>,
    },
    FinishIndexedDef {
        resume_at: usize,
        state: Box<IndexedDefState>,
        boundary_tys: Vec<TypeId>,
    },
}

impl GenFrame {
    pub(crate) const fn resume_at(&self) -> usize {
        match self {
            Self::AfterLoopInitials { resume_at, .. }
            | Self::AfterLoopBody { resume_at, .. }
            | Self::AfterForIters { resume_at, .. }
            | Self::AfterForBody { resume_at, .. }
            | Self::FinishReadFacet { resume_at, .. }
            | Self::FinishWithFacet { resume_at, .. }
            | Self::FinishMutMethodCall { resume_at, .. }
            | Self::AfterIndexedBoundaries { resume_at, .. }
            | Self::FinishIndexedDef { resume_at, .. } => *resume_at,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct LoopInitState {
    pub(crate) id: ExprId,
    pub(crate) step_var: Option<SymId>,
    pub(crate) body: ExprId,
    pub(crate) loop_name: Option<SymId>,
    pub(crate) span: Span,
    pub(crate) summary: LoopSyntaxSummary,
    pub(crate) init_stmts: Vec<StmtId>,
    pub(crate) boundaries_by_var: FastHashMap<SymId, Vec<Boundary1D>>,
    pub(crate) carry_forward_vars: FastHashSet<SymId>,
    pub(crate) init_scope_mark: TxMark,
}

#[derive(Clone, Debug)]
pub(crate) struct LoopBodyState {
    pub(crate) id: ExprId,
    pub(crate) step_var: Option<SymId>,
    pub(crate) body: ExprId,
    pub(crate) loop_name: Option<SymId>,
    pub(crate) span: Span,
    pub(crate) summary: LoopSyntaxSummary,
    pub(crate) boundaries_by_var: FastHashMap<SymId, Vec<Boundary1D>>,
    pub(crate) carry_forward_vars: FastHashSet<SymId>,
    pub(crate) init_var_tys: FastHashMap<SymId, TypeId>,
    pub(crate) declared_var_tys: FastHashMap<SymId, (TypeId, Option<Span>)>,
    pub(crate) var_defs: FastHashMap<SymId, Vec<DefId>>,
    pub(crate) primed_defs: FastHashMap<SymId, (SymId, DefId)>,
    pub(crate) cur_carriers: FastHashMap<SymId, TypeId>,
    pub(crate) while_stops: Vec<(StmtId, ExprId, Span)>,
    pub(crate) until_stops: Vec<(StmtId, ExprId, Span)>,
    pub(crate) loop_mark: TxMark,
    pub(crate) trial_mark: TxMark,
    pub(crate) gen_log_mark: usize,
    pub(crate) round: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct ForInitState {
    pub(crate) id: ExprId,
    pub(crate) gens: Vec<ForGen>,
    pub(crate) guard: Option<ExprId>,
    pub(crate) body: ExprId,
    pub(crate) span: Span,
    pub(crate) summary: LoopSyntaxSummary,
}

#[derive(Clone, Debug)]
pub(crate) struct ForBodyState {
    pub(crate) id: ExprId,
    pub(crate) single_gen_iter: Option<ExprId>,
    pub(crate) bound_keys: Vec<(SymId, Option<DefId>, TypeId)>,
    pub(crate) domain_may_exceed_one: bool,
    pub(crate) guard: Option<ExprId>,
    pub(crate) body: ExprId,
    pub(crate) span: Span,
    pub(crate) summary: LoopSyntaxSummary,
    pub(crate) while_stops: Vec<(StmtId, ExprId, Span)>,
    pub(crate) until_stops: Vec<(StmtId, ExprId, Span)>,
    pub(crate) for_mark: TxMark,
}

#[derive(Clone, Debug)]
pub(crate) struct IndexedDefState {
    pub(crate) key: IndexedDefKey,
    pub(crate) name: SymId,
    pub(crate) local: bool,
    pub(crate) keys: Vec<IndexKey>,
    pub(crate) value: ExprId,
    pub(crate) boundaries: Vec<BoundaryItem>,
    pub(crate) def_id: Option<DefId>,
    pub(crate) scope_mark: TxMark,
    pub(crate) boundary_val_count: usize,
    pub(crate) self_recursive: bool,
    pub(crate) base_val_ty: TypeId,
    pub(crate) cur_val_ty: TypeId,
    pub(crate) trial_mark: TxMark,
    pub(crate) gen_log_mark: usize,
    pub(crate) round: usize,
}

pub(crate) type FamilyScopeKey = (Option<ExprId>, SymId);

#[derive(Clone, Debug)]
pub(crate) struct FamilyPieceEntry {
    pub(crate) def_key: IndexedDefKey,
    pub(crate) axes: Vec<PiecewiseDomain>,
    pub(crate) has_reducer: bool,
    pub(crate) exact_cover: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct FamilyTypeInfo {
    pub(crate) defs: Vec<DefId>,
    pub(crate) piece_morphs: Vec<TypeId>,
    pub(crate) piece_vals: Vec<TypeId>,
    pub(crate) morph_ty: TypeId,
    pub(crate) val_ty: TypeId,
    pub(crate) dirty: bool,
}

#[derive(Clone, Debug)]
pub(crate) enum GenUndo {
    PopFamilyPiece {
        key: FamilyScopeKey,
        pushed_scope: bool,
    },
    RestoreFamilyType {
        key: FamilyScopeKey,
        had_prev: bool,
        pushed_def: bool,
    },
}

/// Per-unit storage of checked generation loop plans, indexed-definition plans,
/// and active iterative worklist state (embedded inside [`crate::env::TypeEnv`]
/// and [`crate::env::TypedUnit`]).
#[derive(Clone, Debug)]
pub struct GenTable {
    /// Checked `loop` / `for` plans keyed by expression handle.
    pub loops: FastHashMap<ExprId, GenLoopPlan>,
    /// Checked `IndexedDef` plans keyed by statement or top-level declaration handle.
    pub indexed_defs: FastHashMap<IndexedDefKey, IndexedDefPlan>,
    /// Pre-interned `#skippedByBreak` atom type.
    pub skipped_by_break_ty: TypeId,
    /// Bound loop variable names (`loop_expr -> binding_sym`).
    pub(crate) loop_bindings: FastHashMap<ExprId, SymId>,
    /// Bound loop definition handles (`def_id -> loop_expr`) for `sim::len` / `sim::frames`.
    pub(crate) loop_def_plans: FastHashMap<DefId, ExprId>,
    /// Active `with bound(n)` facet expressions suppressing `E_GEN_UNBOUNDED_FRAMES` on inner `::frames`.
    pub(crate) bounded_frames_exprs: FastHashMap<ExprId, u64>,
    /// Active piecewise domains (per dimension axis) collected per lexical block (`None` = top-level) and family name.
    pub(crate) family_pieces: FastHashMap<FamilyScopeKey, Vec<FamilyPieceEntry>>,
    /// Per-scope ordered list of piecewise family names awaiting block-exit / unit-exit disjointness checks.
    pub(crate) scope_families: FastHashMap<Option<ExprId>, Vec<SymId>>,
    /// Published piecewise family `(defs, piece_morphs, morph_ty, val_ty)` per `(scope, family_name)`.
    pub(crate) family_types: FastHashMap<FamilyScopeKey, FamilyTypeInfo>,
    /// Families whose batched piecewise morphism join is pending materialization on read or scope exit.
    pub(crate) dirty_families: FastHashSet<FamilyScopeKey>,
    /// Undo log for `family_pieces` / `family_types` across speculative carrier-widening trials.
    pub(crate) trial_log: Vec<GenUndo>,
    /// Active lexical `Expr::Block` stack (`O(1)` push/pop) isolating block-local piecewise families.
    pub(crate) block_stack: Vec<ExprId>,
    /// Lazily populated flag indicating top-level `Decl::Bind` loop names were indexed.
    pub(crate) decl_loops_indexed: bool,
    /// Active enclosing loop stack (maintained iteratively, zero recursion).
    pub(crate) active_loops: Vec<ActiveLoopCtx>,
    /// Pending iterative continuation frames keyed by `check_expr_iter`'s `work.len()`.
    pub(crate) frames: Vec<GenFrame>,
    /// Speculative retry count consumed inside the current top-level loop nest.
    pub(crate) nested_loop_retries: usize,
}

impl GenTable {
    /// Creates an empty generation checking table with pre-interned `#skippedByBreak`.
    #[must_use]
    pub fn new(arena: &mut TypeArena, interner: &mut Interner) -> Self {
        let skipped_sym = interner.intern("skippedByBreak");
        let skipped_by_break_ty = arena.atom(skipped_sym);
        Self {
            loops: FastHashMap::default(),
            indexed_defs: FastHashMap::default(),
            skipped_by_break_ty,
            loop_bindings: FastHashMap::default(),
            loop_def_plans: FastHashMap::default(),
            bounded_frames_exprs: FastHashMap::default(),
            family_pieces: FastHashMap::default(),
            scope_families: FastHashMap::default(),
            family_types: FastHashMap::default(),
            dirty_families: FastHashSet::default(),
            trial_log: Vec::new(),
            block_stack: Vec::new(),
            decl_loops_indexed: false,
            active_loops: Vec::new(),
            frames: Vec::new(),
            nested_loop_retries: 0,
        }
    }

    pub(crate) fn current_block(&self) -> Option<ExprId> {
        self.block_stack.last().copied()
    }

    pub(crate) fn rollback_trial_log(&mut self, mark: usize) {
        for entry in self.trial_log.drain(mark..).rev() {
            match entry {
                GenUndo::PopFamilyPiece { key, pushed_scope } => {
                    if let Some(list) = self.family_pieces.get_mut(&key) {
                        let _ = list.pop();
                        if list.is_empty() {
                            self.family_pieces.remove(&key);
                        }
                    }
                    if pushed_scope && let Some(names) = self.scope_families.get_mut(&key.0) {
                        let _ = names.pop();
                        if names.is_empty() {
                            self.scope_families.remove(&key.0);
                        }
                    }
                }
                GenUndo::RestoreFamilyType {
                    key,
                    had_prev,
                    pushed_def,
                } => {
                    if !had_prev {
                        self.family_types.remove(&key);
                        self.dirty_families.remove(&key);
                    } else if let Some(info) = self.family_types.get_mut(&key) {
                        let _ = info.piece_morphs.pop();
                        let _ = info.piece_vals.pop();
                        if pushed_def {
                            let _ = info.defs.pop();
                        }
                        if info.piece_morphs.len() == 1
                            && let (Some(&m), Some(&v)) =
                                (info.piece_morphs.first(), info.piece_vals.first())
                        {
                            info.morph_ty = m;
                            info.val_ty = v;
                            info.dirty = false;
                            self.dirty_families.remove(&key);
                        } else {
                            info.dirty = true;
                            self.dirty_families.insert(key);
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rollback_trial_log_handles_missing_and_unpushed_def_edges() {
        let mut arena = TypeArena::new();
        let mut interner = Interner::new();
        let mut table = GenTable::new(&mut arena, &mut interner);
        let key = (None, interner.intern("fam"));
        let fam2 = (None, interner.intern("fam2"));
        let dummy_piece = FamilyPieceEntry {
            def_key: IndexedDefKey::Decl(zed_syntax::ast::DeclId(0)),
            axes: Vec::new(),
            has_reducer: false,
            exact_cover: true,
        };
        table
            .family_pieces
            .insert(key, vec![dummy_piece.clone(), dummy_piece]);
        table.scope_families.insert(None, vec![key.1, fam2.1]);
        table.family_types.insert(
            key,
            FamilyTypeInfo {
                defs: vec![DefId(0)],
                piece_morphs: vec![arena.int_ty, arena.bool_ty, arena.str_ty],
                piece_vals: vec![arena.int_ty, arena.bool_ty, arena.str_ty],
                morph_ty: arena.any,
                val_ty: arena.any,
                dirty: true,
            },
        );
        table.trial_log.push(GenUndo::PopFamilyPiece {
            key,
            pushed_scope: true,
        });
        table.trial_log.push(GenUndo::PopFamilyPiece {
            key,
            pushed_scope: false,
        });
        table.trial_log.push(GenUndo::PopFamilyPiece {
            key: fam2,
            pushed_scope: true,
        });
        table.trial_log.push(GenUndo::RestoreFamilyType {
            key: (None, interner.intern("missing")),
            had_prev: true,
            pushed_def: false,
        });
        table.trial_log.push(GenUndo::RestoreFamilyType {
            key,
            had_prev: true,
            pushed_def: true,
        });
        table.trial_log.push(GenUndo::RestoreFamilyType {
            key,
            had_prev: true,
            pushed_def: false,
        });
        table.trial_log.push(GenUndo::RestoreFamilyType {
            key: fam2,
            had_prev: false,
            pushed_def: false,
        });
        table.rollback_trial_log(0);
        assert!(!table.family_types[&key].dirty);
        assert_eq!(table.family_types[&key].morph_ty, arena.int_ty);
        assert!(!table.family_pieces.contains_key(&key));
        assert!(!table.scope_families.contains_key(&None));
    }
}
