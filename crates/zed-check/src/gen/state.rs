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
    pub(crate) while_stops: Vec<(StmtId, ExprId, Span)>,
    pub(crate) until_stops: Vec<(StmtId, ExprId, Span)>,
    pub(crate) loop_mark: TxMark,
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
    pub(crate) bound_keys: Vec<SymId>,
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
    pub(crate) family_pieces: FastHashMap<(Option<ExprId>, SymId), Vec<Vec<PiecewiseDomain>>>,
    /// Active lexical `Expr::Block` stack (`O(1)` push/pop) isolating block-local piecewise families.
    pub(crate) block_stack: Vec<ExprId>,
    /// Lazily populated flag indicating top-level `Decl::Bind` loop names were indexed.
    pub(crate) decl_loops_indexed: bool,
    /// Active enclosing loop stack (maintained iteratively, zero recursion).
    pub(crate) active_loops: Vec<ActiveLoopCtx>,
    /// Pending iterative continuation frames keyed by `check_expr_iter`'s `work.len()`.
    pub(crate) frames: Vec<GenFrame>,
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
            block_stack: Vec::new(),
            decl_loops_indexed: false,
            active_loops: Vec::new(),
            frames: Vec::new(),
        }
    }

    pub(crate) fn current_block(&self) -> Option<ExprId> {
        self.block_stack.last().copied()
    }
}
