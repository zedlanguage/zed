//! Acyclic generation, `loop`, `for`-with-stops, `IndexedDef`, `U_k` break-checkpoint,
//! Presburger `::len`, retention-window, and push-mode disjointness type checking
//! (`design/03-core-calculus-and-semantics/04-generations-and-recursion.md` §4.1–§4.4, §4.6).

#[path = "gen/boundary.rs"]
pub mod boundary;
#[path = "gen/boundary_expr.rs"]
pub mod boundary_expr;
#[path = "gen/bounds_prop.rs"]
pub(crate) mod bounds_prop;
#[path = "gen/bounds_prop_ext.rs"]
pub(crate) mod bounds_prop_ext;
#[path = "gen/checkpoint.rs"]
pub mod checkpoint;
#[path = "gen/disjoint.rs"]
pub mod disjoint;
#[path = "gen/disjoint_ast.rs"]
pub mod disjoint_ast;
#[path = "gen/disjoint_cross.rs"]
mod disjoint_cross;
#[path = "gen/dot_loop.rs"]
pub(crate) mod dot_loop;
#[path = "gen/facet_check.rs"]
mod facet_check;
#[path = "gen/flow.rs"]
pub mod flow;
#[path = "gen/flow_expr.rs"]
mod flow_expr;
#[path = "gen/for_check.rs"]
mod for_check;
#[path = "gen/indexed_bounds.rs"]
mod indexed_bounds;
#[path = "gen/indexed_check.rs"]
mod indexed_check;
#[path = "gen/loop_check.rs"]
mod loop_check;
#[path = "gen/loop_init.rs"]
mod loop_init;
pub(crate) use loop_init::widen_carrier_type;
#[path = "gen/loop_plan.rs"]
mod loop_plan;
#[path = "gen/must_assign.rs"]
mod must_assign;
#[path = "gen/presburger.rs"]
pub mod presburger;
#[path = "gen/retention.rs"]
pub mod retention;
#[path = "gen/single_write.rs"]
pub(crate) mod single_write;
#[path = "gen/state.rs"]
mod state;
#[path = "gen/widen.rs"]
mod widen;

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, StmtId};
use zed_types::TypeId;

use crate::env::{TypeEnv, TypedUnit};
use crate::infer::{CallableFrame, CheckInputs, CheckMode, Step};

pub use boundary::{
    Boundary1D, BoundaryCollision, BoundaryCoverageResult, BoundaryReadReason, MultiDimBoundary,
    MultiDimBoxCollision, MultiDimObligation, MultiDimRead, SelfRead1D, UncoveredRead1D,
    check_1d_boundary_collisions, check_1d_boundary_coverage, check_multi_dim_boundaries,
    check_multi_dim_boundary_collisions,
};
pub use boundary_expr::RelativeOffset;
pub use checkpoint::{
    BindingNodeInput, BreakCheckpointPlan, BreakDagInput, BreakNodeInput, CheckpointLevel,
    MustAssignResult, analyze_must_assign, compute_break_checkpoints,
};
pub use disjoint::{
    DisjointnessProof, ExclusiveArm, PiecewiseCollision, PiecewiseDomain,
    check_piecewise_disjointness,
};
pub use disjoint_ast::{NonKeyMutViolation, find_non_key_mut_calls};
pub use presburger::{ClosedFormLen, StepCountKind, StepCountPlan};
pub use retention::{
    BoundFacetValidation, FamilyRetentionMode, IndexedWavefrontPlan, RetentionWindow,
    infer_2d_family_retention, validate_bound_facet,
};
pub use state::GenTable;

use state::GenFrame;

/// Diagnostic code: illegal field or value read of an enclosing loop's own binding
/// inside its body (`walk.x`; only `walk::frames[...]` is legal inside `walk`).
pub const E_GEN_SELF_LOOP_FIELD: &str = "E_GEN_SELF_LOOP_FIELD";
/// Diagnostic code: reading a primed variable `x'` inside a pre-step `while` guard.
pub const E_GEN_PRIMED_READ: &str = "E_GEN_PRIMED_READ";
/// Diagnostic code: unprimed keyed push `x[k] <- e` inside a `loop` (repair: `x'[k] <- e`).
pub const E_GEN_UNPRIMED_LOOP_PUSH: &str = "E_GEN_UNPRIMED_LOOP_PUSH";
/// Diagnostic code: invalid `initial` scope, un-updated `initial` target, or `initial`
/// RHS reading generation variables, step-locals, or step index `t`.
pub const E_GEN_INITIAL_SCOPE: &str = "E_GEN_INITIAL_SCOPE";
/// Diagnostic code: `with carryForward` placed on a keyed `initial` statement.
pub const E_GEN_CARRY_FORWARD_KEYED: &str = "E_GEN_CARRY_FORWARD_KEYED";
/// Diagnostic code: duplicate or overlapping `(variable, negative frame index)` boundary.
pub const E_GEN_BOUNDARY_COLLISION: &str = "E_GEN_BOUNDARY_COLLISION";
/// Diagnostic code: recurrence generation variable left un-updated on a non-breaking path.
pub const E_GEN_UNUPDATED_RECURRENCE: &str = "E_GEN_UNUPDATED_RECURRENCE";
/// Diagnostic code: non-key-dependent `*.` mutating call inside a `for` or `IndexedDef`.
pub const E_GEN_NON_DISJOINT_MUT: &str = "E_GEN_NON_DISJOINT_MUT";
/// Diagnostic code: negative-offset self-read or implicit sentinel not covered by boundaries.
pub const E_GEN_MISSING_BOUNDARY: &str = "E_GEN_MISSING_BOUNDARY";
/// Diagnostic code: forbidden forward self-read (`frames[t + k]` or `a[i + k]`).
pub const E_GEN_FORWARD_READ: &str = "E_GEN_FORWARD_READ";
/// Diagnostic code: unbounded data-dependent lookback (`x[i - k[i]]`).
pub const E_GEN_UNBOUNDED_LOOKBACK: &str = "E_GEN_UNBOUNDED_LOOKBACK";
/// Diagnostic code: `while` or `until` guard pure type is not `bool`.
pub const E_GEN_GUARD_NOT_BOOL: &str = "E_GEN_GUARD_NOT_BOOL";
/// Diagnostic code: `break;`, `while`, or `until` outside `loop`/`for` or across a lambda/fn.
pub const E_GEN_BREAK_INVALID: &str = "E_GEN_BREAK_INVALID";
/// Diagnostic code: runtime `sim::frames` read on a loop without a proven step bound or `with bound(n)`.
pub const E_GEN_UNBOUNDED_FRAMES: &str = "E_GEN_UNBOUNDED_FRAMES";
/// Diagnostic code: invalid `with bound(n)` facet argument (negative, non-constant, or `overflow:`).
pub const E_GEN_INVALID_BOUND_FACET: &str = "E_GEN_INVALID_BOUND_FACET";
/// Diagnostic code: overlapping domains across piecewise `IndexedDef` or push-mode writers.
pub const E_GEN_PIECEWISE_COLLISION: &str = "E_GEN_PIECEWISE_COLLISION";

/// Execution timing of a loop stop guard (`design/03-04 §4.3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardPos {
    /// Pre-step `while` guard over frame `t - 1` and `t`.
    Before,
    /// Post-step `until` guard over frame `t - 1` and primed frame `t`.
    After,
}

/// Checked metadata for a single `while` or `until` guard.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardPlan {
    /// Guard timing position (`Before` for `while`, `After` for `until`).
    pub pos: GuardPos,
    /// Statement handle.
    pub stmt: StmtId,
    /// Guard condition expression.
    pub cond: ExprId,
    /// Extracted failure atoms bubbled into the loop result type (`never` if pure).
    pub bubbled_atoms: TypeId,
}

/// Checked plan for a single generation variable inside a `loop`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GenVarPlan {
    /// Unprimed base variable symbol.
    pub name: SymId,
    /// Committed un-skipped semantic type `T`.
    pub ty: TypeId,
    /// True when hidden from frames and loop result (neither base nor primed exposed).
    pub local: bool,
    /// True when exposed under its base field name `x` (`initial .x` or legacy non-`local`).
    pub expose_base: bool,
    /// Primed field symbol `x'` when exposed via top-level `.x' = ...;`.
    pub expose_primed: Option<SymId>,
    /// True when declared `with carryForward`.
    pub carry_forward: bool,
    /// True when implicit `x' = x` fallback is synthesized on un-updated paths.
    pub uses_carry_forward_fallback: bool,
    /// Inferred physical retention window (`0` = static in-place overwrite).
    pub retention: RetentionWindow,
}

/// Checked plan for a single top-level step-local binding inside a `loop`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepLocalPlan {
    /// Binding symbol name.
    pub name: SymId,
    /// Base binding type `T`.
    pub base_ty: TypeId,
    /// Frame field type (`T` if in `U_1` or no breaks, else `T | #skippedByBreak`).
    pub frame_ty: TypeId,
    /// Post-loop result field type (`frame_ty`, plus `| #outOfBounds` if `may_be_zero`).
    pub result_ty: TypeId,
    /// True when hidden from frames and loop result via `local`.
    pub local: bool,
    /// True when the binding lies in checkpoint closure `U_1`.
    pub in_u1: bool,
    /// True when the binding depends only on `t` and outer scope (no gen vars / frames).
    pub key_only: bool,
    /// True when eligible for parallel `fam` split (`key_only && statically_counted`).
    pub parallel_fam_eligible: bool,
}

/// Complete checked plan for a `loop` or `for` expression, consumed by `R4-01a/gen-zir`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenLoopPlan {
    /// Expression handle of the `loop` or `for`.
    pub expr: ExprId,
    /// True for `Expr::Loop`, false for `Expr::For`.
    pub is_loop: bool,
    /// Optional explicit step index symbol `t`.
    pub step_var: Option<SymId>,
    /// Optional enclosing binding name (e.g. `sim` in `sim = loop { ... }`).
    pub loop_name: Option<SymId>,
    /// Generation variable plans in first-seen order.
    pub gen_vars: Vec<GenVarPlan>,
    /// Top-level step-local plans in source order.
    pub step_locals: Vec<StepLocalPlan>,
    /// Checked `while` and `until` guard plans.
    pub guards: Vec<GuardPlan>,
    /// Deterministic `U_k` break-checkpoint plan.
    pub checkpoints: BreakCheckpointPlan,
    /// Presburger closed-form or runtime-tested step count plan.
    pub step_count: StepCountPlan,
    /// Synthesized frame record type (`sim::frames[t]`).
    pub frame_ty: TypeId,
    /// Synthesized post-loop value type (`sim`, including any bubbled guard atoms).
    pub result_ty: TypeId,
    /// Explicit runtime `with bound(n)` demanded by external `sim::frames` reads.
    pub demanded_bound: Option<u64>,
    /// Failure atoms bubbled from `while`/`until`/`where` guards (`never` if none).
    pub guard_atoms: TypeId,
}

/// Stable handle keying a checked [`IndexedDefPlan`] (statement or top-level decl).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IndexedDefKey {
    /// Block- or loop-local `Stmt::IndexedDef`.
    Stmt(StmtId),
    /// Top-level or annotated `Decl::IndexedDef`.
    Decl(DeclId),
}

/// Complete checked plan for an `IndexedDef` family equation, consumed by `R4-01a/gen-zir`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexedDefPlan {
    /// Family name symbol.
    pub name: SymId,
    /// True when declared `local`.
    pub local: bool,
    /// Dimensionality (number of bracketed index keys).
    pub dims: usize,
    /// Synthesized key domain type.
    pub key_ty: TypeId,
    /// Synthesized element value type.
    pub value_ty: TypeId,
    /// Synthesized morphism type (`key_ty -> value_ty`).
    pub morphism_ty: TypeId,
    /// 1D boundary coverage outcome (when `dims == 1`).
    pub boundary_1d: Option<BoundaryCoverageResult>,
    /// Multi-dimensional `#assertEmpty` obligations (when `dims >= 2`).
    pub multi_dim_obligations: Vec<MultiDimObligation>,
    /// Certified hyperplane wavefront normal and dependence vectors (when `dims >= 2`).
    pub wavefront: Option<IndexedWavefrontPlan>,
    /// Pairwise disjointness proof across all pieces targeting `name`.
    pub disjointness: DisjointnessProof,
}

impl TypedUnit {
    /// Returns the checked [`GenLoopPlan`] for `loop` or `for` expression `expr`, if any.
    #[must_use]
    pub fn gen_loop_plan(&self, expr: ExprId) -> Option<&GenLoopPlan> {
        self.gen_plans.loops.get(&expr)
    }

    /// Returns the checked [`IndexedDefPlan`] for statement or declaration `key`, if any.
    #[must_use]
    pub fn indexed_def_plan(&self, key: IndexedDefKey) -> Option<&IndexedDefPlan> {
        self.gen_plans.indexed_defs.get(&key)
    }

    /// Returns the complete [`GenTable`] recorded during unit checking.
    #[must_use]
    pub const fn gen_table(&self) -> &GenTable {
        &self.gen_plans
    }
}

/// Records the enclosing binding name `sim` when checking `sim = loop { ... };`.
pub(crate) fn note_bound_loop(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    val_expr: ExprId,
    stmt_span: Span,
) {
    if let [BindTarget::Name(sym)] = targets
        && matches!(inputs.ast.expr(val_expr), Some(Expr::Loop { .. }))
    {
        env.gen_plans.loop_bindings.insert(val_expr, *sym);
        if let Some(def_id) = env.binder_def(*sym, stmt_span) {
            env.gen_plans.loop_def_plans.insert(def_id, val_expr);
        }
    }
}

/// Attempts to enter iterative checking for generation AST expressions
/// (`Expr::Loop`, `Expr::For`, `Expr::ReadFacet`, `Expr::WithFacet`, `Expr::MutMethodCall`).
pub(crate) fn try_enter_gen_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    expr: &Expr,
    _mode: CheckMode,
    span: Span,
    work: &mut Vec<Step>,
) -> bool {
    match expr {
        Expr::Loop { step_var, body } => {
            loop_check::enter_loop_expr(env, inputs, id, *step_var, *body, span, work);
            true
        }
        Expr::For { gens, guard, body } => {
            for_check::enter_for_expr(env, inputs, id, gens, *guard, *body, span, work);
            true
        }
        Expr::ReadFacet { receiver, facet }
            if matches!(inputs.interner.resolve(*facet), Some("len" | "frames"))
                || facet_check::is_loop_facet_receiver(env, inputs, *receiver) =>
        {
            facet_check::enter_read_facet(env, inputs, id, *receiver, *facet, span, work);
            true
        }
        Expr::WithFacet { base, facet, args }
            if matches!(
                inputs.interner.resolve(*facet),
                Some("bound" | "mustConsume" | "onAbort")
            ) =>
        {
            facet_check::enter_with_facet(env, inputs, id, *base, *facet, args, span, work);
            true
        }
        Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => {
            facet_check::enter_mut_method_call(env, id, *receiver, *method, args, work);
            true
        }
        _ => false,
    }
}

/// Drains all ready [`GenFrame`] continuations above `frame_base` whose
/// `resume_at == work.len()`.
pub(crate) fn drain_ready_gen_frames(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &[CallableFrame],
    frame_base: usize,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    while env.gen_plans.frames.len() > frame_base
        && env
            .gen_plans
            .frames
            .last()
            .is_some_and(|frame| frame.resume_at() == work.len())
    {
        let Some(frame) = env.gen_plans.frames.pop() else {
            break;
        };
        match frame {
            GenFrame::AfterLoopInitials { state, .. } => {
                loop_check::finish_loop_initials(env, inputs, callables, *state, work, vals);
            }
            GenFrame::AfterLoopBody { state, .. } => {
                loop_check::finish_loop_body(env, inputs, *state, work, vals);
            }
            GenFrame::AfterForIters { state, .. } => {
                for_check::finish_for_iters(env, inputs, callables, *state, work, vals);
            }
            GenFrame::AfterForBody { state, .. } => {
                for_check::finish_for_body(env, inputs, *state, vals);
            }
            GenFrame::FinishReadFacet {
                id,
                receiver,
                facet,
                skip_recv_pop,
                span,
                ..
            } => {
                facet_check::finish_read_facet(
                    env,
                    inputs,
                    id,
                    receiver,
                    facet,
                    skip_recv_pop,
                    span,
                    vals,
                );
            }
            GenFrame::FinishWithFacet { id, args, .. } => {
                facet_check::finish_with_facet(env, id, &args, vals);
            }
            GenFrame::FinishMutMethodCall {
                id,
                method,
                arg_count,
                ..
            } => {
                facet_check::finish_mut_method_call(env, inputs, id, method, arg_count, vals);
            }
            GenFrame::AfterIndexedBoundaries { state, .. } => {
                indexed_check::finish_indexed_boundaries(env, inputs, *state, work, vals);
            }
            GenFrame::FinishIndexedDef {
                state,
                boundary_tys,
                ..
            } => {
                indexed_check::finish_indexed_def(env, inputs, *state, boundary_tys, work, vals);
            }
        }
    }
}

/// Handles generation-specific block statements (`Stmt::Initial`, `Stmt::While`,
/// `Stmt::Until`, `Stmt::Break`, `Stmt::IndexedDef`).
pub(crate) fn exec_gen_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    callables: &[CallableFrame],
    sid: StmtId,
    span: Span,
    work: &mut Vec<Step>,
) {
    facet_check::exec_gen_stmt(env, inputs, callables, sid, span, work);
}

/// Intercepts block-local `Stmt::Decl(Decl::IndexedDef)` (including annotated forms)
/// without modifying `infer_local_decl.rs`.
pub(crate) fn try_exec_local_gen_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    raw_decl_id: DeclId,
    stmt_span: Span,
    work: &mut Vec<Step>,
) -> bool {
    let mut did = raw_decl_id;
    while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(did) {
        did = *decl;
    }
    if matches!(inputs.ast.decl(did), Some(Decl::IndexedDef { .. })) {
        indexed_check::enter_decl_indexed_def(env, inputs, did, stmt_span, work);
        return true;
    }
    false
}

/// Post-pass invoked by `crate::check_unit` when `top_decls` contains any
/// top-level `Decl::IndexedDef` (`O(1)` early return when none are present).
pub(crate) fn check_top_level_indexed_defs(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
    source: Option<&str>,
) {
    indexed_check::check_top_level_indexed_defs(typed, ast, top_decls, resolved, interner, source);
}

/// Lazily indexes top-level `Decl::Bind { value: Expr::Loop { .. } }` loop binding
/// names once per checking session (`O(decls)` once, `O(1)` thereafter).
pub(crate) fn ensure_top_loop_bindings_indexed(env: &mut TypeEnv, inputs: &CheckInputs<'_>) {
    dot_loop::ensure_top_loop_bindings_indexed(env, inputs);
}

/// Materializes any pending dirty piecewise family type before reading `sym`.
pub(crate) fn materialize_dirty_family(env: &mut TypeEnv, sym: SymId) {
    indexed_check::materialize_dirty_family(env, sym);
}

/// Maintains active lexical block nesting in [`GenTable::block_stack`] and
/// flushes deferred piecewise family disjointness checks once at block exit.
pub(crate) fn track_block_step(env: &mut TypeEnv, inputs: &CheckInputs<'_>, step: &Step) {
    if let Step::EnterBlock { id, .. } = step {
        env.gen_plans.block_stack.push(*id);
    } else if let Step::FinishBlock { id, .. } = step {
        indexed_check::flush_scope_piecewise_families(env, inputs, Some(*id));
        let _ = env.gen_plans.block_stack.pop();
    }
}

pub(crate) fn emit_gen_error(env: &mut TypeEnv, code: &'static str, span: Span, msg: String) {
    env.push_diag(DiagDoc::error(code, span, msg));
}

pub(crate) fn emit_gen_error_with_note(
    env: &mut TypeEnv,
    code: &'static str,
    span: Span,
    msg: String,
    note: String,
) {
    let mut doc = DiagDoc::error(code, span, msg);
    doc.notes.push(note);
    env.push_diag(doc);
}
