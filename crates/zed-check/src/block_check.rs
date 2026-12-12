//! Uniform four-form block value & effect checking (`design/03-02 §2.1`,
//! `design/03-04 §4.4`, `design/03-06 §6.1`, `design/04-03 §1.3`).
//!
//! Enforces Forms 0–3 across bare blocks, `if`/`else`, nested `if..else` trees,
//! one-armed `if`, `match` arms, braced functions/methods/lambdas, `loop`
//! bodies, and `for` bodies, coupled with compiler-inferred `readsExternal` /
//! `writesExternal` facts in [`crate::effects`].

#![forbid(unsafe_code)]

mod analyze;
mod branches;
pub(crate) mod destruct;
mod diags;
mod dot_assign;
mod dot_diags;
mod post;
mod prepass;
mod sinks;
mod unused_val;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, Expr, ExprId, LoopSyntaxSummary, Stmt, SyntaxMode, primed_base_name,
};
use zed_types::TypeId;

use crate::cone_walk::walk_expr_preorder;
use crate::env::{TypeEnv, TypedUnit};
use crate::gen_check::GenLoopPlan;

pub(crate) use self::analyze::finish_uniform_block;
pub(crate) use self::branches::{
    LoopUniformInput, check_if_uniform_branches, check_match_uniform_branches, finish_for_uniform,
    finish_loop_uniform,
};
pub(crate) use self::destruct::{finish_bind_stmt, note_bind_stmt, note_decl_bind};
pub(crate) use self::dot_assign::stmt_non_log_expr;
pub(crate) use self::dot_assign::unwrap_annotated;
pub(crate) use self::post::verify_unit_uniform_blocks;
pub(crate) use self::prepass::precollect_empty_callables;

/// Returns `true` iff `ast` was parsed under default-local / dot-exposed
/// block polarity ([`SyntaxMode::DotAssign`]), activating `R9-04` semantics.
#[must_use]
pub fn dot_assign_active(ast: &AstArena) -> bool {
    ast.syntax_mode() == SyntaxMode::DotAssign
}

/// Pre-registers Form 0 (effect-only) callables during staged header seeding.
pub fn seed_staged_empty_callables(
    env: &mut crate::env::TypeEnv,
    inputs: &crate::CheckInputs<'_>,
    top_decls: &[zed_syntax::ast::DeclId],
) {
    crate::remap::collect_unit_remap_annots(
        env,
        inputs.ast,
        top_decls,
        inputs.resolved,
        inputs.interner,
    );
    precollect_empty_callables(env, inputs.ast, top_decls, inputs.resolved, inputs.interner);
}

/// Validates uniform four-form branch rules on a DAG-split `Expr::If` join node
/// and propagates its classified [`BlockForm`] and diverging status onto every
/// enclosing trivial wrapper block.
pub fn finalize_staged_if_uniform(
    env: &mut crate::env::TypeEnv,
    inputs: &crate::CheckInputs<'_>,
    if_expr: ExprId,
    then_branch: ExprId,
    else_branch: Option<ExprId>,
    wrapper_blocks: &[ExprId],
    pruned: Option<bool>,
) {
    let cond = match inputs.ast.expr(if_expr) {
        Some(zed_syntax::ast::Expr::If { cond, .. }) => Some(*cond),
        _ => None,
    };
    match pruned {
        Some(false) => env.effects.dead_branches.record_dead_branch(
            then_branch,
            crate::effects::DeadBranchReason::IfConditionPruned,
            cond,
        ),
        Some(true) => {
            if let Some(eb) = else_branch {
                env.effects.dead_branches.record_dead_branch(
                    eb,
                    crate::effects::DeadBranchReason::IfConditionPruned,
                    cond,
                );
            }
        }
        None => {}
    }
    check_if_uniform_branches(
        env,
        inputs,
        if_expr,
        then_branch,
        else_branch,
        matches!(pruned, Some(false)),
        matches!(pruned, Some(true)),
    );
    let form = env.blocks.expr_branch_form_in(inputs.ast, if_expr);
    for &blk in wrapper_blocks {
        env.blocks.block_forms.insert(blk, form.clone());
    }
    if env.blocks.diverging_exprs.contains(&if_expr) {
        for &blk in wrapper_blocks {
            env.blocks.diverging_exprs.insert(blk);
        }
    }
}

/// Runs unit-wide external effect inference and post-effect Form 0 validation
/// (`E_DEAD_EFFECTLESS_BLOCK`, `E_EMPTY_BLOCK_VALUE`, `main()` exit-0) for
/// staged compilation passes.
pub fn finalize_staged_unit_uniform_blocks(
    env: &mut crate::env::TypeEnv,
    inputs: &crate::CheckInputs<'_>,
    top_decls: &[zed_syntax::ast::DeclId],
) {
    crate::effects::infer_unit_effects(
        env,
        inputs.ast,
        top_decls,
        inputs.resolved,
        inputs.interner,
    );
    verify_unit_uniform_blocks(
        env,
        inputs.ast,
        top_decls,
        inputs.resolved,
        inputs.interner,
        inputs.source,
    );
}

/// Form 0 block or Form 0 conditional/call used in a value-requiring position.
pub const E_EMPTY_BLOCK_VALUE: &str = "E_EMPTY_BLOCK_VALUE";
/// Explicit Form 0 block lacks `writesExternal` or enclosing loop/stream effect.
pub const E_DEAD_EFFECTLESS_BLOCK: &str = "E_DEAD_EFFECTLESS_BLOCK";
/// Block contains two or more bare (non-assignment) expressions.
pub const E_MULTIPLE_BARE_EXPRESSIONS: &str = "E_MULTIPLE_BARE_EXPRESSIONS";
/// Block mixes non-`local` value bindings with a bare (non-assignment) expression.
pub const E_UNMASKED_BLOCK_BINDING: &str = "E_UNMASKED_BLOCK_BINDING";
/// Conditional (`if`/`else`, one-armed `if`, `match`) branches disagree on block shape.
pub const E_BRANCH_SHAPE_MISMATCH: &str = "E_BRANCH_SHAPE_MISMATCH";
/// Form 2 exposed-bindings branches disagree on their non-`local` field set.
pub const E_BRANCH_BINDING_MISMATCH: &str = "E_BRANCH_BINDING_MISMATCH";

/// Configuration for [`crate::check_unit_with_config`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckConfig {
    /// Enforces the normative four-form block value/effect rules (`design/03-02 §2.1`).
    ///
    /// Enabled by default via [`CheckConfig::default()`] (`CheckConfig::DOT_ASSIGN`).
    pub enforce_uniform_blocks: bool,
    /// Parses source-level entry points under [`SyntaxMode::DotAssign`]
    /// (default-local bare bindings, dot-exposed `.x` block fields).
    ///
    /// Enabled by default via [`CheckConfig::default()`] (`CheckConfig::DOT_ASSIGN`).
    /// The new block semantics activate whenever the checked [`AstArena`]
    /// records [`SyntaxMode::DotAssign`] (see [`dot_assign_active`]).
    pub dot_assign: bool,
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self::DOT_ASSIGN
    }
}

impl CheckConfig {
    /// Legacy-polarity strict configuration enabling uniform four-form block checking.
    pub const UNIFORM_BLOCKS: Self = Self {
        enforce_uniform_blocks: true,
        dot_assign: false,
    };

    /// Explicit opt-out configuration disabling uniform four-form block checking.
    pub const LEGACY_BLOCKS: Self = Self {
        enforce_uniform_blocks: false,
        dot_assign: false,
    };

    /// Uniform four-form checking under default-local / dot-exposed block
    /// polarity (`R9-04`), paired with [`SyntaxMode::DotAssign`].
    pub const DOT_ASSIGN: Self = Self {
        enforce_uniform_blocks: true,
        dot_assign: true,
    };

    /// Returns the [`SyntaxMode`] used by source-level entry points.
    #[must_use]
    pub const fn syntax_mode(self) -> SyntaxMode {
        if self.dot_assign {
            SyntaxMode::DotAssign
        } else {
            SyntaxMode::Legacy
        }
    }
}

/// External value classification of a block or conditional expression under
/// `design/03-02 §2.1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlockForm {
    /// Form 0 — Functionally empty (effect-only) block producing no value.
    Empty,
    /// Form 1 — Bare-expression block (zero assignments + one bare expression).
    BareExpr,
    /// Form 2 — Exposed-bindings closed structural record block (sorted field names).
    ExposedRecord(Vec<SymId>),
    /// Form 3 — Masked `local` helper bindings + one bare expression.
    MaskedBareExpr,
}

/// Coarse external shape compared across branches of `if`/`else` and `match`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BranchShape {
    /// Form 0 (effect-only, produces no value).
    Empty,
    /// Form 1 or Form 3 (evaluates to a single bare expression value).
    BareExpr,
    /// Form 2 (evaluates to a closed structural record of exposed bindings).
    ExposedRecord,
}

impl BranchShape {
    /// Human-readable description used in `E_BRANCH_SHAPE_MISMATCH` diagnostics.
    #[must_use]
    pub const fn describe(self) -> &'static str {
        match self {
            Self::Empty => "functionally empty (Form 0)",
            Self::BareExpr => "a bare-expression value (Form 1/3)",
            Self::ExposedRecord => "an exposed-bindings record (Form 2)",
        }
    }
}

impl BlockForm {
    /// Projects this [`BlockForm`] onto its coarse [`BranchShape`].
    #[must_use]
    pub const fn branch_shape(&self) -> BranchShape {
        match self {
            Self::Empty => BranchShape::Empty,
            Self::BareExpr | Self::MaskedBareExpr => BranchShape::BareExpr,
            Self::ExposedRecord(_) => BranchShape::ExposedRecord,
        }
    }
}

/// Deferred post-effect validation record for an explicit Form 0 block.
#[derive(Clone, Debug)]
pub(crate) struct EmptyBlockCheck {
    pub(crate) expr: ExprId,
    pub(crate) span: Span,
    pub(crate) has_loop_or_stream_effect: bool,
    pub(crate) is_else_branch_with_if_end: Option<Span>,
    pub(crate) is_main_body: bool,
}

/// Unit-wide four-form block classification table stored on [`crate::TypeEnv`]
/// and exposed immutably via [`TypedUnit`].
#[derive(Clone, Debug, Default)]
pub struct BlockTable {
    /// Classified [`BlockForm`] for every checked block, conditional, and loop.
    pub block_forms: FastHashMap<ExprId, BlockForm>,
    /// Callable definitions whose body is Form 0 (effect-only, produces no value).
    pub empty_defs: FastHashSet<DefId>,
    pub(crate) deferred_empty_blocks: FastHashMap<ExprId, EmptyBlockCheck>,
    pub(crate) loop_body_exprs: FastHashSet<ExprId>,
    pub(crate) diverging_exprs: FastHashSet<ExprId>,
    pub(crate) dot_unbound_reported: FastHashSet<ExprId>,
    pub(crate) record_destructs: FastHashMap<Span, Vec<SymId>>,
    pub(crate) in_interface_law: bool,
}

impl BlockTable {
    /// Returns the classified [`BlockForm`] of `expr`, if recorded.
    #[must_use]
    pub fn block_form(&self, expr: ExprId) -> Option<&BlockForm> {
        self.block_forms.get(&expr)
    }

    /// Returns `true` iff `expr` is classified as Form 0 (`BlockForm::Empty`).
    #[must_use]
    pub fn is_empty_form(&self, expr: ExprId) -> bool {
        matches!(self.block_forms.get(&expr), Some(BlockForm::Empty))
    }

    /// Resolves the [`BlockForm`] of any branch expression (non-blocks default
    /// to [`BlockForm::BareExpr`]).
    #[must_use]
    pub fn expr_branch_form(&self, expr: ExprId) -> BlockForm {
        self.block_forms
            .get(&expr)
            .cloned()
            .unwrap_or(BlockForm::BareExpr)
    }

    /// Resolves the [`BlockForm`] of `expr`, transparently unwrapping
    /// `Expr::Annotated` wrappers (`design/03-05b §4.1(1)`).
    #[must_use]
    pub fn expr_branch_form_in(&self, ast: &AstArena, expr: ExprId) -> BlockForm {
        self.expr_branch_form(dot_assign::unwrap_annotated(ast, expr))
    }
}

impl TypedUnit {
    /// Returns the four-form [`BlockForm`] inferred for `expr` (when checked
    /// with [`CheckConfig::enforce_uniform_blocks`]).
    #[must_use]
    pub fn block_form(&self, expr: ExprId) -> Option<&BlockForm> {
        self.blocks.block_form(expr)
    }
}

/// Result type of a Form 1 / Form 3 `loop` bare expression (`design/03-04
/// §4.1`, `§4.3`). A bare expression that reads a step-local, the step index,
/// or the loop's own name — or carries per-step loop control/mutation at loop
/// depth 0 (`BareEvalSite::PerStepInStep`) — has no value when no step ran and
/// is not computed when `break;` ends the final step; lowering yields
/// `#outOfBounds` and `#skippedByBreak` there, so the type carries the same
/// atoms. Returns `bare_ty` unchanged for any other bare expression. `O(|bare|)`.
fn widen_step_dependent_bare(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &zed_intern::Interner,
    summary: &LoopSyntaxSummary,
    plan: &GenLoopPlan,
    bare: ExprId,
    bare_ty: TypeId,
) -> TypeId {
    let may_zero = plan.step_count.may_be_zero;
    let has_breaks = !plan.checkpoints.break_levels.is_empty();
    if !(may_zero || has_breaks) || !bare_reads_step(ast, interner, summary, plan, bare) {
        return bare_ty;
    }
    let mut parts = vec![bare_ty];
    if may_zero {
        parts.push(env.out_of_bounds_ty);
    }
    if has_breaks {
        parts.push(env.gen_plans.skipped_by_break_ty);
    }
    env.arena.union(parts)
}

/// True iff `bare` mentions a step-local, the step index, or the loop's own
/// name (directly or via punned call argument / record field), or performs
/// depth-0 loop mutation/control (`MutMethodCall`, `break`, `push`, `emit`,
/// `return`, primed bind) matching `classify_bare_eval_site`. Conservative by
/// symbol name so a nested rebinding only widens, never narrows.
fn bare_reads_step(
    ast: &AstArena,
    interner: &zed_intern::Interner,
    summary: &LoopSyntaxSummary,
    plan: &GenLoopPlan,
    bare: ExprId,
) -> bool {
    let mut names: FastHashSet<SymId> = summary.step_locals.iter().map(|sl| sl.name).collect();
    names.extend(plan.step_var);
    names.extend(plan.loop_name);
    let mut work: Vec<(ExprId, u32, u32)> = vec![(bare, 0, 0)];
    let mut fn_roots: FastHashSet<ExprId> = FastHashSet::default();
    let mut hit = false;
    while !hit && let Some((root, loop_d, fn_d)) = work.pop() {
        walk_expr_preorder(ast, root, |eid| {
            if eid != root && fn_roots.remove(&eid) {
                work.push((eid, loop_d, fn_d + 1));
                return false;
            }
            hit = hit
                || expr_is_step_dependent(ast, interner, &names, eid, loop_d, fn_d, &mut fn_roots);
            if hit {
                return false;
            }
            defer_bare_nested_scope(ast, eid, loop_d, fn_d, &mut work)
        });
    }
    hit
}

fn has_step_pun_arg(args: &[zed_syntax::ast::CallArg], names: &FastHashSet<SymId>) -> bool {
    args.iter()
        .any(|a| a.value.is_none() && a.label.is_some_and(|l| names.contains(&l)))
}

fn expr_is_step_dependent(
    ast: &AstArena,
    interner: &zed_intern::Interner,
    names: &FastHashSet<SymId>,
    eid: ExprId,
    loop_d: u32,
    fn_d: u32,
    fn_roots: &mut FastHashSet<ExprId>,
) -> bool {
    match ast.expr(eid) {
        Some(Expr::Name(sym)) => names.contains(sym),
        Some(Expr::MutMethodCall { args, .. }) => loop_d == 0 || has_step_pun_arg(args, names),
        Some(
            Expr::Call { args, .. } | Expr::MethodCall { args, .. } | Expr::WithFacet { args, .. },
        ) => has_step_pun_arg(args, names),
        Some(Expr::Record(fields)) => fields
            .iter()
            .any(|rf| rf.value.is_none() && names.contains(&rf.name)),
        Some(Expr::Block { stmts, .. }) => {
            block_has_step_taint(ast, interner, stmts, loop_d, fn_d, fn_roots)
        }
        _ => false,
    }
}

fn block_has_step_taint(
    ast: &AstArena,
    interner: &zed_intern::Interner,
    stmts: &[zed_syntax::ast::StmtId],
    loop_d: u32,
    fn_d: u32,
    fn_roots: &mut FastHashSet<ExprId>,
) -> bool {
    let has_primed = |ts: &[BindTarget]| {
        ts.iter()
            .any(|t| matches!(t, BindTarget::Name(s) if primed_base_name(interner, *s).is_some()))
    };
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::Break | Stmt::Push { .. } | Stmt::Emit { .. }) if loop_d == 0 => {
                return true;
            }
            Some(Stmt::Return(_)) if fn_d == 0 => return true,
            Some(Stmt::Bind { targets, .. }) if loop_d == 0 && has_primed(targets) => return true,
            Some(Stmt::Decl(did)) => match ast.decl(crate::elab::unwrap_annotated(ast, *did)) {
                Some(Decl::Push { .. }) if loop_d == 0 => return true,
                Some(Decl::Bind { targets, .. }) if loop_d == 0 && has_primed(targets) => {
                    return true;
                }
                Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
                    fn_roots.insert(*body);
                    for p in params {
                        if let Some(d) = p.default {
                            fn_roots.insert(d);
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    false
}

fn defer_bare_nested_scope(
    ast: &AstArena,
    eid: ExprId,
    loop_d: u32,
    fn_d: u32,
    work: &mut Vec<(ExprId, u32, u32)>,
) -> bool {
    match ast.expr(eid) {
        Some(Expr::Loop { body, .. }) => {
            work.push((*body, loop_d + 1, fn_d));
            false
        }
        Some(Expr::For { gens, guard, body }) => {
            work.push((*body, loop_d + 1, fn_d));
            if let Some(g) = *guard {
                work.push((g, loop_d + 1, fn_d));
            }
            for g in gens.iter().rev() {
                work.push((g.iter, loop_d, fn_d));
            }
            false
        }
        Some(Expr::Lambda { params, body }) => {
            work.push((*body, loop_d, fn_d + 1));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    work.push((d, loop_d, fn_d + 1));
                }
            }
            false
        }
        _ => true,
    }
}
