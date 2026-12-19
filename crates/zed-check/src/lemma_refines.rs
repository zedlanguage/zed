//! Inline `S0`-erased `lemma(p)` assertions and relational `@refines(spec_fn, by: eps)`
//! tolerance specifications linking `@approx` fast kernels to exact strict-IEEE
//! reference specs (`RATTLE` cherry-pick).
//!
//! - `lemma(cond)` is typechecked as `(bool) -> ()`, verified statically by the surface
//!   obligation prover (or recorded for check/debug mode when open), rejected fail-closed
//!   when statically refuted or impure, and completely `S0`-erased (`0 B` / `0` instructions)
//!   during ZIR and kernel lowering so `--opt release` incurs zero runtime overhead.
//! - `@refines(spec_fn, by: eps)` validates placement, target spec purity/strictness,
//!   signature compatibility, `@approx` budget consistency, and relational error bounds
//!   against the exact reference oracle (`|fast(x) - spec(x)| <= eps`).

#![forbid(unsafe_code)]

mod num_eval;
mod refines_eval;
#[cfg(test)]
mod tests;

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Rat;
use zed_resolve::{DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Param};
use zed_types::{TypeId, is_subtype};
use zed_zir::{EdgeFact, ZirType};

use crate::TypedUnit;
use crate::calls::{CallSite, ResolvedCallArg};
use crate::cone_walk::walk_expr_preorder;
use crate::effects::is_builtin_void_sink_name;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KCallKind, KStep};
use crate::elab::lower_expr_step::{CallFinishKind, LowerStep, ZirLowerer};
use crate::env::TypeEnv;
use crate::erased::is_builtin_impure_name;
use crate::infer::CheckInputs;
use crate::obligations::SurfaceGrade;
use crate::obligations::surface_eval::{SurfaceEvalOutcome, eval_surface_obligation};

/// Wrong arity or named argument supplied to `lemma(cond)`.
pub const E_LEMMA_ARITY: &str = "E_LEMMA_ARITY";
/// Non-boolean condition supplied to `lemma(cond)`.
pub const E_LEMMA_NON_BOOL: &str = "E_LEMMA_NON_BOOL";
/// Impure / side-effecting expression inside `S0`-erased `lemma(cond)`.
pub const E_LEMMA_IMPURE: &str = "E_LEMMA_IMPURE";
/// `lemma(cond)` statically refuted as false.
pub const E_LEMMA_REFUTED: &str = "E_LEMMA_REFUTED";
/// `lemma(cond)` could not be statically discharged while `require_static_lemma` is set.
pub const E_LEMMA_UNPROVED: &str = "E_LEMMA_UNPROVED";

/// `@refines` placed in an unsupported position (must be on a function or method).
pub const E_REFINES_PLACEMENT: &str = "E_REFINES_PLACEMENT";
/// Missing, duplicate, unknown, or malformed `@refines(...)` arguments.
pub const E_REFINES_INVALID_ARGS: &str = "E_REFINES_INVALID_ARGS";
/// Negative, NaN, infinite, or non-constant tolerance in `@refines(..., by: eps)`.
pub const E_REFINES_INVALID_TOLERANCE: &str = "E_REFINES_INVALID_TOLERANCE";
/// Spec function named in `@refines(spec_fn, ...)` not found in the unit.
pub const E_REFINES_UNKNOWN_SPEC: &str = "E_REFINES_UNKNOWN_SPEC";
/// Function attempts to `@refines` itself.
pub const E_REFINES_SELF_REF: &str = "E_REFINES_SELF_REF";
/// Parameter count or numeric signature mismatch between fast kernel and reference spec.
pub const E_REFINES_SIGNATURE_MISMATCH: &str = "E_REFINES_SIGNATURE_MISMATCH";
/// Reference spec function in `@refines` is itself `@approx` or impure.
pub const E_REFINES_SPEC_NOT_STRICT: &str = "E_REFINES_SPEC_NOT_STRICT";
/// `@refines` used inside a `@cryptosafe` scope.
pub const E_REFINES_IN_CRYPTOSAFE: &str = "E_REFINES_IN_CRYPTOSAFE";
/// `@approx` budget on the fast function is looser than `@refines(..., by: eps)`.
pub const E_REFINES_BUDGET_CONFLICT: &str = "E_REFINES_BUDGET_CONFLICT";
/// Relational error bound `|fast(x) - spec(x)| <= eps` violated on a certified sample.
pub const E_REFINES_BOUND_VIOLATED: &str = "E_REFINES_BOUND_VIOLATED";

/// Checking mode controlling `S0` lemma enforcement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LemmaMode {
    /// Erase all verified lemmas to zero runtime instructions/bytes (`--opt release`).
    ReleaseErased,
    /// Check lemmas in debug/check mode before erasure.
    DebugCheck,
}

/// Static verification status for a single `lemma(cond)` site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LemmaStatus {
    /// Discharged statically by the surface obligation prover.
    DischargedStatic(SurfaceGrade),
    /// Pure and well-typed; verified in check/debug mode and erased in release.
    CheckModeVerified,
    /// Statically refuted with a concrete witness.
    Refuted(String),
    /// Rejected because the condition contains an impure / side-effecting call.
    Impure,
}

/// One checked `lemma(cond)` site recorded in [`LemmaRefinesReport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedLemmaSite {
    /// Call expression ID of `lemma(cond)`.
    pub expr: ExprId,
    /// Condition expression ID `cond`.
    pub cond: ExprId,
    /// Source span of the `lemma(...)` call.
    pub span: Span,
    /// Static verification outcome.
    pub status: LemmaStatus,
}

/// Parsed and validated `@refines(spec_fn, by: eps[, rel: rel_eps])` specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinesSpec {
    /// Name of the fast/approximate function carrying `@refines`.
    pub fast_fn: SymId,
    /// Name of the exact strict-IEEE reference function.
    pub spec_fn: SymId,
    /// Absolute tolerance bound `by: eps` (`>= 0`).
    pub abs_tol: Rat,
    /// Optional relative tolerance bound `rel: rel_eps` (`>= 0`).
    pub rel_tol: Option<Rat>,
    /// Span of the `@refines(...)` annotation.
    pub span: Span,
}

/// One checked `@refines` site recorded in [`LemmaRefinesReport`].
#[derive(Clone, Debug, PartialEq)]
pub struct CheckedRefinesSite {
    /// Validated relational specification.
    pub spec: RefinesSpec,
    /// Number of deterministic domain points certified against the reference oracle.
    pub samples_checked: usize,
    /// Maximum absolute error `|fast(x) - spec(x)|` observed across certified points.
    pub max_abs_err_f64: f64,
    /// Whether the relational error bound held across every certified point.
    pub verified: bool,
}

/// Configuration for [`check_unit_lemma_refines_with_config`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LemmaRefinesConfig {
    /// Erasure/verification mode (`ReleaseErased` or `DebugCheck`).
    pub mode: LemmaMode,
    /// When `true`, emit [`E_LEMMA_UNPROVED`] for lemmas not statically discharged.
    pub require_static_lemma: bool,
}

impl Default for LemmaRefinesConfig {
    fn default() -> Self {
        Self {
            mode: LemmaMode::ReleaseErased,
            require_static_lemma: false,
        }
    }
}

/// Unit-wide report produced by [`check_unit_lemma_refines`].
#[derive(Clone, Debug, Default)]
pub struct LemmaRefinesReport {
    /// All checked `lemma(cond)` sites in the unit.
    pub lemmas: Vec<CheckedLemmaSite>,
    /// All checked `@refines(...)` sites in the unit.
    pub refines: Vec<CheckedRefinesSite>,
    /// Diagnostics emitted during lemma and `@refines` checking.
    pub diags: Vec<DiagDoc>,
}

/// Typechecks a prelude/builtin `lemma(cond)` call as `(bool) -> ()`.
pub(crate) fn try_check_lemma_call(
    env: &mut TypeEnv,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> TypeId {
    if args.len() != 1 || args[0].label.is_some() {
        env.diags.push(DiagDoc::error(
            E_LEMMA_ARITY,
            site.span,
            "`lemma(cond)` requires exactly one positional `bool` argument",
        ));
        return env.arena.unit;
    }
    if !is_subtype(&env.arena, args[0].ty, env.arena.bool_ty).unwrap_or(false) {
        env.diags.push(DiagDoc::error(
            E_LEMMA_NON_BOOL,
            args[0].span,
            "`lemma(cond)` condition must have type `bool`",
        ));
    }
    env.arena.unit
}

/// Returns `true` iff `callee` is a prelude/unresolved call to `lemma`.
#[must_use]
pub(crate) fn is_erased_lemma_callee(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    callee: ExprId,
) -> bool {
    let Some(Expr::Name(sym)) = ast.expr(callee) else {
        return false;
    };
    if interner.resolve(*sym) != Some("lemma") {
        return false;
    }
    match resolved.expr_resolution(callee) {
        None | Some(Resolution::Error) => true,
        Some(Resolution::Single(def_id)) => resolved
            .def(*def_id)
            .is_some_and(|d| matches!(d.kind, DefKind::Prelude { .. })),
        _ => false,
    }
}

/// Schedules `S0`-erased ZIR lowering for `lemma(cond)` (`arg_count: 0`, zero runtime cost).
pub(crate) fn try_enter_lemma_zir(
    ctx: &ZirLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Option<Result<(), ElabError>> {
    if !is_erased_lemma_callee(ctx.ast, ctx.resolved, ctx.interner, callee) {
        return None;
    }
    work.push(LowerStep::FinishCall {
        call_id,
        kind: CallFinishKind::ErasedLemma,
        arg_count: 0,
        ret_fact: EdgeFact::typed(ZirType::Unit),
        span,
    });
    Some(Ok(()))
}

/// Schedules `S0`-erased `zed-kernel` lowering for `lemma(cond)` (`Term::Lit(Value::Unit)`).
pub(crate) fn try_enter_lemma_kernel(
    ctx: &KernelLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    span: Span,
    work: &mut Vec<KStep>,
) -> Option<Result<(), ElabError>> {
    if !is_erased_lemma_callee(ctx.ast, ctx.resolved, ctx.interner, callee) {
        return None;
    }
    work.push(KStep::FinishCall {
        call_id,
        kind: KCallKind::ErasedLemma,
        arg_count: 0,
        span,
    });
    Some(Ok(()))
}

/// Checks every `lemma(cond)` and `@refines(...)` site in a unit with default config.
#[must_use]
pub fn check_unit_lemma_refines(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> LemmaRefinesReport {
    check_unit_lemma_refines_with_config(
        ast,
        top_decls,
        resolved,
        typed,
        interner,
        LemmaRefinesConfig::default(),
    )
}

/// Checks every `lemma(cond)` and `@refines(...)` site in a unit (`O(V + E)`, iterative).
#[must_use]
pub fn check_unit_lemma_refines_with_config(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    cfg: LemmaRefinesConfig,
) -> LemmaRefinesReport {
    let mut report = LemmaRefinesReport::default();
    if interner.get("lemma").is_some() {
        check_unit_lemmas(ast, top_decls, resolved, interner, cfg, &mut report);
    }
    if interner.get("refines").is_some() {
        refines_eval::check_unit_refines(ast, top_decls, typed, interner, &mut report);
    }
    report
}

/// Collects and verifies all `lemma(cond)` sites across top-level declarations.
fn check_unit_lemmas(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    cfg: LemmaRefinesConfig,
    report: &mut LemmaRefinesReport,
) {
    let mut work: Vec<DeclId> = top_decls.to_vec();
    while let Some(did) = work.pop() {
        let Some(decl) = ast.decl(did) else {
            continue;
        };
        match decl {
            Decl::Annotated { decl: inner, .. } => work.push(*inner),
            Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
                scan_expr_for_lemmas(ast, *body, params, resolved, interner, cfg, report);
            }
            Decl::Bind { value, .. } | Decl::Push { value, .. } => {
                scan_expr_for_lemmas(ast, *value, &[], resolved, interner, cfg, report);
            }
            Decl::Expr(expr) => {
                scan_expr_for_lemmas(ast, *expr, &[], resolved, interner, cfg, report);
            }
            _ => {}
        }
    }
}

/// Iteratively walks `root` to find and verify every `lemma(cond)` call.
fn scan_expr_for_lemmas(
    ast: &AstArena,
    root: ExprId,
    params: &[Param],
    resolved: &ResolvedUnit,
    interner: &Interner,
    cfg: LemmaRefinesConfig,
    report: &mut LemmaRefinesReport,
) {
    walk_expr_preorder(ast, root, &mut |eid| {
        if let Some(Expr::Call { callee, args }) = ast.expr(eid)
            && is_erased_lemma_callee(ast, resolved, interner, *callee)
            && args.len() == 1
            && args[0].label.is_none()
            && let Some(cond) = args[0].value
        {
            let span = ast.expr_span(eid).unwrap_or(Span::new(
                zed_span::FileId(0),
                zed_span::BytePos(0),
                zed_span::BytePos(0),
            ));
            verify_lemma_site(
                ast, eid, cond, span, params, resolved, interner, cfg, report,
            );
        }
        true
    });
}

/// Verifies purity and discharges `lemma(cond)` statically or records check-mode status.
#[expect(
    clippy::too_many_arguments,
    reason = "internal AST check threads arena, interner, and report"
)]
fn verify_lemma_site(
    ast: &AstArena,
    call_id: ExprId,
    cond: ExprId,
    span: Span,
    params: &[Param],
    resolved: &ResolvedUnit,
    interner: &Interner,
    cfg: LemmaRefinesConfig,
    report: &mut LemmaRefinesReport,
) {
    if expr_has_impure_call(ast, cond, resolved, interner) {
        report.diags.push(DiagDoc::error(
            E_LEMMA_IMPURE,
            span,
            "`lemma(cond)` must be pure (`S0`-erasable) with no external or port effects",
        ));
        report.lemmas.push(CheckedLemmaSite {
            expr: call_id,
            cond,
            span,
            status: LemmaStatus::Impure,
        });
        return;
    }
    let status = match eval_surface_obligation(ast, cond, params, interner) {
        SurfaceEvalOutcome::Proved(grade) => LemmaStatus::DischargedStatic(grade),
        SurfaceEvalOutcome::Refuted { witness } => {
            report.diags.push(DiagDoc::error(
                E_LEMMA_REFUTED,
                span,
                format!("`lemma` assertion statically refuted: {witness}"),
            ));
            LemmaStatus::Refuted(witness)
        }
        SurfaceEvalOutcome::Open => {
            if cfg.require_static_lemma {
                report.diags.push(DiagDoc::error(
                    E_LEMMA_UNPROVED,
                    span,
                    "`lemma` assertion could not be statically discharged",
                ));
            }
            LemmaStatus::CheckModeVerified
        }
    };
    report.lemmas.push(CheckedLemmaSite {
        expr: call_id,
        cond,
        span,
        status,
    });
}

/// Returns `true` iff `root` contains any impure builtin, port push/emit, or sink call.
pub(crate) fn expr_has_impure_call(
    ast: &AstArena,
    root: ExprId,
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> bool {
    let mut impure = false;
    walk_expr_preorder(ast, root, &mut |eid| {
        if impure {
            return false;
        }
        if let Some(Expr::Call { callee, .. }) = ast.expr(eid)
            && let Some(Expr::Name(sym)) = ast.expr(*callee)
            && let Some(name) = interner.resolve(*sym)
            && matches!(
                resolved.expr_resolution(*callee),
                None | Some(Resolution::Error) | Some(Resolution::Single(_))
            )
            && (is_builtin_impure_name(interner, *sym) || is_builtin_void_sink_name(name))
        {
            impure = true;
            return false;
        }
        true
    });
    impure
}

/// Helper used by `calls_builtin.rs` when checking `lemma(...)` directly.
pub(crate) fn try_check_lemma_builtin(
    env: &mut TypeEnv,
    _inputs: &CheckInputs<'_>,
    site: CallSite,
    cname: &str,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    (cname == "lemma").then(|| try_check_lemma_call(env, site, args))
}

/// Builds a map of top-level function declarations indexed by `SymId` (used by `refines_eval`).
pub(crate) fn collect_top_fn_map(
    ast: &AstArena,
    top_decls: &[DeclId],
) -> FastHashMap<SymId, DeclId> {
    let mut map = FastHashMap::default();
    for &did in top_decls {
        let mut cur = did;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
            cur = *decl;
        }
        if let Some(Decl::Function { name, .. } | Decl::Method { name, .. }) = ast.decl(cur) {
            map.insert(*name, did);
        }
    }
    map
}
