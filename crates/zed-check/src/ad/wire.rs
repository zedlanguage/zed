//! Surface type-checking and call-plan recording for automatic differentiation
//! (`jvp`, `vjp`, `grad`, `gradient`, `hvp`), symbolic differentiation and
//! simplification (`diff`, `derivative`, `simplify`, `expand`), and polymorphic
//! numeric `abs` / `min` / `max` (`R6-02b`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_types::{TypeId, TypeNode};
use zed_zir::ZirLayout;

use crate::calls::{CallSite, ResolvedCallArg};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::wire_rules::{
    check_grad_surface, check_hvp_surface, check_jvp_surface, check_sym_surface, check_vjp_surface,
    target_calls_kink_prim,
};
use super::{E_AD_ARITY_MISMATCH, E_AD_NON_DIFFERENTIABLE_CALLEE};

/// Permanent diagnostic code for symbolic `simplify`/`expand` on floats without `laws: #reals`.
pub const E_SYM_FLOAT_LAWS: &str = "E_SYM_FLOAT_LAWS";

/// Static shape & layout specialization metadata recorded at a `matmul` call site (`R6-02a`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinalgCallSite {
    /// Static row count `M` of left operand `A`.
    pub m: Option<usize>,
    /// Static contraction dimension `K`.
    pub k: Option<usize>,
    /// Static column count `N` of right operand `B`.
    pub n: Option<usize>,
    /// Optional verified `with layout(...)` descriptor (including GF(2) XOR swizzle).
    pub layout: Option<ZirLayout>,
}

/// Surface AD or symbolic transform operator kind (`R6-02b`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AdSurfaceKind {
    /// Forward-mode `jvp`.
    Jvp,
    /// Reverse-mode `vjp`.
    Vjp,
    /// Reverse-mode scalar `grad` / `gradient`.
    Grad,
    /// Forward-over-reverse Hessian-vector product `hvp`.
    Hvp,
    /// Symbolic derivative `diff` / `derivative`.
    SymDiff,
    /// Symbolic algebraic simplification `simplify`.
    SymSimplify,
    /// Symbolic polynomial expansion `expand`.
    SymExpand,
}

impl AdSurfaceKind {
    /// Returns `true` for symbolic algebra operators (`diff`/`derivative`/`simplify`/`expand`).
    #[must_use]
    pub const fn is_symbolic(self) -> bool {
        matches!(self, Self::SymDiff | Self::SymSimplify | Self::SymExpand)
    }

    /// Canonical operator display name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Jvp => "jvp",
            Self::Vjp => "vjp",
            Self::Grad => "grad",
            Self::Hvp => "hvp",
            Self::SymDiff => "diff",
            Self::SymSimplify => "simplify",
            Self::SymExpand => "expand",
        }
    }
}

/// Invocation mode of a surface AD / symbolic call expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AdInvokeMode {
    /// Curried transform returning a callable function value (`jvp(f)`, `grad(f)`, ...).
    Curried,
    /// Fully applied evaluation (`jvp(f, x, dx)`, `vjp(f, x, u)`, `grad(f, x)`, ...).
    Applied,
    /// Two-stage pullback `vjp(f, x...) -> (y, u -> dx)` returning value plus pullback closure.
    VjpPullback,
}

/// Differentiated/transformed callee target resolved at type-checking time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AdTarget {
    /// Direct top-level function definition (`f` or `f::zir`).
    TopFunc(DefId),
    /// Inline capture-free lambda expression `(x: f64) -> ...`.
    InlineLambda(ExprId),
    /// Nested curried AD/symbolic call expression (e.g. `jvp(grad(f), x, v)`).
    NestedAd(ExprId),
}

/// Checked call plan recorded on [`crate::TypedUnit`] for elaboration into ZIR and `zed-kernel`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdCallPlan {
    /// Operator kind (`Jvp`, `Vjp`, `Grad`, `Hvp`, `SymDiff`, `SymSimplify`, `SymExpand`).
    pub kind: AdSurfaceKind,
    /// Invocation mode (`Curried`, `Applied`, `VjpPullback`).
    pub mode: AdInvokeMode,
    /// Resolved callable target.
    pub target: AdTarget,
    /// Underlying AST expression of the target (unwrapped from `f::zir`).
    pub target_expr: ExprId,
    /// Positional value argument expressions (excluding `f` and named options).
    pub arg_exprs: Vec<ExprId>,
    /// Positional value argument types (matching `arg_exprs`).
    pub arg_tys: Vec<TypeId>,
    /// Primal parameter types of `f`.
    pub param_tys: Vec<TypeId>,
    /// Primal return type of `f`.
    pub ret_ty: TypeId,
    /// Overall checked result type of this call expression.
    pub result_ty: TypeId,
    /// Differentiated parameter axis for `SymDiff` (`0` by default).
    pub axis: usize,
    /// `true` when `laws: #reals` was explicitly supplied.
    pub use_reals: bool,
    /// `true` when `kinks: #zero` was explicitly supplied.
    pub kinks_zero: bool,
    /// Optional Revolve checkpoint slot budget (`checkpoints: k`).
    pub checkpoints: Option<usize>,
    /// Optional Revolve step count hint (`steps: n`).
    pub steps: Option<usize>,
    /// `true` when the callee contains non-smooth `abs`/`min`/`max` kinks.
    pub may_kink: bool,
    /// Source span of the call site.
    pub span: Span,
}

/// Compact side-table bundle carried on [`crate::TypedUnit`] and [`TypeEnv`]
/// for both `R6-02a` linalg specialization and `R6-02b` AD/symbolic lowering.
#[derive(Clone, Debug, Default)]
pub struct LinalgAdUnitData {
    /// Byte offset where compiler-linked embedded prelude begins (`None` if no prelude).
    pub trusted_prelude_start: Option<u32>,
    /// Interned `(#dimensionMismatch, #singularMatrix)` atom symbols for native linalg codegen.
    pub linalg_atoms: Option<(SymId, SymId)>,
    /// Static shape / layout metadata attached to verified `matmul` call sites.
    pub linalg_call_sites: FastHashMap<ExprId, LinalgCallSite>,
    /// Checked surface AD and symbolic call plans keyed by call `ExprId`.
    pub ad_calls: FastHashMap<ExprId, AdCallPlan>,
    /// Interned `#notDifferentiable` symbol populated when AD calls exist.
    pub not_diff_sym: Option<SymId>,
}

#[derive(Default)]
pub(super) struct AdOptions {
    pub(super) axis: usize,
    pub(super) use_reals: bool,
    pub(super) kinks_zero: bool,
    pub(super) checkpoints: Option<usize>,
    pub(super) steps: Option<usize>,
}

/// Handles polymorphic numeric `abs(f64|f32|rat)`, `min(T, T)`, `max(T, T)` on
/// continuous carriers while leaving `int` on the existing interval-refinement path.
pub(crate) fn try_check_poly_numeric_builtin(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    cname: &str,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    if !matches!(cname, "abs" | "min" | "max") || args.iter().any(|a| a.label.is_some()) {
        return None;
    }
    let ce = site.callee_expr?;
    let is_cont = |t: TypeId| matches!(env.arena.get(t), Some(TypeNode::Float(_) | TypeNode::Rat));
    let ret = match (cname, args) {
        ("abs", [a]) if is_cont(a.ty) => a.ty,
        ("min" | "max", [a, b]) if is_cont(a.ty) && a.ty == b.ty => a.ty,
        _ => return None,
    };
    if let Some(Resolution::Single(def_id)) = inputs.resolved.expr_resolution(ce) {
        let _ = env.selected_calls.insert(site.call_id.0, *def_id);
    }
    env.resolved_builtin_spans.insert(site.span);
    Some(ret)
}

/// Attempts surface AD (`jvp`/`vjp`/`grad`/`gradient`/`hvp`) or symbolic
/// (`diff`/`derivative`/`simplify`/`expand`) call checking inside `try_check_builtin_callee`.
pub(crate) fn try_check_ad_or_sym_callee(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    cname: &str,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    let Some(Expr::Call { args: raw_args, .. }) = inputs.ast.expr(site.call_id) else {
        return None;
    };
    let kind = classify_surface_kind(env, inputs, cname, raw_args, args)?;
    env.resolved_builtin_spans.insert(site.span);
    Some(check_ad_or_sym_call(
        env, inputs, site, kind, raw_args, args,
    ))
}

fn classify_surface_kind(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    cname: &str,
    raw_args: &[CallArg],
    args: &[ResolvedCallArg],
) -> Option<AdSurfaceKind> {
    match cname {
        "jvp" => Some(AdSurfaceKind::Jvp),
        "vjp" => Some(AdSurfaceKind::Vjp),
        "grad" | "gradient" => Some(AdSurfaceKind::Grad),
        "hvp" => Some(AdSurfaceKind::Hvp),
        "derivative" => Some(AdSurfaceKind::SymDiff),
        "simplify" => Some(AdSurfaceKind::SymSimplify),
        "expand" => Some(AdSurfaceKind::SymExpand),
        "diff" => {
            let first = raw_args.first()?.value?;
            if is_zir_facet_read(inputs.ast, inputs.interner, first) {
                return Some(AdSurfaceKind::SymDiff);
            }
            let first_ty = args.first().map(|a| a.ty)?;
            matches!(env.arena.get(first_ty), Some(TypeNode::Fn { .. }))
                .then_some(AdSurfaceKind::SymDiff)
        }
        _ => None,
    }
}

fn is_zir_facet_read(ast: &AstArena, interner: &Interner, eid: ExprId) -> bool {
    matches!(
        ast.expr(eid),
        Some(Expr::ReadFacet { facet, .. }) if interner.resolve(*facet) == Some("zir")
    )
}

fn unwrap_zir_facet(ast: &AstArena, interner: &Interner, eid: ExprId) -> ExprId {
    if let Some(Expr::ReadFacet { receiver, facet }) = ast.expr(eid)
        && interner.resolve(*facet) == Some("zir")
    {
        return *receiver;
    }
    eid
}

fn parse_ad_options(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    raw_args: &[CallArg],
    args: &[ResolvedCallArg],
) -> (Vec<ExprId>, Vec<TypeId>, AdOptions) {
    let mut pos_exprs = Vec::new();
    let mut pos_tys = Vec::new();
    let mut opts = AdOptions::default();
    for (raw, resolved) in raw_args.iter().zip(args.iter()).skip(1) {
        let Some(val_eid) = raw.value else {
            continue;
        };
        let Some(lbl_sym) = resolved.label else {
            pos_exprs.push(val_eid);
            pos_tys.push(resolved.ty);
            continue;
        };
        match inputs.interner.resolve(lbl_sym) {
            Some("laws") => {
                if let Some(Expr::Atom(tag)) = inputs.ast.expr(val_eid) {
                    opts.use_reals = inputs.interner.resolve(*tag) == Some("reals");
                }
            }
            Some("kinks") => {
                if let Some(Expr::Atom(tag)) = inputs.ast.expr(val_eid) {
                    opts.kinks_zero = inputs.interner.resolve(*tag) == Some("zero");
                }
            }
            Some("axis") => {
                if let Some(n) = parse_nonneg_int_lit(inputs.ast, inputs.interner, val_eid) {
                    opts.axis = n;
                }
            }
            Some("checkpoints") => {
                opts.checkpoints = parse_nonneg_int_lit(inputs.ast, inputs.interner, val_eid);
                if opts.checkpoints == Some(0) {
                    env.push_diag(DiagDoc::error(
                        E_AD_ARITY_MISMATCH,
                        resolved.span,
                        "Revolve `checkpoints` budget must be >= 1",
                    ));
                }
            }
            Some("steps") => {
                opts.steps = parse_nonneg_int_lit(inputs.ast, inputs.interner, val_eid);
            }
            _ => {
                pos_exprs.push(val_eid);
                pos_tys.push(resolved.ty);
            }
        }
    }
    (pos_exprs, pos_tys, opts)
}

fn parse_nonneg_int_lit(ast: &AstArena, interner: &Interner, eid: ExprId) -> Option<usize> {
    if let Some(Expr::Int(sym)) = ast.expr(eid) {
        return interner
            .resolve(*sym)?
            .replace('_', "")
            .parse::<usize>()
            .ok();
    }
    None
}

fn resolve_ad_target(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    target_expr: ExprId,
) -> Option<(AdTarget, TypeId)> {
    let ty = if let Some(&t) = env.expr_types.get(target_expr.0) {
        t
    } else if let Some(Resolution::Single(def_id)) = inputs.resolved.expr_resolution(target_expr) {
        *env.def_types.get(*def_id)?
    } else {
        return None;
    };
    if env.linalg_ad.ad_calls.contains_key(&target_expr) {
        return Some((AdTarget::NestedAd(target_expr), ty));
    }
    if matches!(inputs.ast.expr(target_expr), Some(Expr::Lambda { .. })) {
        return Some((AdTarget::InlineLambda(target_expr), ty));
    }
    if let Some(Resolution::Single(def_id)) = inputs.resolved.expr_resolution(target_expr) {
        return Some((AdTarget::TopFunc(*def_id), ty));
    }
    None
}

fn resolve_checked_callee(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    kind: AdSurfaceKind,
    raw_args: &[CallArg],
    span: Span,
) -> Option<(AdTarget, ExprId, TypeId, Vec<TypeId>, TypeId)> {
    let Some(first_raw) = raw_args.first().and_then(|a| a.value) else {
        env.push_diag(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            span,
            format!(
                "`{}` requires a target function as its first argument",
                kind.name()
            ),
        ));
        return None;
    };
    let target_expr = unwrap_zir_facet(inputs.ast, inputs.interner, first_raw);
    let Some((target, callee_ty)) = resolve_ad_target(env, inputs, target_expr) else {
        env.push_diag(DiagDoc::error(
            E_AD_NON_DIFFERENTIABLE_CALLEE,
            span,
            format!(
                "`{}` requires a top-level function, `f::zir`, or lambda callee",
                kind.name()
            ),
        ));
        return None;
    };
    match env.arena.get(callee_ty).cloned() {
        Some(TypeNode::Fn { params, ret }) => {
            Some((target, target_expr, callee_ty, params.to_vec(), ret))
        }
        _ => {
            env.push_diag(DiagDoc::error(
                E_AD_NON_DIFFERENTIABLE_CALLEE,
                span,
                format!("`{}` target must be a callable function", kind.name()),
            ));
            None
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "dispatches surface AD/symbolic typing rules over parsed call metadata"
)]
fn dispatch_ad_surface_check(
    env: &mut TypeEnv,
    interner: &Interner,
    kind: AdSurfaceKind,
    callee_ty: TypeId,
    param_tys: &[TypeId],
    ret_ty: TypeId,
    pos_tys: &[TypeId],
    opts: &AdOptions,
    may_kink: bool,
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    let not_diff = interner.get("notDifferentiable");
    match kind {
        AdSurfaceKind::Jvp => check_jvp_surface(
            env, interner, callee_ty, param_tys, pos_tys, not_diff, may_kink, span,
        ),
        AdSurfaceKind::Vjp => {
            check_vjp_surface(env, param_tys, ret_ty, pos_tys, not_diff, may_kink, span)
        }
        AdSurfaceKind::Grad => {
            check_grad_surface(env, param_tys, ret_ty, pos_tys, not_diff, may_kink, span)
        }
        AdSurfaceKind::Hvp => {
            check_hvp_surface(env, param_tys, ret_ty, pos_tys, not_diff, may_kink, span)
        }
        AdSurfaceKind::SymDiff | AdSurfaceKind::SymSimplify | AdSurfaceKind::SymExpand => {
            check_sym_surface(env, kind, param_tys, ret_ty, pos_tys, opts, span)
        }
    }
}

fn check_ad_or_sym_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    kind: AdSurfaceKind,
    raw_args: &[CallArg],
    args: &[ResolvedCallArg],
) -> TypeId {
    let Some((target, target_expr, callee_ty, param_tys, ret_ty)) =
        resolve_checked_callee(env, inputs, kind, raw_args, site.span)
    else {
        return env.arena.never;
    };
    let (pos_exprs, pos_tys, opts) = parse_ad_options(env, inputs, raw_args, args);
    let may_kink = !opts.kinks_zero && target_calls_kink_prim(inputs, target);
    let Some((mode, result_ty)) = dispatch_ad_surface_check(
        env,
        inputs.interner,
        kind,
        callee_ty,
        &param_tys,
        ret_ty,
        &pos_tys,
        &opts,
        may_kink,
        site.span,
    ) else {
        return env.arena.never;
    };
    env.linalg_ad.ad_calls.insert(
        site.call_id,
        AdCallPlan {
            kind,
            mode,
            target,
            target_expr,
            arg_exprs: pos_exprs,
            arg_tys: pos_tys,
            param_tys,
            ret_ty,
            result_ty,
            axis: opts.axis,
            use_reals: opts.use_reals,
            kinks_zero: opts.kinks_zero,
            checkpoints: opts.checkpoints,
            steps: opts.steps,
            may_kink,
            span: site.span,
        },
    );
    result_ty
}

#[cfg(test)]
#[path = "wire_tests.rs"]
mod tests;
