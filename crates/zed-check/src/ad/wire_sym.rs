//! Symbolic algebra surface rules (`diff`/`derivative`, `integral`, `simplify`,
//! `expand`, `nnf`, `anf`, `dnf`, `cnf`, `collect`) and local callable binding
//! tracking for [`super::wire`] (`design/04-05 §9.1–§9.2`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::wire::{AdInvokeMode, AdOptions, AdSurfaceKind, E_SYM_FLOAT_LAWS, unwrap_zir_facet};
use super::wire_rules::check_arg_slice;
use super::{E_AD_ARITY_MISMATCH, E_AD_NON_DIFFERENTIABLE_TYPE};

/// Records `def_id -> rhs` when a binding RHS is an inline lambda, curried
/// AD/symbolic call, or alias thereof so downstream `derivative(d)` /
/// `integral(d)` and dimensional-unit calculus resolve transparently.
pub(crate) fn record_local_fn_binding(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    val_expr: ExprId,
) {
    let rhs = unwrap_zir_facet(inputs.ast, inputs.interner, val_expr);
    if env.linalg_ad.ad_calls.contains_key(&rhs)
        || matches!(inputs.ast.expr(rhs), Some(Expr::Lambda { .. }))
    {
        env.linalg_ad.local_fn_bindings.insert(def_id, rhs);
    } else if let Some(Resolution::Single(src)) = inputs.resolved.expr_resolution(rhs)
        && let Some(&target) = env.linalg_ad.local_fn_bindings.get(src)
    {
        env.linalg_ad.local_fn_bindings.insert(def_id, target);
    }
}

/// Iteratively checks whether `root` or any nested component (union, tuple,
/// record, array, set, morphism, range, function, payload atom, intersection,
/// negation, difference, or recursive `mu` body) carries a floating-point type.
pub(crate) fn type_contains_float(arena: &TypeArena, root: TypeId) -> bool {
    let mut visited = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if !visited.insert(tid) {
            continue;
        }
        match arena.get(tid) {
            Some(TypeNode::Float(_)) => return true,
            Some(
                TypeNode::AtomPayload { payload: child, .. }
                | TypeNode::Array { elem: child, .. }
                | TypeNode::Set(child)
                | TypeNode::Range { elem: child, .. }
                | TypeNode::Neg(child)
                | TypeNode::Mu { body: child, .. },
            ) => stack.push(*child),
            Some(TypeNode::Diff(lhs, rhs)) => stack.extend([*lhs, *rhs]),
            Some(TypeNode::Morphism {
                guarantee,
                permission,
                val,
                ..
            }) => stack.extend([*guarantee, *permission, *val]),
            Some(TypeNode::Fn { params, ret }) => {
                stack.push(*ret);
                stack.extend(params.iter().copied());
            }
            Some(TypeNode::Tuple(elems) | TypeNode::Union(elems) | TypeNode::Inter(elems)) => {
                stack.extend(elems.iter().copied());
            }
            Some(TypeNode::Record(rec)) => {
                stack.extend(rec.fields.iter().map(|f| f.ty));
            }
            _ => {}
        }
    }
    false
}

pub(super) fn check_sym_surface(
    env: &mut TypeEnv,
    kind: AdSurfaceKind,
    param_tys: &[TypeId],
    ret_ty: TypeId,
    pos_tys: &[TypeId],
    opts: &AdOptions,
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    let has_float = type_contains_float(&env.arena, ret_ty)
        || param_tys
            .iter()
            .any(|&t| type_contains_float(&env.arena, t));
    if matches!(kind, AdSurfaceKind::SymSimplify | AdSurfaceKind::SymExpand)
        && has_float
        && !opts.use_reals
    {
        env.push_diag(DiagDoc::error(
            E_SYM_FLOAT_LAWS,
            span,
            format!(
                "symbolic `{}` on floating-point carriers requires explicit `laws: #reals` opt-in",
                kind.name()
            ),
        ));
        return None;
    }
    if kind == AdSurfaceKind::SymDiff && opts.axis >= param_tys.len() && !param_tys.is_empty() {
        env.push_diag(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            span,
            format!(
                "symbolic `diff` axis {} out of bounds for {} parameters",
                opts.axis,
                param_tys.len()
            ),
        ));
        return None;
    }
    if pos_tys.is_empty() {
        return Some((
            AdInvokeMode::Curried,
            env.arena.func(param_tys.iter().copied(), ret_ty),
        ));
    }
    if pos_tys.len() == param_tys.len() {
        check_arg_slice(env, pos_tys, param_tys, "argument", span)?;
        return Some((AdInvokeMode::Applied, ret_ty));
    }
    env.push_diag(DiagDoc::error(
        E_AD_ARITY_MISMATCH,
        span,
        format!(
            "`{}` expects 0 or {} value arguments, got {}",
            kind.name(),
            param_tys.len(),
            pos_tys.len()
        ),
    ));
    None
}

pub(super) fn check_integral_surface(
    env: &mut TypeEnv,
    param_tys: &[TypeId],
    ret_ty: TypeId,
    pos_tys: &[TypeId],
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    if param_tys.len() != 1 {
        env.push_diag(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            span,
            format!(
                "`integral` requires a single-parameter function, got {} parameters",
                param_tys.len()
            ),
        ));
        return None;
    }
    let base_ret = without_atoms(&mut env.arena, ret_ty);
    let is_num = |t: TypeId| {
        matches!(
            env.arena.get(t),
            Some(TypeNode::Int(_) | TypeNode::Rat | TypeNode::Float(_))
        )
    };
    if !is_num(base_ret) || !is_num(param_tys[0]) {
        env.push_diag(DiagDoc::error(
            E_AD_NON_DIFFERENTIABLE_TYPE,
            span,
            "`integral` requires scalar numeric (`int`, `rat`, `f64`, or `f32`) parameter and return types",
        ));
        return None;
    }
    let expected = [param_tys[0], ret_ty];
    if pos_tys.is_empty() {
        return Some((AdInvokeMode::Curried, env.arena.func(expected, ret_ty)));
    }
    if pos_tys.len() == 2 {
        check_arg_slice(env, pos_tys, &expected, "integral", span)?;
        return Some((AdInvokeMode::Applied, ret_ty));
    }
    env.push_diag(DiagDoc::error(
        E_AD_ARITY_MISMATCH,
        span,
        format!(
            "`{}` expects 0 or 2 value arguments (x, c), got {}",
            AdSurfaceKind::SymIntegral.name(),
            pos_tys.len()
        ),
    ));
    None
}

pub(super) fn check_bool_sym_surface(
    env: &mut TypeEnv,
    kind: AdSurfaceKind,
    param_tys: &[TypeId],
    ret_ty: TypeId,
    pos_tys: &[TypeId],
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    let base_ret = without_atoms(&mut env.arena, ret_ty);
    let ok = matches!(
        env.arena.get(base_ret),
        Some(TypeNode::Bool | TypeNode::Int(_))
    );
    if !ok {
        env.push_diag(DiagDoc::error(
            E_AD_NON_DIFFERENTIABLE_TYPE,
            span,
            format!(
                "symbolic `{}` requires a `bool` or bit-word `int` return type",
                kind.name()
            ),
        ));
        return None;
    }
    if pos_tys.is_empty() {
        return Some((
            AdInvokeMode::Curried,
            env.arena.func(param_tys.iter().copied(), ret_ty),
        ));
    }
    if pos_tys.len() == param_tys.len() {
        check_arg_slice(env, pos_tys, param_tys, "argument", span)?;
        return Some((AdInvokeMode::Applied, ret_ty));
    }
    env.push_diag(DiagDoc::error(
        E_AD_ARITY_MISMATCH,
        span,
        format!(
            "`{}` expects 0 or {} value arguments, got {}",
            kind.name(),
            param_tys.len(),
            pos_tys.len()
        ),
    ));
    None
}

pub(super) fn parse_ad_options(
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
                const MAX_AD_REVOLVE_STEPS: usize = 1_000_000;
                opts.steps = parse_nonneg_int_lit(inputs.ast, inputs.interner, val_eid);
                if matches!(opts.steps, Some(0))
                    || opts.steps.is_some_and(|n| n > MAX_AD_REVOLVE_STEPS)
                {
                    env.push_diag(DiagDoc::error(
                        E_AD_ARITY_MISMATCH,
                        resolved.span,
                        "Revolve `steps` must be between 1 and 1_000_000",
                    ));
                }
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

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::StringInterner;
    use zed_types::{TypeArena, TypeNode};

    #[test]
    fn type_contains_float_covers_all_composite_variants_and_cycles() {
        let mut arena = TypeArena::new();
        let mut interner = StringInterner::new();
        let f64_ty = arena.f64_ty;
        let int_ty = arena.int_ty;
        let tag = interner.intern("ok");
        let fld = interner.intern("x");
        assert!(type_contains_float(&arena, f64_ty));
        assert!(!type_contains_float(&arena, int_ty));
        let payload = arena.atom_payload(tag, f64_ty);
        assert!(type_contains_float(&arena, payload));
        let arr = arena.array(f64_ty);
        assert!(type_contains_float(&arena, arr));
        let set_ty = arena.set(f64_ty);
        assert!(type_contains_float(&arena, set_ty));
        let rng = arena.range(f64_ty);
        assert!(type_contains_float(&arena, rng));
        let neg = arena.neg(f64_ty);
        assert!(type_contains_float(&arena, neg));
        let diff = arena.intern(TypeNode::Diff(int_ty, f64_ty));
        assert!(type_contains_float(&arena, diff));
        let morph = arena.morphism(int_ty, f64_ty, true);
        assert!(type_contains_float(&arena, morph));
        let func = arena.func([int_ty], f64_ty);
        assert!(type_contains_float(&arena, func));
        let tup = arena.tuple([int_ty, f64_ty]);
        assert!(type_contains_float(&arena, tup));
        let uni = arena.union([int_ty, f64_ty]);
        assert!(type_contains_float(&arena, uni));
        let inter = arena.intern(TypeNode::Inter(vec![int_ty, f64_ty].into_boxed_slice()));
        assert!(type_contains_float(&arena, inter));
        let rec = arena.closed_record([(fld, f64_ty)]);
        assert!(type_contains_float(&arena, rec));
        let mv = arena.mu_var(0);
        let mu_body = arena.tuple([f64_ty, mv]);
        let mu_ty = arena.mu(None, mu_body);
        assert!(matches!(mu_ty, Ok(id) if type_contains_float(&arena, id)));
        // DAG with shared non-float nodes exercises visited deduplication.
        let shared = arena.tuple([int_ty, int_ty]);
        let pair = arena.tuple([shared, shared]);
        assert!(!type_contains_float(&arena, pair));
    }

    #[test]
    fn wire_sym_surface_operators_and_options_coverage() {
        let check = |src: &str| {
            let mut interner = StringInterner::new();
            let (_, _, typed) = crate::check_module_source_with_config(
                zed_span::FileId(0),
                src,
                &mut interner,
                crate::CheckConfig::default(),
            );
            typed
                .diags
                .as_slice()
                .iter()
                .map(|d| d.code)
                .collect::<Vec<_>>()
        };
        // integral: curried, applied, wrong param arity, non-numeric, wrong value arity
        assert!(
            check("f(x: int) -> int = x; main() -> int { g = integral(f); g(2, 1) }").is_empty()
        );
        assert!(check("f(x: int) -> int = x; main() -> int = integral(f, 2, 1);").is_empty());
        assert!(
            check("f(a: int, b: int) -> int = a + b; main() -> int = integral(f, 1, 2);")
                .iter()
                .any(|c| *c == E_AD_ARITY_MISMATCH)
        );
        assert!(
            check("f(x: bool) -> bool = x; main() -> bool = integral(f, true, false);")
                .iter()
                .any(|c| *c == E_AD_NON_DIFFERENTIABLE_TYPE)
        );
        assert!(
            check("f(x: int) -> int = x; main() -> int = integral(f, 1);")
                .iter()
                .any(|c| *c == E_AD_ARITY_MISMATCH)
        );
        // bool symbolic (nnf/cnf): curried, applied, non-bool, wrong value arity
        assert!(
            check(
                "f(a: bool, b: bool) -> bool = a && b; main() -> bool { g = nnf(f); g(true, \
            false) }"
            )
            .is_empty()
        );
        assert!(check("f(a: bool) -> bool = !a; main() -> bool = cnf(f, true);").is_empty());
        assert!(
            check(r#"f(x: Utf8String) -> Utf8String = x; main() -> Utf8String = dnf(f, "a");"#)
                .iter()
                .any(|c| *c == E_AD_NON_DIFFERENTIABLE_TYPE)
        );
        assert!(
            check("f(a: bool, b: bool) -> bool = a || b; main() -> bool = anf(f, true);")
                .iter()
                .any(|c| *c == E_AD_ARITY_MISMATCH)
        );
        // simplify/expand param float check + options (laws, kinks, axis, checkpoints: 0, steps,
        // unknown label)
        assert!(
            check("f(p: (f64, int)) -> int = 1; main() -> int { s = simplify(f); s((1.0, 2)) }")
                .iter()
                .any(|c| *c == E_SYM_FLOAT_LAWS)
        );
        assert!(
            check(
                "f(x: f64) -> f64 = x; main() -> f64 = derivative(f, 1.0, kinks: #zero, axis: 0, \
            steps: 2);"
            )
            .is_empty()
        );
        assert!(
            check("f(x: f64) -> f64 = x; main() -> f64 = derivative(f, 1.0, checkpoints: 0);")
                .iter()
                .any(|c| *c == E_AD_ARITY_MISMATCH)
        );
        assert!(check("f(x: int) -> int = x; main() -> int = simplify(f, extra: 1);").is_empty());
        assert!(
            check("f(x: int) -> int = x; main() -> int = diff(f, 1, axis: 2);")
                .iter()
                .any(|c| *c == E_AD_ARITY_MISMATCH)
        );
        assert!(
            check("f(x: int) -> int = x; main() -> int = simplify(f, 1, 2);")
                .iter()
                .any(|c| *c == E_AD_ARITY_MISMATCH)
        );
        assert!(
            check("f(x: f64) -> f64 = x; main() -> f64 = simplify(f, 1.0, laws: #reals);")
                .is_empty()
        );
        assert!(
            check("f(x: int) -> int = x; main() -> (int, int) -> int = integral(f);").is_empty()
        );
        assert!(
            check("f(x: f64) -> f64 = x; main() -> f64 = derivative(f, 1.0, steps: true);")
                .is_empty()
        );
        // OPT-B-4: reject steps == 0 and steps > 1_000_000 (DoS bound matching MAX_REVOLVE_STEPS).
        assert!(
            check("f(x: f64) -> f64 = x; main() -> f64 = derivative(f, 1.0, steps: 0);")
                .iter()
                .any(|c| *c == E_AD_ARITY_MISMATCH)
        );
        assert!(
            check("f(x: f64) -> f64 = x; main() -> f64 = derivative(f, 1.0, steps: 1000001);")
                .iter()
                .any(|c| *c == E_AD_ARITY_MISMATCH)
        );
    }
}
