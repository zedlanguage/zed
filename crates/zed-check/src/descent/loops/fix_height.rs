//! Finite-height `IterationOrder::Fix` lattice verification helpers factored
//! from [`super`] (`R4-02a/descent-table`).

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, Expr, ExprId, Stmt};
use zed_types::{TypeArena, TypeId, TypeNode, is_finite_type};

use super::{LoopMeta, expr_is_loop_invariant};
use crate::env::TypeEnv;
use crate::fix_check::FixDomainKind;

/// Verifies that an `IterationOrder::Fix` loop ascends a provably finite-height
/// lattice (finite carrier/element/key type or idempotent join with loop-invariant
/// operands) and has no step-local shadowing of its generation variables.
pub(super) fn is_finite_height_fix_loop(
    env: &TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    meta: &LoopMeta,
    domain: FixDomainKind,
) -> bool {
    !meta.summary.gen_updates.is_empty()
        && meta.summary.gen_updates.iter().all(|upd| {
            let Some(base_sym) = upd.base_sym else {
                return false;
            };
            if !meta.initialized.contains(&base_sym) || meta.step_locals.contains(&base_sym) {
                return false;
            }
            let Some(Stmt::Bind { value, .. }) = upd.stmt.and_then(|s| ast.stmt(s)) else {
                return false;
            };
            if env
                .expr_types
                .get(value.0)
                .is_some_and(|&ty| is_finite_lattice_ty(&env.arena, ty, domain))
            {
                return true;
            }
            fix_rhs_is_invariant_join(ast, interner, *value, base_sym, &meta.variant_syms)
        })
}

fn is_finite_lattice_ty(arena: &TypeArena, ty: TypeId, domain: FixDomainKind) -> bool {
    match arena.get(ty) {
        Some(TypeNode::Union(items)) if !items.is_empty() => items
            .iter()
            .all(|&m| is_finite_lattice_atom(arena, m, domain)),
        _ => is_finite_lattice_atom(arena, ty, domain),
    }
}

fn is_finite_lattice_atom(arena: &TypeArena, ty: TypeId, domain: FixDomainKind) -> bool {
    if is_finite_type(arena, ty) {
        return true;
    }
    match arena.get(ty) {
        Some(TypeNode::Set(elem)) => is_finite_type(arena, *elem),
        Some(TypeNode::Morphism {
            permission, val, ..
        }) => {
            is_finite_type(arena, *permission)
                && (domain == FixDomainKind::Definedness || is_finite_type(arena, *val))
        }
        _ => false,
    }
}

fn fix_rhs_is_invariant_join(
    ast: &AstArena,
    interner: &Interner,
    rhs: ExprId,
    base_sym: SymId,
    variant_syms: &FastHashSet<SymId>,
) -> bool {
    match ast.expr(rhs) {
        Some(Expr::MethodCall {
            receiver,
            method,
            args,
        }) => {
            matches!(ast.expr(*receiver), Some(Expr::Name(s)) if *s == base_sym)
                && matches!(
                    interner.resolve(*method),
                    Some("union" | "insert" | "max" | "min")
                )
                && !args.is_empty()
                && args.iter().all(|a| {
                    a.value
                        .is_some_and(|e| expr_is_loop_invariant(ast, interner, e, variant_syms))
                })
        }
        Some(Expr::Call { callee, args }) => {
            let (Some(Expr::Name(fn_sym)), [a0, a1]) = (ast.expr(*callee), args.as_slice()) else {
                return false;
            };
            let (Some(fname), Some(e0), Some(e1)) = (interner.resolve(*fn_sym), a0.value, a1.value)
            else {
                return false;
            };
            if !matches!(fname, "max" | "min" | "bitOr" | "bitAnd") {
                return false;
            }
            let other = if matches!(ast.expr(e0), Some(Expr::Name(s)) if *s == base_sym) {
                e1
            } else if matches!(ast.expr(e1), Some(Expr::Name(s)) if *s == base_sym) {
                e0
            } else {
                return false;
            };
            expr_is_loop_invariant(ast, interner, other, variant_syms)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_lattice_ty_requires_finite_codomain_under_lattice_but_not_definedness() {
        let mut a = TypeArena::new();
        let (b, i) = (a.bool_ty, a.int_ty);
        let (mbi, mbb, mib) = (a.map(b, i), a.map(b, b), a.map(i, b));
        let (sb, si) = (a.set(b), a.set(i));
        assert!(is_finite_lattice_ty(&a, mbi, FixDomainKind::Definedness));
        assert!(!is_finite_lattice_ty(&a, mbi, FixDomainKind::Lattice));
        assert!(is_finite_lattice_ty(&a, mbb, FixDomainKind::Lattice));
        assert!(!is_finite_lattice_ty(&a, mib, FixDomainKind::Definedness));
        assert!(is_finite_lattice_ty(&a, sb, FixDomainKind::Lattice));
        assert!(!is_finite_lattice_ty(&a, si, FixDomainKind::Lattice));
        assert!(is_finite_lattice_ty(&a, b, FixDomainKind::Lattice));
        let (u_ok, u_bad) = (a.union([mbi, mbb]), a.union([mbi, mib]));
        assert!(is_finite_lattice_ty(&a, u_ok, FixDomainKind::Definedness));
        assert!(!is_finite_lattice_ty(&a, u_ok, FixDomainKind::Lattice));
        assert!(!is_finite_lattice_ty(&a, u_bad, FixDomainKind::Definedness));
    }

    #[test]
    fn fix_rhs_is_invariant_join_checks_call_arity_callee_and_self_operand() {
        let mut interner = Interner::new();
        let src = "f(x: int, c: int) = (x.insert(c), max(x, c), max(c, x), max(c, c), combine(x, c), \
            abs(x), (x + 1), max(x:, c:));";
        let parsed = zed_syntax::parse_module(zed_span::FileId(0), src, &mut interner);
        let x_sym = interner.intern("x");
        let mut variant = FastHashSet::default();
        variant.insert(x_sym);
        let mut checked = false;
        if let Some(zed_syntax::ast::Decl::Function { body, .. }) =
            parsed.top_decls.first().and_then(|&d| parsed.arena.decl(d))
            && let Some(Expr::Tuple(items)) = parsed.arena.expr(*body)
        {
            let results: Vec<bool> = items
                .iter()
                .map(|&e| fix_rhs_is_invariant_join(&parsed.arena, &interner, e, x_sym, &variant))
                .collect();
            assert_eq!(
                results,
                vec![true, true, true, false, false, false, false, false]
            );
            checked = true;
        }
        assert!(checked);
    }

    #[test]
    fn is_finite_height_fix_loop_rejects_missing_base_uninit_shadowed_and_non_bind() {
        use zed_syntax::ast::{GenVarUpdate, GenVarUpdateKind, LoopSyntaxSummary};

        let mut interner = Interner::new();
        let parsed =
            zed_syntax::parse_module(zed_span::FileId(0), "id(a: int) = a;", &mut interner);
        let prelude = crate::standard_prelude_with_collections(&mut interner);
        let resolved =
            zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let env = TypeEnv::new(&resolved, &mut interner);
        let x = interner.intern("x");
        let x_prime = interner.intern("x'");
        let mk_upd = |base_sym| GenVarUpdate {
            sym: x_prime,
            base_sym,
            kind: GenVarUpdateKind::PrimedBind,
            local: false,
            top_level: true,
            span: zed_span::Span::synthetic(),
            stmt: None,
            expr: None,
        };
        let mut meta = LoopMeta {
            summary: LoopSyntaxSummary {
                kind: None,
                gen_updates: vec![mk_upd(None)],
                gen_vars: Vec::new(),
                step_locals: Vec::new(),
                local_hidden: Vec::new(),
                initials: Vec::new(),
                stops: Vec::new(),
                frame_lookbacks: Vec::new(),
            },
            initialized: FastHashSet::default(),
            step_locals: FastHashSet::default(),
            bound_locals: FastHashSet::default(),
            variant_syms: FastHashSet::default(),
        };
        assert!(!is_finite_height_fix_loop(
            &env,
            &parsed.arena,
            &interner,
            &meta,
            FixDomainKind::Lattice,
        ));
        meta.summary.gen_updates = vec![mk_upd(Some(x))];
        assert!(!is_finite_height_fix_loop(
            &env,
            &parsed.arena,
            &interner,
            &meta,
            FixDomainKind::Lattice,
        ));
        meta.initialized.insert(x);
        meta.step_locals.insert(x);
        assert!(!is_finite_height_fix_loop(
            &env,
            &parsed.arena,
            &interner,
            &meta,
            FixDomainKind::Lattice,
        ));
        meta.step_locals.clear();
        assert!(!is_finite_height_fix_loop(
            &env,
            &parsed.arena,
            &interner,
            &meta,
            FixDomainKind::Lattice,
        ));
    }
}
