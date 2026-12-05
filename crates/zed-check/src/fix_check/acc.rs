//! Finite-height / ascending chain condition (ACC) carrier verification for
//! `Fix(Lattice)` and `Fix(Definedness)` loops (`design/03-01` `T-Fix`, `F-09`).
//!
//! A monotone `Fix` variable satisfies ACC iff EITHER:
//! 1. Its carrier lattice has statically finite height (`bool`, bounded integer
//!    `int[lo..=hi]`, `Set(E)` with finite `E`, or `Map(K, V)` with finite `K`
//!    under `Definedness`), OR
//! 2. Its updates form a finitely generated join-sublattice: every join operand
//!    is either loop-invariant or a bare generation variable (or `frames[t-1].v`)
//!    sharing the same lattice kind (no function calls or dynamic constructors
//!    generating fresh elements across unbounded `int`/`Set`/`Map` carriers).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_syntax::ast::{Expr, ExprId, LoopSyntaxSummary};
use zed_types::{TypeId, TypeNode, is_finite_type};

use super::GenForceReason;
use super::orders::{LatticeKind, VarDomainClass};
use super::polarity::{Polarity, PolarityCtx, eval_expr_polarity, is_frames_prev_field};
use super::updates::VarUpdateState;
use crate::env::TypeEnv;

/// Verifies an explicit finite-height / ACC witness on every updated generation
/// variable, downgrading unbounded `int` `max`/`min`/`bitOr`/`bitAnd` and
/// non-finite dynamic `Set`/`Map` carriers with self-dependent non-variable
/// operands to `IterationOrder::Gen`.
pub(super) fn verify_finite_height_acc(
    env: &TypeEnv,
    pctx: &PolarityCtx<'_>,
    loop_expr: ExprId,
    _summary: &LoopSyntaxSummary,
    per_var: &FastHashMap<SymId, VarUpdateState>,
    rejected: &mut FastHashSet<SymId>,
    reasons: &mut Vec<GenForceReason>,
) {
    let var_tys = collect_loop_var_types(env, loop_expr);

    for (&var, state) in per_var {
        if rejected.contains(&var) {
            continue;
        }
        let ok = match state.domain {
            Some(VarDomainClass::Lattice(kind)) if kind.requires_bounded_int_acc() => {
                has_finite_int_carrier(env, &var_tys, var)
                    || operands_form_finite_join_sublattice(
                        pctx,
                        per_var,
                        kind,
                        &state.join_operands,
                    )
            }
            Some(VarDomainClass::Lattice(LatticeKind::SetUnion)) => {
                has_finite_set_carrier(env, &var_tys, var)
                    || operands_form_finite_join_sublattice(
                        pctx,
                        per_var,
                        LatticeKind::SetUnion,
                        &state.join_operands,
                    )
            }
            Some(VarDomainClass::Definedness) => {
                has_finite_map_domain(env, &var_tys, var) || state.all_operands_invariant
            }
            _ => true,
        };
        if !ok {
            rejected.insert(var);
            reasons.push(GenForceReason::NonMonotoneUpdate { var });
        }
    }
}

fn has_finite_int_carrier(env: &TypeEnv, var_tys: &FastHashMap<SymId, TypeId>, var: SymId) -> bool {
    var_tys
        .get(&var)
        .is_some_and(|&ty| is_finite_type(&env.arena, ty))
}

fn has_finite_set_carrier(env: &TypeEnv, var_tys: &FastHashMap<SymId, TypeId>, var: SymId) -> bool {
    var_tys.get(&var).is_some_and(|&ty| {
        matches!(
            env.arena.get(ty),
            Some(TypeNode::Set(e)) if is_finite_type(&env.arena, *e)
        )
    })
}

fn has_finite_map_domain(env: &TypeEnv, var_tys: &FastHashMap<SymId, TypeId>, var: SymId) -> bool {
    var_tys.get(&var).is_some_and(|&ty| {
        matches!(
            env.arena.get(ty),
            Some(TypeNode::Morphism { permission, .. }) if is_finite_type(&env.arena, *permission)
        )
    })
}

fn operands_form_finite_join_sublattice(
    pctx: &PolarityCtx<'_>,
    per_var: &FastHashMap<SymId, VarUpdateState>,
    kind: LatticeKind,
    operands: &[ExprId],
) -> bool {
    operands.iter().all(|&op| {
        if eval_expr_polarity(pctx, op) == Polarity::Invariant {
            return true;
        }
        bare_same_lattice_var(pctx, per_var, kind, op)
    })
}

fn bare_same_lattice_var(
    pctx: &PolarityCtx<'_>,
    per_var: &FastHashMap<SymId, VarUpdateState>,
    kind: LatticeKind,
    expr: ExprId,
) -> bool {
    let target_sym = match pctx.ast.expr(expr) {
        Some(Expr::Name(sym)) if pctx.gen_vars.contains(sym) => Some(*sym),
        Some(Expr::Field { receiver, field })
            if pctx.gen_vars.contains(field)
                && is_frames_prev_field(pctx.ast, pctx.interner, *receiver) =>
        {
            Some(*field)
        }
        _ => None,
    };
    target_sym.is_some_and(|sym| {
        matches!(
            per_var.get(&sym).and_then(|st| st.domain),
            Some(VarDomainClass::Lattice(k)) if k == kind
        )
    })
}

fn collect_loop_var_types(env: &TypeEnv, loop_expr: ExprId) -> FastHashMap<SymId, TypeId> {
    let mut map = FastHashMap::default();
    if let Some(plan) = env.gen_plans.loops.get(&loop_expr) {
        for v in &plan.gen_vars {
            map.insert(v.name, v.ty);
        }
    }
    map
}

#[cfg(test)]
mod tests {
    use zed_hash::FastHashSet;
    use zed_intern::{Interner, SymId};
    use zed_span::FileId;
    use zed_syntax::{
        ast::{Decl, Expr, ExprId},
        parse_module,
    };

    use super::super::monotone::{
        collect_monotone_info, eval_call_pol, eval_method_pol, fold_monotone_operands,
    };
    use super::super::polarity::{Polarity, PolarityCtx, eval_expr_polarity, eval_in_pol};
    use crate::env::TypeEnv;

    #[test]
    fn polarity_whitelist_matrix_covers_all_expr_and_op_forms() {
        let mut i = Interner::new();
        let src = "@total @monotone m_fn(a: int) -> int = a;\n\
f(x: int, s: Set(int), b: bool, n: int, r: int, xs: [int], loc: int) = (\
[x], { 1 -> 2 }, r.a, frames[t - 1].inv, xs[0], 0..<5, 0.., { a: 1 }, \"v=${n}\", \
s.union(s), s.union(!b), s.contains(1), s.contains(x), \
max(x, 1), max(x, !b), bitOr(x, 1), m_fn(x), m_fn(!b), #tag(1), \
1 in { 1 }, 1 in s, x in s, 1 not in s, 1 >= 0, x >= 0, 0 >= x, x >= -x, \
1 - 0, 1 - (-x), x - x, true && true, loc, (1)(2));";
        let mut p = parse_module(FileId(0), src, &mut i);
        assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
        let pre = crate::standard_prelude_with_collections(&mut i);
        let res = zed_resolve::resolve_unit(&p.arena, &p.top_decls, &i, &pre);
        let env = TypeEnv::new(&res, &mut i);
        // Synthetic nested `Decl::Annotated` covers the unwrap loop in `collect_verified_monotone_defs`.
        let inner_decl = p.top_decls[0];
        let _nested = p.arena.alloc_decl(
            Decl::Annotated {
                annots: vec![zed_syntax::ast::Annot {
                    name: i.intern("monotone"),
                    args: Vec::new(),
                    has_parens: false,
                    span: zed_span::Span::synthetic(),
                }],
                decl: inner_decl,
            },
            zed_span::Span::synthetic(),
        );
        let mon = collect_monotone_info(&env, &p.arena, &res, &i, None);
        assert!(!mon.monotone_defs.is_empty());
        let gen_vars: FastHashSet<SymId> = [i.intern("x"), i.intern("s"), i.intern("b")]
            .into_iter()
            .collect();
        let step_locals: FastHashSet<SymId> = [i.intern("loc")].into_iter().collect();
        let var_orders = zed_hash::FastHashMap::default();
        let ctx = PolarityCtx {
            ast: &p.arena,
            resolved: &res,
            selected_calls: &env.selected_calls,
            interner: &i,
            gen_vars: &gen_vars,
            var_orders: &var_orders,
            step_locals: &step_locals,
            monotone_defs: &mon.monotone_defs,
            this_polarity: Polarity::Invariant,
            disallow_arith_shift: false,
        };
        let mut ran = false;
        if let Some(Decl::Function { body, .. }) = p.arena.decl(p.top_decls[1])
            && let Some(Expr::Tuple(xs)) = p.arena.expr(*body)
        {
            for &e in xs {
                let _ = eval_expr_polarity(&ctx, e);
            }
            ran = true;
        }
        assert!(ran);
        assert_eq!(
            eval_expr_polarity(&ctx, ExprId(u32::MAX)),
            Polarity::Unknown
        );
        assert_eq!(
            eval_in_pol(Polarity::Invariant, Polarity::AntiMonotone),
            Polarity::AntiMonotone
        );
    }

    #[test]
    fn monotone_builtin_method_and_call_edge_matrix() {
        let mut i = Interner::new();
        let src = "f(n: int) = (min(n, 0), max(n, 0), bitOr(n, 0), bitAnd(n, 0));";
        let p = parse_module(FileId(0), src, &mut i);
        let pre = crate::standard_prelude_with_collections(&mut i);
        let res = zed_resolve::resolve_unit(&p.arena, &p.top_decls, &i, &pre);
        let env = TypeEnv::new(&res, &mut i);
        let (gv, empty_syms, empty_defs, vo) = (
            [i.intern("n")].into_iter().collect(),
            FastHashSet::default(),
            FastHashSet::default(),
            zed_hash::FastHashMap::default(),
        );
        let (max_s, min_s, bor_s, band_s, ins_s) = (
            i.intern("max"),
            i.intern("min"),
            i.intern("bitOr"),
            i.intern("bitAnd"),
            i.intern("insert"),
        );
        let ctx = PolarityCtx {
            ast: &p.arena,
            resolved: &res,
            selected_calls: &env.selected_calls,
            interner: &i,
            gen_vars: &gv,
            var_orders: &vo,
            step_locals: &empty_syms,
            monotone_defs: &empty_defs,
            this_polarity: Polarity::Invariant,
            disallow_arith_shift: false,
        };
        let (e_unres, inv, mono, bit, unk) = (
            ExprId(u32::MAX),
            Polarity::Invariant,
            Polarity::Monotone,
            Polarity::BitMonotone,
            Polarity::Unknown,
        );
        let calls: Vec<(ExprId, ExprId)> = match p.arena.decl(p.top_decls[0]) {
            Some(Decl::Function { body, .. }) => match p.arena.expr(*body) {
                Some(Expr::Tuple(xs)) => xs
                    .iter()
                    .filter_map(|&cid| match p.arena.expr(cid) {
                        Some(Expr::Call { callee, .. }) => Some((cid, *callee)),
                        _ => None,
                    })
                    .collect(),
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        assert_eq!(calls.len(), 4);
        for (sym, r, a, exp) in [
            (min_s, mono, inv, mono),
            (max_s, unk, mono, unk),
            (max_s, mono, unk, unk),
            (ins_s, mono, inv, mono),
            (ins_s, unk, inv, unk),
        ] {
            assert_eq!(eval_method_pol(&ctx, e_unres, sym, r, &[a]), exp);
        }
        for ((cid, ce), sym, a, b, exp) in [
            (calls[0], min_s, mono, inv, mono),
            (calls[1], max_s, unk, mono, unk),
            (calls[2], bor_s, bit, inv, bit),
            (calls[3], band_s, mono, inv, unk),
            (calls[2], bor_s, bit, unk, unk),
            // Unresolved call/callee must fail closed to Unknown (never fail-open).
            ((e_unres, e_unres), min_s, mono, inv, unk),
            ((e_unres, e_unres), bor_s, inv, inv, unk),
        ] {
            assert_eq!(eval_call_pol(&ctx, cid, ce, sym, &[a, b]), exp);
        }
        assert_eq!(fold_monotone_operands(bit, &[]), unk);
        assert_eq!(fold_monotone_operands(Polarity::AntiMonotone, &[inv]), unk);
        assert_eq!(fold_monotone_operands(Polarity::DefMonotone, &[]), unk);
        assert_eq!(fold_monotone_operands(mono, &[]), mono);
    }
}
