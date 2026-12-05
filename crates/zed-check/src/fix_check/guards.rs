//! Absence-guarded partial-map insertion, loose failure-atom exclusion, and
//! keyed-push uniqueness helpers backing [`super::updates`]
//! (`design/03-04 §4.6`, `design/06-04 §4.3 #11`, `R5-03/ddg-static-gen-b`).

use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, BinOp, DisplayExpr, Expr, ExprId, UnaryOp};
use zed_types::{TypeNode, has_atoms};

use super::monotone::{is_user_selected_method, is_user_selected_method_raw};
use super::polarity::{Polarity, PolarityCtx, eval_expr_polarity};
use crate::descent::numeric_expr::{AffineExpr, extract_affine_expr};
use crate::env::TypeEnv;

/// Recognizes an absence-guarded partial-map insert (`if k in m { m } else { m.set(k, v) }`
/// and negated/contains equivalents) while verifying key invariance, value
/// monotonicity, and absence of loose failure atoms (`F-09`).
pub(super) fn try_classify_absence_guarded_insert(
    env: &TypeEnv,
    pctx: &PolarityCtx<'_>,
    base: SymId,
    cond: ExprId,
    then_b: ExprId,
    else_b: ExprId,
) -> bool {
    let Some((guard_key, insert_on_then)) = parse_membership_guard(
        pctx.ast,
        pctx.selected_calls,
        pctx.resolved,
        pctx.interner,
        base,
        cond,
    ) else {
        return false;
    };
    if eval_expr_polarity(pctx, guard_key) != Polarity::Invariant {
        return false;
    }
    let (insert_br, id_br) = if insert_on_then {
        (then_b, else_b)
    } else {
        (else_b, then_b)
    };
    let Some(id_inner) = unwrap_single_expr_block(pctx.ast, id_br) else {
        return false;
    };
    if !matches!(pctx.ast.expr(id_inner), Some(Expr::Name(s)) if *s == base) {
        return false;
    }
    let Some(ins_inner) = unwrap_single_expr_block(pctx.ast, insert_br) else {
        return false;
    };
    let Some(Expr::MethodCall {
        receiver,
        method,
        args,
    }) = pctx.ast.expr(ins_inner)
    else {
        return false;
    };
    if !matches!(pctx.ast.expr(*receiver), Some(Expr::Name(s)) if *s == base)
        || !matches!(pctx.interner.resolve(*method), Some("set" | "insert"))
        || is_user_selected_method(pctx, ins_inner)
    {
        return false;
    }
    let [k_arg, v_arg] = args.as_slice() else {
        return false;
    };
    let (Some(set_key), Some(set_val)) = (k_arg.value, v_arg.value) else {
        return false;
    };
    simple_key_eq(pctx.ast, guard_key, set_key)
        && eval_expr_polarity(pctx, set_val) == Polarity::Invariant
        && !expr_yields_loose_failure_atoms(env, pctx.ast, set_val)
}

pub(super) fn parse_membership_guard(
    ast: &AstArena,
    selected_calls: &DenseMap<u32, DefId>,
    resolved: &ResolvedUnit,
    interner: &Interner,
    base: SymId,
    cond: ExprId,
) -> Option<(ExprId, bool)> {
    match ast.expr(cond)? {
        Expr::Unary {
            op: UnaryOp::Not,
            operand,
        } => {
            let (k, ins_then) =
                parse_membership_guard(ast, selected_calls, resolved, interner, base, *operand)?;
            Some((k, !ins_then))
        }
        Expr::Binary {
            op: BinOp::In,
            lhs,
            rhs,
        } if matches!(ast.expr(*rhs), Some(Expr::Name(s)) if *s == base) => Some((*lhs, false)),
        Expr::Binary {
            op: BinOp::NotIn,
            lhs,
            rhs,
        } if matches!(ast.expr(*rhs), Some(Expr::Name(s)) if *s == base) => Some((*lhs, true)),
        Expr::MethodCall {
            receiver,
            method,
            args,
        } if matches!(ast.expr(*receiver), Some(Expr::Name(s)) if *s == base)
            && interner.resolve(*method) == Some("contains")
            && args.len() == 1
            && !is_user_selected_method_raw(selected_calls, resolved, cond) =>
        {
            Some((args[0].value?, false))
        }
        _ => None,
    }
}

pub(super) fn unwrap_single_expr_block(ast: &AstArena, mut expr: ExprId) -> Option<ExprId> {
    while let Some(Expr::Block { stmts, tail }) = ast.expr(expr) {
        if !stmts.is_empty() {
            return None;
        }
        expr = (*tail)?;
    }
    Some(expr)
}

pub(super) fn is_map_type(env: &TypeEnv, expr: ExprId) -> bool {
    env.expr_types
        .get(expr.0)
        .and_then(|&ty| env.arena.get(ty))
        .is_some_and(|node| matches!(node, TypeNode::Morphism { .. }))
}

pub(super) fn base_looks_like_map(interner: &Interner, base: SymId) -> bool {
    matches!(interner.resolve(base), Some("m" | "map" | "memo" | "tbl"))
}

fn simple_key_eq(ast: &AstArena, a: ExprId, b: ExprId) -> bool {
    match (ast.expr(a), ast.expr(b)) {
        (Some(Expr::Name(x)), Some(Expr::Name(y)))
        | (Some(Expr::Int(x)), Some(Expr::Int(y)))
        | (Some(Expr::String(x)), Some(Expr::String(y)))
        | (Some(Expr::Atom(x)), Some(Expr::Atom(y))) => x == y,
        (Some(Expr::Bool(x)), Some(Expr::Bool(y))) => x == y,
        _ => false,
    }
}

/// Returns `true` iff `root` or any unhandled subexpression inside `root`
/// carries loose failure atoms in `env.expr_types` (`design/06-04 §4.3 #11`).
#[must_use]
pub(super) fn expr_yields_loose_failure_atoms(env: &TypeEnv, ast: &AstArena, root: ExprId) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        if env
            .expr_types
            .get(eid.0)
            .is_some_and(|&ty| has_atoms(&env.arena, ty))
        {
            return true;
        }
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        push_atom_check_children(expr, &mut stack);
    }
    false
}

fn push_atom_check_children(expr: &Expr, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::Else { arms, .. } => stack.extend(arms.iter().map(|a| a.body)),
        Expr::Unary { operand, .. }
        | Expr::Field {
            receiver: operand, ..
        } => {
            stack.push(*operand);
        }
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            stack.push(*lhs);
            stack.push(*rhs);
        }
        Expr::Call { callee, args } => {
            stack.push(*callee);
            stack.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::MethodCall { receiver, args, .. } => {
            stack.push(*receiver);
            stack.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.push(*cond);
            stack.push(*then_branch);
            if let Some(eb) = else_branch {
                stack.push(*eb);
            }
        }
        Expr::Match { scrutinee, arms } => {
            stack.push(*scrutinee);
            for arm in arms {
                if let Some(g) = arm.guard {
                    stack.push(g);
                }
                stack.push(arm.body);
            }
        }
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::Display(DisplayExpr::Set(xs)) => {
            stack.extend(xs.iter().copied());
        }
        Expr::Display(DisplayExpr::Map(pairs)) => {
            for &(k, v) in pairs {
                stack.push(k);
                stack.push(v);
            }
        }
        Expr::Block {
            stmts,
            tail: Some(t),
        } if stmts.is_empty() => stack.push(*t),
        _ => {}
    }
}

/// Static key form for proving pairwise distinctness across `m'[k_i] <- v_i` pushes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PushKeyForm {
    IntConst(Int),
    Affine { var: SymId, offset: Int },
    StrConst(SymId),
    AtomConst(SymId),
    BoolConst(bool),
    Opaque,
}

#[must_use]
pub(super) fn classify_push_key(
    ast: &AstArena,
    interner: &Interner,
    key_expr: ExprId,
) -> PushKeyForm {
    if let Some(aff) = extract_affine_expr(ast, interner, key_expr) {
        match aff {
            AffineExpr::Const(c) => return PushKeyForm::IntConst(c),
            AffineExpr::VarOffset { var, offset } => return PushKeyForm::Affine { var, offset },
            _ => {}
        }
    }
    match ast.expr(key_expr) {
        Some(Expr::String(s)) => PushKeyForm::StrConst(*s),
        Some(Expr::Atom(s)) => PushKeyForm::AtomConst(*s),
        Some(Expr::Bool(b)) => PushKeyForm::BoolConst(*b),
        _ => PushKeyForm::Opaque,
    }
}

pub(super) fn classify_keyed_push(
    env: &TypeEnv,
    pctx: &PolarityCtx<'_>,
    upd: &zed_syntax::ast::GenVarUpdate,
    push_keys: &mut Vec<PushKeyForm>,
) -> Result<(), bool> {
    let Some(stmt_id) = upd.stmt else {
        return Err(true);
    };
    let Some(zed_syntax::ast::Stmt::Push { target, value }) = pctx.ast.stmt(stmt_id) else {
        return Err(true);
    };
    let [key_expr] = target.keys.as_slice() else {
        return Err(true);
    };
    if eval_expr_polarity(pctx, *key_expr) != Polarity::Invariant {
        return Err(true);
    }
    if eval_expr_polarity(pctx, *value) != Polarity::Invariant
        || expr_yields_loose_failure_atoms(env, pctx.ast, *value)
    {
        return Err(false);
    }
    let key_form = classify_push_key(pctx.ast, pctx.interner, *key_expr);
    if push_keys
        .iter()
        .any(|prev| !push_keys_provably_distinct(prev, &key_form))
    {
        return Err(true);
    }
    push_keys.push(key_form);
    Ok(())
}

pub(super) fn check_definedness_args(
    env: &TypeEnv,
    pctx: &PolarityCtx<'_>,
    args: &[zed_syntax::ast::CallArg],
    is_insert_if_absent: bool,
) -> Result<Option<ExprId>, bool> {
    if is_insert_if_absent {
        let [k_arg, v_arg] = args else {
            return Err(true);
        };
        let (Some(k), Some(v)) = (k_arg.value, v_arg.value) else {
            return Err(true);
        };
        if eval_expr_polarity(pctx, k) != Polarity::Invariant {
            return Err(true);
        }
        if eval_expr_polarity(pctx, v) != Polarity::Invariant
            || expr_yields_loose_failure_atoms(env, pctx.ast, v)
        {
            return Err(false);
        }
        Ok(None)
    } else {
        let [delta_arg] = args else {
            return Err(true);
        };
        let delta = delta_arg.value.ok_or(true)?;
        if !matches!(
            eval_expr_polarity(pctx, delta),
            Polarity::Invariant | Polarity::DefMonotone
        ) || expr_yields_loose_failure_atoms(env, pctx.ast, delta)
        {
            return Err(false);
        }
        Ok(Some(delta))
    }
}

#[must_use]
pub(super) fn push_keys_provably_distinct(a: &PushKeyForm, b: &PushKeyForm) -> bool {
    match (a, b) {
        (PushKeyForm::IntConst(x), PushKeyForm::IntConst(y)) => x != y,
        (
            PushKeyForm::Affine {
                var: v1,
                offset: o1,
            },
            PushKeyForm::Affine {
                var: v2,
                offset: o2,
            },
        ) => v1 == v2 && o1 != o2,
        (PushKeyForm::StrConst(x), PushKeyForm::StrConst(y)) => x != y,
        (PushKeyForm::AtomConst(x), PushKeyForm::AtomConst(y)) => x != y,
        (PushKeyForm::BoolConst(x), PushKeyForm::BoolConst(y)) => x != y,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::FileId;
    use zed_syntax::{ast::Decl, parse_module};

    #[test]
    fn guards_edges() {
        let mut i = Interner::new();
        let src = "f(m: int, x: int) = (m.insertIfAbsent(x), m.insertIfAbsent(m, 1), m.insertIfAbsent(1, !m), m.insertIfAbsent(a:, b:), m.mergeNew(), m.mergeNew(!m), x * x, true, true);";
        let p = parse_module(FileId(0), src, &mut i);
        let prelude = crate::standard_prelude_with_collections(&mut i);
        let res = zed_resolve::resolve_unit(&p.arena, &p.top_decls, &i, &prelude);
        let env = TypeEnv::new(&res, &mut i);
        let (m_sym, mp_sym) = (i.intern("m"), i.intern("m'"));
        let (gv, sl, mf, vo) = (
            [m_sym].into_iter().collect(),
            zed_hash::FastHashSet::default(),
            zed_hash::FastHashSet::default(),
            zed_hash::FastHashMap::default(),
        );
        let pctx = PolarityCtx {
            ast: &p.arena,
            resolved: &res,
            selected_calls: &env.selected_calls,
            interner: &i,
            gen_vars: &gv,
            var_orders: &vo,
            step_locals: &sl,
            monotone_defs: &mf,
            this_polarity: Polarity::Invariant,
            disallow_arith_shift: false,
        };
        let xs = match p.arena.decl(p.top_decls[0]) {
            Some(Decl::Function { body, .. }) => match p.arena.expr(*body) {
                Some(Expr::Tuple(xs)) => xs.as_slice(),
                _ => &[],
            },
            _ => &[],
        };
        let mut all_ok = xs.len() == 9;
        for (idx, &xe) in xs.iter().take(6).enumerate() {
            all_ok &= matches!(
                p.arena.expr(xe),
                Some(Expr::MethodCall { args, .. })
                    if check_definedness_args(&env, &pctx, args, idx < 4).is_err()
            );
        }
        let upd_none = zed_syntax::ast::GenVarUpdate {
            sym: mp_sym,
            base_sym: Some(m_sym),
            kind: zed_syntax::ast::GenVarUpdateKind::PrimedKeyedPush,
            local: false,
            top_level: true,
            span: zed_span::Span::synthetic(),
            stmt: None,
            expr: None,
        };
        let mut keys = Vec::new();
        all_ok &= classify_push_key(&p.arena, &i, xs[6]) == PushKeyForm::Opaque
            && simple_key_eq(&p.arena, xs[7], xs[8])
            && !push_keys_provably_distinct(&PushKeyForm::Opaque, &PushKeyForm::Opaque)
            && classify_keyed_push(&env, &pctx, &upd_none, &mut keys) == Err(true)
            && Polarity::AntiMonotone.join(Polarity::AntiMonotone) == Polarity::AntiMonotone
            && Polarity::Monotone.join(Polarity::AntiMonotone) == Polarity::Unknown;
        assert!(all_ok);
    }

    #[test]
    fn polarity_edges() {
        let cases = [
            ("f(x: int) = \"a=${x}\";", false, Polarity::Invariant),
            ("f(x: int) = #tag(x);", false, Polarity::Invariant),
            ("f(k: int) = -k;", false, Polarity::AntiMonotone),
            ("f(k: int) = -k;", true, Polarity::Unknown),
            ("f(k: int) = k + 1;", false, Polarity::Monotone),
            ("f(k: int) = 1 - k;", false, Polarity::AntiMonotone),
            (
                "f(s: Set(int)) = 1 not in s;",
                false,
                Polarity::AntiMonotone,
            ),
            ("f(k: int) = k >= 0;", false, Polarity::Monotone),
            ("f(k: int) = 0 >= k;", false, Polarity::AntiMonotone),
            (
                "f(s: Set(bool)) = if s.contains(true) { true } else { false };",
                false,
                Polarity::Unknown,
            ),
            (
                "f(s: Set(bool)) = { local t = true; t };",
                false,
                Polarity::Unknown,
            ),
            ("f(x: int) = { x: };", false, Polarity::Unknown),
            ("f(x: int) = ((z: int) -> z)(x);", false, Polarity::Unknown),
            ("f(k: int) = max(k, 1);", false, Polarity::Monotone),
        ];
        for (esrc, ds, exp) in cases {
            let mut ii = Interner::new();
            let pp = parse_module(FileId(0), esrc, &mut ii);
            let pre2 = crate::standard_prelude_with_collections(&mut ii);
            let res2 = zed_resolve::resolve_unit(&pp.arena, &pp.top_decls, &ii, &pre2);
            let env2 = TypeEnv::new(&res2, &mut ii);
            let (g2, s2, m2, vo2) = (
                [ii.intern("s"), ii.intern("k")].into_iter().collect(),
                [ii.intern("loc")].into_iter().collect(),
                zed_hash::FastHashSet::default(),
                zed_hash::FastHashMap::default(),
            );
            let c2 = PolarityCtx {
                ast: &pp.arena,
                resolved: &res2,
                selected_calls: &env2.selected_calls,
                interner: &ii,
                gen_vars: &g2,
                var_orders: &vo2,
                step_locals: &s2,
                monotone_defs: &m2,
                this_polarity: Polarity::Invariant,
                disallow_arith_shift: ds,
            };
            assert!(matches!(
                pp.arena.decl(pp.top_decls[0]),
                Some(Decl::Function { body: b2, .. }) if eval_expr_polarity(&c2, *b2) == exp
            ));
        }
    }
}
