//! Iterative alpha-normalized BLAKE3 content addressing and conservative HC4
//! outer domain bound derivation for opaque `where` predicates
//! (`design/04-02 §1.2.2, §3.4`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, FiniteSet, Interval};
use zed_hash::Hasher;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_types::{TypeArena, TypeId, format_type};

use super::opaque::OpaqueAtomId;
use super::predicate::{WhereBinOp, WhereExpr, WhereUnaryOp};

const DOMAIN_OPAQUE_ATOM: &str = "zed.where.opaque.v1";
const MAX_OUTER_BITS: u64 = 4096;
/// Computes the alpha-normalized BLAKE3 [`OpaqueAtomId`] of `expr` in one
/// iterative pass (strictly invariant to renaming `binder`, `SymId` numbering,
/// and `TypeArena` allocation order).
#[must_use]
pub fn compute_opaque_atom_id(
    expr: &WhereExpr,
    binder: SymId,
    arena: &TypeArena,
    interner: &Interner,
) -> OpaqueAtomId {
    let mut h = Hasher::with_domain(DOMAIN_OPAQUE_ATOM);
    let mut stack: Vec<&WhereExpr> = vec![expr];
    while let Some(cur) = stack.pop() {
        hash_where_step(&mut h, cur, binder, arena, interner, &mut stack);
    }
    OpaqueAtomId(h.finish())
}

fn hash_where_step<'a>(
    h: &mut Hasher,
    cur: &'a WhereExpr,
    binder: SymId,
    arena: &TypeArena,
    interner: &Interner,
    stack: &mut Vec<&'a WhereExpr>,
) {
    if hash_where_leaf(h, cur, binder, interner) {
        return;
    }
    hash_where_compound(h, cur, arena, interner, stack);
}

fn hash_where_leaf(h: &mut Hasher, cur: &WhereExpr, binder: SymId, interner: &Interner) -> bool {
    match cur {
        WhereExpr::Var(sym) => {
            if *sym == binder {
                h.write_tag(0x01);
            } else {
                h.write_tag(0x02);
                h.write_str(interner.resolve(*sym).unwrap_or(""));
            }
        }
        WhereExpr::IntLit(n) => {
            h.write_tag(0x03);
            h.write_str(&n.to_string());
        }
        WhereExpr::FloatLit(f) => {
            h.write_tag(0x04);
            h.write_u64(f.to_bits());
        }
        WhereExpr::BoolLit(b) => {
            h.write_tag(0x05);
            h.write_bool(*b);
        }
        WhereExpr::StrLit(s) => {
            h.write_tag(0x06);
            h.write_str(s);
        }
        WhereExpr::AtomLit(sym) => {
            h.write_tag(0x07);
            h.write_str(interner.resolve(*sym).unwrap_or(""));
        }
        _ => return false,
    }
    true
}

fn hash_where_compound<'a>(
    h: &mut Hasher,
    cur: &'a WhereExpr,
    arena: &TypeArena,
    interner: &Interner,
    stack: &mut Vec<&'a WhereExpr>,
) {
    match cur {
        WhereExpr::Len(inner) => {
            h.write_tag(0x08);
            stack.push(inner);
        }
        WhereExpr::Field(inner, field) => {
            h.write_tag(0x09);
            h.write_str(interner.resolve(*field).unwrap_or(""));
            stack.push(inner);
        }
        WhereExpr::Unary(op, inner) => {
            h.write_tag(0x0A);
            h.write_u8(match op {
                WhereUnaryOp::Neg => 0,
                WhereUnaryOp::Not => 1,
            });
            stack.push(inner);
        }
        WhereExpr::Binary(op, lhs, rhs) => {
            h.write_tag(0x0B);
            h.write_u8(*op as u8);
            stack.push(rhs);
            stack.push(lhs);
        }
        WhereExpr::InRange {
            target,
            lo,
            hi,
            inclusive,
        } => {
            h.write_tag(0x0C);
            h.write_str(&lo.to_string());
            h.write_str(&hi.to_string());
            h.write_bool(*inclusive);
            stack.push(target);
        }
        WhereExpr::InSet { target, elems } => {
            h.write_tag(0x0D);
            h.write_u32(elems.len() as u32);
            for e in elems {
                h.write_str(&e.to_string());
            }
            stack.push(target);
        }
        WhereExpr::IsType { target, ty } => {
            h.write_tag(0x0E);
            h.write_str(&format_type(arena, interner, *ty));
            stack.push(target);
        }
        WhereExpr::Call {
            callee_digest,
            args,
            ..
        } => {
            h.write_tag(0x0F);
            h.write_digest(*callee_digest);
            h.write_u32(args.len() as u32);
            for arg in args.iter().rev() {
                stack.push(arg);
            }
        }
        _ => {}
    }
}
/// Derives conservative outer integer domain bounds for nonlinear predicates
/// via exact HC4 hull consistency (`design/04-02 §1.2.2, §3.4`), e.g.
/// `x * x < 100` -> `int[-9..=9]`, `x * x <= 100` -> `int[-10..=10]`.
#[must_use]
pub fn derive_outer_bound(
    arena: &mut TypeArena,
    binder: SymId,
    expr: &WhereExpr,
) -> Option<TypeId> {
    let WhereExpr::Binary(op, lhs, rhs) = expr else {
        return None;
    };
    let (eff_op, rhs_const) = if is_binder_square(lhs, binder)
        && let WhereExpr::IntLit(c) = rhs.as_ref()
    {
        (*op, c)
    } else if is_binder_square(rhs, binder)
        && let WhereExpr::IntLit(c) = lhs.as_ref()
        && let Some(flipped) = op.flip_cmp()
    {
        (flipped, c)
    } else {
        return None;
    };
    if rhs_const.bit_len() > MAX_OUTER_BITS {
        return None;
    }
    match eff_op {
        WhereBinOp::Lt => {
            if *rhs_const <= Int::zero() {
                Some(arena.never)
            } else {
                let k = int_isqrt_floor(&rhs_const.sub(&Int::one()));
                Some(arena.int_interval(Interval::closed(Bound::Finite(k.neg()), Bound::Finite(k))))
            }
        }
        WhereBinOp::Le => {
            if *rhs_const < Int::zero() {
                Some(arena.never)
            } else {
                let k = int_isqrt_floor(rhs_const);
                Some(arena.int_interval(Interval::closed(Bound::Finite(k.neg()), Bound::Finite(k))))
            }
        }
        WhereBinOp::Eq => {
            if *rhs_const < Int::zero() {
                Some(arena.never)
            } else if rhs_const.is_zero() {
                Some(arena.int_singleton(Int::zero()))
            } else {
                let k = int_isqrt_floor(rhs_const);
                if &k.mul(&k) == rhs_const {
                    Some(arena.int_set(FiniteSet::from_elements([k.neg(), k])))
                } else {
                    Some(arena.never)
                }
            }
        }
        _ => None,
    }
}

fn is_binder_square(expr: &WhereExpr, binder: SymId) -> bool {
    matches!(
        expr,
        WhereExpr::Binary(WhereBinOp::Mul, a, b)
            if matches!(a.as_ref(), WhereExpr::Var(s) if *s == binder)
                && matches!(b.as_ref(), WhereExpr::Var(s) if *s == binder)
    )
}
/// Exact integer floor square root `floor(sqrt(n))` for `0 <= n` with `n.bit_len() <= 4096`.
fn int_isqrt_floor(n: &Int) -> Int {
    if *n <= Int::zero() {
        return Int::zero();
    }
    if *n == Int::one() {
        return Int::one();
    }
    let mut lo = Int::one();
    let half_bits = ((n.bit_len() / 2) + 1) as u16;
    let mut hi = Int::pow2(half_bits);
    let two = Int::from(2i64);
    while lo < hi {
        let Ok(mid) = lo.add(&hi).add(&Int::one()).div_floor(&two) else {
            break;
        };
        if mid.mul(&mid) <= *n {
            lo = mid;
        } else {
            hi = mid.sub(&Int::one());
        }
    }
    lo
}

pub(super) fn wrap_where_neg(node: WhereExpr, neg: bool) -> WhereExpr {
    if neg {
        WhereExpr::Unary(WhereUnaryOp::Not, Box::new(node))
    } else {
        node
    }
}

pub(super) fn ast_binop_to_where(op: zed_syntax::ast::BinOp) -> Option<WhereBinOp> {
    use zed_syntax::ast::BinOp;
    match op {
        BinOp::Add => Some(WhereBinOp::Add),
        BinOp::Sub => Some(WhereBinOp::Sub),
        BinOp::Mul => Some(WhereBinOp::Mul),
        BinOp::IntDiv => Some(WhereBinOp::Div),
        BinOp::Mod => Some(WhereBinOp::Mod),
        BinOp::Eq => Some(WhereBinOp::Eq),
        BinOp::Ne => Some(WhereBinOp::Ne),
        BinOp::Lt => Some(WhereBinOp::Lt),
        BinOp::Le => Some(WhereBinOp::Le),
        BinOp::Gt => Some(WhereBinOp::Gt),
        BinOp::Ge => Some(WhereBinOp::Ge),
        BinOp::And => Some(WhereBinOp::And),
        BinOp::Or => Some(WhereBinOp::Or),
        _ => None,
    }
}

pub(super) fn callee_digest_for(
    resolved: &zed_resolve::ResolvedUnit,
    interner: &Interner,
    eid: zed_syntax::ast::ExprId,
    name: SymId,
    is_method: bool,
) -> zed_hash::Digest {
    let mut h = Hasher::with_domain("zed.where.callee.v1");
    h.write_bool(is_method);
    h.write_str(interner.resolve(name).unwrap_or(""));
    if let Some(zed_resolve::Resolution::Single(def_id)) = resolved.expr_resolution(eid) {
        h.write_u32(u32::try_from(def_id.index()).unwrap_or(u32::MAX));
    }
    h.finish()
}

pub(super) fn step_ast_pred_in_or_call(
    ast: &zed_syntax::ast::AstArena,
    resolved: &zed_resolve::ResolvedUnit,
    interner: &Interner,
    eid: zed_syntax::ast::ExprId,
    work: &mut Vec<super::predicate::AstPredStep>,
) -> Option<()> {
    use super::predicate::AstPredStep;
    use zed_syntax::ast::{BinOp, Expr, ExprId};
    match ast.expr(eid)? {
        Expr::Binary {
            op: op @ (BinOp::In | BinOp::NotIn),
            lhs,
            rhs,
        } => step_ast_pred_in(ast, interner, *lhs, *rhs, *op == BinOp::NotIn, work),
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let arg_ids: Vec<ExprId> = args.iter().map(|a| a.value).collect::<Option<_>>()?;
            let digest = callee_digest_for(resolved, interner, eid, *method, true);
            work.push(AstPredStep::FinishCall(*method, digest, arg_ids.len() + 1));
            work.extend(arg_ids.into_iter().rev().map(AstPredStep::Eval));
            work.push(AstPredStep::Eval(*receiver));
            Some(())
        }
        Expr::Call { callee, args } => {
            let Expr::Name(cname) = ast.expr(*callee)? else {
                return None;
            };
            let arg_ids: Vec<ExprId> = args.iter().map(|a| a.value).collect::<Option<_>>()?;
            if interner.resolve(*cname) == Some("len") && arg_ids.len() == 1 {
                work.push(AstPredStep::FinishLen);
                work.push(AstPredStep::Eval(arg_ids[0]));
                return Some(());
            }
            let digest = callee_digest_for(resolved, interner, eid, *cname, false);
            work.push(AstPredStep::FinishCall(*cname, digest, arg_ids.len()));
            work.extend(arg_ids.into_iter().rev().map(AstPredStep::Eval));
            Some(())
        }
        _ => None,
    }
}

fn step_ast_pred_in(
    ast: &zed_syntax::ast::AstArena,
    interner: &Interner,
    lhs: zed_syntax::ast::ExprId,
    rhs: zed_syntax::ast::ExprId,
    neg: bool,
    work: &mut Vec<super::predicate::AstPredStep>,
) -> Option<()> {
    use super::predicate::AstPredStep;
    use crate::lit::eval_const_int;
    use zed_syntax::ast::{DisplayExpr, Expr, RangeKind};
    match ast.expr(rhs)? {
        Expr::Range {
            start,
            kind,
            end: Some(hi_id),
        } => {
            let lo = eval_const_int(ast, interner, *start)?;
            let hi = eval_const_int(ast, interner, *hi_id)?;
            work.push(AstPredStep::FinishInRange {
                lo,
                hi,
                inclusive: *kind == RangeKind::Through,
                neg,
            });
            work.push(AstPredStep::Eval(lhs));
            Some(())
        }
        Expr::Display(DisplayExpr::Set(items)) => {
            let elems: Vec<Int> = items
                .iter()
                .map(|&e| eval_const_int(ast, interner, e))
                .collect::<Option<_>>()?;
            work.push(AstPredStep::FinishInSet { elems, neg });
            work.push(AstPredStep::Eval(lhs));
            Some(())
        }
        _ => None,
    }
}
/// Checks extra refinements on call arguments (including label-punned args) and
/// struct constructor fields, propagating refined return/struct provenance onto `call_id`.
pub(crate) fn check_call_and_ctor_refinements(
    env: &mut crate::env::TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    call_id: zed_syntax::ast::ExprId,
    arg_tys: &[TypeId],
) {
    use zed_syntax::ast::Expr;
    let Some(expr) = inputs.ast.expr(call_id) else {
        return;
    };
    let (recv_expr, call_args) = match expr {
        Expr::Call { args, .. } => (None, args.as_slice()),
        Expr::MethodCall { receiver, args, .. } | Expr::MutMethodCall { receiver, args, .. } => {
            (Some(*receiver), args.as_slice())
        }
        _ => return,
    };
    for a in call_args {
        if let Some(v) = a.value {
            super::check_refined_fn_value_escape(env, inputs, v, a.span, None);
        }
    }
    let Some(callee_def) = env.selected_calls.get(call_id.0).copied() else {
        return;
    };
    if let Some(ret_ex) = env.fn_ret_refined.get(&callee_def).cloned() {
        env.expr_refined.insert(call_id, ret_ex);
    }
    if env.struct_defs.contains_key(&callee_def) {
        super::opaque::check_ctor_refinements(env, inputs, call_id, callee_def, call_args, arg_tys);
        return;
    }
    let Some(sig) = env.fn_sigs.get(&callee_def).cloned() else {
        return;
    };
    let mut entries: Vec<(
        Option<SymId>,
        super::subtype::RefineValSource,
        zed_span::Span,
    )> = Vec::new();
    if let Some(r) = recv_expr {
        let rsp = inputs
            .ast
            .expr_span(r)
            .unwrap_or_else(zed_span::Span::synthetic);
        entries.push((None, super::subtype::RefineValSource::Expr(r), rsp));
    }
    for (idx, a) in call_args.iter().enumerate() {
        if let Some(v) = a.value {
            entries.push((a.label, super::subtype::RefineValSource::Expr(v), a.span));
        } else if let Some(lbl) = a.label {
            let pdef = super::opaque::resolve_pun_arg_def(env, call_id, idx, lbl);
            entries.push((
                Some(lbl),
                super::subtype::RefineValSource::PunDef(pdef),
                a.span,
            ));
        }
    }
    let resolved_args: Vec<crate::calls::ResolvedCallArg> = entries
        .iter()
        .enumerate()
        .map(|(i, &(label, _, span))| crate::calls::ResolvedCallArg {
            label,
            ty: arg_tys.get(i).copied().unwrap_or(env.arena.any),
            span,
        })
        .collect();
    let Ok(assigned) = crate::calls::assign_arg_slots(inputs.interner, &sig, &resolved_args) else {
        return;
    };
    for (slot_idx, got) in assigned.iter().enumerate() {
        if let Some(arg_idx) = got
            && let Some(ex) = env.param_refined.get(&(callee_def, slot_idx)).cloned()
        {
            let (_, src, sp) = entries[*arg_idx];
            let vty = arg_tys.get(*arg_idx).copied().unwrap_or(env.arena.any);
            super::subtype::check_extra_refinement_src(env, inputs, &ex, src, vty, sp, None);
        }
    }
}

/// Merges child [`super::ExtraRefinement`]s across an intersection type `A & B`.
pub(crate) fn merge_and_refinements(
    env: &mut crate::env::TypeEnv,
    tid: zed_syntax::ast::TypeId,
    children: &[zed_syntax::ast::TypeId],
    lowered: TypeId,
    span: zed_span::Span,
) -> TypeId {
    if lowered == env.arena.never {
        return lowered;
    }
    let mut merged = env.refined_metas.get(&tid).cloned().unwrap_or_default();
    for child in children {
        if let Some(ex) = env.refined_metas.get(child).cloned()
            && !merged.merge(ex)
        {
            return super::push_invalid_range(
                env,
                span,
                "contradictory intersection type refinement",
            );
        }
    }
    if !merged.is_empty() {
        env.refined_metas.insert(tid, merged);
    }
    lowered
}
