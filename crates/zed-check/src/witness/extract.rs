//! Iterative AST-to-[`KeyExpr`] extraction for remap key maps (`R3-02a`).
//!
//! Uses explicit worklist frames and scoped local pure bindings so arbitrarily
//! deep arithmetic, tuple, block, or piecewise conditional key maps extract in
//! `O(n)` without native AST recursion or dropped dependencies.

use zed_domains::{FacetProofGrade, KeyExpr};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::{Int, Rat};
use zed_syntax::ast::{BinOp, Expr, ExprId, UnaryOp};
use zed_types::TypeNode;

use crate::lit::{eval_const_int, parse_int_lexeme};
use crate::witness::algebra::{combine_binary, merge_opaque, negate_key_expr, opaque_empty};
use crate::witness::extract_opaque::{
    dispatch_block, dispatch_call, dispatch_else, dispatch_field, dispatch_for, dispatch_match,
    dispatch_method_call, dispatch_nested_lambda, dispatch_record, dispatch_with,
    push_opaque_children,
};
use crate::witness::piecewise_ast::try_extract_if_piecewise;
use crate::witness::{WitnessContext, resolved_expr_def};

pub(crate) enum Frame {
    Eval(ExprId),
    PushVal(KeyExpr),
    UnaryNeg,
    Binary(BinOp),
    Tuple(usize),
    Tag(u32),
    VerifiedCall {
        target_id: u32,
        arity: usize,
        grade: FacetProofGrade,
        bijective: bool,
    },
    OpaqueCombine {
        arity: usize,
        depends_on_value: bool,
    },
    BindLocal {
        name: SymId,
    },
    BindMulti {
        names: Vec<SymId>,
    },
    DropTop,
    BlockRestore(Vec<(SymId, Option<KeyExpr>)>),
}

/// Extracts a pure algebraic [`KeyExpr`] from surface AST node `root`
/// iteratively without native recursion, also recording canonical keys for any
/// `@injective` calls referenced.
pub(crate) fn extract_key_expr(
    ctx: &WitnessContext<'_>,
    root: ExprId,
) -> (KeyExpr, Vec<(u32, String)>) {
    let mut locals: FastHashMap<SymId, KeyExpr> = FastHashMap::default();
    let mut targets: Vec<(u32, String)> = Vec::new();
    let expr = extract_with_locals(ctx, root, &mut locals, &mut targets);
    (expr, targets)
}

pub(crate) fn extract_with_locals(
    ctx: &WitnessContext<'_>,
    root: ExprId,
    locals: &mut FastHashMap<SymId, KeyExpr>,
    targets: &mut Vec<(u32, String)>,
) -> KeyExpr {
    let mut work = vec![Frame::Eval(root)];
    let mut vals: Vec<KeyExpr> = Vec::new();

    while let Some(frame) = work.pop() {
        match frame {
            Frame::Eval(eid) => dispatch_eval(ctx, eid, locals, targets, &mut work, &mut vals),
            Frame::PushVal(v) => vals.push(v),
            Frame::UnaryNeg => {
                let inner = vals.pop().unwrap_or_else(opaque_empty);
                vals.push(negate_key_expr(inner));
            }
            Frame::Binary(op) => {
                let rhs = vals.pop().unwrap_or_else(opaque_empty);
                let lhs = vals.pop().unwrap_or_else(opaque_empty);
                vals.push(combine_binary(op, lhs, rhs));
            }
            Frame::Tuple(n) => {
                let elems = pop_n(&mut vals, n);
                vals.push(KeyExpr::Tuple(elems));
            }
            Frame::Tag(tag_id) => {
                let inner = vals.pop().unwrap_or_else(opaque_empty);
                vals.push(KeyExpr::Tag {
                    tag_id,
                    inner: Box::new(inner),
                });
            }
            Frame::VerifiedCall {
                target_id,
                arity,
                grade,
                bijective,
            } => {
                let args = pop_n(&mut vals, arity);
                vals.push(KeyExpr::VerifiedCall {
                    target_id,
                    args,
                    grade,
                    bijective,
                });
            }
            Frame::OpaqueCombine {
                arity,
                depends_on_value,
            } => {
                let args = pop_n(&mut vals, arity);
                vals.push(merge_opaque(&args, depends_on_value));
            }
            Frame::BindLocal { name } => {
                let bound = vals.pop().unwrap_or_else(opaque_empty);
                locals.insert(name, bound);
            }
            Frame::BindMulti { names } => {
                let rhs = vals.pop().unwrap_or_else(opaque_empty);
                let opaque = merge_opaque(&[rhs], false);
                for name in names {
                    locals.insert(name, opaque.clone());
                }
            }
            Frame::DropTop => {
                let _ = vals.pop();
            }
            Frame::BlockRestore(saved) => restore_locals(locals, saved),
        }
    }
    vals.pop().unwrap_or_else(opaque_empty)
}

fn restore_locals(locals: &mut FastHashMap<SymId, KeyExpr>, saved: Vec<(SymId, Option<KeyExpr>)>) {
    for (name, prev) in saved.into_iter().rev() {
        if let Some(old) = prev {
            locals.insert(name, old);
        } else {
            locals.remove(&name);
        }
    }
}

fn dispatch_eval(
    ctx: &WitnessContext<'_>,
    eid: ExprId,
    locals: &mut FastHashMap<SymId, KeyExpr>,
    targets: &mut Vec<(u32, String)>,
    work: &mut Vec<Frame>,
    vals: &mut Vec<KeyExpr>,
) {
    let Some(expr) = ctx.ast.expr(eid) else {
        vals.push(opaque_empty());
        return;
    };
    match expr {
        Expr::Int(sym) => vals.push(parse_int_expr(ctx, *sym)),
        Expr::Rat(sym) => vals.push(parse_rat_expr(ctx, *sym)),
        Expr::Atom(sym) => vals.push(KeyExpr::ConstTag(sym.0)),
        Expr::Name(sym) => vals.push(resolve_name(ctx, eid, *sym, locals)),
        Expr::Index { receiver, index } => {
            dispatch_index(ctx, *receiver, *index, locals, work, vals)
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => push_neg(*operand, work),
        Expr::Binary { op, lhs, rhs } => push_binary(*op, *lhs, *rhs, work),
        Expr::Tuple(elems) => push_tuple(elems, work),
        Expr::Call { callee, args } => {
            dispatch_call(ctx, *callee, args, locals, targets, work, vals);
        }
        Expr::Field { receiver, field } => {
            dispatch_field(ctx, *receiver, *field, locals, work, vals);
        }
        Expr::Block { stmts, tail } => dispatch_block(ctx, stmts, *tail, locals, work, vals),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => dispatch_if(
            ctx,
            eid,
            (*cond, *then_branch, *else_branch),
            locals,
            targets,
            work,
            vals,
        ),
        Expr::Float(_)
        | Expr::String(_)
        | Expr::Bool(_)
        | Expr::This
        | Expr::OpFunc(_)
        | Expr::Error => vals.push(opaque_empty()),
        other => dispatch_opaque_eval(ctx, other, locals, work),
    }
}

fn dispatch_opaque_eval(
    ctx: &WitnessContext<'_>,
    expr: &Expr,
    locals: &mut FastHashMap<SymId, KeyExpr>,
    work: &mut Vec<Frame>,
) {
    match expr {
        Expr::Unary { operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        }
        | Expr::Loop { body: operand, .. } => push_opaque_children(work, &[*operand]),
        Expr::Range { start, end, .. } => push_range(*start, *end, work),
        Expr::InfixCall { lhs, rhs, .. } => push_opaque_children(work, &[*lhs, *rhs]),
        Expr::MethodCall { receiver, args, .. }
        | Expr::MutMethodCall { receiver, args, .. }
        | Expr::WithFacet {
            base: receiver,
            args,
            ..
        } => dispatch_method_call(ctx, *receiver, args, locals, work),
        Expr::Array(elems) => push_opaque_children(work, elems),
        Expr::StringInterp { parts, .. } => dispatch_string_interp(parts, work),
        Expr::Display(d) => dispatch_display(d, work),
        Expr::Record(fields) => dispatch_record(ctx, fields, locals, work),
        Expr::Else { expr: base, arms } => dispatch_else(*base, arms, work),
        Expr::Match { scrutinee, arms } => dispatch_match(*scrutinee, arms, work),
        Expr::With { base, updates } => dispatch_with(*base, updates, work),
        Expr::For { gens, guard, body } => dispatch_for(gens, *guard, *body, work),
        Expr::Lambda { params, body } => dispatch_nested_lambda(params, *body, locals, work),
        Expr::Annotated { expr, .. } => work.push(Frame::Eval(*expr)),
        _ => push_opaque_children(work, &[]),
    }
}

fn dispatch_string_interp(parts: &[zed_syntax::ast::StringPart], work: &mut Vec<Frame>) {
    let holes: Vec<ExprId> = parts
        .iter()
        .filter_map(|p| match *p {
            zed_syntax::ast::StringPart::Hole(h) => Some(h),
            zed_syntax::ast::StringPart::Literal(_) => None,
        })
        .collect();
    push_opaque_children(work, &holes);
}

fn dispatch_display(d: &zed_syntax::ast::DisplayExpr, work: &mut Vec<Frame>) {
    match d {
        zed_syntax::ast::DisplayExpr::Empty => push_opaque_children(work, &[]),
        zed_syntax::ast::DisplayExpr::Set(elems) => push_opaque_children(work, elems),
        zed_syntax::ast::DisplayExpr::Map(entries)
        | zed_syntax::ast::DisplayExpr::BiMap(entries) => {
            let flat: Vec<_> = entries.iter().flat_map(|&(k, v)| [k, v]).collect();
            push_opaque_children(work, &flat);
        }
    }
}

fn push_neg(operand: ExprId, work: &mut Vec<Frame>) {
    work.push(Frame::UnaryNeg);
    work.push(Frame::Eval(operand));
}

fn push_binary(op: BinOp, lhs: ExprId, rhs: ExprId, work: &mut Vec<Frame>) {
    work.push(Frame::Binary(op));
    work.push(Frame::Eval(rhs));
    work.push(Frame::Eval(lhs));
}

fn push_tuple(elems: &[ExprId], work: &mut Vec<Frame>) {
    work.push(Frame::Tuple(elems.len()));
    for &child in elems.iter().rev() {
        work.push(Frame::Eval(child));
    }
}

fn push_range(start: ExprId, end: Option<ExprId>, work: &mut Vec<Frame>) {
    if let Some(e) = end {
        push_opaque_children(work, &[start, e]);
    } else {
        push_opaque_children(work, &[start]);
    }
}

fn parse_int_expr(ctx: &WitnessContext<'_>, sym: SymId) -> KeyExpr {
    ctx.interner
        .resolve(sym)
        .and_then(|s| parse_int_lexeme(s, false))
        .map_or_else(opaque_empty, KeyExpr::ConstInt)
}

fn parse_rat_expr(ctx: &WitnessContext<'_>, sym: SymId) -> KeyExpr {
    ctx.interner
        .resolve(sym)
        .and_then(parse_rat_lexeme)
        .map_or_else(opaque_empty, KeyExpr::ConstRat)
}

fn dispatch_index(
    ctx: &WitnessContext<'_>,
    receiver: ExprId,
    index: ExprId,
    locals: &FastHashMap<SymId, KeyExpr>,
    work: &mut Vec<Frame>,
    vals: &mut Vec<KeyExpr>,
) {
    if let Some(coord) = try_tuple_index(ctx, receiver, index, locals) {
        vals.push(KeyExpr::Coord(coord));
    } else {
        push_opaque_children(work, &[receiver, index]);
    }
}

fn dispatch_if(
    ctx: &WitnessContext<'_>,
    eid: ExprId,
    parts: (ExprId, ExprId, Option<ExprId>),
    locals: &mut FastHashMap<SymId, KeyExpr>,
    targets: &mut Vec<(u32, String)>,
    work: &mut Vec<Frame>,
    vals: &mut Vec<KeyExpr>,
) {
    let (cond, then_branch, else_branch) = parts;
    if let Some(pw) = try_extract_if_piecewise(ctx, eid, locals, targets) {
        vals.push(pw);
        return;
    }
    if let Some(eb) = else_branch {
        push_opaque_children(work, &[cond, then_branch, eb]);
    } else {
        push_opaque_children(work, &[cond, then_branch]);
    }
}

/// Resolves a punned symbol (without an [`ExprId`]) against `locals`, `value_param`,
/// and `key_params`.
pub(crate) fn resolve_sym_only(
    ctx: &WitnessContext<'_>,
    sym: SymId,
    locals: &FastHashMap<SymId, KeyExpr>,
) -> KeyExpr {
    if let Some(bound) = locals.get(&sym) {
        return bound.clone();
    }
    if let Some((v_sym, _)) = ctx.value_param
        && sym == v_sym
    {
        return KeyExpr::Opaque {
            depends_on_value: true,
            depends_on_coords: Vec::new(),
        };
    }
    for (idx, &(k_sym, _, k_ty)) in ctx.key_params.iter().enumerate() {
        if sym == k_sym {
            if ctx.key_params.len() == 1
                && let Some(arity) = uniform_tuple_arity(ctx.arena, k_ty)
            {
                return KeyExpr::Tuple((0..arity as u32).map(KeyExpr::Coord).collect());
            }
            return KeyExpr::Coord(idx as u32);
        }
    }
    opaque_empty()
}

fn resolve_name(
    ctx: &WitnessContext<'_>,
    eid: ExprId,
    sym: SymId,
    locals: &FastHashMap<SymId, KeyExpr>,
) -> KeyExpr {
    if let Some(bound) = locals.get(&sym) {
        return bound.clone();
    }
    let resolved_def = resolved_expr_def(ctx.resolved, eid);
    if let Some((v_sym, v_def)) = ctx.value_param {
        let same = match (resolved_def, v_def) {
            (Some(a), Some(b)) => a == b,
            _ => sym == v_sym,
        };
        if same {
            return KeyExpr::Opaque {
                depends_on_value: true,
                depends_on_coords: Vec::new(),
            };
        }
    }
    for (idx, &(k_sym, k_def, k_ty)) in ctx.key_params.iter().enumerate() {
        let same = match (resolved_def, k_def) {
            (Some(a), Some(b)) => a == b,
            _ => sym == k_sym,
        };
        if same {
            if ctx.key_params.len() == 1
                && let Some(arity) = uniform_tuple_arity(ctx.arena, k_ty)
            {
                return KeyExpr::Tuple((0..arity as u32).map(KeyExpr::Coord).collect());
            }
            return KeyExpr::Coord(idx as u32);
        }
    }
    opaque_empty()
}

fn try_tuple_index(
    ctx: &WitnessContext<'_>,
    receiver: ExprId,
    index: ExprId,
    locals: &FastHashMap<SymId, KeyExpr>,
) -> Option<u32> {
    let Expr::Name(sym) = ctx.ast.expr(receiver)? else {
        return None;
    };
    if locals.contains_key(sym) || ctx.key_params.len() != 1 {
        return None;
    }
    let (k_sym, k_def, k_ty) = ctx.key_params[0];
    let resolved_def = resolved_expr_def(ctx.resolved, receiver);
    let same = match (resolved_def, k_def) {
        (Some(a), Some(b)) => a == b,
        _ => *sym == k_sym,
    };
    if !same {
        return None;
    }
    let arity = uniform_tuple_arity(ctx.arena, k_ty)?;
    let idx = eval_const_int(ctx.ast, ctx.interner, index)?.as_small()?;
    let u = u32::try_from(idx).ok()?;
    ((u as usize) < arity).then_some(u)
}

fn uniform_tuple_arity(arena: &zed_types::TypeArena, ty: zed_types::TypeId) -> Option<usize> {
    match arena.get(ty)? {
        TypeNode::Tuple(elems) => Some(elems.len()),
        TypeNode::Union(members) if !members.is_empty() => {
            let first = match arena.get(members[0])? {
                TypeNode::Tuple(elems) => elems.len(),
                _ => return None,
            };
            members
                .iter()
                .all(|&m| matches!(arena.get(m), Some(TypeNode::Tuple(e)) if e.len() == first))
                .then_some(first)
        }
        _ => None,
    }
}

fn parse_rat_lexeme(raw: &str) -> Option<Rat> {
    let stripped = raw.strip_suffix('r').unwrap_or(raw).replace('_', "");
    if let Some((whole, frac)) = stripped.split_once('.') {
        let combined = format!("{whole}{frac}");
        let num = parse_int_lexeme(&combined, false)?;
        let den = Int::from(10u64)
            .pow_checked(&Int::from(frac.len() as u64), 1024)
            .ok()?;
        return Rat::new(num, den).ok();
    }
    let n = parse_int_lexeme(&stripped, false)?;
    Some(Rat::from_int(n))
}

fn pop_n(vals: &mut Vec<KeyExpr>, n: usize) -> Vec<KeyExpr> {
    debug_assert!(vals.len() >= n, "witness extractor value stack underflow");
    let start = vals.len().saturating_sub(n);
    vals.split_off(start)
}
