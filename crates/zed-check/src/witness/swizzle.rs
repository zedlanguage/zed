//! Iterative AST-to-[`KeyExpr::BitSwizzle`] extractor for GF(2)-linear bit
//! swizzles and two-level affine+XOR key maps (Catalog Entry 10).

use zed_domains::{KeyDomain, KeyExpr};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefKind, Resolution};
use zed_syntax::ast::{BinOp, BindTarget, CallArg, Expr, ExprId, Stmt};

use crate::lit::parse_int_lexeme;
use crate::witness::swizzle_ops::{
    BitOp, BitVal, apply_bin_op, apply_bit_op, finalize_bit_val, identity_sym_vec,
};
use crate::witness::{WitnessContext, resolved_expr_def};

enum Step {
    Eval(ExprId),
    Bit(BitOp),
    Bin(BinOp),
    Bind(SymId),
    Restore(Vec<(SymId, Option<BitVal>)>),
}

/// Attempts to lower a surface AST expression containing primitive bitwise
/// operations (`bitXor`, `bitAnd`, `bitOr`, `shl`, `shr`) into [`KeyExpr::BitSwizzle`].
pub(crate) fn try_extract_bit_swizzle(
    ctx: &WitnessContext<'_>,
    root: ExprId,
    domains: &[KeyDomain],
) -> Option<KeyExpr> {
    if !contains_primitive_bit_op(ctx, root) {
        return None;
    }
    let val = eval_bit_expr(ctx, root)?;
    finalize_bit_val(val, domains)
}

fn is_primitive_bit_op(ctx: &WitnessContext<'_>, callee: ExprId) -> Option<BitOp> {
    let Some(Expr::Name(sym)) = ctx.ast.expr(callee) else {
        return None;
    };
    let is_prim_res = match ctx.resolved.expr_resolution(callee) {
        None => true,
        Some(Resolution::Single(def_id)) => ctx
            .resolved
            .def(*def_id)
            .is_some_and(|d| matches!(d.kind, DefKind::Prelude { .. })),
        _ => false,
    };
    if !is_prim_res {
        return None;
    }
    match ctx.interner.resolve(*sym) {
        Some("bitXor" | "bit_xor" | "xor") => Some(BitOp::Xor),
        Some("bitAnd" | "bit_and") => Some(BitOp::And),
        Some("bitOr" | "bit_or") => Some(BitOp::Or),
        Some("shl" | "bitShl" | "bit_shl") => Some(BitOp::Shl),
        Some("shr" | "bitShr" | "bit_shr") => Some(BitOp::Shr),
        _ => None,
    }
}

fn contains_primitive_bit_op(ctx: &WitnessContext<'_>, root: ExprId) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        match ctx.ast.expr(eid) {
            Some(Expr::Call { callee, args }) => {
                if is_primitive_bit_op(ctx, *callee).is_some() {
                    return true;
                }
                for a in args {
                    if let Some(e) = a.value {
                        stack.push(e);
                    }
                }
            }
            Some(Expr::Binary { lhs, rhs, .. }) => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            Some(Expr::Block { stmts, tail }) => {
                for &sid in stmts {
                    if let Some(Stmt::Bind { value, .. } | Stmt::Expr(value)) = ctx.ast.stmt(sid) {
                        stack.push(*value);
                    }
                }
                if let Some(t) = tail {
                    stack.push(*t);
                }
            }
            _ => {}
        }
    }
    false
}

fn eval_bit_expr(ctx: &WitnessContext<'_>, root: ExprId) -> Option<BitVal> {
    let mut work = vec![Step::Eval(root)];
    let mut vals: Vec<BitVal> = Vec::new();
    let mut locals: FastHashMap<SymId, BitVal> = FastHashMap::default();
    while let Some(step) = work.pop() {
        match step {
            Step::Eval(eid) => dispatch_bit_eval(ctx, eid, &locals, &mut work, &mut vals)?,
            Step::Bit(op) => {
                let (Some(rhs), Some(lhs)) = (vals.pop(), vals.pop()) else {
                    return None;
                };
                vals.push(apply_bit_op(op, lhs, rhs)?);
            }
            Step::Bin(op) => {
                let (Some(rhs), Some(lhs)) = (vals.pop(), vals.pop()) else {
                    return None;
                };
                vals.push(apply_bin_op(op, lhs, rhs)?);
            }
            Step::Bind(name) => {
                let v = vals.pop()?;
                locals.insert(name, v);
            }
            Step::Restore(saved) => {
                for (name, prev) in saved.into_iter().rev() {
                    if let Some(old) = prev {
                        locals.insert(name, old);
                    } else {
                        locals.remove(&name);
                    }
                }
            }
        }
    }
    vals.pop()
}

fn dispatch_bit_eval(
    ctx: &WitnessContext<'_>,
    eid: ExprId,
    locals: &FastHashMap<SymId, BitVal>,
    work: &mut Vec<Step>,
    vals: &mut Vec<BitVal>,
) -> Option<()> {
    match ctx.ast.expr(eid) {
        Some(Expr::Int(sym)) => {
            let n = ctx
                .interner
                .resolve(*sym)
                .and_then(|s| parse_int_lexeme(s, false))?;
            vals.push(BitVal::Const(n));
            Some(())
        }
        Some(Expr::Name(sym)) => {
            if let Some(bound) = locals.get(sym) {
                vals.push(bound.clone());
                return Some(());
            }
            let coord = resolve_key_coord(ctx, eid, *sym)?;
            vals.push(identity_sym_vec(coord));
            Some(())
        }
        Some(Expr::Call { callee, args }) => {
            let op = is_primitive_bit_op(ctx, *callee)?;
            let (a0, a1) = two_expr_args(args)?;
            work.push(Step::Bit(op));
            work.push(Step::Eval(a1));
            work.push(Step::Eval(a0));
            Some(())
        }
        Some(Expr::Binary { op, lhs, rhs }) => {
            work.push(Step::Bin(*op));
            work.push(Step::Eval(*rhs));
            work.push(Step::Eval(*lhs));
            Some(())
        }
        Some(Expr::Block { stmts, tail }) => {
            let tail_id = (*tail)?;
            let mut saved = Vec::new();
            let mut binds = Vec::new();
            for &sid in stmts {
                let Some(Stmt::Bind { targets, value, .. }) = ctx.ast.stmt(sid) else {
                    return None;
                };
                if targets.len() != 1 {
                    return None;
                }
                let BindTarget::Name(sym) = targets[0] else {
                    return None;
                };
                saved.push((sym, locals.get(&sym).cloned()));
                binds.push((sym, *value));
            }
            work.push(Step::Restore(saved));
            work.push(Step::Eval(tail_id));
            for (sym, val_eid) in binds.into_iter().rev() {
                work.push(Step::Bind(sym));
                work.push(Step::Eval(val_eid));
            }
            Some(())
        }
        _ => None,
    }
}

fn two_expr_args(args: &[CallArg]) -> Option<(ExprId, ExprId)> {
    match args {
        [a0, a1] => match (a0.value, a1.value) {
            (Some(e0), Some(e1)) => Some((e0, e1)),
            _ => None,
        },
        _ => None,
    }
}

fn resolve_key_coord(ctx: &WitnessContext<'_>, eid: ExprId, sym: SymId) -> Option<u32> {
    let resolved_def = resolved_expr_def(ctx.resolved, eid);
    for (idx, &(k_sym, k_def, _)) in ctx.key_params.iter().enumerate() {
        let same = match (resolved_def, k_def) {
            (Some(a), Some(b)) => a == b,
            _ => sym == k_sym,
        };
        if same {
            return Some(idx as u32);
        }
    }
    None
}
