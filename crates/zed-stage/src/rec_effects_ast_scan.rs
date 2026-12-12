//! Pattern local-binding counting, allocating builtin method classification,
//! and strict loop-variant (`initial`/`while`/primed-update) extraction for
//! [`super::scan_callable_decls`].

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, Expr, ExprId, InitTarget, Pat, PatId, Stmt, UnaryOp,
};

/// Extracted numeric loop variant metadata derived solely from the loop's own
/// `initial`, `while` guard, and primed variant update `v' = ...`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct LoopVarInfo {
    /// Strict lower bound proven on the variant inside the loop body (e.g. `k > 0` -> `1`).
    pub(crate) guard_lb: Option<Int>,
    /// Positive subtraction step when `v' = v - step` (`step >= 1`).
    pub(crate) linear_step: Option<Int>,
    /// Constant divisor `d >= 2` ONLY when the variant itself updates via `v' = v div d` / `v / d`.
    pub(crate) halving_divisor: Option<i64>,
}

pub(super) fn count_bind_targets(targets: &[BindTarget]) -> usize {
    targets
        .iter()
        .filter(|t| matches!(t, BindTarget::Name(_)))
        .count()
}

pub(super) fn count_pat_locals(ast: &AstArena, root: PatId) -> usize {
    let mut stack = vec![root];
    let mut count = 0usize;
    while let Some(pid) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(_) => count += 1,
            Pat::Atom {
                fields, positional, ..
            } => {
                stack.extend(positional.iter().copied());
                for f in fields {
                    if let Some(p) = f.pat {
                        stack.push(p);
                    } else {
                        count += 1;
                    }
                }
            }
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                for f in fields {
                    if let Some(p) = f.pat {
                        stack.push(p);
                    } else {
                        count += 1;
                    }
                }
            }
            Pat::Tuple(items) => stack.extend(items.iter().copied()),
            Pat::List { items, rest } => {
                stack.extend(items.iter().copied());
                count += usize::from(rest.is_some());
            }
            Pat::Or(alts) => stack.extend(alts.first().copied()),
            Pat::Is { binder, .. } if binder.is_some() => {
                count += 1;
            }
            _ => {}
        }
    }
    count
}

pub(super) fn is_builtin_allocating_combinator(name: &str) -> bool {
    matches!(
        name,
        "join3"
            | "joinN"
            | "zipN"
            | "intervalJoin"
            | "rangeUnion"
            | "rangeIntersect"
            | "rangeDiff"
            | "diff"
            | "classes"
            | "reindex"
            | "discard"
            | "discardTopDown"
            | "map"
            | "filter"
            | "scan"
            | "join"
    )
}

pub(super) fn is_builtin_allocating_method(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "filter"
            | "scan"
            | "join"
            | "push"
            | "pop"
            | "set"
            | "insert"
            | "remove"
            | "delete"
            | "patch"
            | "splice"
            | "concat"
            | "append"
            | "slice"
            | "sliceByKey"
            | "take"
            | "drop"
            | "reverse"
            | "sort"
            | "sortBy"
            | "sortByDesc"
            | "group"
            | "groupBy"
            | "chunkBy"
            | "flatMap"
            | "zip"
            | "unzip"
            | "keys"
            | "values"
            | "entries"
            | "orderedValues"
            | "toArray"
            | "toList"
            | "toSet"
            | "toMap"
            | "toSeq"
            | "toString"
            | "toBytes"
            | "split"
            | "chars"
            | "bytes"
            | "trim"
            | "replace"
            | "repeat"
            | "union"
            | "intersect"
            | "diff"
            | "symDiff"
            | "reindex"
            | "rekey"
            | "inverse"
            | "image"
            | "classes"
            | "discard"
            | "discardTopDown"
    )
}

pub(super) fn analyze_loop_variant(
    ast: &AstArena,
    interner: &Interner,
    body: ExprId,
) -> LoopVarInfo {
    let Some(Expr::Block { stmts, .. }) = ast.expr(body) else {
        return LoopVarInfo::default();
    };
    let mut init_names: FastHashSet<&str> = FastHashSet::default();
    let mut whiles: Vec<ExprId> = Vec::new();
    let mut updates: Vec<(&str, ExprId)> = Vec::new();
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::Initial { target, .. }) => match target {
                InitTarget::Typed { name, .. } => {
                    init_names.extend(interner.resolve(*name));
                }
                InitTarget::Names(syms) => {
                    init_names.extend(syms.iter().filter_map(|&sym| interner.resolve(sym)));
                }
                _ => {}
            },
            Some(Stmt::While(cond)) => whiles.push(*cond),
            Some(Stmt::Bind { targets, value, .. }) => {
                if let [BindTarget::Name(sym)] = targets.as_slice()
                    && let Some(raw) = interner.resolve(*sym)
                    && let Some(base) = raw.strip_suffix('\'')
                {
                    updates.push((base, *value));
                }
            }
            _ => {}
        }
    }
    for (base, rhs) in updates {
        if !init_names.contains(base) {
            continue;
        }
        let guard_lb = extract_loop_while_lb(ast, interner, &whiles, base);
        if let Some(d) = match_self_div_update(ast, interner, base, rhs) {
            return LoopVarInfo {
                guard_lb,
                linear_step: None,
                halving_divisor: Some(d),
            };
        }
        if let Some(step) = match_self_sub_update(ast, interner, base, rhs) {
            return LoopVarInfo {
                guard_lb,
                linear_step: Some(step),
                halving_divisor: None,
            };
        }
    }
    LoopVarInfo::default()
}

fn parse_int_lit(ast: &AstArena, interner: &Interner, mut eid: ExprId) -> Option<Int> {
    let mut negate = false;
    while let Some(Expr::Unary {
        op: UnaryOp::Neg,
        operand,
    }) = ast.expr(eid)
    {
        negate = !negate;
        eid = *operand;
    }
    let Expr::Int(sym) = ast.expr(eid)? else {
        return None;
    };
    let s = interner.resolve(*sym)?.replace('_', "");
    let val = Int::from(s.parse::<i128>().ok()?);
    Some(if negate { val.neg() } else { val })
}

fn is_named(ast: &AstArena, interner: &Interner, eid: ExprId, base: &str) -> bool {
    matches!(ast.expr(eid), Some(Expr::Name(sym)) if interner.resolve(*sym) == Some(base))
}

fn match_self_div_update(
    ast: &AstArena,
    interner: &Interner,
    base: &str,
    rhs: ExprId,
) -> Option<i64> {
    let Expr::Binary {
        op: BinOp::Div | BinOp::IntDiv,
        lhs,
        rhs: div_rhs,
    } = ast.expr(rhs)?
    else {
        return None;
    };
    if !is_named(ast, interner, *lhs, base) {
        return None;
    }
    let d = parse_int_lit(ast, interner, *div_rhs)?.as_small()?;
    (d >= 2).then_some(d)
}

fn match_self_sub_update(
    ast: &AstArena,
    interner: &Interner,
    base: &str,
    rhs: ExprId,
) -> Option<Int> {
    let Expr::Binary {
        op: BinOp::Sub,
        lhs,
        rhs: sub_rhs,
    } = ast.expr(rhs)?
    else {
        return None;
    };
    if !is_named(ast, interner, *lhs, base) {
        return None;
    }
    let step = parse_int_lit(ast, interner, *sub_rhs)?;
    step.is_positive().then_some(step)
}

fn extract_loop_while_lb(
    ast: &AstArena,
    interner: &Interner,
    whiles: &[ExprId],
    base: &str,
) -> Option<Int> {
    for &cond in whiles {
        let Some(Expr::Binary { op, lhs, rhs }) = ast.expr(cond) else {
            continue;
        };
        if is_named(ast, interner, *lhs, base)
            && let Some(c) = parse_int_lit(ast, interner, *rhs)
        {
            match op {
                BinOp::Gt => return Some(c.add(&Int::one())),
                BinOp::Ge => return Some(c),
                _ => {}
            }
        } else if is_named(ast, interner, *rhs, base)
            && let Some(c) = parse_int_lit(ast, interner, *lhs)
        {
            match op {
                BinOp::Lt => return Some(c.add(&Int::one())),
                BinOp::Le => return Some(c),
                _ => {}
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_syntax::ast::{AstArena, BindTarget, Expr, ExprId, InitTarget, PatId, Stmt};

    use super::{LoopVarInfo, analyze_loop_variant, count_pat_locals};

    #[test]
    fn ast_scan_handles_missing_pat_non_block_and_uninitialized_primed_updates() {
        let mut ast = AstArena::new();
        let mut interner = Interner::new();
        let sp = Span::synthetic();

        assert_eq!(count_pat_locals(&ast, PatId(999)), 0);
        let z_sym = interner.intern("z");
        let zp_sym = interner.intern("z'");
        let one_sym = interner.intern("1");
        let name_e = ast.alloc_expr(Expr::Name(z_sym), sp);
        assert_eq!(
            analyze_loop_variant(&ast, &interner, name_e),
            LoopVarInfo::default()
        );

        let one_e = ast.alloc_expr(Expr::Int(one_sym), sp);
        let sub_e = ast.alloc_expr(
            Expr::Binary {
                op: zed_syntax::ast::BinOp::Sub,
                lhs: name_e,
                rhs: one_e,
            },
            sp,
        );
        let fb_stmt = ast.alloc_stmt(
            Stmt::Initial {
                target: InitTarget::Indexed {
                    name: z_sym,
                    keys: Vec::new(),
                },
                value: one_e,
                carry_forward: false,
            },
            sp,
        );
        let uninit_upd = ast.alloc_stmt(
            Stmt::Bind {
                local: false,
                targets: vec![BindTarget::Name(zp_sym)],
                ty: None,
                value: sub_e,
            },
            sp,
        );
        let blk = ast.alloc_expr(
            Expr::Block {
                stmts: vec![fb_stmt, uninit_upd],
                tail: None,
            },
            sp,
        );
        assert_eq!(
            analyze_loop_variant(&ast, &interner, blk),
            LoopVarInfo::default()
        );
        let zero_e = ast.alloc_expr(Expr::Int(interner.intern("0")), sp);
        let neg_name = ast.alloc_expr(
            Expr::Unary {
                op: super::UnaryOp::Neg,
                operand: name_e,
            },
            sp,
        );
        let bad_int = ast.alloc_expr(Expr::Int(interner.intern("bad")), sp);
        let big_int = ast.alloc_expr(Expr::Int(interner.intern("99999999999999999999999999")), sp);
        assert!(super::parse_int_lit(&ast, &interner, neg_name).is_none());
        assert!(super::parse_int_lit(&ast, &interner, bad_int).is_none());
        assert!(super::parse_int_lit(&ast, &interner, ExprId(999)).is_none());
        for rhs in [
            ast.alloc_expr(
                Expr::Binary {
                    op: super::BinOp::Div,
                    lhs: name_e,
                    rhs: name_e,
                },
                sp,
            ),
            ast.alloc_expr(
                Expr::Binary {
                    op: super::BinOp::Div,
                    lhs: name_e,
                    rhs: one_e,
                },
                sp,
            ),
            ast.alloc_expr(
                Expr::Binary {
                    op: super::BinOp::Div,
                    lhs: name_e,
                    rhs: big_int,
                },
                sp,
            ),
        ] {
            assert!(super::match_self_div_update(&ast, &interner, "z", rhs).is_none());
        }
        assert!(super::match_self_div_update(&ast, &interner, "z", ExprId(999)).is_none());
        for rhs in [
            ast.alloc_expr(
                Expr::Binary {
                    op: super::BinOp::Sub,
                    lhs: name_e,
                    rhs: name_e,
                },
                sp,
            ),
            ast.alloc_expr(
                Expr::Binary {
                    op: super::BinOp::Sub,
                    lhs: name_e,
                    rhs: zero_e,
                },
                sp,
            ),
        ] {
            assert!(super::match_self_sub_update(&ast, &interner, "z", rhs).is_none());
        }
        assert!(super::match_self_sub_update(&ast, &interner, "z", ExprId(999)).is_none());
    }
}
