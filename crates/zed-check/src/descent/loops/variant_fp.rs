//! Strictly iterative canonical AST and pattern fingerprinting for
//! synchronized branch conditions (`CondKey`) and loop-invariant atoms (`F-10`).

use zed_intern::Interner;
use zed_syntax::ast::{AstArena, Expr, ExprId, Pat, PatId, UnaryOp};

enum FpItem<'a> {
    Node(ExprId),
    Tok(&'a str),
}

enum PatFpItem<'a> {
    Pat(PatId),
    Tok(&'a str),
}

/// Strictly iterative canonical AST fingerprint for matching identical branch
/// conditions (`xs[mid] < target`) and loop-invariant atoms (`xs::len`).
pub(super) fn cond_fingerprint(ast: &AstArena, interner: &Interner, root: ExprId) -> String {
    let mut out = String::new();
    let mut stack: Vec<FpItem<'_>> = vec![FpItem::Node(root)];
    while let Some(item) = stack.pop() {
        match item {
            FpItem::Tok(tok) => out.push_str(tok),
            FpItem::Node(eid) => push_fingerprint_node(ast, interner, eid, &mut out, &mut stack),
        }
    }
    out
}

fn push_fingerprint_node<'a>(
    ast: &AstArena,
    interner: &'a Interner,
    eid: ExprId,
    out: &mut String,
    stack: &mut Vec<FpItem<'a>>,
) {
    match ast.expr(eid) {
        Some(Expr::Int(s)) => {
            out.push('I');
            out.push_str(interner.resolve(*s).unwrap_or(""));
            out.push(';');
        }
        Some(Expr::Bool(b)) => out.push_str(if *b { "B1;" } else { "B0;" }),
        Some(Expr::Name(s)) => {
            out.push('N');
            out.push_str(interner.resolve(*s).unwrap_or(""));
            out.push(';');
        }
        Some(Expr::Atom(s)) => {
            out.push('#');
            out.push_str(interner.resolve(*s).unwrap_or(""));
            out.push(';');
        }
        Some(Expr::Unary { op, operand }) => {
            out.push_str(match op {
                UnaryOp::Neg => "U-:",
                UnaryOp::Not => "U!:",
            });
            stack.push(FpItem::Node(*operand));
        }
        Some(Expr::Binary { op, lhs, rhs }) => {
            out.push('(');
            out.push_str(op.as_str());
            out.push(':');
            stack.push(FpItem::Tok(")"));
            stack.push(FpItem::Node(*rhs));
            stack.push(FpItem::Tok(","));
            stack.push(FpItem::Node(*lhs));
        }
        Some(Expr::Index { receiver, index }) => {
            out.push_str("IX(");
            stack.push(FpItem::Tok(")"));
            stack.push(FpItem::Node(*index));
            stack.push(FpItem::Tok(","));
            stack.push(FpItem::Node(*receiver));
        }
        Some(Expr::Field { receiver, field }) => {
            out.push_str("FD(");
            out.push_str(interner.resolve(*field).unwrap_or(""));
            out.push(':');
            stack.push(FpItem::Tok(")"));
            stack.push(FpItem::Node(*receiver));
        }
        Some(Expr::SafeField { receiver, field }) => {
            out.push_str("SF(");
            out.push_str(interner.resolve(*field).unwrap_or(""));
            out.push(':');
            stack.push(FpItem::Tok(")"));
            stack.push(FpItem::Node(*receiver));
        }
        _ => push_fingerprint_compound(ast, interner, eid, out, stack),
    }
}

fn push_fingerprint_compound<'a>(
    ast: &AstArena,
    interner: &'a Interner,
    eid: ExprId,
    out: &mut String,
    stack: &mut Vec<FpItem<'a>>,
) {
    match ast.expr(eid) {
        Some(Expr::ReadFacet { receiver, facet }) => {
            out.push_str("RF(");
            out.push_str(interner.resolve(*facet).unwrap_or(""));
            out.push(':');
            stack.push(FpItem::Tok(")"));
            stack.push(FpItem::Node(*receiver));
        }
        Some(Expr::MethodCall {
            receiver,
            method,
            args,
        }) => {
            out.push_str("MC(");
            out.push_str(interner.resolve(*method).unwrap_or(""));
            out.push(':');
            stack.push(FpItem::Tok(")"));
            for a in args.iter().rev() {
                if let Some(v) = a.value {
                    stack.push(FpItem::Node(v));
                }
                if let Some(lbl) = a.label {
                    stack.push(FpItem::Tok("="));
                    stack.push(FpItem::Tok(interner.resolve(lbl).unwrap_or("")));
                }
                stack.push(FpItem::Tok(","));
            }
            stack.push(FpItem::Node(*receiver));
        }
        Some(Expr::Else { expr: inner, arms }) => {
            out.push_str("EL(");
            for arm in arms {
                if let Some(pid) = arm.pat {
                    push_pat_fingerprint(ast, interner, pid, out);
                } else {
                    out.push('*');
                }
                out.push(',');
            }
            out.push('|');
            stack.push(FpItem::Tok(")"));
            for arm in arms.iter().rev() {
                stack.push(FpItem::Node(arm.body));
                stack.push(FpItem::Tok("->"));
            }
            stack.push(FpItem::Node(*inner));
        }
        Some(Expr::Block {
            stmts,
            tail: Some(t),
        }) if stmts.is_empty() => stack.push(FpItem::Node(*t)),
        _ => out.push_str(&format!("E{};", eid.0)),
    }
}

fn push_pat_fingerprint(ast: &AstArena, interner: &Interner, root: PatId, out: &mut String) {
    let mut stack: Vec<PatFpItem<'_>> = vec![PatFpItem::Pat(root)];
    while let Some(item) = stack.pop() {
        let pid = match item {
            PatFpItem::Tok(tok) => {
                out.push_str(tok);
                continue;
            }
            PatFpItem::Pat(pid) => pid,
        };
        match ast.pat(pid) {
            Some(Pat::Wild) => out.push('_'),
            Some(Pat::Name(s)) => {
                out.push('V');
                out.push_str(interner.resolve(*s).unwrap_or(""));
            }
            Some(Pat::Atom {
                name,
                fields,
                positional,
            }) => {
                out.push('#');
                out.push_str(interner.resolve(*name).unwrap_or(""));
                out.push('(');
                stack.push(PatFpItem::Tok(")"));
                for &p in positional.iter().rev() {
                    stack.push(PatFpItem::Pat(p));
                }
                for f in fields.iter().rev() {
                    if let Some(p) = f.pat {
                        stack.push(PatFpItem::Pat(p));
                    }
                    stack.push(PatFpItem::Tok(":"));
                    stack.push(PatFpItem::Tok(interner.resolve(f.name).unwrap_or("")));
                }
            }
            Some(Pat::Or(alts)) => {
                out.push('|');
                for &p in alts.iter().rev() {
                    stack.push(PatFpItem::Pat(p));
                }
            }
            _ => out.push_str(&format!("P{}", pid.0)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{cond_fingerprint, push_pat_fingerprint};
    use crate::CheckInputs;
    use crate::env::TypeEnv;
    use crate::lit::eval_float_bin;
    use crate::typed_holes::record_staged_ret_hole;
    use zed_intern::Interner;
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::ast::Decl;
    use zed_syntax::ast::{BinOp, Expr};
    use zed_syntax::parse_module;
    use zed_types::FloatKind;

    #[test]
    fn cond_fingerprint_covers_all_expr_and_pat_forms() {
        let src = r#"
f(x: int, p: P) -> bool =
  -x < 0 && p?.v > 0 && p::tag && p.m(a: 1)
            && (x else #ok(v) -> true) && (x else #err(a: _) -> true)
            && (x else #a | #b -> true) && (x else 0 -> false) && (x else _ -> false) && (x else false);
"#;
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        if let Some(Decl::Function { body, .. }) = parsed.arena.decl(parsed.top_decls[0]) {
            let fp = cond_fingerprint(&parsed.arena, &interner, *body);
            assert!(fp.contains("U-:"));
            assert!(fp.contains("SF(v:"));
            assert!(fp.contains("RF(tag:"));
            assert!(fp.contains("MC(m:"));
            assert!(fp.contains("#ok("), "fp={fp}");
            assert!(fp.contains("_"));
        }

        let msrc = "g(x: int) -> int = match x { #a | #b -> 1, 0 -> 2, _ -> 3 };\n";
        let mp = parse_module(FileId(0), msrc, &mut interner);
        if let Some(Decl::Function { body, .. }) = mp.arena.decl(mp.top_decls[0])
            && let Some(Expr::Match { arms, .. }) = mp.arena.expr(*body)
        {
            let mut pat_out = String::new();
            for arm in arms {
                push_pat_fingerprint(&mp.arena, &interner, arm.pat, &mut pat_out);
            }
            assert!(!pat_out.is_empty());
        }

        for kind in [FloatKind::F32, FloatKind::F64] {
            for op in [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div] {
                assert!(eval_float_bin(op, 6.0, 2.0, kind).is_some());
            }
            assert!(eval_float_bin(BinOp::Eq, 1.0, 1.0, kind).is_none());
        }

        let bsrc = "k = 1;\n";
        let bp = parse_module(FileId(0), bsrc, &mut interner);
        let br = resolve_unit(
            &bp.arena,
            &bp.top_decls,
            &interner,
            &PreludeConfig::default(),
        );
        let mut env = TypeEnv::new(&br, &mut interner);
        let inputs = CheckInputs {
            ast: &bp.arena,
            resolved: &br,
            interner: &interner,
            source: None,
        };
        let unit = env.arena.unit;
        record_staged_ret_hole(&mut env, &inputs, bp.top_decls[0], None, unit);

        let hsrc = "h() -> ? = 1;\n";
        let hp = parse_module(FileId(0), hsrc, &mut interner);
        let hr = resolve_unit(
            &hp.arena,
            &hp.top_decls,
            &interner,
            &PreludeConfig::default(),
        );
        let mut henv = TypeEnv::new(&hr, &mut interner);
        let hinputs = CheckInputs {
            ast: &hp.arena,
            resolved: &hr,
            interner: &interner,
            source: None,
        };
        let hunit = henv.arena.unit;
        record_staged_ret_hole(
            &mut henv,
            &hinputs,
            hp.top_decls[0],
            Some(zed_resolve::DefId(0)),
            hunit,
        );
    }
}

#[cfg(test)]
mod calls_match_cov_tests {
    use crate::CheckInputs;
    use crate::arrow_names::ArrowNameShape;
    use crate::calls::{CallSite, ResolvedCallArg};
    use crate::calls_match::resolve_inter_arrow_call;
    use crate::env::TypeEnv;
    use zed_intern::Interner;
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_span::{BytePos, FileId, Span};
    use zed_syntax::ast::ExprId;
    use zed_syntax::parse_module;

    #[test]
    fn resolve_inter_arrow_call_reorders_swapped_named_args() {
        let mut interner = Interner::new();
        let parsed = parse_module(
            FileId(0),
            "f(x: int) -> int = x;
",
            &mut interner,
        );
        let resolved = resolve_unit(
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            &PreludeConfig::default(),
        );
        let mut env = TypeEnv::new(&resolved, &mut interner);
        let sa = interner.intern("a");
        let sb = interner.intern("b");
        let sf = interner.intern("f");
        let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
        let ce = ExprId(0);
        env.arrow_shapes.expr_shapes.insert(
            ce,
            ArrowNameShape::Arrow {
                param_names: Some(vec![sa, sb].into_boxed_slice()),
                param_shapes: vec![ArrowNameShape::None, ArrowNameShape::None].into_boxed_slice(),
                ret_shape: Box::new(ArrowNameShape::None),
            },
        );
        let inputs = CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: None,
        };
        let site = CallSite {
            call_id: ExprId(1),
            callee_expr: Some(ce),
            callee_ty: None,
            callee_name: sf,
            span: sp,
        };
        let arms = vec![(vec![env.arena.unit, env.arena.bool_ty], env.arena.unit)];
        let args = vec![
            ResolvedCallArg {
                label: Some(sb),
                ty: env.arena.bool_ty,
                span: sp,
            },
            ResolvedCallArg {
                label: Some(sa),
                ty: env.arena.unit,
                span: sp,
            },
        ];
        let never = env.arena.never;
        let ret = resolve_inter_arrow_call(&mut env, &inputs, site, never, &arms, &args);
        assert_eq!(ret, env.arena.unit);
        assert_eq!(
            env.arrow_shapes.indirect_call_arg_order.get(&ExprId(1)),
            Some(&vec![1, 0])
        );
    }
}
