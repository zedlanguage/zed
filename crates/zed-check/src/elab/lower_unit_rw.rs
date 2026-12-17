//! ZIR emission of the unit pass's runtime rewrites
//! ([`crate::unit_rewrite::UnitRewrite`]).
//!
//! [`intercept`] runs on every popped worklist step of
//! [`crate::elab::lower_expr::lower_expr_iter`]. An expression with a recorded
//! rewrite is replaced by its operands followed by the rewrite program. A
//! built-in `.to("unit")` call without a recorded rewrite is refused, so an
//! unchecked conversion never reaches code generation.

#![forbid(unsafe_code)]

use zed_num::{CanonF32, CanonF64};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::unit_rewrite::{RwConst, RwNode, RwOp, UnitRewrite};

/// Unit-rewrite worklist steps.
#[derive(Clone, Copy, Debug)]
pub(crate) enum UnitRwStep {
    /// Enter `ExprId` without consulting the rewrite table.
    EnterRaw(ExprId),
    /// Pop the operands of `ExprId`'s rewrite and emit its program.
    Finish(ExprId),
}

/// Handles unit-rewrite steps. Returns the step to run normally, or `None`
/// when the step was consumed here.
pub(crate) fn intercept(
    ctx: &mut ZirLowerer<'_>,
    step: LowerStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<Option<LowerStep>, ElabError> {
    match step {
        LowerStep::EnterExpr(eid) => enter(ctx, eid, work).map(|done| (!done).then_some(step)),
        LowerStep::UnitRw(UnitRwStep::EnterRaw(eid)) => Ok(Some(LowerStep::EnterExpr(eid))),
        LowerStep::UnitRw(UnitRwStep::Finish(eid)) => {
            finish(ctx, eid, vals);
            Ok(None)
        }
        other => Ok(Some(other)),
    }
}

fn enter(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    let Some(rw) = ctx.typed.unit_rewrite(eid) else {
        return reject_unplanned_to(ctx, eid).map(|()| false);
    };
    let operands = match rw {
        UnitRewrite::Value { .. } => vec![eid],
        other => other.operands(),
    };
    work.push(LowerStep::UnitRw(UnitRwStep::Finish(eid)));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for &op in operands.iter().rev() {
        work.push(LowerStep::UnitRw(UnitRwStep::EnterRaw(op)));
    }
    Ok(true)
}

/// Refuses a built-in `x.to("unit")` call that the unit pass did not plan.
pub(crate) fn reject_unplanned_to(ctx: &ZirLowerer<'_>, eid: ExprId) -> Result<(), ElabError> {
    if is_builtin_to(ctx.ast, ctx.interner, ctx.typed, eid) {
        return Err(ElabError::UnsupportedExpr {
            kind: "unit conversion `.to` without a checked unit plan",
            span: ctx.ast.expr_span(eid).unwrap_or(Span::synthetic()),
        });
    }
    Ok(())
}

/// `true` for a `.to` method call that resolved to no user callee.
pub(crate) fn is_builtin_to(
    ast: &zed_syntax::ast::AstArena,
    interner: &zed_intern::Interner,
    typed: &crate::env::TypedUnit,
    eid: ExprId,
) -> bool {
    matches!(ast.expr(eid), Some(Expr::MethodCall { method, .. })
        if interner.resolve(*method) == Some("to"))
        && typed.selected_calls.get(eid.0).is_none()
}

fn finish(ctx: &mut ZirLowerer<'_>, eid: ExprId, vals: &mut Vec<ValueId>) {
    let Some(rw) = ctx.typed.unit_rewrite(eid) else {
        return;
    };
    let span = ctx.ast.expr_span(eid).unwrap_or(Span::synthetic());
    let typed = ctx.typed;
    let num_fact = ctx.ty_cache.lower_opt(&typed.arena, Some(rw.carrier()));
    let bool_fact = ctx
        .ty_cache
        .lower_opt(&typed.arena, Some(typed.arena.bool_ty));
    let inputs = match rw {
        UnitRewrite::Value { .. } => vec![pop_val(vals)],
        other => drain_vals(vals, other.operands().len()),
    };
    let mut out: Vec<ValueId> = Vec::with_capacity(rw.prog().nodes.len());
    for node in &rw.prog().nodes {
        let v = match node {
            RwNode::Input(i) => inputs.get(usize::from(*i)).copied().unwrap_or(ValueId(0)),
            RwNode::Const(c) => {
                let fact = match c {
                    RwConst::Bool(_) => bool_fact.clone(),
                    RwConst::Atom(sym) => EdgeFact::typed(ZirType::Atom(Some(*sym))),
                    _ => num_fact.clone(),
                };
                ctx.emit_const(ctx.cur_region, zir_const(c), fact, span)
            }
            RwNode::Prim(op, a, b) => {
                let at = |k: u16| out.get(usize::from(k)).copied().unwrap_or(ValueId(0));
                let args = if op.is_unary() {
                    vec![at(*a)]
                } else {
                    vec![at(*a), at(*b)]
                };
                let fact = if op.yields_bool() {
                    bool_fact.clone()
                } else {
                    num_fact.clone()
                };
                ctx.emit_prim(ctx.cur_region, zir_prim(*op), &args, fact, span)
            }
        };
        out.push(v);
    }
    vals.push(out.last().copied().unwrap_or(ValueId(0)));
}

fn zir_const(c: &RwConst) -> ConstVal {
    match c {
        RwConst::Int(n) => ConstVal::Int(n.clone()),
        RwConst::Rat(r) => ConstVal::Rat(r.clone()),
        RwConst::F64(b) => ConstVal::F64(CanonF64::new(f64::from_bits(*b))),
        RwConst::F32(b) => ConstVal::F32(CanonF32::new(f32::from_bits(*b))),
        RwConst::Bool(b) => ConstVal::Bool(*b),
        RwConst::Str(s) => ConstVal::Str(s.clone()),
        RwConst::Atom(s) => ConstVal::Atom(*s),
    }
}

const fn zir_prim(op: RwOp) -> PrimOp {
    match op {
        RwOp::Add => PrimOp::Add,
        RwOp::Mul => PrimOp::Mul,
        RwOp::Div => PrimOp::Div,
        RwOp::Neg => PrimOp::Neg,
        RwOp::Lt => PrimOp::Lt,
        RwOp::Le => PrimOp::Le,
        RwOp::Eq => PrimOp::Eq,
        RwOp::Ne => PrimOp::Ne,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::SymId;
    use zed_num::{Int, Rat};

    #[test]
    fn zir_const_and_prim_cover_all_variants() {
        let _ = zir_const(&RwConst::Int(Int::from(1)));
        let _ = zir_const(&RwConst::Rat(Rat::from_int(Int::from(2))));
        let _ = zir_const(&RwConst::F64(1.5_f64.to_bits()));
        let _ = zir_const(&RwConst::F32(2.5_f32.to_bits()));
        let _ = zir_const(&RwConst::Bool(true));
        let _ = zir_const(&RwConst::Str("m".to_owned()));
        let _ = zir_const(&RwConst::Atom(SymId(0)));
        for op in [
            RwOp::Add,
            RwOp::Mul,
            RwOp::Div,
            RwOp::Neg,
            RwOp::Lt,
            RwOp::Le,
            RwOp::Eq,
            RwOp::Ne,
        ] {
            let _ = zir_prim(op);
        }
    }

    fn lower_both(src: &str) {
        let mut interner = zed_intern::Interner::new();
        let (parsed, resolved, typed, _) =
            crate::elaborate_module_source(zed_span::FileId(0), src, &mut interner).expect("elab");
        let _ = crate::elab::lower_unit_to_kernel(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
    }

    #[test]
    fn lower_mut_method_pair_field_map_and_loop_step_bind() {
        let src = r#"
int.take_and_add(d: int) -> (int, int) = (this + d, this);

use_mut_places(m: Map(Utf8String, int)) -> int {
    x = 1;
    a = x*.take_and_add(2);
    rec = { v: 10, w: 20 };
    b = rec.v*.take_and_add(3);
    c = (m["k"]*.take_and_add(4)) else #notFound -> 0;
    a + b + c
}

loop_mut_step_bind() -> int = loop i {
    initial acc = 0;
    got = acc*.take_and_add(1);
    until i >= 3;
    acc' + got
};
"#;
        lower_both(src);
    }

    #[test]
    fn lower_packed_loop_without_outer_zero_guard_and_neg_init() {
        let src = r#"
packed_no_guard() -> int = loop i {
    initial a0 = 0;
    initial a1 = 1;
    initial a2 = 2;
    initial a3 = 3;
    initial a4 = 4;
    initial a5 = 5;
    initial a6 = 6;
    initial a7 = 7;
    initial a8 = 8;
    initial a9 = 9;
    a0' = a0 + 1;
    a1' = a1 + 1;
    a2' = a2 + 1;
    a3' = a3 + 1;
    a4' = a4 + 1;
    a5' = a5 + 1;
    a6' = a6 + 1;
    a7' = a7 + 1;
    a8' = a8 + 1;
    a9' = a9 + 1;
    if i >= 2 { break; };
    a0' + a9'
};

neg_only_init() {
    walk = loop t {
        initial walk::frames[-1].x = 1;
        while t < 3;
        x' = x + 1;
        x'
    };
    walk
}
"#;
        lower_both(src);
    }

    #[test]
    fn lower_reduce_set_short_circuit_and_empty() {
        let src = r#"
set_bool_reduce(s: Set(bool)) -> (bool, bool) = (
    s >< (&&) else #empty -> true,
    s >< (||) else #empty -> false
);

empty_reduce() -> int = ([] >< (+)) else #empty -> 0;
"#;
        lower_both(src);
    }

    #[test]
    fn lower_branch_bind_annotated_and_port_push_in_loops() {
        let src = r#"
branch_local_and_annot(flag: bool) -> int = loop i {
    initial a = 0;
    @pure if flag {
        tmp = a + 1;
        a' = tmp;
    } else {
        a' = a + 2;
    };
    if i >= 2 { break; };
    a'
};

push_decl_and_loop_stdio(xs: [int]) -> int {
    ack = stdout <- "start";
    r1 = loop i {
        initial s = 0;
        stdout <- "step";
        s' = s + 1;
        until i >= 2;
        s'
    };
    r2 = for x in xs {
        stdout <- "item";
        x
    };
    r1 + r2.len
}
"#;
        lower_both(src);
    }

    #[test]
    fn lower_closure_default_args_punned_interp_pat_as_into_and_ad() {
        let src = r#"
match_single_slot(x: #box(v: int) | #none) -> int = match x {
    #box(v: 1) -> 1,
    #box(v:) -> v,
    #none -> 0
};

helper_pun(x: int, y: int) -> int = x + y;

closure_defaults_and_puns(base: int) -> int {
    x = base + 1;
    y = base + 2;
    int.add_def(d: int = base) -> int = this + d;
    f = (k: int) -> k.add_def() + helper_pun(x:, y:);
    f(10)
}

interp_kernel_paths(n: int, s: Utf8String) -> Utf8String {
    a = "${n}";
    b = "${s}";
    c = "${n}-${s}";
    a ++ b ++ c
}

as_into_reduced_same_arity(m: Map(int, Map(int, int))) =
    m as r -> c -> v into r -> c -> v >< (+);

"#;
        lower_both(src);
        let ad_src = r#"
ad_fn(t: f64) -> f64 = t * t + t;
ad_subgrad_and_repeat(x: f64) -> f64 =
    grad(ad_fn, x) + grad(ad_fn, x) + grad((t: f64) -> t * t, x);
"#;
        lower_both(ad_src);
    }

    #[test]
    fn batch5_nested_ad_and_punned_local_order() {
        let ad_src = r#"
poly(x: f64) -> f64 = x * x * x;
d1(x: f64) -> f64 = grad(poly, x);
d2(x: f64) -> f64 = grad(d1, x);
"#;
        lower_both(ad_src);
        let pun_src = r#"
mk_pair(a: int, b: int) -> { a: int, b: int } = { a:, b: };
use_puns(seed: int) -> int {
    a = seed + 1;
    b = seed + 2;
    r = mk_pair(a:, b:);
    r.a + r.b
}
"#;
        lower_both(pun_src);
    }
}

#[cfg(test)]
mod d1_cov_wave_c {
    use crate::elab::lower_call_args::collect_default_dep_slots;
    use crate::elab::lower_closure::{CaptureInputs, CaptureScratch, compute_lambda_captures};
    use crate::elaborate_module_source;
    use zed_hash::FastHashMap;
    use zed_intern::Interner;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::{CallArg, Decl, DeclId, Expr, Param, PushTarget, RecordField, Stmt};

    #[test]
    fn d1_wave_c_closure_walk_and_call_arg_puns() {
        let mut interner = Interner::new();
        let (mut parsed, resolved, _typed, _) =
            elaborate_module_source(FileId(0), "main() -> int = 1;", &mut interner).expect("elab");
        let sp = Span::synthetic();
        let sym_a = interner.intern("a");
        let e_err = parsed.arena.alloc_expr(Expr::Error, sp);
        let e_without = parsed.arena.alloc_expr(
            Expr::Without {
                base: e_err,
                facet: sym_a,
                args: Some(vec![CallArg {
                    label: Some(sym_a),
                    value: None,
                    span: sp,
                }]),
            },
            sp,
        );
        let e_call_pun = parsed.arena.alloc_expr(
            Expr::Call {
                callee: e_err,
                args: vec![CallArg {
                    label: Some(sym_a),
                    value: None,
                    span: sp,
                }],
            },
            sp,
        );
        let e_rec_pun = parsed.arena.alloc_expr(
            Expr::Record(vec![RecordField {
                name: sym_a,
                value: None,
                span: sp,
            }]),
            sp,
        );
        let push_decl = parsed.arena.alloc_decl(
            Decl::Push {
                target: PushTarget {
                    path: vec![sym_a],
                    port: None,
                    keys: Vec::new(),
                },
                value: e_err,
            },
            sp,
        );
        let s_emit_some = parsed.arena.alloc_stmt(
            Stmt::Emit {
                target: Some(PushTarget {
                    path: vec![sym_a],
                    port: None,
                    keys: Vec::new(),
                }),
                value: e_without,
            },
            sp,
        );
        let s_emit_none = parsed.arena.alloc_stmt(
            Stmt::Emit {
                target: None,
                value: e_err,
            },
            sp,
        );
        let s_decl_missing = parsed.arena.alloc_stmt(Stmt::Decl(DeclId(u32::MAX)), sp);
        let s_decl_push = parsed.arena.alloc_stmt(Stmt::Decl(push_decl), sp);
        let body = parsed.arena.alloc_expr(
            Expr::Block {
                stmts: vec![s_emit_some, s_emit_none, s_decl_missing, s_decl_push],
                tail: Some(e_err),
            },
            sp,
        );

        let binder_defs = FastHashMap::default();
        let outer_locals = FastHashMap::default();
        let outer_scope_syms = FastHashMap::default();
        let inputs = CaptureInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            binder_defs: &binder_defs,
            outer_locals: &outer_locals,
            outer_scope_syms: &outer_scope_syms,
            has_this: false,
        };
        let mut scratch = CaptureScratch::with_defs(resolved.defs.len());
        let _ = compute_lambda_captures(&inputs, &[], body, &mut scratch);

        let params = vec![Param {
            name: sym_a,
            ty: None,
            default: Some(e_call_pun),
            span: sp,
        }];
        let _ = collect_default_dep_slots(
            &parsed.arena,
            &resolved,
            &binder_defs,
            &params,
            0,
            false,
            &[(0, 0, e_call_pun), (0, 0, e_rec_pun)],
        );
    }
}
