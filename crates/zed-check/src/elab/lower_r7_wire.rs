//! Iterative ZIR lowering for `R7-01/rt-compile`, `R7-03b/user-grammar`,
//! and `R7-03b/persist-store` (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, Purity, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals};
pub(crate) use crate::elab::lower_r7_wire_kernel::{
    KR7Step, run_r7_kernel_step, try_enter_r7_kernel_expr,
};
use crate::persist_store_wire::StoreOpKind;
use crate::rt_compile_wire::{DEFAULT_RT_COMPILE_MEM_LIMIT, DEFAULT_RT_COMPILE_WORK_LIMIT};
use crate::user_grammar_wire::{GrammarOpCall, GrammarOpKind};

/// ZIR worklist step for `R7` runtime compile, user-grammar, and store ops.
pub(crate) enum ZirR7Step {
    RtCompile {
        target_fid: i64,
        has_work: bool,
        has_mem: bool,
        static_count: usize,
        fact: EdgeFact,
        span: Span,
    },
    Grammar {
        kind: GrammarOpKind,
        rule_idx: u32,
        has_delim: bool,
        fact: EdgeFact,
        span: Span,
    },
    Store {
        kind: StoreOpKind,
        arg_count: usize,
        fact: EdgeFact,
        span: Span,
    },
}

/// Attempts to lower an `R7` expression (`compile`, grammar op, or `store_*`) into ZIR.
pub(crate) fn try_enter_r7_zir_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    if let Some(plan) = ctx.typed.r7.rt_compile_sites.get(&eid).cloned() {
        let target_fid = plan
            .target_def
            .and_then(|d| ctx.func_ids.get(d).copied())
            .map_or(-1i64, |fid| i64::from(fid.0));
        work.push(LowerStep::R7(Box::new(ZirR7Step::RtCompile {
            target_fid,
            has_work: plan.work_limit_expr.is_some(),
            has_mem: plan.mem_limit_expr.is_some(),
            static_count: plan.static_args.len(),
            fact: fact.clone(),
            span,
        })));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        for &s in plan.static_args.iter().rev() {
            work.push(LowerStep::EnterExpr(s));
        }
        work.push(LowerStep::EnterExpr(plan.target_expr));
        if let Some(m) = plan.mem_limit_expr {
            work.push(LowerStep::EnterExpr(m));
        }
        if let Some(w) = plan.work_limit_expr {
            work.push(LowerStep::EnterExpr(w));
        }
        return Ok(true);
    }
    if let Some(gop) = ctx.typed.r7.grammar_ops.get(&eid).copied() {
        let (arg_exprs, has_delim) = extract_grammar_arg_exprs(expr, gop);
        work.push(LowerStep::R7(Box::new(ZirR7Step::Grammar {
            kind: gop.kind,
            rule_idx: gop.rule_idx,
            has_delim,
            fact: fact.clone(),
            span,
        })));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        for &e in arg_exprs.iter().rev() {
            work.push(LowerStep::EnterExpr(e));
        }
        return Ok(true);
    }
    if let Some(sop) = ctx.typed.r7.store_ops.get(&eid).cloned() {
        let mut impure_fact = fact.clone();
        impure_fact.purity = Purity::Impure;
        work.push(LowerStep::R7(Box::new(ZirR7Step::Store {
            kind: sop.kind,
            arg_count: sop.arg_exprs.len(),
            fact: impure_fact,
            span,
        })));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        for &e in sop.arg_exprs.iter().rev() {
            work.push(LowerStep::EnterExpr(e));
        }
        return Ok(true);
    }
    Ok(false)
}

/// Finishes one [`ZirR7Step`] on the ZIR lowering value stack.
pub(crate) fn run_r7_zir_step(
    ctx: &mut ZirLowerer<'_>,
    step: ZirR7Step,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        ZirR7Step::RtCompile {
            target_fid,
            has_work,
            has_mem,
            static_count,
            fact,
            span,
        } => finish_zir_rt_compile(
            ctx,
            (target_fid, has_work, has_mem, static_count),
            fact,
            span,
            vals,
        ),
        ZirR7Step::Grammar {
            kind,
            rule_idx,
            has_delim,
            fact,
            span,
        } => finish_zir_grammar(ctx, kind, rule_idx, has_delim, fact, span, vals),
        ZirR7Step::Store {
            kind,
            arg_count,
            fact,
            span,
        } => finish_zir_store(ctx, kind, arg_count, fact, span, vals),
    }
    Ok(())
}

fn finish_zir_rt_compile(
    ctx: &mut ZirLowerer<'_>,
    spec: (i64, bool, bool, usize),
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let (target_fid, has_work, has_mem, static_count) = spec;
    let int_f = EdgeFact::typed(ZirType::Int);
    let pop_n = usize::from(has_work) + usize::from(has_mem) + 1 + static_count;
    let mut drained = drain_vals(vals, pop_n).into_iter();
    let work_v = if has_work {
        drained.next().unwrap_or(ValueId(0))
    } else {
        ctx.emit_const(
            ctx.cur_region,
            ConstVal::Int(Int::from(DEFAULT_RT_COMPILE_WORK_LIMIT as i64)),
            int_f.clone(),
            span,
        )
    };
    let mem_v = if has_mem {
        drained.next().unwrap_or(ValueId(0))
    } else {
        ctx.emit_const(
            ctx.cur_region,
            ConstVal::Int(Int::from(DEFAULT_RT_COMPILE_MEM_LIMIT as i64)),
            int_f.clone(),
            span,
        )
    };
    let target_v = drained.next().unwrap_or(ValueId(0));
    let fid_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(Int::from(target_fid)),
        int_f,
        span,
    );
    let mut ins = Vec::with_capacity(4 + static_count);
    ins.extend([fid_v, work_v, mem_v, target_v]);
    ins.extend(drained);
    let out = ctx.emit_prim(ctx.cur_region, PrimOp::RtCompile, &ins, fact, span);
    vals.push(out);
}

fn finish_zir_grammar(
    ctx: &mut ZirLowerer<'_>,
    kind: GrammarOpKind,
    rule_idx: u32,
    has_delim: bool,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let str_f = EdgeFact::typed(ZirType::Str);
    let mut drained = drain_vals(vals, 1 + usize::from(has_delim)).into_iter();
    let input_v = drained.next().unwrap_or(ValueId(0));
    let blob_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Bytes(ctx.typed.r7.user_grammars.zug1_blob.clone()),
        bytes_f,
        span,
    );
    let rule_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(Int::from(i64::from(rule_idx))),
        int_f,
        span,
    );
    let out = match kind {
        GrammarOpKind::Parse => ctx.emit_prim(
            ctx.cur_region,
            PrimOp::GrammarParse,
            &[blob_v, rule_v, input_v],
            fact,
            span,
        ),
        GrammarOpKind::Serialize => ctx.emit_prim(
            ctx.cur_region,
            PrimOp::GrammarSerialize,
            &[blob_v, rule_v, input_v],
            fact,
            span,
        ),
        GrammarOpKind::ParseRecover => {
            let delim_v = if has_delim {
                drained.next().unwrap_or(ValueId(0))
            } else {
                ctx.emit_const(ctx.cur_region, ConstVal::Str("\n".to_owned()), str_f, span)
            };
            ctx.emit_prim(
                ctx.cur_region,
                PrimOp::GrammarParseRecover,
                &[blob_v, rule_v, input_v, delim_v],
                fact,
                span,
            )
        }
    };
    vals.push(out);
}

fn finish_zir_store(
    ctx: &mut ZirLowerer<'_>,
    kind: StoreOpKind,
    arg_count: usize,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let arg_vals = drain_vals(vals, arg_count);
    let op_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(Int::from(i64::from(kind as u8))),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let sym_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Bytes(ctx.typed.r7.store_sym_blob.clone()),
        EdgeFact::typed(ZirType::Bytes),
        span,
    );
    let mut ins = Vec::with_capacity(2 + arg_vals.len());
    ins.push(op_v);
    ins.push(sym_v);
    ins.extend(arg_vals);
    let out = ctx.emit_prim(ctx.cur_region, PrimOp::StoreOp, &ins, fact, span);
    vals.push(out);
}

pub(crate) fn extract_grammar_arg_exprs(expr: &Expr, gop: GrammarOpCall) -> (Vec<ExprId>, bool) {
    match expr {
        Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. } => (vec![*receiver], false),
        Expr::MethodCall { receiver, args, .. } => {
            if gop.is_static {
                let es: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
                let has_delim = gop.kind == GrammarOpKind::ParseRecover && es.len() == 2;
                (es, has_delim)
            } else {
                (vec![*receiver], false)
            }
        }
        _ => (Vec::new(), false),
    }
}

#[cfg(test)]
mod tests {
    use crate::elab::lower_unit_to_kernel;
    use crate::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::FileId;

    #[test]
    fn grammar_parse_recover_prop_and_atom_payload_patterns() {
        let src = r#"
struct Tok grammar {
    w: alnum
}
rec_default(s: Utf8String) = Tok.parseTextRecovering(s);
rec_delim(s: Utf8String) = Tok.parseTextRecovering(s, ";");
ser_prop(t: Tok) -> Utf8String = t.serializeText;
pat_atom_rec(x: #pair(a: int, b: int) | #none) -> int = match x {
    #pair(a:, b:) -> a + b,
    #none -> 0
};
pat_atom_rec_nested(x: #tag({ a: int }) | #none) -> int = match x {
    #tag({ a: v }) -> v,
    #none -> 0
};
pat_atom_single_slot(x: #one(int) | #none) -> int = match x {
    #one(v) -> v,
    #none -> 0
};
"#;
        let mut interner = Interner::new();
        let (parsed, resolved, typed, _) =
            elaborate_module_source(FileId(0), src, &mut interner).expect("elab");
        assert!(
            lower_unit_to_kernel(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner
            )
            .is_ok()
        );
    }

    #[test]
    fn coll_args_to_sources_pun_and_user_facet_with() {
        let mut interner = Interner::new();
        let s = interner.intern("x");
        let args = [zed_syntax::ast::CallArg {
            label: Some(s),
            value: None,
            span: zed_span::Span::synthetic(),
        }];
        let srcs = crate::elab::lower_expr_coll::args_to_sources(&args);
        assert_eq!(srcs.len(), 1);
    }

    #[test]
    fn dot_assign_decl_push_and_closure_walk_emit_push() {
        let src = r#"
ack = stdout <- "hi";
push_top(msg: Utf8String) -> int {
    _a = stdout <- msg;
    1
}
"#;
        let mut interner = Interner::new();
        let parsed = zed_syntax::parse_module_with_mode(
            FileId(0),
            src,
            &mut interner,
            zed_syntax::SyntaxMode::DotAssign,
        );
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let prelude = crate::standard_prelude_with_collections(&mut interner);
        let resolved =
            zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = crate::check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(src),
        );
        let _ = crate::elab::lower_unit_to_zir(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
        let _ = lower_unit_to_kernel(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
        let cl_src = r#"
outer(msg: Utf8String) -> int {
    f = (k: int) -> {
        _a = stdout <- msg;
        _u = k with units("m");
        k
    };
    f(1)
}
"#;
        let p2 = zed_syntax::parse_module_with_mode(
            FileId(0),
            cl_src,
            &mut interner,
            zed_syntax::SyntaxMode::DotAssign,
        );
        let r2 = zed_resolve::resolve_unit(&p2.arena, &p2.top_decls, &interner, &prelude);
        let mut outer_locals = zed_hash::FastHashMap::default();
        let mut outer_scope_syms = zed_hash::FastHashMap::default();
        let mut binder_defs = zed_hash::FastHashMap::default();
        for raw in 0..r2.defs.len() {
            let did = zed_resolve::DefId(raw as u32);
            outer_locals.insert(did, zed_zir::ValueId(raw as u32));
            if let Some(info) = r2.def(did) {
                outer_scope_syms.insert(info.name, did);
                binder_defs.insert((info.name, info.span), did);
            }
        }
        let inputs = crate::elab::lower_closure::CaptureInputs {
            ast: &p2.arena,
            resolved: &r2,
            binder_defs: &binder_defs,
            outer_locals: &outer_locals,
            outer_scope_syms: &outer_scope_syms,
            has_this: false,
        };
        let mut scratch = crate::elab::lower_closure::CaptureScratch::with_defs(r2.defs.len());
        for raw in 0..p2.arena.expr_count() {
            let eid = zed_syntax::ast::ExprId(raw as u32);
            if let Some(zed_syntax::ast::Expr::Lambda { params, body, .. }) = p2.arena.expr(eid) {
                let _ = crate::elab::lower_closure::compute_lambda_captures(
                    &inputs,
                    params,
                    *body,
                    &mut scratch,
                );
            }
        }
    }
}
