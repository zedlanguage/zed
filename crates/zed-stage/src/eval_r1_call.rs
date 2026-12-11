//! Pure R1 call dispatch for `eval_r1`: parenthesized callee resolution,
//! omitted default parameter evaluation, and sound 3-way failure-atom bubbling.

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution};
use zed_syntax::ast::{
    AstArena, Decl, DeclId, Expr, ExprId, Param, StringPart, Type as AstType, TypeId as AstTypeId,
};
use zed_zir::ConstVal;

use crate::eval_memo::CallMemo;
use crate::eval_ops::{ScopeFrames, const_val_mem_bytes, match_call_args_partial};
use crate::eval_r1::{EvalBudget, EvalCtx, EvalStep, ResidualReason, push_val};
use crate::eval_r1_kernel::eval_prelude_metered;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AtomParamFit {
    Accept,
    Bubble,
    Unknown,
}

enum FitTask {
    Enter(AstTypeId),
    CombineOr(usize),
    CombineAnd(usize),
}

pub(crate) fn enter_eval_string_interp(
    ctx: &EvalCtx<'_>,
    eid: ExprId,
    parts: &[StringPart],
    work: &mut Vec<EvalStep>,
) -> Result<(), ResidualReason> {
    let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(eid) else {
        return Err(ResidualReason::NonStaticOperand);
    };
    let is_prelude_utf8 = ctx.resolved.defs.get(*def_id).is_some_and(|info| {
        matches!(info.kind, DefKind::Prelude { is_func: true })
            && ctx.interner.resolve(info.name) == Some("Utf8String")
    });
    if !is_prelude_utf8 {
        return Err(ResidualReason::NonStaticOperand);
    }
    let holes: Vec<ExprId> = parts
        .iter()
        .filter_map(|p| match *p {
            StringPart::Hole(h) => Some(h),
            StringPart::Literal(_) => None,
        })
        .collect();
    work.push(EvalStep::StringInterpFinish(eid, holes.len()));
    for &h in holes.iter().rev() {
        work.push(EvalStep::Enter(h));
    }
    Ok(())
}

pub(crate) fn finish_eval_string_interp(
    ctx: &EvalCtx<'_>,
    interp_id: ExprId,
    hole_count: usize,
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
) -> Result<(), ResidualReason> {
    let start = vals.len().saturating_sub(hole_count);
    let hole_vals: Vec<ConstVal> = vals.drain(start..).collect();
    let drained_bytes: usize = hole_vals.iter().map(const_val_mem_bytes).sum();
    budget.release_bytes(drained_bytes);
    let Some(Expr::StringInterp { parts, .. }) = ctx.ast.expr(interp_id) else {
        return Err(ResidualReason::RuntimeFailure);
    };
    let mut out = String::new();
    let mut hole_iter = hole_vals.into_iter();
    for part in parts {
        match *part {
            StringPart::Literal(sym) => {
                let text = ctx
                    .interner
                    .resolve(sym)
                    .ok_or(ResidualReason::RuntimeFailure)?;
                out.push_str(text);
            }
            StringPart::Hole(_) => match hole_iter.next() {
                Some(ConstVal::Str(s)) => out.push_str(&s),
                _ => return Err(ResidualReason::RuntimeFailure),
            },
        }
    }
    push_val(ConstVal::Str(out), vals, budget)
}

#[expect(
    clippy::too_many_arguments,
    reason = "call dispatch threads eval context, call site, arity, scopes, work/value stacks, budget, and optional call memo"
)]
pub(crate) fn finish_eval_call(
    ctx: &EvalCtx<'_>,
    call_id: ExprId,
    argc: usize,
    scopes: &mut ScopeFrames,
    work: &mut Vec<EvalStep>,
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
    memo: &mut Option<&mut CallMemo<'_>>,
) -> Result<(), ResidualReason> {
    let start = vals.len().saturating_sub(argc);
    let args: Vec<ConstVal> = vals.drain(start..).collect();
    let drained_bytes: usize = args.iter().map(const_val_mem_bytes).sum();
    budget.release_bytes(drained_bytes);
    let (callee_id, ast_args) = match ctx.ast.expr(call_id) {
        Some(Expr::Call { callee, args }) => (*callee, args.as_slice()),
        _ => return Err(ResidualReason::RuntimeFailure),
    };
    let Some(Resolution::Single(def_id)) = ctx
        .resolved
        .expr_resolution(call_id)
        .or_else(|| ctx.resolved.expr_resolution(callee_id))
    else {
        return Err(ResidualReason::NonStaticOperand);
    };
    if let Some(info) = ctx.resolved.defs.get(*def_id)
        && matches!(info.kind, DefKind::Prelude { is_func: true })
        && let Some(name) = ctx.interner.resolve(info.name)
    {
        if ast_args.iter().any(|a| a.label.is_some()) {
            return Err(ResidualReason::NonStaticOperand);
        }
        let out = eval_prelude_metered(
            name,
            &args,
            Some(ctx.interner),
            ctx.atoms,
            budget.remaining_kernel_limits(),
            budget.max_pow_bits(),
        )?;
        return push_val(out, vals, budget);
    }
    let Some((decl_id, param_names, body)) = ctx.pure_fns.funcs.get(def_id) else {
        return Err(ResidualReason::Impure);
    };
    if args.is_empty()
        && param_names.is_empty()
        && let Some(val) = ctx.pure_fns.settled_zero_arg.get(def_id)
    {
        return push_val(val.clone(), vals, budget);
    }
    let assigned = match_call_args_partial(param_names, ast_args, args)?;
    let ast_params = decl_params(ctx.ast, *decl_id);
    let mut cache_key = None;
    if assigned.iter().all(Option::is_some) {
        if let Some(atom_val) =
            first_bubbled_atom_arg(ctx.ast, ctx.interner, ast_params, &assigned)?
        {
            return push_val(atom_val, vals, budget);
        }
        if let Some(m) = memo.as_deref_mut() {
            let ordered: Vec<ConstVal> = assigned.iter().filter_map(Clone::clone).collect();
            let (key, cached) = m.lookup_call(ctx, *def_id, &ordered);
            if let Some(val) = cached {
                return push_val(val, vals, budget);
            }
            cache_key = Some(key);
        }
    }
    push_call_frame_steps(
        param_names,
        ast_params,
        assigned,
        *def_id,
        *decl_id,
        *body,
        cache_key,
        scopes,
        work,
        budget,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "frame push threads params, args, callee ids, optional cache key, scopes, work stack, and budget"
)]
fn push_call_frame_steps(
    param_names: &[SymId],
    ast_params: &[Param],
    assigned: Vec<Option<ConstVal>>,
    def_id: DefId,
    decl_id: DeclId,
    body: ExprId,
    cache_key: Option<zed_hash::Digest>,
    scopes: &mut ScopeFrames,
    work: &mut Vec<EvalStep>,
    budget: &mut EvalBudget,
) -> Result<(), ResidualReason> {
    let CallFrameInit {
        frame,
        missing_defaults,
    } = build_call_frame(param_names, ast_params, assigned)?;
    let frame_bytes: usize = frame.values().map(const_val_mem_bytes).sum();
    budget.charge_bytes(frame_bytes)?;
    scopes.push_call(frame, frame_bytes);
    if let Some(key) = cache_key {
        work.push(EvalStep::CacheCallResult(key));
    }
    work.push(EvalStep::PopCallFrame);
    work.push(EvalStep::Enter(body));
    if !missing_defaults.is_empty() {
        work.push(EvalStep::CheckCallBubbles(def_id, decl_id));
        for (pname, def_expr) in missing_defaults.into_iter().rev() {
            work.push(EvalStep::BindLocal(pname));
            work.push(EvalStep::Enter(def_expr));
        }
    }
    Ok(())
}

struct CallFrameInit {
    frame: FastHashMap<SymId, ConstVal>,
    missing_defaults: Vec<(SymId, ExprId)>,
}

fn decl_params(ast: &AstArena, decl_id: DeclId) -> &[Param] {
    match ast.decl(decl_id) {
        Some(Decl::Function { params, .. } | Decl::Method { params, .. }) => params.as_slice(),
        _ => &[],
    }
}

fn build_call_frame(
    param_names: &[SymId],
    ast_params: &[Param],
    assigned: Vec<Option<ConstVal>>,
) -> Result<CallFrameInit, ResidualReason> {
    let mut frame: FastHashMap<SymId, ConstVal> = FastHashMap::default();
    let mut missing_defaults: Vec<(SymId, ExprId)> = Vec::new();
    for (idx, (&pname, slot)) in param_names.iter().zip(assigned).enumerate() {
        if let Some(v) = slot {
            frame.insert(pname, v);
        } else if let Some(param) = ast_params.get(idx)
            && let Some(def_expr) = param.default
        {
            missing_defaults.push((pname, def_expr));
        } else {
            return Err(ResidualReason::NonStaticOperand);
        }
    }
    Ok(CallFrameInit {
        frame,
        missing_defaults,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "post-default check threads eval context, callee def/decl, scopes, work/value stacks, budget, and optional call memo"
)]
pub(crate) fn check_call_frame_bubbles(
    ctx: &EvalCtx<'_>,
    def_id: DefId,
    decl_id: DeclId,
    scopes: &mut ScopeFrames,
    work: &mut Vec<EvalStep>,
    vals: &mut Vec<ConstVal>,
    budget: &mut EvalBudget,
    memo: &mut Option<&mut CallMemo<'_>>,
) -> Result<(), ResidualReason> {
    let params = decl_params(ctx.ast, decl_id);
    for param in params {
        if let Some(ConstVal::Atom(tag)) = scopes.lookup_local(param.name) {
            match classify_atom_param_fit(ctx.ast, ctx.interner, param.ty, *tag) {
                AtomParamFit::Accept => {}
                AtomParamFit::Bubble => {
                    let bubbled = ConstVal::Atom(*tag);
                    while let Some(step) = work.pop() {
                        if matches!(step, EvalStep::PopCallFrame) {
                            break;
                        }
                    }
                    budget.release_bytes(scopes.pop_call());
                    return push_val(bubbled, vals, budget);
                }
                AtomParamFit::Unknown => return Err(ResidualReason::NonStaticOperand),
            }
        }
    }
    if let Some(m) = memo.as_deref_mut() {
        let mut ordered = Vec::with_capacity(params.len());
        for p in params {
            let val = scopes
                .lookup_local(p.name)
                .ok_or(ResidualReason::RuntimeFailure)?;
            ordered.push(val.clone());
        }
        let (call_key, cached) = m.lookup_call(ctx, def_id, &ordered);
        if let Some(val) = cached {
            while let Some(step) = work.pop() {
                if matches!(step, EvalStep::PopCallFrame) {
                    break;
                }
            }
            budget.release_bytes(scopes.pop_call());
            return push_val(val, vals, budget);
        }
        if let Some(body_step) = work.pop()
            && let Some(pop_step) = work.pop()
        {
            work.push(EvalStep::CacheCallResult(call_key));
            work.push(pop_step);
            work.push(body_step);
        }
    }
    Ok(())
}

fn first_bubbled_atom_arg(
    ast: &AstArena,
    interner: &Interner,
    params: &[Param],
    assigned: &[Option<ConstVal>],
) -> Result<Option<ConstVal>, ResidualReason> {
    for (param, slot) in params.iter().zip(assigned.iter()) {
        if let Some(ConstVal::Atom(tag)) = slot {
            match classify_atom_param_fit(ast, interner, param.ty, *tag) {
                AtomParamFit::Accept => {}
                AtomParamFit::Bubble => return Ok(Some(ConstVal::Atom(*tag))),
                AtomParamFit::Unknown => return Err(ResidualReason::NonStaticOperand),
            }
        }
    }
    Ok(None)
}

/// Iteratively classifies whether a parameter type annotation accepts a bare
/// atom `#tag`, provably rejects it (must bubble), or requires full type
/// resolution (fail closed to dynamic residualization).
pub(crate) fn classify_atom_param_fit(
    ast: &AstArena,
    interner: &Interner,
    param_ty: Option<AstTypeId>,
    tag: SymId,
) -> AtomParamFit {
    let Some(root_ty) = param_ty else {
        return AtomParamFit::Unknown;
    };
    let mut tasks = vec![FitTask::Enter(root_ty)];
    let mut results: Vec<AtomParamFit> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            FitTask::Enter(tid) => step_fit_type(ast, interner, tid, tag, &mut tasks, &mut results),
            FitTask::CombineOr(n) => {
                let start = results.len().saturating_sub(n);
                let mut saw_accept = false;
                let mut all_bubble = true;
                for f in results.drain(start..) {
                    saw_accept |= f == AtomParamFit::Accept;
                    all_bubble &= f == AtomParamFit::Bubble;
                }
                results.push(if saw_accept {
                    AtomParamFit::Accept
                } else if all_bubble {
                    AtomParamFit::Bubble
                } else {
                    AtomParamFit::Unknown
                });
            }
            FitTask::CombineAnd(n) => {
                let start = results.len().saturating_sub(n);
                let mut saw_bubble = false;
                let mut all_accept = true;
                for f in results.drain(start..) {
                    saw_bubble |= f == AtomParamFit::Bubble;
                    all_accept &= f == AtomParamFit::Accept;
                }
                results.push(if saw_bubble {
                    AtomParamFit::Bubble
                } else if all_accept {
                    AtomParamFit::Accept
                } else {
                    AtomParamFit::Unknown
                });
            }
        }
    }
    results.pop().unwrap_or(AtomParamFit::Unknown)
}

fn step_fit_type(
    ast: &AstArena,
    interner: &Interner,
    tid: AstTypeId,
    tag: SymId,
    tasks: &mut Vec<FitTask>,
    results: &mut Vec<AtomParamFit>,
) {
    match ast.ty(tid) {
        Some(AstType::Atom(sym)) => results.push(if *sym == tag {
            AtomParamFit::Accept
        } else {
            AtomParamFit::Bubble
        }),
        Some(AstType::AnyAtom) => results.push(AtomParamFit::Accept),
        Some(AstType::Name(path)) if path.len() == 1 => {
            let fit = match interner.resolve(path[0]) {
                Some("any") => AtomParamFit::Accept,
                Some(
                    "int" | "bool" | "f64" | "f32" | "f16" | "bf16" | "rat" | "Utf8String"
                    | "Bytes" | "Unit" | "never",
                ) => AtomParamFit::Bubble,
                _ => AtomParamFit::Unknown,
            };
            results.push(fit);
        }
        Some(
            AstType::AtomApply { .. }
            | AstType::LitInt { .. }
            | AstType::LitRat { .. }
            | AstType::LitFloat { .. }
            | AstType::LitBool(_)
            | AstType::LitString(_)
            | AstType::Range { .. }
            | AstType::Array(_)
            | AstType::Tuple(_)
            | AstType::Record(_)
            | AstType::Arrow { .. },
        ) => results.push(AtomParamFit::Bubble),
        Some(AstType::Or(xs)) if !xs.is_empty() => {
            tasks.push(FitTask::CombineOr(xs.len()));
            tasks.extend(xs.iter().rev().map(|&x| FitTask::Enter(x)));
        }
        Some(AstType::And(xs)) if !xs.is_empty() => {
            tasks.push(FitTask::CombineAnd(xs.len()));
            tasks.extend(xs.iter().rev().map(|&x| FitTask::Enter(x)));
        }
        _ => results.push(AtomParamFit::Unknown),
    }
}

#[cfg(test)]
mod tests {
    use zed_span::Span;

    use super::*;

    #[test]
    fn atom_param_fit_classifies_unions_intersections_any_and_unknown_precisely() {
        let mut interner = Interner::new();
        let mut ast = AstArena::new();
        let sp = Span::synthetic();
        let ok = interner.intern("ok");
        let bad = interner.intern("bad");
        let any_sym = interner.intern("any");
        let int_sym = interner.intern("int");
        let alias_sym = interner.intern("MyInt");

        let t_ok = ast.alloc_type(AstType::Atom(ok), sp);
        let t_any_atom = ast.alloc_type(AstType::AnyAtom, sp);
        let t_any = ast.alloc_type(AstType::Name(vec![any_sym]), sp);
        let t_int = ast.alloc_type(AstType::Name(vec![int_sym]), sp);
        let t_alias = ast.alloc_type(AstType::Name(vec![alias_sym]), sp);
        let t_or_unk = ast.alloc_type(AstType::Or(vec![t_int, t_alias]), sp);
        let t_and_acc = ast.alloc_type(AstType::And(vec![t_ok, t_any]), sp);
        let t_and_bub = ast.alloc_type(AstType::And(vec![t_alias, t_int]), sp);
        let t_and_unk = ast.alloc_type(AstType::And(vec![t_alias, t_ok]), sp);

        assert_eq!(
            classify_atom_param_fit(&ast, &interner, None, bad),
            AtomParamFit::Unknown
        );
        assert_eq!(
            classify_atom_param_fit(&ast, &interner, Some(t_any_atom), bad),
            AtomParamFit::Accept
        );
        assert_eq!(
            classify_atom_param_fit(&ast, &interner, Some(t_any), bad),
            AtomParamFit::Accept
        );
        assert_eq!(
            classify_atom_param_fit(&ast, &interner, Some(t_or_unk), bad),
            AtomParamFit::Unknown
        );
        assert_eq!(
            classify_atom_param_fit(&ast, &interner, Some(t_and_acc), ok),
            AtomParamFit::Accept
        );
        assert_eq!(
            classify_atom_param_fit(&ast, &interner, Some(t_and_bub), bad),
            AtomParamFit::Bubble
        );
        assert_eq!(
            classify_atom_param_fit(&ast, &interner, Some(t_and_unk), ok),
            AtomParamFit::Unknown
        );
    }
}
