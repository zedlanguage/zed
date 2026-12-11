//! Type checking and per-hole `Utf8String(...)` conversion planning for
//! interpolated string literals (`design/02-01 §6.4`).

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{ExprId, StringPart};
use zed_types::{TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::atom_bubble::{AtomBubblePolicy, merge_operand_atoms, split_arg_atoms};
use crate::calls::{CallSite, ResolvedCallArg};
use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::{FnSig, ParamSig, TypeEnv};
use crate::infer::{CheckInputs, CheckMode, Step, record};
use crate::ufcs::{collect_matching_candidates, resolve_overload_set};

/// Resolved conversion plan for one `${expr}` hole inside `Expr::StringInterp`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterpHolePlan {
    /// Selected `Utf8String(...)` callable (`None` for direct passthrough or error recovery).
    pub callee: Option<DefId>,
    /// Runtime failure-atom bubbling policy for the hole argument.
    pub bubble: AtomBubblePolicy,
    /// Resulting semantic type of converting this hole (including any bubbled atoms).
    pub out_ty: TypeId,
}

impl crate::env::TypedUnit {
    /// Returns per-hole `Utf8String(...)` conversion plans for an interpolated string `expr`.
    #[must_use]
    pub fn interp_holes(&self, expr: ExprId) -> Option<&[InterpHolePlan]> {
        self.interp_holes.get(&expr).map(Vec::as_slice)
    }
}

/// Schedules synthesis of every `${expr}` hole inside an interpolated string literal.
pub(crate) fn enter_string_interp(
    id: ExprId,
    parts: &[StringPart],
    span: Span,
    work: &mut Vec<Step>,
) {
    let mut holes = Vec::with_capacity(parts.len().div_ceil(2));
    for part in parts {
        if let StringPart::Hole(h) = *part {
            holes.push(h);
        }
    }
    work.reserve(holes.len() + 1);
    let holes_len = holes.len();
    work.push(Step::FinishStringInterp { id, holes, span });
    if holes_len > 0 {
        for part in parts.iter().rev() {
            if let StringPart::Hole(h) = *part {
                work.push(Step::EnterExpr {
                    id: h,
                    mode: CheckMode::Synth,
                });
            }
        }
    }
}

/// Resolves `Utf8String(hole)` conversion overloads for every interpolation hole,
/// propagating failure atoms identically to `"a" ++ Utf8String(e1) ++ "b"`.
pub(crate) fn finish_string_interp(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    holes: &[ExprId],
    span: Span,
    vals: &mut Vec<TypeId>,
) {
    let start = vals.len().saturating_sub(holes.len());
    let candidates = collect_utf8_candidates(inputs, id);
    let utf8_sym = inputs.interner.get("Utf8String").unwrap_or(SymId(0));

    let mut plans = Vec::with_capacity(holes.len());
    let mut bubbled_atoms = Vec::new();
    let mut saw_never = false;

    let hole_ctx = HoleCheckCtx {
        interp_id: id,
        utf8_sym,
        candidates: &candidates,
    };
    let temp_sigs = if candidates.is_empty() {
        Vec::new()
    } else {
        register_local_utf8_sigs(env, &candidates, utf8_sym)
    };
    for (&hole_id, &hole_ty) in holes.iter().zip(&vals[start..]) {
        let hole_span = inputs.ast.expr_span(hole_id).unwrap_or(span);
        if hole_ty == env.arena.never {
            saw_never = true;
            plans.push(InterpHolePlan {
                callee: None,
                bubble: AtomBubblePolicy::None,
                out_ty: env.arena.never,
            });
            continue;
        }
        let plan = check_single_hole(
            env,
            inputs,
            hole_ctx,
            hole_ty,
            hole_span,
            &mut bubbled_atoms,
        );
        if without_atoms(&mut env.arena, plan.out_ty) == env.arena.never {
            saw_never = true;
        }
        plans.push(plan);
    }
    vals.truncate(start);
    for d in temp_sigs {
        env.fn_sigs.remove(&d);
    }

    env.interp_holes.insert(id, plans);
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &bubbled_atoms);
    let final_ty = if saw_never {
        if bubbled == env.arena.never {
            env.arena.never
        } else {
            bubbled
        }
    } else if bubbled == env.arena.never {
        env.arena.str_ty
    } else {
        env.arena.union([env.arena.str_ty, bubbled])
    };
    record(env, id, final_ty, vals);
}

fn collect_utf8_candidates(inputs: &CheckInputs<'_>, id: ExprId) -> Vec<DefId> {
    match inputs.resolved.expr_resolution(id) {
        Some(Resolution::Single(d)) => vec![*d],
        Some(Resolution::Overload(set_id)) => inputs.resolved.overload_candidates(*set_id).to_vec(),
        _ => Vec::new(),
    }
}

#[derive(Clone, Copy)]
struct HoleCheckCtx<'a> {
    interp_id: ExprId,
    utf8_sym: SymId,
    candidates: &'a [DefId],
}

fn bubble_pure_atom_hole(
    env: &mut TypeEnv,
    hole_ty: TypeId,
    bubbled_atoms: &mut Vec<TypeId>,
) -> InterpHolePlan {
    let hole_atoms = extract_atoms(&mut env.arena, hole_ty);
    if hole_atoms != env.arena.never {
        bubbled_atoms.push(hole_atoms);
    }
    InterpHolePlan {
        callee: None,
        bubble: AtomBubblePolicy::None,
        out_ty: hole_ty,
    }
}

fn check_single_hole(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    hctx: HoleCheckCtx<'_>,
    hole_ty: TypeId,
    hole_span: Span,
    bubbled_atoms: &mut Vec<TypeId>,
) -> InterpHolePlan {
    let pure_hole = without_atoms(&mut env.arena, hole_ty);
    if hctx.candidates.is_empty() {
        if pure_hole == env.arena.never {
            return bubble_pure_atom_hole(env, hole_ty, bubbled_atoms);
        }
        return check_hole_without_overloads(env, inputs, hole_ty, hole_span, bubbled_atoms);
    }
    let arg = [ResolvedCallArg {
        label: None,
        ty: hole_ty,
        span: hole_span,
    }];
    // Pure-atom holes (e.g. `10 div 0 : #divByZero`) bubble directly only when
    // no in-scope `Utf8String(...)` overload accepts the raw atom type itself.
    if pure_hole == env.arena.never
        && collect_matching_candidates(env, inputs.interner, hctx.candidates, &arg)
            .0
            .is_empty()
    {
        return bubble_pure_atom_hole(env, hole_ty, bubbled_atoms);
    }
    let site = CallSite {
        call_id: hctx.interp_id,
        callee_expr: None,
        callee_ty: None,
        callee_name: hctx.utf8_sym,
        span: hole_span,
    };
    let ret_ty = resolve_overload_set(
        env,
        inputs.interner,
        inputs.source,
        site,
        None,
        hctx.candidates,
        &arg,
    );
    let callee = env.selected_calls.remove(hctx.interp_id.0);
    let bubble = env
        .call_arg_bubbles
        .remove(&hctx.interp_id)
        .and_then(|v| v.into_iter().next())
        .unwrap_or(AtomBubblePolicy::None);
    let ret_atoms = extract_atoms(&mut env.arena, ret_ty);
    if ret_atoms != env.arena.never {
        bubbled_atoms.push(ret_atoms);
    }
    check_hole_return_type(env, inputs, ret_ty, hole_span);
    InterpHolePlan {
        callee,
        bubble,
        out_ty: ret_ty,
    }
}

fn check_hole_return_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ret_ty: TypeId,
    hole_span: Span,
) {
    let pure_ret = without_atoms(&mut env.arena, ret_ty);
    if pure_ret != env.arena.never
        && !is_subtype(&env.arena, pure_ret, env.arena.str_ty).unwrap_or(false)
    {
        let diag = type_mismatch_diag(
            &env.arena,
            inputs.interner,
            MismatchDiag {
                code: E_TYPE_MISMATCH,
                expected: env.arena.str_ty,
                found: pure_ret,
                span: hole_span,
                context: "string interpolation conversion `Utf8String(...)` must return `Utf8String`",
                expected_span: None,
                repairs: Vec::new(),
            },
        );
        push_constrained_diag(env, inputs.interner, diag);
    }
}

fn register_local_utf8_sigs(env: &mut TypeEnv, candidates: &[DefId], name: SymId) -> Vec<DefId> {
    let mut added = Vec::new();
    for &d in candidates {
        if env.fn_sigs.contains_key(&d) {
            continue;
        }
        let Some(TypeNode::Fn { params, ret }) = env
            .effective_type(d)
            .and_then(|t| env.arena.get(t).cloned())
        else {
            continue;
        };
        let param_sigs = params
            .iter()
            .map(|&ty| ParamSig {
                name: SymId(0),
                ty,
                has_default: false,
                span: Span::synthetic(),
            })
            .collect();
        env.fn_sigs.insert(
            d,
            FnSig {
                def_id: d,
                name,
                params: param_sigs,
                ret_ty: ret,
                is_method: false,
                is_prelude: false,
                span: Span::synthetic(),
                ret_span: None,
            },
        );
        added.push(d);
    }
    added
}

fn check_hole_without_overloads(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    hole_ty: TypeId,
    hole_span: Span,
    bubbled_atoms: &mut Vec<TypeId>,
) -> InterpHolePlan {
    let str_ty = env.arena.str_ty;
    if let Some((_, atoms, bubble)) = split_arg_atoms(&mut env.arena, hole_ty, str_ty) {
        let out_ty = if atoms != env.arena.never {
            bubbled_atoms.push(atoms);
            env.arena.union([str_ty, atoms])
        } else {
            str_ty
        };
        return InterpHolePlan {
            callee: None,
            bubble,
            out_ty,
        };
    }
    if is_subtype(&env.arena, hole_ty, str_ty).unwrap_or(false) {
        return InterpHolePlan {
            callee: None,
            bubble: AtomBubblePolicy::None,
            out_ty: str_ty,
        };
    }
    let diag = type_mismatch_diag(
        &env.arena,
        inputs.interner,
        MismatchDiag {
            code: E_TYPE_MISMATCH,
            expected: str_ty,
            found: hole_ty,
            span: hole_span,
            context: "string interpolation hole requires `Utf8String` or an in-scope `Utf8String(...)` conversion",
            expected_span: None,
            repairs: Vec::new(),
        },
    );
    push_constrained_diag(env, inputs.interner, diag);
    InterpHolePlan {
        callee: None,
        bubble: AtomBubblePolicy::None,
        out_ty: str_ty,
    }
}
