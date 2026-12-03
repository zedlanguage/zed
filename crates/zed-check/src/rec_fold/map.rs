//! Regular parameterized `.map(Param: f, ...)` checking (`design/04-01 §5.3`).
//!
//! Enforces strictly named parameter callbacks (even when a type parameter is
//! declared `positional`), verifies strictly positive value-position
//! occurrences of every mapped type parameter via [`super::value_pos`],
//! synthesizes the canonical transformed `Mu` or structural result type
//! `Name(Y1, ..., Yn)`, and records automatic functor identity, composition,
//! and map-fold fusion law flags.

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{DeclId, Expr, ExprId, TypeParamDecl};
use zed_types::{TypeId, extract_atoms, format_type, is_subtype, without_atoms};

use crate::calls::{CallSite, ResolvedCallArg};
use crate::calls_match::{collect_arrow_arms, union_with_atoms};
use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::index::{ReceiverTarget, decl_name, decl_type_params};
use super::layer::{insert_concrete_tparam_subst, lower_decl_body_with_subst};
use super::value_pos::{MappedParamRef, check_mapped_params_value_positions};
use super::{
    E_REC_MAP_INELIGIBLE, FunctorLawFlags, RecMapParamTransform, RecMapPlan, split_loose_atoms,
};

struct MatchedMapArg {
    arg_idx: usize,
    param_decl: TypeParamDecl,
    param_def: Option<DefId>,
}

type EvalCallbacksOut = (
    Vec<RecMapParamTransform>,
    FastHashMap<SymId, TypeId>,
    Vec<TypeId>,
    bool,
);

/// Checks regular parameterized `.map(Param: f, ...)` on a user `type`/`struct`.
pub(crate) fn check_rec_map(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    target: &ReceiverTarget,
    args: &[ResolvedCallArg],
    recv_atoms: TypeId,
    pure_recv: TypeId,
) -> TypeId {
    let Some((target_def, decl_id, target_name, tparams)) =
        resolve_parameterized_decl(env, inputs, target, pure_recv, site.span)
    else {
        return recv_atoms;
    };

    let call_args = &args[1..];
    let Some(matched) =
        match_named_map_args(env, inputs, site.span, target_name, &tparams, call_args)
    else {
        return recv_atoms;
    };

    let param_refs: Vec<MappedParamRef> = matched
        .iter()
        .map(|m| MappedParamRef {
            param_decl: m.param_decl,
            param_def: m.param_def,
        })
        .collect();
    if !check_mapped_params_value_positions(env, inputs, target, target_def, decl_id, &param_refs) {
        return recv_atoms;
    }

    let arg_exprs = extract_call_arg_exprs(inputs, site.call_id);
    let Some((transforms, out_by_param, all_atoms, any_fn_atom)) = evaluate_map_callbacks(
        env, inputs, target, call_args, &arg_exprs, &matched, recv_atoms,
    ) else {
        return recv_atoms;
    };

    let output_type_args = collect_output_type_args(env, target, &tparams, &out_by_param);
    let Some(transformed) =
        synthesize_mapped_type(env, inputs, target, target_def, decl_id, &output_type_args)
    else {
        return recv_atoms;
    };

    let bubbled = env.arena.union(all_atoms);
    let final_ret = union_with_atoms(&mut env.arena, transformed, bubbled);
    let laws = build_functor_laws(env, target, target_def, &transforms, any_fn_atom);

    env.rec_fold.map_plans.insert(
        site.call_id,
        RecMapPlan {
            target_def,
            target_name,
            is_recursive: target.scc_idx.is_some(),
            transforms,
            output_type_args,
            result_ty: final_ret,
            laws,
            span: site.span,
        },
    );
    final_ret
}

fn collect_output_type_args(
    env: &TypeEnv,
    target: &ReceiverTarget,
    tparams: &[TypeParamDecl],
    out_by_param: &FastHashMap<SymId, TypeId>,
) -> Vec<(SymId, TypeId)> {
    tparams
        .iter()
        .map(|tp| {
            let ty = out_by_param
                .get(&tp.name)
                .copied()
                .or_else(|| {
                    target
                        .concrete_args
                        .iter()
                        .find(|&&(n, _)| n == tp.name)
                        .map(|&(_, t)| t)
                })
                .unwrap_or(env.arena.any);
            (tp.name, ty)
        })
        .collect()
}

fn build_functor_laws(
    env: &TypeEnv,
    target: &ReceiverTarget,
    target_def: DefId,
    transforms: &[RecMapParamTransform],
    any_fn_atom: bool,
) -> FunctorLawFlags {
    let fold_eligible = target
        .scc_idx
        .and_then(|idx| env.rec.type_sccs.get(idx))
        .is_some_and(|scc| scc.fold_eligible);
    let composed_from_map = target.from_map_expr.filter(|&prev| {
        env.rec_fold
            .map_plans
            .get(&prev)
            .is_some_and(|p| p.target_def == target_def)
    });
    FunctorLawFlags {
        identity_preserving: !any_fn_atom && transforms.iter().all(|t| t.is_identity),
        composed_from_map,
        map_fold_fusion_ready: fold_eligible && !any_fn_atom,
    }
}

fn resolve_parameterized_decl(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &ReceiverTarget,
    pure_recv: TypeId,
    span: Span,
) -> Option<(DefId, DeclId, SymId, Vec<TypeParamDecl>)> {
    if let Some(def_id) = target.def_id
        && let Some(&decl_id) = env.rec_fold.index.decl_by_def.get(&def_id)
    {
        let tparams = decl_type_params(inputs.ast, decl_id).to_vec();
        let name = decl_name(inputs.ast, decl_id).unwrap_or(SymId(0));
        if !tparams.is_empty() {
            if env.lowered_aliases.get(&def_id) == Some(&env.arena.never) {
                let dname = inputs.interner.resolve(name).unwrap_or("?");
                push_constrained_diag(
                    env,
                    inputs.interner,
                    DiagDoc::error(
                        E_REC_MAP_INELIGIBLE,
                        span,
                        format!(
                            "type `{dname}` is non-regular or invalid and is not eligible for `.map`"
                        ),
                    ),
                );
                return None;
            }
            return Some((def_id, decl_id, name, tparams));
        }
        let dname = inputs.interner.resolve(name).unwrap_or("?");
        push_constrained_diag(
            env,
            inputs.interner,
            DiagDoc::error(
                E_REC_MAP_INELIGIBLE,
                span,
                format!("type `{dname}` has no type parameters and does not expose `.map`"),
            ),
        );
        return None;
    }
    let ty_s = format_type(&env.arena, inputs.interner, pure_recv);
    push_constrained_diag(
        env,
        inputs.interner,
        DiagDoc::error(
            E_REC_MAP_INELIGIBLE,
            span,
            format!("type `{ty_s}` is not a parameterized declaration eligible for `.map`"),
        ),
    );
    None
}

fn match_named_map_args(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    span: Span,
    target_name: SymId,
    tparams: &[TypeParamDecl],
    call_args: &[ResolvedCallArg],
) -> Option<Vec<MatchedMapArg>> {
    let dname = inputs.interner.resolve(target_name).unwrap_or("?");
    if call_args.is_empty() {
        push_constrained_diag(
            env,
            inputs.interner,
            DiagDoc::error(
                E_REC_MAP_INELIGIBLE,
                span,
                format!("`.map` on `{dname}` requires at least one named parameter mapping"),
            ),
        );
        return None;
    }
    let mut seen = vec![false; tparams.len()];
    let mut matched = Vec::with_capacity(call_args.len());
    for (arg_idx, arg) in call_args.iter().enumerate() {
        let Some(lbl) = arg.label else {
            push_constrained_diag(
                env,
                inputs.interner,
                DiagDoc::error(
                    E_REC_MAP_INELIGIBLE,
                    arg.span,
                    format!(
                        "`.map` on `{dname}` requires named arguments matching type parameter names (even for `positional` parameters)"
                    ),
                ),
            );
            return None;
        };
        let Some(pidx) = tparams.iter().position(|tp| tp.name == lbl) else {
            let lname = inputs.interner.resolve(lbl).unwrap_or("?");
            push_constrained_diag(
                env,
                inputs.interner,
                DiagDoc::error(
                    E_REC_MAP_INELIGIBLE,
                    arg.span,
                    format!("type `{dname}` has no type parameter named `{lname}` for `.map`"),
                ),
            );
            return None;
        };
        if seen[pidx] {
            let lname = inputs.interner.resolve(lbl).unwrap_or("?");
            push_constrained_diag(
                env,
                inputs.interner,
                DiagDoc::error(
                    E_REC_MAP_INELIGIBLE,
                    arg.span,
                    format!("duplicate `.map` callback supplied for type parameter `{lname}`"),
                ),
            );
            return None;
        }
        seen[pidx] = true;
        let param_decl = tparams[pidx];
        let param_def = env
            .rec_fold
            .index
            .tparam_defs
            .get(&(param_decl.name, param_decl.span))
            .copied();
        matched.push(MatchedMapArg {
            arg_idx,
            param_decl,
            param_def,
        });
    }
    Some(matched)
}

fn evaluate_map_callbacks(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &ReceiverTarget,
    call_args: &[ResolvedCallArg],
    arg_exprs: &[Option<ExprId>],
    matched: &[MatchedMapArg],
    recv_atoms: TypeId,
) -> Option<EvalCallbacksOut> {
    let mut transforms = Vec::with_capacity(matched.len());
    let mut out_by_param: FastHashMap<SymId, TypeId> = FastHashMap::default();
    let mut all_atoms = vec![recv_atoms];
    let mut any_fn_atom = false;

    for m in matched {
        let arg = call_args[m.arg_idx];
        let arg_expr = arg_exprs.get(m.arg_idx).copied().flatten();
        let (transform, fn_atoms) =
            check_single_map_callback(env, inputs, target, m, arg, arg_expr)?;
        if fn_atoms != env.arena.never {
            any_fn_atom = true;
            all_atoms.push(fn_atoms);
        }
        out_by_param.insert(m.param_decl.name, transform.dst_ty);
        transforms.push(transform);
    }
    Some((transforms, out_by_param, all_atoms, any_fn_atom))
}

fn check_single_map_callback(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &ReceiverTarget,
    m: &MatchedMapArg,
    arg: ResolvedCallArg,
    arg_expr: Option<ExprId>,
) -> Option<(RecMapParamTransform, TypeId)> {
    let f_atoms = extract_atoms(&mut env.arena, arg.ty);
    let pure_f = without_atoms(&mut env.arena, arg.ty);
    let unary: Vec<(TypeId, TypeId)> = collect_arrow_arms(&env.arena, pure_f)
        .into_iter()
        .filter_map(|(params, ret)| (params.len() == 1).then_some((params[0], ret)))
        .collect();
    if unary.is_empty() {
        let pname = inputs.interner.resolve(m.param_decl.name).unwrap_or("?");
        let found_s = format_type(&env.arena, inputs.interner, pure_f);
        push_constrained_diag(
            env,
            inputs.interner,
            DiagDoc::error(
                E_REC_MAP_INELIGIBLE,
                arg.span,
                format!(
                    "`.map` callback for parameter `{pname}` must be a unary function, found `{found_s}`"
                ),
            ),
        );
        return None;
    }
    let param_in = env.arena.union(unary.iter().map(|&(p, _)| p));
    let raw_out = env.arena.union(unary.iter().map(|&(_, r)| r));
    let concrete_in = target
        .concrete_args
        .iter()
        .find(|&&(n, _)| n == m.param_decl.name)
        .map(|&(_, t)| t);
    if let Some(cin) = concrete_in
        && !is_subtype(&env.arena, cin, param_in).unwrap_or(false)
    {
        let d = type_mismatch_diag(
            &env.arena,
            inputs.interner,
            MismatchDiag {
                code: E_TYPE_MISMATCH,
                span: arg.span,
                expected: param_in,
                found: cin,
                context: "`.map` callback input type mismatch",
                expected_span: Some(m.param_decl.span),
                repairs: Vec::new(),
            },
        );
        push_constrained_diag(env, inputs.interner, d);
        return None;
    }
    let (dst_ty, out_atoms) = split_loose_atoms(&mut env.arena, raw_out);
    let fn_atoms = env.arena.union([f_atoms, out_atoms]);
    let src_ty = concrete_in.unwrap_or(param_in);
    let is_identity = arg_expr.is_some_and(|e| is_identity_lambda(inputs, e));
    let transform = RecMapParamTransform {
        param_name: m.param_decl.name,
        param_def: m.param_def,
        was_positional: m.param_decl.positional,
        src_ty,
        dst_ty,
        is_identity,
    };
    Some((transform, fn_atoms))
}

fn synthesize_mapped_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &ReceiverTarget,
    target_def: DefId,
    decl_id: DeclId,
    output_type_args: &[(SymId, TypeId)],
) -> Option<TypeId> {
    if let Some(scc_idx) = target.scc_idx
        && let Some(scc) = env.rec.type_sccs.get(scc_idx).cloned()
    {
        let mut subst: FastHashMap<DefId, TypeId> = FastHashMap::default();
        for (local, &mdef) in scc.members.iter().enumerate() {
            let var_ty = env.arena.mu_var(u32::try_from(local).unwrap_or(u32::MAX));
            subst.insert(mdef, var_ty);
        }
        let mut eqs: Vec<(Option<SymId>, TypeId)> = Vec::with_capacity(scc.members.len());
        for &mdef in &scc.members {
            let mdecl = env.rec_fold.index.decl_by_def.get(&mdef).copied()?;
            insert_concrete_tparam_subst(env, inputs, mdecl, output_type_args, &mut subst);
            let body = lower_decl_body_with_subst(env, inputs, mdef, mdecl, &subst)?;
            eqs.push((decl_name(inputs.ast, mdecl), body));
        }
        let closed = env.arena.mu_group(&eqs).ok()?;
        let target_slot = scc
            .members
            .iter()
            .position(|&d| d == target_def)
            .unwrap_or(0);
        return closed.get(target_slot).copied();
    }

    let mut subst: FastHashMap<DefId, TypeId> = FastHashMap::default();
    insert_concrete_tparam_subst(env, inputs, decl_id, output_type_args, &mut subst);
    lower_decl_body_with_subst(env, inputs, target_def, decl_id, &subst)
}

fn extract_call_arg_exprs(inputs: &CheckInputs<'_>, call_id: ExprId) -> Vec<Option<ExprId>> {
    match inputs.ast.expr(call_id) {
        Some(Expr::MethodCall { args, .. }) => args.iter().map(|a| a.value).collect(),
        _ => Vec::new(),
    }
}

fn is_identity_lambda(inputs: &CheckInputs<'_>, expr_id: ExprId) -> bool {
    let Some(Expr::Lambda { params, body }) = inputs.ast.expr(expr_id) else {
        return false;
    };
    let [param] = params.as_slice() else {
        return false;
    };
    matches!(inputs.ast.expr(*body), Some(Expr::Name(sym)) if *sym == param.name)
}
