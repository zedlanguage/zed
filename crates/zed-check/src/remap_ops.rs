//! Checking implementations for `.rekey`, `reindex`, `.inverse`, `.image`,
//! `.where`, `discard`, `discardTopDown`, and `.map` (`R3-02a`).

use zed_domains::{
    CatalogEntry, EdgeInvertibility, InjectivityOutcome, InjectivityRefusal, KeyExpr,
    WitnessDetail, check_injective,
};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::TypeId;
use zed_zir::{EmptyLevelPolicy, LineageTransform, RemapMoveKind};

use crate::calls::ResolvedCallArg;
use crate::coll_ops::check_key_type;
use crate::coll_seq::{expect_arity, require_finite};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::remap::{
    CallbackInput, CollShape, ConservationOutcome, RemapOpKind, RemapPlan, check_remap_callback,
    wrap_atoms,
};
use crate::remap_lit::{
    LiteralInverseCheck, check_literal_map_inverse, exact_literal_vals_guarantee,
    map_int_affine_guarantee, synthesize_identity_cert,
};
use crate::witness::{
    InjectiveFnInfo, InjectivityCertificate, KeyMapCheckResult, LambdaCheckInputs, UniqueFieldInfo,
    build_collision_diag, build_refusal_diag, check_key_lambda_indexed, resolved_expr_def,
    type_to_key_domain,
};

#[expect(
    clippy::too_many_arguments,
    reason = "rekey checker inspects env, inputs, call_id, source shape, args, arg ASTs, and span"
)]
pub(crate) fn check_rekey_op(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    pure_r: TypeId,
    shape: CollShape,
    rest: &[ResolvedCallArg],
    arg_exprs: &[Option<ExprId>],
    span: Span,
) -> TypeId {
    if rest.is_empty() || rest.len() > 2 {
        let _ = expect_arity(env, "rekey", 1, rest.len(), span);
        return env.arena.map(shape.permission, shape.val);
    }
    require_finite(env, inputs.interner, "rekey", pure_r, span);
    let (key_two_arg, kf_atoms, out_key_ty) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "rekey",
            fn_ty: rest[0].ty,
            unary_in: shape.permission,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    check_key_type(env, inputs.interner, out_key_ty, rest[0].span);
    let (has_val_fn, val_two_arg, vf_atoms, out_val_ty) = if let Some(v_arg) = rest.get(1) {
        let (v2, va, vt) = check_remap_callback(
            env,
            inputs.interner,
            CallbackInput {
                op_name: "reindex",
                fn_ty: v_arg.ty,
                unary_in: shape.val,
                binary_in: (shape.permission, shape.val),
                span: v_arg.span,
            },
        );
        (true, v2, va, vt)
    } else {
        (false, false, env.arena.never, shape.val)
    };
    let fn_atoms = env.arena.union([kf_atoms, vf_atoms]);
    let plan_args = RekeyPlanArgs {
        has_val_fn,
        key_two_arg,
        val_two_arg,
        out_key_ty,
        out_val_ty,
    };
    if kf_atoms != env.arena.never && out_key_ty == env.arena.never {
        record_atom_only_rekey_plan(env, call_id, shape, &plan_args);
        return fn_atoms;
    }
    let outcome = check_rekey_arg_witness(
        env,
        inputs,
        arg_exprs.first().copied(),
        shape.permission,
        rest[0].span,
    );
    let core = finish_rekey_plan(env, call_id, shape, outcome, plan_args);
    wrap_atoms(env, core, fn_atoms)
}

fn record_atom_only_rekey_plan(
    env: &mut TypeEnv,
    call_id: ExprId,
    shape: CollShape,
    args: &RekeyPlanArgs,
) {
    env.remaps.plans.insert(
        call_id,
        RemapPlan {
            op: RemapOpKind::Rekey {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: args.has_val_fn,
                key_two_arg: args.key_two_arg,
                val_two_arg: args.val_two_arg,
                value_only: false,
                is_array_src: shape.is_array,
            },
            cert: Some(synthesize_identity_cert()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            source_key_ty: shape.permission,
            target_key_ty: shape.permission,
            val_ty: args.out_val_ty,
        },
    );
}

struct RekeyPlanArgs {
    has_val_fn: bool,
    key_two_arg: bool,
    val_two_arg: bool,
    out_key_ty: TypeId,
    out_val_ty: TypeId,
}

fn check_rekey_arg_witness(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    key_arg: Option<Option<ExprId>>,
    key_ty: TypeId,
    span: Span,
) -> ConservationOutcome {
    if let Some(Some(ke)) = key_arg {
        return verify_rekey_witness(env, inputs, ke, key_ty, span);
    }
    let (reason, repair_hint) = if key_arg == Some(None) {
        (
            "punned key-mapping argument cannot be certified for injectivity",
            "pass an inline catalog lambda `k -> ...` or a non-punned `@injective` function reference",
        )
    } else {
        (
            "missing key-mapping expression",
            "pass a key-mapping lambda `k -> ...`",
        )
    };
    let refusal = InjectivityRefusal {
        nearest_entry: CatalogEntry::Identity,
        domain_refusal: None,
        reason: reason.to_string(),
        repair_hint,
    };
    let diag = build_refusal_diag(span, &refusal, inputs.source);
    crate::diag_constraints::push_constrained_diag(env, inputs.interner, diag);
    ConservationOutcome::Rejected
}

fn finish_rekey_plan(
    env: &mut TypeEnv,
    call_id: ExprId,
    shape: CollShape,
    outcome: ConservationOutcome,
    args: RekeyPlanArgs,
) -> TypeId {
    let (cert, may_collide, move_kind, lineage, out_guarantee) = match outcome {
        ConservationOutcome::CollisionFree(c) => {
            let (mk, lin, g) = classify_cert_lineage(env, shape.guarantee, &c);
            (Some(c), false, mk, lin, g)
        }
        ConservationOutcome::BubblesCollision(c) => {
            let (mk, lin, g) = classify_cert_lineage(env, shape.guarantee, &c);
            (Some(c), true, mk, lin, g)
        }
        ConservationOutcome::Rejected => (
            None,
            true,
            RemapMoveKind::Repack,
            LineageTransform::Preserve,
            env.arena.never,
        ),
    };
    let map_ty = env.arena.bounded_morphism(
        out_guarantee,
        args.out_key_ty,
        args.out_val_ty,
        shape.finite,
    );
    env.remaps.plans.insert(
        call_id,
        RemapPlan {
            op: RemapOpKind::Rekey {
                move_kind,
                has_val_fn: args.has_val_fn,
                key_two_arg: args.key_two_arg,
                val_two_arg: args.val_two_arg,
                value_only: false,
                is_array_src: shape.is_array,
            },
            cert,
            lineage,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide,
            source_key_ty: shape.permission,
            target_key_ty: args.out_key_ty,
            val_ty: args.out_val_ty,
        },
    );
    if may_collide {
        env.arena.union([map_ty, env.remaps.collision_ty])
    } else {
        map_ty
    }
}

fn verify_rekey_witness(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    key_expr: ExprId,
    key_ty: TypeId,
    span: Span,
) -> ConservationOutcome {
    if let Some(Expr::Name(_)) = inputs.ast.expr(key_expr)
        && let Some(def_id) = resolved_expr_def(inputs.resolved, key_expr)
    {
        return verify_named_fn_witness(env, inputs, def_id, key_ty, span);
    }
    let (injective_fns, unique_fields) =
        collect_scoped_witness_tables(env, inputs, key_expr, key_ty);
    let check_inputs = LambdaCheckInputs {
        ast: inputs.ast,
        resolved: inputs.resolved,
        interner: inputs.interner,
        arena: &env.arena,
        injective_fns,
        unique_fields,
        source: inputs.source,
    };
    match check_key_lambda_indexed(check_inputs, key_expr, key_ty, &env.binder_defs) {
        KeyMapCheckResult::Certified(cert) => classify_cert_outcome(cert),
        KeyMapCheckResult::Collision { diag, .. } | KeyMapCheckResult::Refused { diag, .. } => {
            crate::diag_constraints::push_constrained_diag(env, inputs.interner, diag);
            ConservationOutcome::Rejected
        }
    }
}

/// Collects only the `@injective` function and `@unique` field witness entries
/// actually referenced inside `key_expr` in `O(|key_expr|)` instead of cloning
/// the module-wide witness tables on every `.rekey` call.
fn collect_scoped_witness_tables(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    key_expr: ExprId,
    key_ty: TypeId,
) -> (
    FastHashMap<DefId, InjectiveFnInfo>,
    FastHashMap<(TypeId, SymId), UniqueFieldInfo>,
) {
    let mut injective_fns = FastHashMap::default();
    let mut unique_fields = FastHashMap::default();
    if env.remaps.injective_fns.is_empty() && env.remaps.unique_fields.is_empty() {
        return (injective_fns, unique_fields);
    }
    let mut stack = vec![key_expr];
    while let Some(eid) = stack.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        if let Some(def_id) = resolved_expr_def(inputs.resolved, eid)
            && let Some(&info) = env.remaps.injective_fns.get(&def_id)
        {
            injective_fns.insert(def_id, info);
        }
        if let Expr::Field { field, .. } = expr
            && let Some(&info) = env.remaps.unique_fields.get(&(key_ty, *field))
        {
            unique_fields.insert((key_ty, *field), info);
        }
        match expr {
            Expr::Lambda { body, .. } | Expr::Annotated { expr: body, .. } => stack.push(*body),
            _ => crate::gen_check::boundary_expr::push_expr_children(inputs.ast, expr, &mut stack),
        }
    }
    (injective_fns, unique_fields)
}

fn verify_named_fn_witness(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    key_ty: TypeId,
    span: Span,
) -> ConservationOutcome {
    let Some(&info) = env.remaps.injective_fns.get(&def_id) else {
        let refusal = InjectivityRefusal {
            nearest_entry: CatalogEntry::VerifiedFacet,
            domain_refusal: None,
            reason: "named function passed to `.rekey` carries no proof-grade `@injective` witness"
                .to_string(),
            repair_hint: "annotate the function with `@injective` or pass an inline catalog lambda",
        };
        let diag = build_refusal_diag(span, &refusal, inputs.source);
        crate::diag_constraints::push_constrained_diag(env, inputs.interner, diag);
        return ConservationOutcome::Rejected;
    };
    let dom = type_to_key_domain(&env.arena, key_ty);
    let target_id = crate::witness::stable_verified_call_id(&info, inputs.interner);
    let target_key = crate::witness::canonical_verified_call_key(&info, inputs.interner);
    let expr = KeyExpr::VerifiedCall {
        target_id,
        args: vec![KeyExpr::Coord(0)],
        grade: info.grade,
        bijective: info.bijective,
    };
    match check_injective(&expr, &[dom]) {
        InjectivityOutcome::Proven(w) => {
            classify_cert_outcome(InjectivityCertificate::from_witness_resolved(
                w,
                inputs.interner,
                &[(target_id, target_key)],
            ))
        }
        InjectivityOutcome::Collision(col) => {
            let diag = build_collision_diag(span, &col, inputs.interner, inputs.source);
            crate::diag_constraints::push_constrained_diag(env, inputs.interner, diag);
            ConservationOutcome::Rejected
        }
        InjectivityOutcome::Refused(r) => {
            let diag = build_refusal_diag(span, &r, inputs.source);
            crate::diag_constraints::push_constrained_diag(env, inputs.interner, diag);
            ConservationOutcome::Rejected
        }
    }
}

pub(crate) fn classify_cert_outcome(cert: InjectivityCertificate) -> ConservationOutcome {
    let safe_tier = matches!(
        cert.witness.invertibility,
        EdgeInvertibility::Bijective | EdgeInvertibility::Injective | EdgeInvertibility::Backlinked
    );
    if cert.witness.requires_collision_atom || !safe_tier {
        ConservationOutcome::BubblesCollision(cert)
    } else {
        ConservationOutcome::CollisionFree(cert)
    }
}

fn classify_cert_lineage(
    env: &mut TypeEnv,
    guarantee: TypeId,
    cert: &InjectivityCertificate,
) -> (RemapMoveKind, LineageTransform, TypeId) {
    match &cert.witness.detail {
        WitnessDetail::Identity => (RemapMoveKind::Repack, LineageTransform::Preserve, guarantee),
        WitnessDetail::Permutation { order } => {
            let lin = if LineageTransform::is_valid_bijection(order) {
                LineageTransform::Repack(order.clone())
            } else {
                LineageTransform::Widen
            };
            (RemapMoveKind::Repack, lin, env.arena.never)
        }
        WitnessDetail::Residue { .. } => (
            RemapMoveKind::Widen,
            LineageTransform::Widen,
            env.arena.never,
        ),
        WitnessDetail::MonotoneIntAffine { slope, offset } => {
            let g = map_int_affine_guarantee(&mut env.arena, guarantee, slope, offset);
            (RemapMoveKind::Repack, LineageTransform::Preserve, g)
        }
        _ => (
            RemapMoveKind::Repack,
            LineageTransform::Preserve,
            env.arena.never,
        ),
    }
}

pub(crate) fn check_inverse_op(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expr_id: ExprId,
    recv_expr: Option<ExprId>,
    pure_r: TypeId,
    shape: CollShape,
    span: Span,
) -> TypeId {
    require_finite(env, inputs.interner, "inverse", pure_r, span);
    check_key_type(env, inputs.interner, shape.val, span);
    if shape.is_set {
        let cert = synthesize_identity_cert();
        env.remaps.plans.insert(
            expr_id,
            RemapPlan {
                op: RemapOpKind::Inverse,
                cert: Some(cert),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
                source_key_ty: shape.permission,
                target_key_ty: shape.val,
                val_ty: shape.permission,
            },
        );
        return env.arena.set(shape.permission);
    }

    let lit_check = recv_expr.map_or(LiteralInverseCheck::Dynamic, |re| {
        check_literal_map_inverse(inputs.ast, inputs.resolved, inputs.interner, re)
    });
    let (cert, may_collide, inv_guarantee) = match lit_check {
        LiteralInverseCheck::ExhaustiveBijective { cert, exact_vals } => {
            let g = exact_literal_vals_guarantee(&mut env.arena, &exact_vals);
            (Some(cert), false, g)
        }
        LiteralInverseCheck::LiteralCollision(col) => {
            let diag = build_collision_diag(span, &col, inputs.interner, inputs.source);
            crate::diag_constraints::push_constrained_diag(env, inputs.interner, diag);
            (None, true, env.arena.never)
        }
        LiteralInverseCheck::Dynamic => (None, true, env.arena.never),
    };
    let inv_map = env
        .arena
        .bounded_morphism(inv_guarantee, shape.val, shape.permission, true);
    env.remaps.plans.insert(
        expr_id,
        RemapPlan {
            op: RemapOpKind::Inverse,
            cert,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide,
            source_key_ty: shape.permission,
            target_key_ty: shape.val,
            val_ty: shape.permission,
        },
    );
    if may_collide {
        env.arena.union([inv_map, env.remaps.collision_ty])
    } else {
        inv_map
    }
}

pub(crate) fn check_image_op(
    env: &mut TypeEnv,
    interner: &Interner,
    expr_id: ExprId,
    pure_r: TypeId,
    shape: CollShape,
    span: Span,
) -> TypeId {
    require_finite(env, interner, "image", pure_r, span);
    check_key_type(env, interner, shape.val, span);
    env.remaps.plans.insert(
        expr_id,
        RemapPlan {
            op: RemapOpKind::Image,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            source_key_ty: shape.permission,
            target_key_ty: shape.val,
            val_ty: shape.val,
        },
    );
    env.arena.set(shape.val)
}
