//! Calculus-register `as`/`into` nested morphism typechecker, conservation-law
//! verifier, and level-name propagator (`R3-02a` `group-check`).

use zed_diag::DiagDoc;
use zed_domains::WitnessDetail;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Param};
use zed_syntax::parse_module;
use zed_types::{TypeId, TypeNode};
use zed_zir::{LineageTransform, RemapMoveKind};

use crate::coll_ops::check_key_type;
use crate::env::TypeEnv;
use crate::group::{
    LevelNameSource, infer_nested_morphism, peel_morphism_levels, propagate_level_names,
};
use crate::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
use crate::remap::{ConservationOutcome, classify_cert_outcome};
use crate::standard_prelude_with_collections;
use crate::witness::{
    InjectivityCertificate, KeyMapCheckResult, WitnessContext, check_key_map_expr,
};

pub use crate::group_parse::{AsIntoClause, IntoKeyLevel, parse_as_into_clause};

/// Typechecked, witness-certified elaboration of a calculus-register `as`/`into` clause.
#[derive(Clone, Debug)]
pub struct CheckedAsInto {
    /// Original parsed clause.
    pub clause: AsIntoClause,
    /// Source collection type.
    pub source_ty: TypeId,
    /// Inferred output nested morphism type (or `... | #collision`).
    pub result_ty: TypeId,
    /// Conservation law structural move classification (`Repack`, `Widen`, `Truncate`).
    pub move_kind: RemapMoveKind,
    /// Structural keypath lineage transform.
    pub lineage: LineageTransform,
    /// Verified spec-versioned injectivity certificate (when proved).
    pub cert: Option<InjectivityCertificate>,
    /// `true` iff runtime `#collision` atoms may be surfaced.
    pub may_collide: bool,
    /// Propagated canonical level and leaf names (`§6.3`).
    pub level_names: Vec<String>,
    /// Synthesized types for each output key level.
    pub out_key_tys: Vec<TypeId>,
    /// Synthesized output leaf value type.
    pub out_val_ty: TypeId,
    /// Diagnostics emitted during checking (empty iff valid).
    pub diags: Vec<DiagDoc>,
}

/// Parses, typechecks, witness-certifies, and infers nested morphism types and
/// propagated level names for a calculus-register `as`/`into` remap clause.
pub fn check_as_into_source(
    file: FileId,
    source: &str,
    source_ty: TypeId,
    env: &mut TypeEnv,
    interner: &mut Interner,
) -> Result<CheckedAsInto, String> {
    let clause = parse_as_into_clause(file, source, interner)?;
    let (in_key_tys, in_val_ty, finite) = extract_as_input_types(env, source_ty, &clause)?;
    let wrapper = build_as_into_wrapper(&clause, interner);
    let parsed = parse_module(file, &wrapper, interner);
    if !parsed.errors.is_empty() {
        return Err(format!(
            "failed to parse `into` expressions: {:?}",
            parsed.errors[0]
        ));
    }
    let prelude = standard_prelude_with_collections(interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    let (params, key_expr_id, key_elem_ids, val_expr_id, reduced_key_id) =
        extract_wrapper_exprs(&parsed.arena, &parsed.top_decls)?;

    let mark = env.begin_tx();
    let diag_start = env.diags.len();
    let (key_params, val_def) =
        bind_as_into_params(env, &resolved, &params, &clause, &in_key_tys, in_val_ty);

    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner,
        source: Some(&wrapper),
    };
    let (out_key_tys, out_val_ty) = synth_as_into_outputs(env, &inputs, &key_elem_ids, val_expr_id);

    let (move_kind, lineage, cert, may_collide) = discharge_as_into_law(
        env,
        &inputs,
        &clause,
        &in_key_tys,
        key_params,
        (clause.val_binder, val_def),
        reduced_key_id.unwrap_or(key_expr_id),
        &wrapper,
    );

    let diags: Vec<DiagDoc> = env.diags[diag_start..].to_vec();
    env.rollback_tx(mark);

    let core_ty = build_as_into_result_ty(env, &clause, &out_key_tys, out_val_ty, finite);
    let result_ty = if may_collide {
        env.arena.union([core_ty, env.remaps.collision_ty])
    } else {
        core_ty
    };
    let level_names = compute_as_into_level_names(&clause, interner);

    Ok(CheckedAsInto {
        clause,
        source_ty,
        result_ty,
        move_kind,
        lineage,
        cert,
        may_collide,
        level_names,
        out_key_tys,
        out_val_ty,
        diags,
    })
}

fn synth_as_into_outputs(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    key_elem_ids: &[ExprId],
    val_expr_id: ExprId,
) -> (Vec<TypeId>, TypeId) {
    let mut out_key_tys = Vec::with_capacity(key_elem_ids.len());
    for &ke in key_elem_ids {
        let kt = check_expr_iter(env, inputs, ke, CheckMode::Synth, FnContext::default());
        let kspan = inputs.ast.expr_span(ke).unwrap_or_else(Span::synthetic);
        check_key_type(env, inputs.interner, kt, kspan);
        out_key_tys.push(kt);
    }
    let out_val_ty = check_expr_iter(
        env,
        inputs,
        val_expr_id,
        CheckMode::Synth,
        FnContext::default(),
    );
    (out_key_tys, out_val_ty)
}

type KeyParamBinds = Vec<(SymId, Option<DefId>, TypeId)>;

fn bind_as_into_params(
    env: &mut TypeEnv,
    resolved: &ResolvedUnit,
    params: &[Param],
    clause: &AsIntoClause,
    in_key_tys: &[TypeId],
    in_val_ty: TypeId,
) -> (KeyParamBinds, Option<DefId>) {
    let mut key_params = Vec::with_capacity(in_key_tys.len());
    for (idx, (&k_sym, &k_ty)) in clause.key_binders.iter().zip(in_key_tys).enumerate() {
        let p = params[idx];
        let pdef = resolved
            .defs
            .iter_enumerated()
            .find(|(_, d)| d.name == p.name && d.span == p.span)
            .map(|(id, _)| id);
        if let Some(d) = pdef {
            env.set_def_type(d, k_ty);
            env.bind_scope_sym(p.name, d);
        }
        key_params.push((k_sym, pdef, k_ty));
    }
    let val_param = params[in_key_tys.len()];
    let val_def = resolved
        .defs
        .iter_enumerated()
        .find(|(_, d)| d.name == val_param.name && d.span == val_param.span)
        .map(|(id, _)| id);
    if let Some(d) = val_def {
        env.set_def_type(d, in_val_ty);
        env.bind_scope_sym(val_param.name, d);
    }
    (key_params, val_def)
}

fn extract_as_input_types(
    env: &mut TypeEnv,
    source_ty: TypeId,
    clause: &AsIntoClause,
) -> Result<(Vec<TypeId>, TypeId, bool), String> {
    if clause.input_tupled {
        let (levels, leaf) = peel_morphism_levels(&mut env.arena, source_ty, 1);
        let Some(lv) = levels.first() else {
            return Err("source expression is not a collection or morphism".to_string());
        };
        if let Some(TypeNode::Tuple(items)) = env.arena.get(lv.permission).cloned()
            && items.len() == clause.key_binders.len()
        {
            return Ok((items.to_vec(), leaf, lv.finite));
        }
        let (nested, n_leaf) =
            peel_morphism_levels(&mut env.arena, source_ty, clause.key_binders.len());
        if nested.len() == clause.key_binders.len() {
            let ks = nested.iter().map(|l| l.permission).collect();
            return Ok((ks, n_leaf, nested.iter().all(|l| l.finite)));
        }
        return Err("tupled `as` key binders do not match source key arity".to_string());
    }
    let (levels, leaf) = peel_morphism_levels(&mut env.arena, source_ty, clause.key_binders.len());
    if levels.len() != clause.key_binders.len() {
        return Err(format!(
            "source has {} collection level(s), but `as` binds {}",
            levels.len(),
            clause.key_binders.len()
        ));
    }
    let ks = levels.iter().map(|l| l.permission).collect();
    Ok((ks, leaf, levels.iter().all(|l| l.finite)))
}

fn build_as_into_wrapper(clause: &AsIntoClause, interner: &Interner) -> String {
    let mut params = Vec::with_capacity(clause.key_binders.len() + 1);
    for &k in &clause.key_binders {
        params.push(interner.resolve_or_empty(k).to_string());
    }
    params.push(interner.resolve_or_empty(clause.val_binder).to_string());
    let key_parts: Vec<&str> = clause
        .into_keys
        .iter()
        .map(|l| l.expr_src.as_str())
        .collect();
    let key_expr = if key_parts.len() == 1 {
        key_parts[0].to_string()
    } else {
        format!("({})", key_parts.join(", "))
    };
    let out_n = clause.into_keys.len();
    let in_n = clause.key_binders.len();
    if out_n < in_n && clause.reduced_op.is_some() {
        let mut red_parts: Vec<String> = key_parts.iter().map(|s| (*s).to_string()).collect();
        for &k in &clause.key_binders[out_n..] {
            red_parts.push(interner.resolve_or_empty(k).to_string());
        }
        return format!(
            "__as_into({}) = ({key_expr}, {}, ({}));\n",
            params.join(", "),
            clause.into_val_src,
            red_parts.join(", "),
        );
    }
    format!(
        "__as_into({}) = ({key_expr}, {});\n",
        params.join(", "),
        clause.into_val_src
    )
}

type WrapperExprs = (Vec<Param>, ExprId, Vec<ExprId>, ExprId, Option<ExprId>);

fn extract_wrapper_exprs(ast: &AstArena, top_decls: &[DeclId]) -> Result<WrapperExprs, String> {
    let decl_id = *top_decls.first().ok_or("missing synthetic wrapper decl")?;
    let Some(Decl::Function { params, body, .. }) = ast.decl(decl_id) else {
        return Err("malformed synthetic wrapper decl".to_string());
    };
    let Some(Expr::Tuple(items)) = ast.expr(*body) else {
        return Err("malformed synthetic wrapper tuple".to_string());
    };
    if items.len() != 2 && items.len() != 3 {
        return Err("expected 2- or 3-tuple in synthetic wrapper".to_string());
    }
    let (key_expr, val_expr) = (items[0], items[1]);
    let reduced_key_expr = items.get(2).copied();
    let key_elems = match ast.expr(key_expr) {
        Some(Expr::Tuple(xs)) => xs.clone(),
        _ => vec![key_expr],
    };
    Ok((
        params.clone(),
        key_expr,
        key_elems,
        val_expr,
        reduced_key_expr,
    ))
}

#[expect(
    clippy::too_many_arguments,
    reason = "as/into conservation law check dispatches across Repack, Widen, and Truncate with witness context"
)]
fn discharge_as_into_law(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    clause: &AsIntoClause,
    in_key_tys: &[TypeId],
    key_params: KeyParamBinds,
    value_param: (SymId, Option<DefId>),
    check_expr_id: ExprId,
    wrapper: &str,
) -> (
    RemapMoveKind,
    LineageTransform,
    Option<InjectivityCertificate>,
    bool,
) {
    let span = inputs
        .ast
        .expr_span(check_expr_id)
        .unwrap_or_else(Span::synthetic);
    let in_n = in_key_tys.len();
    let out_n = clause.into_keys.len();
    let reduced = clause.reduced_op.is_some();

    let wctx = WitnessContext {
        ast: inputs.ast,
        resolved: inputs.resolved,
        interner: inputs.interner,
        arena: &env.arena,
        key_params,
        value_param: Some(value_param),
        injective_fns: env.remaps.injective_fns.clone(),
        unique_fields: env.remaps.unique_fields.clone(),
    };
    match check_key_map_expr(&wctx, check_expr_id, span, Some(wrapper)) {
        KeyMapCheckResult::Certified(cert) => {
            let may_collide = matches!(
                classify_cert_outcome(cert.clone()),
                ConservationOutcome::BubblesCollision(_)
            );
            let (mk, lin) = classify_as_into_move(in_n, out_n, reduced, &cert);
            (mk, lin, Some(cert), may_collide)
        }
        KeyMapCheckResult::Collision { diag, .. } | KeyMapCheckResult::Refused { diag, .. } => {
            env.push_diag(diag);
            let (mk, lin) = if out_n < in_n {
                let kept_levels = u32::try_from(out_n).unwrap_or(u32::MAX);
                (
                    RemapMoveKind::Truncate { reduced },
                    LineageTransform::Truncate { kept_levels },
                )
            } else if out_n > in_n {
                (RemapMoveKind::Widen, LineageTransform::Preserve)
            } else {
                (RemapMoveKind::Repack, LineageTransform::Preserve)
            };
            (mk, lin, None, true)
        }
    }
}

fn classify_as_into_move(
    in_n: usize,
    out_n: usize,
    reduced: bool,
    cert: &InjectivityCertificate,
) -> (RemapMoveKind, LineageTransform) {
    if out_n < in_n {
        let kept_levels = u32::try_from(out_n).unwrap_or(u32::MAX);
        return (
            RemapMoveKind::Truncate { reduced },
            LineageTransform::Truncate { kept_levels },
        );
    }
    if out_n > in_n || matches!(cert.witness.detail, WitnessDetail::Residue { .. }) {
        return (RemapMoveKind::Widen, LineageTransform::Widen);
    }
    if let WitnessDetail::Permutation { order } = &cert.witness.detail {
        let lin = if LineageTransform::is_valid_bijection(order) {
            LineageTransform::Repack(order.clone())
        } else {
            LineageTransform::Widen
        };
        return (RemapMoveKind::Repack, lin);
    }
    (RemapMoveKind::Repack, LineageTransform::Preserve)
}

fn build_as_into_result_ty(
    env: &mut TypeEnv,
    clause: &AsIntoClause,
    out_key_tys: &[TypeId],
    out_val_ty: TypeId,
    finite: bool,
) -> TypeId {
    if clause.output_tupled
        && clause.into_keys.len() == clause.key_binders.len()
        && out_key_tys.len() >= 2
    {
        let tup_key = env.arena.tuple(out_key_tys.iter().copied());
        return env
            .arena
            .bounded_morphism(env.arena.never, tup_key, out_val_ty, finite);
    }
    let pairs: Vec<(TypeId, TypeId)> = out_key_tys.iter().map(|&k| (env.arena.never, k)).collect();
    infer_nested_morphism(&mut env.arena, &pairs, out_val_ty, finite)
}

fn compute_as_into_level_names(clause: &AsIntoClause, interner: &Interner) -> Vec<String> {
    let mut sources = Vec::with_capacity(clause.into_keys.len() + 1);
    for lv in &clause.into_keys {
        if let Some(lbl) = lv.label {
            sources.push(LevelNameSource::Explicit(
                interner.resolve_or_empty(lbl).to_string(),
            ));
        } else if clause
            .key_binders
            .iter()
            .any(|&b| interner.resolve_or_empty(b) == lv.expr_src.trim())
        {
            sources.push(LevelNameSource::SourceBinder(
                lv.expr_src.trim().to_string(),
            ));
        } else {
            sources.push(LevelNameSource::Unnamed);
        }
    }
    let val_binder_name = interner.resolve_or_empty(clause.val_binder);
    if let Some(op) = &clause.reduced_op {
        let leaf = (val_binder_name != "_").then(|| val_binder_name.to_string());
        sources.push(LevelNameSource::ReductionOp {
            op: op.clone(),
            leaf,
        });
    } else if clause.into_val_src.trim() == val_binder_name {
        sources.push(LevelNameSource::SourceBinder(val_binder_name.to_string()));
    } else {
        sources.push(LevelNameSource::Unnamed);
    }
    propagate_level_names(&sources)
}
