//! Bidirectional typechecking for surface calculus-register `Expr::Remap`
//! (`as`/`into`) expressions (`R3-02a/group-check`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId, RemapClause};
use zed_types::{TypeId, TypeNode, extract_atoms, without_atoms};
use zed_zir::{EmptyLevelPolicy, LineageTransform, RemapMoveKind};

use crate::coll_ops::check_key_type;
use crate::coll_seq::require_finite;
use crate::diag::E_TYPE_MISMATCH;
use crate::diag_constraints::push_constrained_diag;
use crate::elab::lower_as_into_fold::ReducerOp;
use crate::env::TypeEnv;
use crate::group::{infer_nested_morphism, peel_morphism_levels};
use crate::infer::{CheckInputs, CheckMode, record};
use crate::infer_step::{Step, push_synth_rev};
use crate::remap::wrap_atoms;
use crate::remap_expr_law::{check_remap_reducer, compute_remap_level_names, discharge_remap_law};
use crate::witness::InjectivityCertificate;

/// Checked reduction operator on a calculus-register `as`/`into` leaf (`>< op`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RemapReducerKind {
    /// Standard algebraic monoid operator (`+`, `*`, `++`, `&&`, `||`) with exact identity.
    Monoid(ReducerOp),
    /// User-supplied binary reducer callable `(acc, elem) -> acc`.
    CustomFn,
}

/// Checked plan for a surface `Expr::Remap` consumed by both ZIR and kernel lowering.
#[derive(Clone, Debug)]
pub struct CheckedRemapExpr {
    /// Input key types per `key_binders` slot.
    pub in_key_tys: Vec<TypeId>,
    /// `true` when input source is a 1-level map whose key is a flat tuple `(K1, K2, ...)`.
    pub input_is_flat_tuple: bool,
    /// `true` when input source is a positional `[T]` array at level 0.
    pub input_is_array: bool,
    /// Input leaf value type.
    pub in_val_ty: TypeId,
    /// Resolver `DefId`s for each `key_binders` slot (`None` for `_`).
    pub key_defs: Vec<Option<DefId>>,
    /// Resolver `DefId` for `val_binder` (`None` for `_`).
    pub val_def: Option<DefId>,
    /// Output key types per `out_keys` slot (atom-stripped).
    pub out_key_tys: Vec<TypeId>,
    /// Output leaf value type (atom-stripped).
    pub out_val_ty: TypeId,
    /// Structural move classification (`Repack`, `Widen`, `Truncate`).
    pub move_kind: RemapMoveKind,
    /// Structural keypath lineage transform.
    pub lineage: LineageTransform,
    /// Verified spec-versioned injectivity certificate (when statically certified).
    pub cert: Option<InjectivityCertificate>,
    /// `true` iff runtime `#collision` atoms may be surfaced.
    pub may_collide: bool,
    /// Optional checked reduction operator (`>< op`).
    pub(crate) reducer: Option<RemapReducerKind>,
    /// Input key indices appended as trailing residue levels prior to `><` fold.
    pub residue_in_indices: Vec<usize>,
    /// Propagated canonical level and leaf names (`§6.3`).
    pub level_names: Vec<String>,
    /// Empty-level preservation policy.
    pub empty_level_policy: EmptyLevelPolicy,
}

/// Persistent worklist state between `AfterRemapSource` and `FinishRemap`.
pub(crate) struct RemapFinishState {
    pub(crate) id: ExprId,
    pub(crate) src_atoms: TypeId,
    pub(crate) in_key_tys: Vec<TypeId>,
    pub(crate) in_val_ty: TypeId,
    pub(crate) input_is_flat_tuple: bool,
    pub(crate) input_is_array: bool,
    pub(crate) finite: bool,
    pub(crate) key_defs: Vec<Option<DefId>>,
    pub(crate) val_def: Option<DefId>,
    pub(crate) saved_syms: Vec<(SymId, Option<DefId>)>,
    pub(crate) span: Span,
}

/// Schedules synthesis of `r.source` followed by `Step::AfterRemapSource`.
pub(crate) fn enter_remap_expr(id: ExprId, r: &RemapClause, span: Span, work: &mut Vec<Step>) {
    work.push(Step::AfterRemapSource { id, span });
    push_synth_rev(&[r.source], work);
}

/// Dispatches `Step::AfterRemapSource` and `Step::FinishRemap`.
pub(crate) fn step_remap_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    step: Step,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match step {
        Step::AfterRemapSource { id, span } => {
            after_remap_source(env, inputs, id, span, work, vals)
        }
        Step::FinishRemap(st) => finish_remap(env, inputs, *st, vals),
        _ => {}
    }
}

fn after_remap_source(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    span: Span,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let src_ty = vals.pop().unwrap_or(env.arena.never);
    let Some(Expr::Remap(r)) = inputs.ast.expr(id) else {
        record(env, id, env.arena.never, vals);
        return;
    };
    let src_atoms = extract_atoms(&mut env.arena, src_ty);
    let pure_src = without_atoms(&mut env.arena, src_ty);
    let input_is_array = matches!(env.arena.get(pure_src), Some(TypeNode::Array { .. }));
    let (in_key_tys, in_val_ty, finite, input_is_flat_tuple) =
        extract_input_levels(env, inputs, pure_src, r, span);
    if pure_src != env.arena.never {
        require_finite(env, inputs.interner, "as/into", pure_src, span);
    }
    let mut saved_syms = Vec::with_capacity(r.key_binders.len() + 1);
    let mut key_defs = Vec::with_capacity(r.key_binders.len());
    for (b, &kty) in r.key_binders.iter().zip(&in_key_tys) {
        key_defs.push(bind_remap_var(env, b.name, b.span, kty, &mut saved_syms));
    }
    let val_def = bind_remap_var(
        env,
        r.val_binder.name,
        r.val_binder.span,
        in_val_ty,
        &mut saved_syms,
    );
    let key_exprs: Vec<ExprId> = r.out_keys.iter().map(|lv| lv.expr).collect();
    let (out_val, reducer) = (r.out_val, r.reducer);
    work.push(Step::FinishRemap(Box::new(RemapFinishState {
        id,
        src_atoms,
        in_key_tys,
        in_val_ty,
        input_is_flat_tuple,
        input_is_array,
        finite,
        key_defs,
        val_def,
        saved_syms,
        span,
    })));
    if let Some(red) = reducer {
        work.push(Step::EnterExpr {
            id: red,
            mode: CheckMode::Synth,
        });
    }
    work.push(Step::EnterExpr {
        id: out_val,
        mode: CheckMode::Synth,
    });
    push_synth_rev(&key_exprs, work);
}

fn bind_remap_var(
    env: &mut TypeEnv,
    name: Option<SymId>,
    span: Span,
    ty: TypeId,
    saved: &mut Vec<(SymId, Option<DefId>)>,
) -> Option<DefId> {
    let sym = name?;
    let def_id = env.binder_defs.get(&(sym, span)).copied()?;
    env.set_def_type(def_id, ty);
    let prev = env.scope_syms.insert(sym, def_id);
    saved.push((sym, prev));
    Some(def_id)
}

fn tuple_elem_types(
    arena: &mut zed_types::TypeArena,
    ty: TypeId,
    want: usize,
) -> Option<Vec<TypeId>> {
    match arena.get(ty)?.clone() {
        TypeNode::Tuple(items) if items.len() == want => Some(items.to_vec()),
        TypeNode::Union(members) if !members.is_empty() => {
            let mut cols: Vec<Vec<TypeId>> = (0..want)
                .map(|_| Vec::with_capacity(members.len()))
                .collect();
            for m in members.iter().copied() {
                let TypeNode::Tuple(items) = arena.get(m)? else {
                    return None;
                };
                if items.len() != want {
                    return None;
                }
                for (c, &it) in cols.iter_mut().zip(items.iter()) {
                    c.push(it);
                }
            }
            Some(cols.into_iter().map(|c| arena.union(c)).collect())
        }
        _ => None,
    }
}

fn extract_input_levels(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pure_src: TypeId,
    r: &RemapClause,
    span: Span,
) -> (Vec<TypeId>, TypeId, bool, bool) {
    let want = r.key_binders.len();
    if pure_src == env.arena.never {
        return (vec![env.arena.never; want], env.arena.never, true, false);
    }
    if r.input_tupled {
        let (levels, leaf) = peel_morphism_levels(&mut env.arena, pure_src, 1);
        if let Some(lv) = levels.first()
            && let Some(items) = tuple_elem_types(&mut env.arena, lv.permission, want)
        {
            return (items, leaf, lv.finite, true);
        }
    }
    let (levels, leaf) = peel_morphism_levels(&mut env.arena, pure_src, want);
    if levels.len() == want {
        let ks = levels.iter().map(|l| l.permission).collect();
        return (ks, leaf, levels.iter().all(|l| l.finite), false);
    }
    let diag = DiagDoc::error(
        E_TYPE_MISMATCH,
        span,
        format!(
            "`as` binds {want} key level(s), but source collection exposes only {} level(s)",
            levels.len()
        ),
    );
    push_constrained_diag(env, inputs.interner, diag);
    let mut ks: Vec<TypeId> = levels.iter().map(|l| l.permission).collect();
    ks.resize(want, env.arena.any);
    (ks, env.arena.any, true, false)
}

fn finish_remap(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    mut st: RemapFinishState,
    vals: &mut Vec<TypeId>,
) {
    for (sym, prev) in std::mem::take(&mut st.saved_syms).into_iter().rev() {
        match prev {
            Some(d) => {
                env.scope_syms.insert(sym, d);
            }
            None => {
                env.scope_syms.remove(&sym);
            }
        }
    }
    let Some(Expr::Remap(r)) = inputs.ast.expr(st.id) else {
        record(env, st.id, env.arena.never, vals);
        return;
    };
    let reducer_ty = r.reducer.map(|_| vals.pop().unwrap_or(env.arena.never));
    let raw_out_val = vals.pop().unwrap_or(env.arena.never);
    let mut raw_out_keys: Vec<TypeId> = (0..r.out_keys.len())
        .map(|_| vals.pop().unwrap_or(env.arena.never))
        .collect();
    raw_out_keys.reverse();
    let mut bubbled = st.src_atoms;
    let out_key_tys = collect_out_key_tys(env, inputs, r, &raw_out_keys, &mut bubbled);
    let va = extract_atoms(&mut env.arena, raw_out_val);
    if va != env.arena.never {
        bubbled = env.arena.union([bubbled, va]);
    }
    let out_val_ty = without_atoms(&mut env.arena, raw_out_val);
    let (reducer, eff_val_ty) = check_remap_reducer(
        env,
        inputs,
        r.reducer,
        reducer_ty,
        out_val_ty,
        st.span,
        &mut bubbled,
    );
    let law = discharge_remap_law(env, inputs, r, &st, reducer);
    let res_ty = finalize_remap_result_ty(
        env,
        r,
        &out_key_tys,
        eff_val_ty,
        st.finite,
        bubbled,
        law.may_collide,
    );
    let level_names = compute_remap_level_names(inputs.ast, inputs.interner, r, reducer);
    env.remaps
        .wire
        .expr_level_names
        .insert(st.id, level_names.clone());
    env.remaps.wire.remap_exprs.insert(
        st.id,
        CheckedRemapExpr {
            in_key_tys: st.in_key_tys,
            input_is_flat_tuple: st.input_is_flat_tuple,
            input_is_array: st.input_is_array,
            in_val_ty: st.in_val_ty,
            key_defs: st.key_defs,
            val_def: st.val_def,
            out_key_tys,
            out_val_ty: eff_val_ty,
            move_kind: law.move_kind,
            lineage: law.lineage,
            cert: law.cert,
            may_collide: law.may_collide,
            reducer,
            residue_in_indices: law.residue_in_indices,
            level_names,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        },
    );
    record(env, st.id, res_ty, vals);
}

fn collect_out_key_tys(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    r: &RemapClause,
    raw_out_keys: &[TypeId],
    bubbled: &mut TypeId,
) -> Vec<TypeId> {
    let mut out = Vec::with_capacity(raw_out_keys.len());
    for (&kt, lv) in raw_out_keys.iter().zip(&r.out_keys) {
        let ka = extract_atoms(&mut env.arena, kt);
        if ka != env.arena.never {
            *bubbled = env.arena.union([*bubbled, ka]);
        }
        let pure_k = without_atoms(&mut env.arena, kt);
        check_key_type(env, inputs.interner, pure_k, lv.span);
        out.push(pure_k);
    }
    out
}

fn finalize_remap_result_ty(
    env: &mut TypeEnv,
    r: &RemapClause,
    out_key_tys: &[TypeId],
    eff_val_ty: TypeId,
    finite: bool,
    bubbled: TypeId,
    may_collide: bool,
) -> TypeId {
    let core_ty = if r.output_tupled && r.out_keys.len() >= 2 && r.reducer.is_none() {
        let tup_key = env.arena.tuple(out_key_tys.iter().copied());
        env.arena
            .bounded_morphism(env.arena.never, tup_key, eff_val_ty, finite)
    } else {
        let pairs: Vec<(TypeId, TypeId)> =
            out_key_tys.iter().map(|&k| (env.arena.never, k)).collect();
        infer_nested_morphism(&mut env.arena, &pairs, eff_val_ty, finite)
    };
    let mut res_ty = wrap_atoms(env, core_ty, bubbled);
    if may_collide {
        res_ty = env.arena.union([res_ty, env.remaps.collision_ty]);
    }
    res_ty
}
