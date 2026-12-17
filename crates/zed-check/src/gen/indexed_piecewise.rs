//! Deferred block-exit / unit-exit piecewise family disjointness verification
//! backing [`super::indexed_check`] (`R4-R3-U5a` / `R5-U6`).

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{ExprId, IndexKey};
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::env::TypeEnv;
use crate::gen_check::disjoint::{
    DisjointnessProof, E_GEN_UNPROVED_DISJOINTNESS, PiecewiseDomain,
    check_multi_dim_piecewise_disjointness, check_piecewise_disjointness,
};
use crate::gen_check::disjoint_ast::extract_piecewise_domain;
use crate::gen_check::state::{FamilyPieceEntry, FamilyScopeKey, GenUndo, IndexedDefState};
use crate::gen_check::{E_GEN_PIECEWISE_COLLISION, emit_gen_error, emit_gen_error_with_note};
use crate::infer::CheckInputs;

/// Records one checked piecewise equation into its enclosing lexical scope so
/// pairwise disjointness runs once at block-exit (or top-level exit) in
/// `O(w log w)` rather than `O(w^2)` per appended statement.
pub(super) fn record_family_piece(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &IndexedDefState,
) -> DisjointnessProof {
    let mut exact_cover = true;
    let axes: Vec<PiecewiseDomain> = state
        .keys
        .iter()
        .map(|&k| {
            let (dom, exact) = extract_piecewise_domain_with_env(env, inputs, k);
            exact_cover &= exact;
            dom
        })
        .collect();
    let has_reducer = matches!(
        inputs.ast.expr(state.value),
        Some(zed_syntax::ast::Expr::WithFacet { facet, .. })
            if inputs.interner.resolve(*facet) == Some("reducer")
    );
    let scope = env.gen_plans.current_block();
    let key = (scope, state.name);
    let in_tx = env.in_tx();
    let entry = env.gen_plans.family_pieces.entry(key).or_default();
    let pushed_scope = entry.is_empty();
    entry.push(FamilyPieceEntry {
        def_key: state.key,
        axes,
        has_reducer,
        exact_cover,
    });
    if pushed_scope {
        env.gen_plans
            .scope_families
            .entry(scope)
            .or_default()
            .push(state.name);
    }
    if in_tx {
        env.gen_plans
            .trial_log
            .push(GenUndo::PopFamilyPiece { key, pushed_scope });
    }
    if has_reducer {
        DisjointnessProof::ArbitratedByReducer
    } else {
        DisjointnessProof::Disjoint
    }
}

/// Checks piecewise disjointness once per family defined in `scope` (`Some(block)`
/// on block exit, `None` after top-level `Decl::IndexedDef` checking), emitting
/// diagnostics and storing the final proof on every `IndexedDefPlan` in each family.
pub(crate) fn flush_scope_piecewise_families(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    scope: Option<ExprId>,
) {
    let Some(names) = env.gen_plans.scope_families.remove(&scope) else {
        return;
    };
    for name in names {
        let Some(entries) = env.gen_plans.family_pieces.get(&(scope, name)).cloned() else {
            continue;
        };
        if entries.len() < 2 {
            continue;
        }
        let proof = if entries.iter().any(|e| e.has_reducer) {
            DisjointnessProof::ArbitratedByReducer
        } else if entries.iter().all(|e| e.axes.len() == 1) {
            let flat: Vec<PiecewiseDomain> = entries.iter().map(|e| e.axes[0]).collect();
            check_piecewise_disjointness(&flat, false)
        } else {
            let multi: Vec<Vec<PiecewiseDomain>> = entries.iter().map(|e| e.axes.clone()).collect();
            check_multi_dim_piecewise_disjointness(&multi)
        };
        let fname = inputs.interner.resolve(name).unwrap_or("?");
        emit_family_disjointness_diags(env, fname, &proof);
        let morph_ty = materialize_family_type(env, (scope, name));
        for entry in &entries {
            if let Some(plan) = env.gen_plans.indexed_defs.get_mut(&entry.def_key) {
                plan.disjointness = proof.clone();
                if let Some(mty) = morph_ty {
                    plan.morphism_ty = mty;
                }
            }
        }
        if let Some((defs, mty)) = env
            .gen_plans
            .family_types
            .get(&(scope, name))
            .map(|info| (info.defs.clone(), info.morph_ty))
        {
            for did in defs {
                env.set_def_type(did, mty);
            }
        }
    }
}

/// Materializes a pending dirty piecewise family type for `sym` in the current
/// block (or enclosing blocks / top level) before an `Expr::Name(sym)` read.
pub(crate) fn materialize_dirty_family(env: &mut TypeEnv, sym: SymId) {
    let found = env
        .gen_plans
        .block_stack
        .iter()
        .rev()
        .copied()
        .map(Some)
        .chain(std::iter::once(None))
        .find(|&sc| env.gen_plans.dirty_families.contains(&(sc, sym)));
    if let Some(sc) = found {
        let _ = materialize_family_type(env, (sc, sym));
    }
}

/// Computes the exact batched `O(w log w)` joined piecewise morphism type for
/// `key` once across all accumulated pieces and updates the active family `DefId`.
pub(super) fn materialize_family_type(env: &mut TypeEnv, key: FamilyScopeKey) -> Option<TypeId> {
    env.gen_plans.dirty_families.remove(&key);
    let (piece_morphs, piece_vals, last_def) = {
        let info = env.gen_plans.family_types.get(&key)?;
        if !info.dirty {
            return Some(info.morph_ty);
        }
        (
            info.piece_morphs.clone(),
            info.piece_vals.clone(),
            info.defs.last().copied(),
        )
    };
    let joined_morph = join_piecewise_morphisms_batch(&mut env.arena, &piece_morphs);
    let joined_val = union_dedup(&mut env.arena, &piece_vals);
    let in_tx = env.in_tx();
    if let Some(info) = env.gen_plans.family_types.get_mut(&key) {
        info.morph_ty = joined_morph;
        info.val_ty = joined_val;
        info.dirty = false;
        if !in_tx {
            info.piece_morphs.clear();
            info.piece_morphs.push(joined_morph);
            info.piece_vals.clear();
            info.piece_vals.push(joined_val);
        }
    }
    if let Some(did) = last_def {
        env.set_def_type(did, joined_morph);
    }
    Some(joined_morph)
}

fn join_piecewise_morphisms_batch(arena: &mut TypeArena, morphs: &[TypeId]) -> TypeId {
    let mut cur: Vec<TypeId> = morphs.to_vec();
    let mut axis_guars: Vec<Vec<TypeId>> = Vec::new();
    let mut axis_perms: Vec<Vec<TypeId>> = Vec::new();
    let mut axis_finites: Vec<bool> = Vec::new();
    loop {
        let mut guars = Vec::with_capacity(cur.len());
        let mut perms = Vec::with_capacity(cur.len());
        let mut nexts = Vec::with_capacity(cur.len());
        let mut all_fin = true;
        let mut all_morph = true;
        for &tid in &cur {
            if let Some(TypeNode::Morphism {
                guarantee,
                permission,
                val,
                finite,
            }) = arena.get(tid)
            {
                guars.push(*guarantee);
                perms.push(*permission);
                nexts.push(*val);
                all_fin &= *finite;
            } else {
                all_morph = false;
                break;
            }
        }
        if !all_morph {
            break;
        }
        axis_guars.push(guars);
        axis_perms.push(perms);
        axis_finites.push(all_fin);
        cur = nexts;
    }
    let mut acc = union_dedup(arena, &cur);
    for ax in (0..axis_guars.len()).rev() {
        let g = union_dedup(arena, &axis_guars[ax]);
        let p = union_dedup(arena, &axis_perms[ax]);
        acc = arena.bounded_morphism(g, p, acc, axis_finites[ax]);
    }
    acc
}

fn union_dedup(arena: &mut TypeArena, items: &[TypeId]) -> TypeId {
    let mut seen: FastHashSet<TypeId> = FastHashSet::default();
    let mut uniq = Vec::with_capacity(items.len().min(64));
    for &tid in items {
        if seen.insert(tid) {
            uniq.push(tid);
        }
    }
    arena.union(uniq)
}

fn emit_family_disjointness_diags(env: &mut TypeEnv, fname: &str, proof: &DisjointnessProof) {
    match proof {
        DisjointnessProof::Collision(cols) => {
            let mut seen: FastHashSet<Span> = FastHashSet::default();
            for c in cols {
                if seen.insert(c.second_span) {
                    emit_gen_error(
                        env,
                        E_GEN_PIECEWISE_COLLISION,
                        c.second_span,
                        format!("overlapping piecewise domains for family `{fname}`"),
                    );
                }
            }
        }
        DisjointnessProof::RequiresAssertEmpty(obs) => {
            let mut seen: FastHashSet<Span> = FastHashSet::default();
            for &(_, second_span) in obs {
                if seen.insert(second_span) {
                    emit_gen_error_with_note(
                        env,
                        E_GEN_UNPROVED_DISJOINTNESS,
                        second_span,
                        format!(
                            "cannot statically prove piecewise domains disjoint for family `{fname}`"
                        ),
                        "add `#assertEmpty`, refine the piecewise key domains to statically disjoint intervals/residues, or declare `with reducer(...)`".to_owned(),
                    );
                }
            }
        }
        DisjointnessProof::Disjoint | DisjointnessProof::ArbitratedByReducer => {}
    }
}

fn extract_piecewise_domain_with_env(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    key: IndexKey,
) -> (PiecewiseDomain, bool) {
    let raw = extract_piecewise_domain(inputs.ast, inputs.interner, key, None);
    if !matches!(raw, PiecewiseDomain::Arbitrary { .. }) {
        return (raw, true);
    }
    let span = key.span();
    let (expr_id, is_point_expr) = match key {
        IndexKey::Expr { expr, .. } => (expr, true),
        IndexKey::Bound { iter, .. } => (iter, false),
    };
    if let Some(&t) = env.expr_types.get(expr_id.0)
        && let Some(TypeNode::Int(dom)) = env.arena.get(t)
        && let iv = dom.interval()
        && let (Some(zed_domains::Bound::Finite(lo)), Some(zed_domains::Bound::Finite(hi))) =
            (iv.lo(), iv.hi())
        && let (Some(lo64), Some(hi64)) = (lo.to_i64(), hi.to_i64())
        && lo64 <= hi64
    {
        let exact = !is_point_expr || lo64 == hi64;
        return (
            PiecewiseDomain::Interval {
                lo: lo64,
                hi: hi64,
                span,
                arm: None,
            },
            exact,
        );
    }
    (raw, true)
}
