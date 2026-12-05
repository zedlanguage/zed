//! Finite-height monotone carrier widening for `loop` generation variables and
//! self-referencing `IndexedDef` families, plus iterative piecewise morphism
//! domain merge (`design/03-04 §4.1–§4.2`, `design/04-01 §3.2`).

use zed_domains::Interval;
use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::DefId;
use zed_syntax::ast::{
    BindTarget, Decl, Expr, ExprId, GenVarUpdate, GenVarUpdateKind, IndexKey, RangeKind, Stmt,
};
use zed_types::{
    Carrier, CarrierMask, TypeArena, TypeId, TypeNode, extract_atoms, is_subtype,
    project_tuple_elem, without_atoms,
};

use crate::env::TypeEnv;
use crate::failure::{CheckExpectation, check_subtype_with_repairs};
use crate::gen_check::IndexedDefKey;
use crate::gen_check::boundary_expr::{extract_const_i64, extract_index_key_const_interval};
use crate::gen_check::loop_init::widen_carrier_type;
use crate::gen_check::state::{FamilyTypeInfo, GenUndo, LoopBodyState};
use crate::infer::CheckInputs;

/// Monotone carrier widening (`prev <: out && next <: out`, `<= 3` rounds):
/// Round `0` joins `prev | next` with scalar-singleton lifting; Round `1` widens
/// numeric intervals and lifts compound carriers; Round `>= 2` returns `any`.
pub(crate) fn widen_gen_carrier(
    arena: &mut TypeArena,
    prev: TypeId,
    next: TypeId,
    round: usize,
) -> TypeId {
    if prev == arena.never {
        return widen_carrier_type(arena, next);
    }
    if is_subtype(arena, next, prev).unwrap_or(false) {
        return prev;
    }
    if round == 0 {
        return join_compound_round0(arena, prev, next);
    }
    if round >= 2 {
        return arena.any;
    }

    let atoms_p = extract_atoms(arena, prev);
    let atoms_n = extract_atoms(arena, next);
    let pure_p = without_atoms(arena, prev);
    let pure_n = without_atoms(arena, next);

    let widened_pure = widen_pure_step_one(arena, pure_p, pure_n);
    let widened_atoms = widen_atom_step_one(arena, atoms_p, atoms_n);
    arena.union([widened_pure, widened_atoms])
}

#[derive(Clone, Copy)]
enum CompoundWrap {
    Set,
    Array,
    Range,
}

fn join_compound_round0(arena: &mut TypeArena, prev: TypeId, next: TypeId) -> TypeId {
    if let Some(TypeNode::Union(members)) = arena.get(next).cloned() {
        let mut acc = prev;
        for m in members {
            acc = join_pair_round0(arena, acc, m);
        }
        return acc;
    }
    join_pair_round0(arena, prev, next)
}

fn join_pair_round0(arena: &mut TypeArena, prev: TypeId, next: TypeId) -> TypeId {
    let mut wraps: Vec<CompoundWrap> = Vec::new();
    let mut cur_l = prev;
    let mut cur_r = next;
    let mut leaf = loop {
        match (arena.get(cur_l).cloned(), arena.get(cur_r).cloned()) {
            (Some(TypeNode::Set(a)), Some(TypeNode::Set(b))) => {
                wraps.push(CompoundWrap::Set);
                cur_l = a;
                cur_r = b;
            }
            (Some(TypeNode::Array { elem: a, .. }), Some(TypeNode::Array { elem: b, .. })) => {
                wraps.push(CompoundWrap::Array);
                cur_l = a;
                cur_r = b;
            }
            (Some(TypeNode::Range { elem: a, .. }), Some(TypeNode::Range { elem: b, .. })) => {
                wraps.push(CompoundWrap::Range);
                cur_l = a;
                cur_r = b;
            }
            (Some(TypeNode::Morphism { .. }), Some(TypeNode::Morphism { .. })) => {
                break join_piecewise_morphism(arena, cur_l, cur_r);
            }
            _ => {
                if cur_l == arena.never || is_subtype(arena, cur_l, cur_r).unwrap_or(false) {
                    break widen_carrier_type(arena, cur_r);
                }
                if cur_r == arena.never || is_subtype(arena, cur_r, cur_l).unwrap_or(false) {
                    break widen_carrier_type(arena, cur_l);
                }
                let joined = arena.union([cur_l, cur_r]);
                break widen_carrier_type(arena, joined);
            }
        }
    };
    while let Some(w) = wraps.pop() {
        leaf = match w {
            CompoundWrap::Set => arena.set(leaf),
            CompoundWrap::Array => arena.array(leaf),
            CompoundWrap::Range => arena.range(leaf),
        };
    }
    leaf
}

fn widen_pure_step_one(arena: &mut TypeArena, prev: TypeId, next: TypeId) -> TypeId {
    let mask = arena.carriers(prev).union(arena.carriers(next));
    carrier_mask_top(arena, mask)
}

fn widen_atom_step_one(arena: &mut TypeArena, prev: TypeId, next: TypeId) -> TypeId {
    if prev == arena.never {
        return next;
    }
    if next == arena.never || is_subtype(arena, next, prev).unwrap_or(false) {
        return prev;
    }
    let mut parts = Vec::new();
    let mut stack = vec![prev, next];
    while let Some(id) = stack.pop() {
        match arena.get(id).cloned() {
            Some(TypeNode::Union(items)) => stack.extend(items.iter().copied()),
            Some(TypeNode::Atom(sym)) => parts.push(arena.atom(sym)),
            Some(TypeNode::AtomPayload { tag, .. }) => parts.push(arena.atom_any_payload(tag)),
            Some(TypeNode::Never) | None => {}
            _ => return arena.any_atom,
        }
    }
    arena.union(parts)
}

fn carrier_mask_top(arena: &mut TypeArena, mask: CarrierMask) -> TypeId {
    if mask.is_empty() {
        return arena.never;
    }
    let mut parts = Vec::new();
    for carrier in mask.iter() {
        let ty = match carrier {
            Carrier::Unit => arena.unit,
            Carrier::Bool => arena.bool_ty,
            Carrier::Int => arena.int_ty,
            Carrier::Rat => arena.rat_ty,
            Carrier::F16 => arena.f16_ty,
            Carrier::Bf16 => arena.bf16_ty,
            Carrier::F32 => arena.f32_ty,
            Carrier::F64 => arena.f64_ty,
            Carrier::Utf8String => arena.str_ty,
            Carrier::Bytes => arena.bytes_ty,
            Carrier::Struct => arena.any_struct,
            Carrier::Array => arena.array(arena.any),
            Carrier::Set => arena.set(arena.any),
            Carrier::Map => arena.morphism(arena.any, arena.any, true),
            Carrier::Range => arena.range(arena.any),
            Carrier::Tuple | Carrier::Fn | Carrier::Atom => arena.any,
        };
        parts.push(ty);
    }
    arena.union(parts)
}

/// Iteratively merges two disjoint piecewise morphism types `a ⊎ b` along their
/// shared nested `Morphism` axis spine (`(L_1 | L_2) .. (U_1 | U_2) -> (V_1 | V_2)`,
/// `finite = f_1 && f_2`; `design/04-01 §3.2`).
pub(crate) fn join_piecewise_morphism(arena: &mut TypeArena, lhs: TypeId, rhs: TypeId) -> TypeId {
    let mut spine: Vec<(TypeId, TypeId, bool, TypeId, TypeId, bool)> = Vec::new();
    let mut cur_l = lhs;
    let mut cur_r = rhs;
    while let (
        Some(TypeNode::Morphism {
            guarantee: g1,
            permission: p1,
            val: v1,
            finite: f1,
        }),
        Some(TypeNode::Morphism {
            guarantee: g2,
            permission: p2,
            val: v2,
            finite: f2,
        }),
    ) = (arena.get(cur_l).cloned(), arena.get(cur_r).cloned())
    {
        spine.push((g1, p1, f1, g2, p2, f2));
        cur_l = v1;
        cur_r = v2;
    }
    let mut acc = arena.union([cur_l, cur_r]);
    while let Some((g1, p1, f1, g2, p2, f2)) = spine.pop() {
        let g = arena.union([g1, g2]);
        let p = arena.union([p1, p2]);
        acc = arena.bounded_morphism(g, p, acc, f1 && f2);
    }
    acc
}

/// Synthesizes the exact nested `(guarantee .. permission) -> val` morphism
/// and outer key domain type for an `IndexedDef` over `keys` (`design/04-01 §3.2`).
pub(crate) fn synthesize_indexed_morphism(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    keys: &[IndexKey],
    val_ty: TypeId,
) -> (TypeId, TypeId) {
    let mut axes: Vec<(TypeId, TypeId, bool)> = Vec::with_capacity(keys.len());
    for &key in keys {
        axes.push(classify_indexed_axis(env, inputs, key));
    }
    let outer_key_ty = if axes[0].0 != env.arena.never {
        axes[0].0
    } else {
        axes[0].1
    };
    let mut cur = val_ty;
    for &(guar, perm, fin) in axes.iter().rev() {
        cur = env.arena.bounded_morphism(guar, perm, cur, fin);
    }
    (outer_key_ty, cur)
}

fn classify_indexed_axis(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    key: IndexKey,
) -> (TypeId, TypeId, bool) {
    if let Some((lo, hi)) = extract_index_key_const_interval(inputs.ast, inputs.interner, key) {
        if lo <= hi {
            let dom = env.arena.int_interval(Interval::from_i64(lo, hi));
            return (dom, dom, true);
        }
        return (env.arena.never, env.arena.never, true);
    }
    let expr_id = match key {
        IndexKey::Bound { iter, .. } => iter,
        IndexKey::Expr { expr, .. } => expr,
    };
    if let Some(Expr::Range { start, kind, .. }) = inputs.ast.expr(expr_id) {
        let perm = if let Some(lo) = extract_const_i64(inputs.ast, inputs.interner, *start) {
            env.arena.int_interval(Interval::at_least(Int::from(lo)))
        } else {
            env.arena.int_ty
        };
        return (env.arena.never, perm, *kind != RangeKind::Open);
    }
    (env.arena.never, env.arena.int_ty, false)
}

/// Records `piece_morph` and `piece_val` into `GenTable::family_types` for
/// `(scope, name)` in strict `O(1)` per piece; multi-piece morphism unions are
/// batched once in `O(w log w)` on first read or at scope exit.
pub(crate) fn publish_family_morphism(
    env: &mut TypeEnv,
    scope: Option<ExprId>,
    name: SymId,
    def_id: Option<DefId>,
    piece_morph: TypeId,
    piece_val: TypeId,
) -> TypeId {
    let key = (scope, name);
    let in_tx = env.in_tx();
    let (had_prev, pushed_def, cur_morph) =
        if let Some(info) = env.gen_plans.family_types.get_mut(&key) {
            info.piece_morphs.push(piece_morph);
            info.piece_vals.push(piece_val);
            info.dirty = true;
            let mut pushed = false;
            if let Some(did) = def_id
                && info.defs.last().copied() != Some(did)
            {
                info.defs.push(did);
                pushed = true;
            }
            let cur = info.morph_ty;
            env.gen_plans.dirty_families.insert(key);
            (true, pushed, cur)
        } else {
            let defs = def_id.into_iter().collect::<Vec<_>>();
            let pushed = !defs.is_empty();
            let info = FamilyTypeInfo {
                defs,
                piece_morphs: vec![piece_morph],
                piece_vals: vec![piece_val],
                morph_ty: piece_morph,
                val_ty: piece_val,
                dirty: false,
            };
            env.gen_plans.family_types.insert(key, info);
            (false, pushed, piece_morph)
        };
    if in_tx {
        env.gen_plans.trial_log.push(GenUndo::RestoreFamilyType {
            key,
            had_prev,
            pushed_def,
        });
    }
    if let Some(did) = def_id {
        env.set_def_type(did, cur_morph);
        env.bind_scope_sym(name, did);
    }
    cur_morph
}

pub(crate) fn resolve_gen_update_source(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    upd: &GenVarUpdate,
) -> Option<(Option<ExprId>, TypeId, usize, usize)> {
    let sid = upd.stmt?;
    match inputs.ast.stmt(sid)? {
        Stmt::Bind { targets, value, .. } => {
            let idx = targets
                .iter()
                .position(|t| *t == BindTarget::Name(upd.sym))
                .unwrap_or(0);
            env.expr_types
                .get(value.0)
                .map(|&ty| (Some(*value), ty, targets.len(), idx))
        }
        Stmt::Push { target, value } if target.keys.is_empty() => env
            .expr_types
            .get(value.0)
            .map(|&ty| (Some(*value), ty, 1, 0)),
        Stmt::Decl(did) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(cur) {
                cur = *decl;
            }
            match inputs.ast.decl(cur)? {
                Decl::Bind { targets, value, .. } => {
                    let idx = targets
                        .iter()
                        .position(|t| *t == BindTarget::Name(upd.sym))
                        .unwrap_or(0);
                    env.expr_types
                        .get(value.0)
                        .map(|&ty| (Some(*value), ty, targets.len(), idx))
                }
                Decl::Push { target, value } if target.keys.is_empty() => env
                    .expr_types
                    .get(value.0)
                    .map(|&ty| (Some(*value), ty, 1, 0)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) fn resolve_gen_update_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    upd: &GenVarUpdate,
) -> Option<TypeId> {
    match upd.kind {
        GenVarUpdateKind::PrimedBind | GenVarUpdateKind::PrimedPush => {
            resolve_primed_bind_or_indexed_type(env, inputs, upd)
        }
        GenVarUpdateKind::PrimedKeyedPush => resolve_keyed_push_type(env, inputs, upd),
        GenVarUpdateKind::MutMethodCall => {
            let eid = upd.expr?;
            let Expr::MutMethodCall { receiver, .. } = inputs.ast.expr(eid)? else {
                return None;
            };
            if matches!(inputs.ast.expr(*receiver), Some(Expr::Name(_))) {
                env.expr_types.get(eid.0).copied()
            } else {
                None
            }
        }
    }
}

fn resolve_primed_bind_or_indexed_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    upd: &GenVarUpdate,
) -> Option<TypeId> {
    if let Some((_, rhs_ty, arity, idx)) = resolve_gen_update_source(env, inputs, upd) {
        if arity > 1 {
            let pure = without_atoms(&mut env.arena, rhs_ty);
            return Some(project_tuple_elem(&mut env.arena, pure, arity, idx));
        }
        return Some(rhs_ty);
    }
    let sid = upd.stmt?;
    match inputs.ast.stmt(sid)? {
        Stmt::IndexedDef { .. } => env
            .gen_plans
            .indexed_defs
            .get(&IndexedDefKey::Stmt(sid))
            .map(|p| p.morphism_ty),
        Stmt::Decl(did) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(cur) {
                cur = *decl;
            }
            env.gen_plans
                .indexed_defs
                .get(&IndexedDefKey::Decl(cur))
                .map(|p| p.morphism_ty)
        }
        _ => None,
    }
}

fn resolve_keyed_push_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    upd: &GenVarUpdate,
) -> Option<TypeId> {
    let sid = upd.stmt?;
    let (keys, val_id) = match inputs.ast.stmt(sid)? {
        Stmt::Push { target, value } => (&target.keys, *value),
        Stmt::Decl(did) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(cur) {
                cur = *decl;
            }
            let Decl::Push { target, value } = inputs.ast.decl(cur)? else {
                return None;
            };
            (&target.keys, *value)
        }
        _ => return None,
    };
    let mut cur_ty = env.expr_types.get(val_id.0).copied()?;
    for &k in keys.iter().rev() {
        let k_ty = env.expr_types.get(k.0).copied().unwrap_or(env.arena.int_ty);
        cur_ty = env.arena.map(k_ty, cur_ty);
    }
    Some(cur_ty)
}

pub(crate) fn check_declared_gen_var_updates(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &LoopBodyState,
) {
    if state.declared_var_tys.is_empty() {
        return;
    }
    for upd in &state.summary.gen_updates {
        let Some(gv) = upd.base_sym else {
            continue;
        };
        let Some(&(expected, annot_span)) = state.declared_var_tys.get(&gv) else {
            continue;
        };
        let Some((expr_id, raw_ty, arity, idx)) = resolve_gen_update_source(env, inputs, upd)
        else {
            continue;
        };
        let actual = if arity > 1 {
            let pure = without_atoms(&mut env.arena, raw_ty);
            project_tuple_elem(&mut env.arena, pure, arity, idx)
        } else {
            raw_ty
        };
        let span = expr_id
            .and_then(|e| inputs.ast.expr_span(e))
            .unwrap_or(upd.span);
        let _ = check_subtype_with_repairs(
            env,
            inputs.interner,
            inputs.source,
            actual,
            CheckExpectation {
                expected,
                expr_id: (arity == 1).then_some(expr_id).flatten(),
                span,
                annot_span,
                context: "generation variable update type mismatch",
                is_return: false,
            },
        );
    }
}
