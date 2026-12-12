//! `initial` scoping, outer-only RHS validation, boundary collision detection,
//! and initial-target type binding helpers backing [`super::loop_check`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, Expr, ExprId, IndexKey, InitTarget, LoopSyntaxSummary, Stmt, StmtId, primed_base_name,
};
use zed_types::{FloatKind, TypeArena, TypeId, TypeNode, project_tuple_elem, without_atoms};

use crate::env::TypeEnv;
use crate::failure::{CheckExpectation, check_subtype_with_repairs};
use crate::gen_check::boundary::{Boundary1D, check_1d_boundary_collisions};
use crate::gen_check::boundary_expr::{extract_index_key_const_interval, push_expr_children};
use crate::gen_check::{
    E_GEN_BOUNDARY_COLLISION, E_GEN_CARRY_FORWARD_KEYED, E_GEN_INITIAL_SCOPE, emit_gen_error,
};
use crate::infer::CheckInputs;
use crate::ty_lower::lower_type;

/// Validates all `initial` statements in a `loop` body (scoping, update
/// membership, `carryForward` rules, and 1D boundary collisions).
pub(crate) fn validate_loop_initials(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    summary: &LoopSyntaxSummary,
    step_var: Option<SymId>,
    loop_name: Option<SymId>,
    loop_span: Span,
) -> (
    Vec<StmtId>,
    FastHashMap<SymId, Vec<Boundary1D>>,
    FastHashSet<SymId>,
) {
    let forbidden = build_init_forbidden_names(inputs.ast, summary, step_var, loop_name);
    let gen_var_set: FastHashSet<SymId> = summary.gen_vars.iter().copied().collect();
    let mut init_stmts = Vec::with_capacity(summary.initials.len());
    let mut boundaries_by_var: FastHashMap<SymId, Vec<Boundary1D>> = FastHashMap::default();
    let mut carry_forward_vars = FastHashSet::default();

    for info in &summary.initials {
        let Some(Stmt::Initial {
            target,
            value,
            carry_forward,
        }) = inputs.ast.stmt(info.stmt)
        else {
            continue;
        };
        init_stmts.push(info.stmt);
        if *carry_forward && target.is_keyed() {
            emit_gen_error(
                env,
                E_GEN_CARRY_FORWARD_KEYED,
                info.span,
                "`with carryForward` is forbidden on keyed `initial` statements".to_owned(),
            );
        }
        let bound_keys = collect_init_target_bound_keys(target);
        check_init_rhs_outer_only(env, inputs, *value, &forbidden, &bound_keys, loop_span);
        collect_initial_target_boundaries(
            env,
            inputs,
            &gen_var_set,
            target,
            *carry_forward || info.carry_forward,
            info.span,
            &mut boundaries_by_var,
            &mut carry_forward_vars,
        );
    }

    for (&var_sym, bounds) in &boundaries_by_var {
        for col in check_1d_boundary_collisions(bounds) {
            let vname = inputs.interner.resolve(var_sym).unwrap_or("?");
            emit_gen_error(
                env,
                E_GEN_BOUNDARY_COLLISION,
                col.second_span,
                format!(
                    "duplicate boundary definition for `{vname}` at frame index `{}`",
                    col.witness
                ),
            );
        }
    }
    (init_stmts, boundaries_by_var, carry_forward_vars)
}

fn build_init_forbidden_names(
    arena: &AstArena,
    summary: &LoopSyntaxSummary,
    step_var: Option<SymId>,
    loop_name: Option<SymId>,
) -> FastHashSet<SymId> {
    let mut forbidden = FastHashSet::default();
    if let Some(t) = step_var {
        forbidden.insert(t);
    }
    if let Some(ln) = loop_name {
        forbidden.insert(ln);
    }
    forbidden.extend(summary.gen_vars.iter().copied());
    forbidden.extend(summary.step_locals.iter().map(|sl| sl.name));
    for info in &summary.initials {
        if let Some(Stmt::Initial { target, .. }) = arena.stmt(info.stmt) {
            match target {
                InitTarget::Typed { name, .. } => {
                    forbidden.insert(*name);
                }
                InitTarget::Names(names) => forbidden.extend(names.iter().copied()),
                _ => {}
            }
        }
    }
    forbidden
}

fn collect_init_target_bound_keys(target: &InitTarget) -> Vec<SymId> {
    match target {
        InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => keys
            .iter()
            .filter_map(|k| match *k {
                IndexKey::Bound { name, .. } => Some(name),
                IndexKey::Expr { .. } => None,
            })
            .collect(),
        InitTarget::Typed { .. } | InitTarget::Names(_) => Vec::new(),
    }
}

enum InitWalk {
    Expr(ExprId),
    PushShadow(Vec<SymId>),
    PopShadow(Vec<SymId>),
}

fn check_init_rhs_outer_only(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    root: ExprId,
    forbidden: &FastHashSet<SymId>,
    bound_keys: &[SymId],
    loop_span: Span,
) {
    let rhs_span = inputs.ast.expr_span(root);
    let mut stack = vec![InitWalk::Expr(root)];
    let mut shadowed: FastHashMap<SymId, u32> = FastHashMap::default();
    for &sym in bound_keys {
        *shadowed.entry(sym).or_insert(0) += 1;
    }
    while let Some(item) = stack.pop() {
        let eid = match item {
            InitWalk::PushShadow(names) => {
                for sym in names {
                    *shadowed.entry(sym).or_insert(0) += 1;
                }
                continue;
            }
            InitWalk::PopShadow(names) => {
                for sym in names {
                    if let Some(cnt) = shadowed.get_mut(&sym) {
                        *cnt = cnt.saturating_sub(1);
                    }
                }
                continue;
            }
            InitWalk::Expr(eid) => eid,
        };
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        let espan = inputs.ast.expr_span(eid).unwrap_or(loop_span);
        match expr {
            Expr::Name(sym) => {
                if shadowed.get(sym).copied().unwrap_or(0) == 0 {
                    check_init_name_ref(
                        env,
                        inputs,
                        eid,
                        *sym,
                        forbidden,
                        (loop_span, rhs_span, espan),
                    );
                }
            }
            Expr::Lambda { params, body } => {
                let names: Vec<SymId> = params.iter().map(|p| p.name).collect();
                stack.push(InitWalk::PopShadow(names.clone()));
                stack.push(InitWalk::Expr(*body));
                stack.push(InitWalk::PushShadow(names));
                for p in params.iter().rev() {
                    if let Some(def_e) = p.default {
                        stack.push(InitWalk::Expr(def_e));
                    }
                }
            }
            Expr::Loop { step_var, body } => {
                let inner_shadows =
                    collect_inner_loop_shadows(inputs.ast, inputs.interner, eid, *step_var);
                stack.push(InitWalk::PopShadow(inner_shadows.clone()));
                stack.push(InitWalk::Expr(*body));
                stack.push(InitWalk::PushShadow(inner_shadows));
            }
            _ => {
                let mut kids = Vec::new();
                push_expr_children(inputs.ast, expr, &mut kids);
                for k in kids {
                    stack.push(InitWalk::Expr(k));
                }
            }
        }
    }
}

pub(crate) fn collect_inner_loop_shadows(
    arena: &AstArena,
    interner: &zed_intern::Interner,
    loop_id: ExprId,
    step_var: Option<SymId>,
) -> Vec<SymId> {
    let inner = super::dot_loop::loop_summary(arena, interner, loop_id);
    let mut names = Vec::new();
    if let Some(s) = step_var {
        names.push(s);
    }
    names.extend(inner.gen_vars.iter().copied());
    names.extend(inner.step_locals.iter().map(|sl| sl.name));
    names.extend(inner.gen_updates.iter().map(|u| u.sym));
    for info in &inner.initials {
        if let Some(Stmt::Initial { target, .. }) = arena.stmt(info.stmt) {
            match target {
                InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => {
                    names.push(*name);
                }
                InitTarget::Names(ns) => names.extend(ns.iter().copied()),
                InitTarget::FrameBoundary { field, .. } => names.push(*field),
            }
        }
    }
    names
}

fn check_init_name_ref(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    eid: ExprId,
    sym: SymId,
    forbidden: &FastHashSet<SymId>,
    spans: (Span, Option<Span>, Span),
) {
    let (loop_span, rhs_span, espan) = spans;
    let in_loop_def = match inputs.resolved.expr_resolution(eid) {
        Some(Resolution::Single(def_id)) => inputs.resolved.def(*def_id).is_some_and(|info| {
            let in_loop = info.span.file == loop_span.file
                && info.span.start >= loop_span.start
                && info.span.end <= loop_span.end;
            let in_rhs = rhs_span.is_some_and(|rs| {
                info.span.file == rs.file && info.span.start >= rs.start && info.span.end <= rs.end
            });
            in_loop && !in_rhs
        }),
        Some(Resolution::Error) | None => forbidden.contains(&sym),
        _ => false,
    };
    let own_primed = primed_base_name(inputs.interner, sym)
        .and_then(|b| inputs.interner.get(b))
        .is_some_and(|bsym| forbidden.contains(&bsym));
    if in_loop_def || own_primed {
        let name = inputs.interner.resolve(sym).unwrap_or("?");
        let msg = format!(
            "`initial` expression may only read outer-scope names; `{name}` belongs to the loop"
        );
        emit_gen_error(env, E_GEN_INITIAL_SCOPE, espan, msg);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "initial target boundary collector checks update membership and records 1D boundary intervals"
)]
fn collect_initial_target_boundaries(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    gen_var_set: &FastHashSet<SymId>,
    target: &InitTarget,
    carry_forward: bool,
    span: Span,
    boundaries_by_var: &mut FastHashMap<SymId, Vec<Boundary1D>>,
    carry_forward_vars: &mut FastHashSet<SymId>,
) {
    let check_updated = |env: &mut TypeEnv, sym: SymId| {
        if !gen_var_set.contains(&sym) {
            let name = inputs.interner.resolve(sym).unwrap_or("?");
            emit_gen_error(
                env,
                E_GEN_INITIAL_SCOPE,
                span,
                format!("`initial` variable `{name}` is never updated by the loop body"),
            );
        }
    };
    match target {
        InitTarget::Typed { name, .. } => {
            check_updated(env, *name);
            boundaries_by_var
                .entry(*name)
                .or_default()
                .push(Boundary1D::point(-1, span));
            if carry_forward {
                carry_forward_vars.insert(*name);
            }
        }
        InitTarget::Names(names) => {
            for &name in names {
                check_updated(env, name);
                boundaries_by_var
                    .entry(name)
                    .or_default()
                    .push(Boundary1D::point(-1, span));
                if carry_forward {
                    carry_forward_vars.insert(name);
                }
            }
        }
        InitTarget::FrameBoundary { keys, field, .. } => {
            check_updated(env, *field);
            if let Some(&first_key) = keys.first()
                && let Some((lo, hi)) =
                    extract_index_key_const_interval(inputs.ast, inputs.interner, first_key)
            {
                boundaries_by_var
                    .entry(*field)
                    .or_default()
                    .push(Boundary1D::range(lo, hi, span));
            }
        }
        InitTarget::Indexed { name, keys } => {
            check_updated(env, *name);
            if let Some(&first_key) = keys.first()
                && let Some((lo, hi)) =
                    extract_index_key_const_interval(inputs.ast, inputs.interner, first_key)
            {
                boundaries_by_var
                    .entry(*name)
                    .or_default()
                    .push(Boundary1D::range(lo, hi, span));
            }
        }
    }
}

pub(crate) struct InitBindTables<'a> {
    pub(crate) init_var_tys: &'a mut FastHashMap<SymId, TypeId>,
    pub(crate) declared_var_tys: &'a mut FastHashMap<SymId, (TypeId, Option<Span>)>,
    pub(crate) var_defs: &'a mut FastHashMap<SymId, Vec<DefId>>,
}

fn push_var_def(var_defs: &mut FastHashMap<SymId, Vec<DefId>>, sym: SymId, def_id: DefId) {
    let list = var_defs.entry(sym).or_default();
    if !list.contains(&def_id) {
        list.push(def_id);
    }
}

/// Binds initial generation-variable types from evaluated `initial` RHS types.
pub(crate) fn bind_initial_target_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &InitTarget,
    rhs_ty: TypeId,
    val_expr: ExprId,
    sspan: Span,
    tables: &mut InitBindTables<'_>,
) {
    match target {
        InitTarget::Typed { name, ty } => {
            let exp = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
            let vspan = inputs.ast.expr_span(val_expr).unwrap_or(sspan);
            let annot_span = inputs.ast.type_span(*ty);
            let _ = check_subtype_with_repairs(
                env,
                inputs.interner,
                inputs.source,
                rhs_ty,
                CheckExpectation {
                    expected: exp,
                    expr_id: Some(val_expr),
                    span: vspan,
                    annot_span,
                    context: "`initial` type mismatch",
                    is_return: false,
                },
            );
            if let Some(def_id) = env.binder_def(*name, sspan) {
                env.set_def_type(def_id, exp);
                env.bind_scope_sym(*name, def_id);
                push_var_def(tables.var_defs, *name, def_id);
            }
            tables.init_var_tys.insert(*name, exp);
            tables.declared_var_tys.insert(*name, (exp, annot_span));
        }
        InitTarget::Names(names) if names.len() == 1 => {
            let name = names[0];
            let widened = widen_carrier_type(&mut env.arena, rhs_ty);
            if let Some(def_id) = env.binder_def(name, sspan) {
                env.set_def_type(def_id, widened);
                env.bind_scope_sym(name, def_id);
                push_var_def(tables.var_defs, name, def_id);
            }
            tables.init_var_tys.insert(name, widened);
        }
        InitTarget::Names(names) => {
            let pure = without_atoms(&mut env.arena, rhs_ty);
            for (i, &name) in names.iter().enumerate() {
                let raw = project_tuple_elem(&mut env.arena, pure, names.len(), i);
                let sub = widen_carrier_type(&mut env.arena, raw);
                if let Some(def_id) = env.binder_def(name, sspan) {
                    env.set_def_type(def_id, sub);
                    env.bind_scope_sym(name, def_id);
                    push_var_def(tables.var_defs, name, def_id);
                }
                tables.init_var_tys.insert(name, sub);
            }
        }
        InitTarget::FrameBoundary { field, .. } => {
            let widened = widen_carrier_type(&mut env.arena, rhs_ty);
            if let Some(def_id) = env.binder_def(*field, sspan) {
                push_var_def(tables.var_defs, *field, def_id);
            }
            tables
                .init_var_tys
                .entry(*field)
                .and_modify(|cur| *cur = env.arena.union([*cur, widened]))
                .or_insert(widened);
        }
        InitTarget::Indexed { name, .. } => {
            if let Some(def_id) = env.binder_def(*name, sspan) {
                push_var_def(tables.var_defs, *name, def_id);
            }
        }
    }
}

/// Widens literal/singleton scalar types (`0`, `1.5`, `true`) to their general
/// scalar carrier (`int`, `f64`, `bool`) so unannotated `initial` variables and
/// `IndexedDef` recursive references do not falsely narrow subsequent iterations.
pub(crate) fn widen_carrier_type(arena: &mut TypeArena, ty: TypeId) -> TypeId {
    if let Some(TypeNode::Union(members)) = arena.get(ty).cloned() {
        let widened: Vec<TypeId> = members
            .iter()
            .map(|&m| widen_scalar_leaf(arena, m))
            .collect();
        return arena.union(widened);
    }
    widen_scalar_leaf(arena, ty)
}

fn widen_scalar_leaf(arena: &TypeArena, ty: TypeId) -> TypeId {
    match arena.get(ty) {
        Some(TypeNode::Int(_)) => arena.int_ty,
        Some(TypeNode::Float(fd)) => match fd.kind() {
            FloatKind::F16 => arena.f16_ty,
            FloatKind::Bf16 => arena.bf16_ty,
            FloatKind::F32 => arena.f32_ty,
            FloatKind::F64 => arena.f64_ty,
        },
        Some(TypeNode::BoolLit(_)) => arena.bool_ty,
        _ => ty,
    }
}

/// Builds a preliminary frame record type for intra-loop `walk::frames[...]` reads.
pub(crate) fn build_prelim_frame_ty(
    env: &mut TypeEnv,
    loop_name: Option<SymId>,
    summary: &LoopSyntaxSummary,
    init_var_tys: &FastHashMap<SymId, TypeId>,
) -> TypeId {
    if loop_name.is_none() {
        return env.arena.any_struct;
    }
    let hidden: FastHashSet<SymId> = summary.local_hidden.iter().copied().collect();
    let fields: Vec<(SymId, TypeId)> = summary
        .gen_vars
        .iter()
        .filter(|sym| !hidden.contains(sym))
        .map(|&sym| {
            (
                sym,
                init_var_tys.get(&sym).copied().unwrap_or(env.arena.any),
            )
        })
        .collect();
    env.arena.closed_record(fields)
}
