//! Lazy `O(D + S)` unit-level index and receiver target resolution backing
//! recursive `.fold` and regular parameterized `.map` checking.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, DefKind, Resolution};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Stmt, StmtId, Type as AstType,
    TypeId as AstTypeId, TypeParamDecl,
};
use zed_types::{TypeId, TypeNode, is_subtype};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::ty_lower::lower_type;

use super::split_loose_atoms;

/// Lazily built `O(D + S)` lookup index over all type/struct declarations,
/// formal type parameter `DefId`s, variable AST type annotations, and recursive
/// type SCC memberships within one compilation unit.
#[derive(Clone, Debug, Default)]
pub(crate) struct UnitTypeIndex {
    indexed: bool,
    pub(crate) decl_by_def: FastHashMap<DefId, DeclId>,
    pub(crate) tparam_defs: FastHashMap<(SymId, Span), DefId>,
    pub(crate) var_ast_ty: FastHashMap<DefId, AstTypeId>,
    pub(crate) var_init_expr: FastHashMap<DefId, ExprId>,
    pub(crate) fn_ret_ast_ty: FastHashMap<DefId, AstTypeId>,
    pub(crate) type_scc_by_def: FastHashMap<DefId, usize>,
    pub(crate) def_by_type_id: FastHashMap<TypeId, DefId>,
}

impl UnitTypeIndex {
    /// Returns `true` once the per-unit index tables have been populated.
    pub(crate) const fn is_indexed(&self) -> bool {
        self.indexed
    }

    fn build(env: &TypeEnv, inputs: &CheckInputs<'_>) -> Self {
        let mut idx = Self {
            indexed: true,
            ..Self::default()
        };
        idx.index_decls(env, inputs);
        idx.index_stmt_binds(env, inputs);
        for (def_id, info) in inputs.resolved.defs.iter_enumerated() {
            if matches!(info.kind, DefKind::TypeParam) {
                idx.tparam_defs.insert((info.name, info.span), def_id);
            }
        }
        for (scc_idx, scc) in env.rec.type_sccs.iter().enumerate() {
            for &member in &scc.members {
                idx.type_scc_by_def.insert(member, scc_idx);
            }
        }
        for (&def_id, &ty) in &env.lowered_aliases {
            if ty != env.arena.never {
                idx.def_by_type_id.entry(ty).or_insert(def_id);
            }
        }
        for (&def_id, info) in &env.struct_defs {
            idx.def_by_type_id.entry(info.record_ty).or_insert(def_id);
        }
        idx
    }

    fn index_decls(&mut self, env: &TypeEnv, inputs: &CheckInputs<'_>) {
        let count = inputs.ast.decl_count();
        for raw in 0..count {
            let decl_id = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
            match inputs.ast.decl(decl_id) {
                Some(Decl::TypeAlias { .. } | Decl::Struct { .. }) => {
                    if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
                        self.decl_by_def.insert(def_id, decl_id);
                    }
                }
                Some(
                    Decl::Function { params, ret_ty, .. } | Decl::Method { params, ret_ty, .. },
                ) => {
                    if let Some(ast_ret) = ret_ty
                        && let Some(def_id) = inputs.resolved.decl_def(decl_id)
                    {
                        self.fn_ret_ast_ty.insert(def_id, *ast_ret);
                    }
                    for p in params {
                        if let Some(ast_ty) = p.ty
                            && let Some(def_id) = env.binder_def(p.name, p.span)
                        {
                            self.var_ast_ty.insert(def_id, ast_ty);
                        }
                    }
                }
                Some(Decl::Bind {
                    targets, ty, value, ..
                }) if targets.len() == 1 => {
                    if let Some(def_id) = inputs.resolved.decl_def(decl_id) {
                        if let Some(ast_ty) = ty {
                            self.var_ast_ty.insert(def_id, *ast_ty);
                        }
                        self.var_init_expr.insert(def_id, *value);
                    }
                }
                _ => {}
            }
        }
    }

    fn index_stmt_binds(&mut self, env: &TypeEnv, inputs: &CheckInputs<'_>) {
        let count = inputs.ast.stmt_count();
        for raw in 0..count {
            let sid = StmtId(u32::try_from(raw).unwrap_or(u32::MAX));
            if let Some(Stmt::Bind {
                targets, ty, value, ..
            }) = inputs.ast.stmt(sid)
                && let Some(span) = inputs.ast.stmt_span(sid)
                && let [BindTarget::Name(sym)] = targets.as_slice()
                && let Some(def_id) = env.binder_def(*sym, span)
            {
                if let Some(ast_ty) = ty {
                    self.var_ast_ty.insert(def_id, *ast_ty);
                }
                self.var_init_expr.insert(def_id, *value);
            }
        }
    }
}

/// Ensures the lazy per-unit type/declaration index on `env.rec_fold` is built.
pub(crate) fn ensure_rec_fold_indexed(env: &mut TypeEnv, inputs: &CheckInputs<'_>) {
    if !env.rec_fold.index.is_indexed() {
        env.rec_fold.index = UnitTypeIndex::build(env, inputs);
    }
}

/// Resolved recursive or parameterized declaration metadata for a method receiver.
#[derive(Clone, Debug)]
pub(crate) struct ReceiverTarget {
    pub(crate) def_id: Option<DefId>,
    pub(crate) name: Option<SymId>,
    pub(crate) scc_idx: Option<usize>,
    pub(crate) concrete_args: Vec<(SymId, TypeId)>,
    pub(crate) from_map_expr: Option<ExprId>,
}

/// Resolves the underlying `type`/`struct` declaration, SCC membership, and
/// concrete type arguments (when instantiated) of `recv_expr` / `pure_recv`.
pub(crate) fn resolve_receiver_target(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    recv_expr: Option<ExprId>,
    pure_recv: TypeId,
) -> ReceiverTarget {
    if let Some(re) = recv_expr
        && let Some(target) = resolve_from_annotated_expr(env, inputs, re)
    {
        return target;
    }

    let def_id = env
        .rec_fold
        .index
        .def_by_type_id
        .get(&pure_recv)
        .copied()
        .or_else(|| resolve_def_from_mu_name(env, pure_recv));
    let name = match def_id {
        Some(d) => env
            .rec_fold
            .index
            .decl_by_def
            .get(&d)
            .and_then(|&decl| decl_name(inputs.ast, decl)),
        None => match env.arena.get(pure_recv) {
            Some(TypeNode::Mu { name, .. }) => *name,
            _ => None,
        },
    };
    let scc_idx = def_id.and_then(|d| env.rec_fold.index.type_scc_by_def.get(&d).copied());
    ReceiverTarget {
        def_id,
        name,
        scc_idx,
        concrete_args: Vec::new(),
        from_map_expr: None,
    }
}

fn resolve_from_annotated_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    recv_expr: ExprId,
) -> Option<ReceiverTarget> {
    let mut visited: FastHashSet<ExprId> = FastHashSet::default();
    let mut cur = recv_expr;
    while visited.insert(cur) {
        if let Some(plan) = env.rec_fold.map_plans.get(&cur).cloned() {
            return Some(target_from_map_plan(env, cur, plan));
        }
        match inputs.ast.expr(cur)? {
            Expr::Block {
                tail: Some(inner), ..
            } => {
                cur = *inner;
            }
            Expr::Name(_) => {
                let Resolution::Single(var_def) = inputs.resolved.expr_resolution(cur)? else {
                    return None;
                };
                if let Some(&init_expr) = env.rec_fold.index.var_init_expr.get(var_def)
                    && let Some(plan) = env.rec_fold.map_plans.get(&init_expr).cloned()
                {
                    return Some(target_from_map_plan(env, init_expr, plan));
                }
                if let Some(&root_ast_ty) = env.rec_fold.index.var_ast_ty.get(var_def) {
                    return target_from_ast_ty(env, inputs, root_ast_ty);
                }
                let Some(&init_expr) = env.rec_fold.index.var_init_expr.get(var_def) else {
                    break;
                };
                cur = init_expr;
            }
            Expr::Call { .. } | Expr::MethodCall { .. } => {
                return env
                    .selected_calls
                    .get(cur.0)
                    .and_then(|def| env.rec_fold.index.fn_ret_ast_ty.get(def).copied())
                    .and_then(|ret_ast_ty| target_from_ast_ty(env, inputs, ret_ast_ty));
            }
            _ => break,
        }
    }
    None
}

fn target_from_map_plan(
    env: &TypeEnv,
    map_expr: ExprId,
    plan: super::RecMapPlan,
) -> ReceiverTarget {
    let scc_idx = env
        .rec_fold
        .index
        .type_scc_by_def
        .get(&plan.target_def)
        .copied();
    ReceiverTarget {
        def_id: Some(plan.target_def),
        name: Some(plan.target_name),
        scc_idx,
        concrete_args: plan.output_type_args,
        from_map_expr: Some(map_expr),
    }
}

fn target_from_ast_ty(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    root_ast_ty: AstTypeId,
) -> Option<ReceiverTarget> {
    let (target_def, decl_id, concrete_ast_ty) =
        find_user_decl_in_ast_ty(env, inputs, root_ast_ty)?;
    let name = decl_name(inputs.ast, decl_id);
    let scc_idx = env.rec_fold.index.type_scc_by_def.get(&target_def).copied();
    let tparams = decl_type_params(inputs.ast, decl_id).to_vec();
    let concrete_args = lower_concrete_type_args(env, inputs, concrete_ast_ty, &tparams);
    Some(ReceiverTarget {
        def_id: Some(target_def),
        name,
        scc_idx,
        concrete_args,
        from_map_expr: None,
    })
}

fn find_user_decl_in_ast_ty(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    root: AstTypeId,
) -> Option<(DefId, DeclId, AstTypeId)> {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if let Some(Resolution::Single(def_id)) = inputs.resolved.type_resolution(tid)
            && let Some(&decl_id) = env.rec_fold.index.decl_by_def.get(def_id)
        {
            return Some((*def_id, decl_id, tid));
        }
        if let Some(AstType::Or(items)) = inputs.ast.ty(tid) {
            stack.extend(items.iter().copied());
        }
    }
    None
}

/// Splits loose failure atoms from `recv_ty` while keeping `target`'s data type
/// (including tagged recursive `Mu` unions and non-recursive tagged aliases) intact.
pub(crate) fn split_receiver_atoms(
    env: &mut TypeEnv,
    recv_ty: TypeId,
    target: &ReceiverTarget,
) -> (TypeId, TypeId) {
    if matches!(env.arena.get(recv_ty), Some(TypeNode::Mu { .. })) {
        return (recv_ty, env.arena.never);
    }
    let decl_ty = target_lowered_ty(env, target);
    match env.arena.get(recv_ty).cloned() {
        Some(TypeNode::Union(items)) => {
            let mut data = Vec::new();
            let mut atoms = Vec::new();
            for m in items {
                let is_atom = matches!(
                    env.arena.get(m),
                    Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. } | TypeNode::AnyAtom)
                );
                let is_target_data =
                    decl_ty.is_some_and(|dt| is_subtype(&env.arena, m, dt).unwrap_or(false));
                if is_atom && !is_target_data {
                    atoms.push(m);
                } else {
                    data.push(m);
                }
            }
            let pure = env.arena.union(data);
            let atom_ty = env.arena.union(atoms);
            (pure, atom_ty)
        }
        _ => {
            if decl_ty.is_some_and(|dt| is_subtype(&env.arena, recv_ty, dt).unwrap_or(false)) {
                (recv_ty, env.arena.never)
            } else {
                split_loose_atoms(&mut env.arena, recv_ty)
            }
        }
    }
}

fn target_lowered_ty(env: &TypeEnv, target: &ReceiverTarget) -> Option<TypeId> {
    let def_id = target.def_id?;
    env.lowered_aliases.get(&def_id).copied()
}

fn lower_concrete_type_args(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ast_ty: AstTypeId,
    tparams: &[TypeParamDecl],
) -> Vec<(SymId, TypeId)> {
    if tparams.is_empty() {
        return Vec::new();
    }
    let Some(AstType::Apply { args, .. }) = inputs.ast.ty(ast_ty) else {
        return Vec::new();
    };
    let mut ordered = vec![env.arena.any; tparams.len()];
    let mut next_pos = 0usize;
    for arg in args {
        let slot = if let Some(lbl) = arg.name {
            tparams.iter().position(|tp| tp.name == lbl)
        } else {
            let s = next_pos;
            next_pos += 1;
            (s < tparams.len()).then_some(s)
        };
        if let Some(idx) = slot {
            ordered[idx] = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, arg.ty);
        }
    }
    tparams
        .iter()
        .zip(ordered)
        .map(|(tp, ty)| (tp.name, ty))
        .collect()
}

fn resolve_def_from_mu_name(env: &TypeEnv, ty: TypeId) -> Option<DefId> {
    let TypeNode::Mu {
        name: Some(sym), ..
    } = env.arena.get(ty)?
    else {
        return None;
    };
    match env.type_alias_by_name.get(sym) {
        Some(&d) => Some(d),
        None => env.struct_by_name.get(sym).copied(),
    }
}

/// Returns the declared type parameters of a `Decl::TypeAlias` or `Decl::Struct`.
pub(crate) fn decl_type_params(ast: &AstArena, decl_id: DeclId) -> &[TypeParamDecl] {
    match ast.decl(decl_id) {
        Some(Decl::TypeAlias { type_params, .. } | Decl::Struct { type_params, .. }) => {
            type_params.as_slice()
        }
        _ => &[],
    }
}

/// Returns the declared name symbol of a `Decl::TypeAlias` or `Decl::Struct`.
pub(crate) fn decl_name(ast: &AstArena, decl_id: DeclId) -> Option<SymId> {
    match ast.decl(decl_id) {
        Some(Decl::TypeAlias { name, .. } | Decl::Struct { name, .. }) => Some(*name),
        _ => None,
    }
}
