//! Recursive `type` and `struct` SCC lowering into contractive regular
//! `TypeNode::Mu` types (`design/04-01 §2.3`, `design/03-04 §4.6`).
//!
//! All dependency walks and Tarjan decompositions are strictly iterative
//! (`O(V + E)` per unit, zero full-module allocations per SCC).

use zed_diag::DiagDoc;
use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId, TypeId as AstTypeId, TypeParamDecl};
use zed_types::{
    MuError, TypeArena, TypeId, TypeNode, has_negative_recursive_occurrence, is_finite_type,
    is_fold_eligible,
};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::record::{
    StructLowerPlan, collect_raw_struct_fields, finish_recursive_struct_lowering,
    finish_struct_lowering,
};
use crate::ty_lower::{lower_type, lower_type_with_subst};

use super::types_split::{
    FieldSplitResult, push_ast_type_children, split_and_lower_acyclic_fields,
    validate_scc_regularity,
};
use super::{
    E_REC_BUDGET_EXCEEDED, E_REC_NON_CONTRACTIVE, E_REC_NON_MONOTONE, E_REC_NON_REGULAR,
    RecTypeSccInfo,
};

pub(super) enum TypeDeclKind {
    Alias {
        ty: AstTypeId,
        type_params: Vec<TypeParamDecl>,
    },
    Struct {
        plan: StructLowerPlan,
        type_params: Vec<TypeParamDecl>,
    },
}

pub(super) struct TypeDeclNode {
    pub(super) def_id: DefId,
    pub(super) name: SymId,
    pub(super) span: Span,
    pub(super) kind: TypeDeclKind,
}

impl TypeDeclNode {
    pub(super) fn type_params(&self) -> &[TypeParamDecl] {
        match &self.kind {
            TypeDeclKind::Alias { type_params, .. } | TypeDeclKind::Struct { type_params, .. } => {
                type_params
            }
        }
    }
}

/// Lowers all top-level `Decl::TypeAlias` and `Decl::Struct` declarations in
/// dependency-first Tarjan SCC order. Acyclic singletons lower directly without
/// `Mu` wrappers; cyclic SCCs undergo regularity validation, field-wise SCC
/// splitting for structs, and minimal `TypeArena::mu_group` Bekič lowering.
pub fn lower_all_type_sccs(env: &mut TypeEnv, inputs: &CheckInputs<'_>, top_decls: &[DeclId]) {
    let nodes = collect_type_decl_nodes(env, inputs, top_decls);
    if nodes.is_empty() {
        return;
    }
    let mut def_to_node: FastHashMap<DefId, usize> = FastHashMap::default();
    def_to_node.reserve(nodes.len());
    for (idx, node) in nodes.iter().enumerate() {
        def_to_node.insert(node.def_id, idx);
    }

    let (graph, self_edges) = build_type_dep_graph(inputs, &nodes, &def_to_node);
    let sccs = tarjan_scc(&graph);
    let has_any_tparams = nodes.iter().any(|n| !n.type_params().is_empty());
    let tparam_defs = if has_any_tparams {
        index_type_param_defs(inputs.resolved)
    } else {
        FastHashMap::default()
    };

    for comp in &sccs.components {
        let mut idxs: Vec<usize> = comp.iter().map(|n| n.0 as usize).collect();
        idxs.sort_unstable();
        let is_cyclic = idxs.len() > 1 || (idxs.len() == 1 && self_edges[idxs[0]]);
        if !is_cyclic {
            lower_acyclic_type_node(env, inputs, &nodes[idxs[0]]);
        } else {
            lower_cyclic_type_scc(env, inputs, &nodes, &idxs, &tparam_defs);
        }
    }
}

fn collect_type_decl_nodes(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
) -> Vec<TypeDeclNode> {
    let mut nodes = Vec::new();
    for &(mut decl_id) in top_decls {
        while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(decl_id) {
            decl_id = *decl;
        }
        let span = inputs
            .ast
            .decl_span(decl_id)
            .unwrap_or_else(Span::synthetic);
        match inputs.ast.decl(decl_id) {
            Some(Decl::TypeAlias {
                name,
                type_params,
                ty,
                ..
            }) => {
                if let Some(def_id) = inputs.resolved.decl_def(decl_id)
                    && env.r7.user_grammars.rule_by_name(*name).is_none()
                {
                    nodes.push(TypeDeclNode {
                        def_id,
                        name: *name,
                        span,
                        kind: TypeDeclKind::Alias {
                            ty: *ty,
                            type_params: type_params.clone(),
                        },
                    });
                }
            }
            Some(Decl::Struct {
                name, type_params, ..
            }) => {
                if let Some(def_id) = inputs.resolved.decl_def(decl_id)
                    && env.r7.user_grammars.rule_by_name(*name).is_none()
                    && let Some(plan) =
                        collect_raw_struct_fields(env, inputs.ast, inputs.interner, def_id)
                {
                    nodes.push(TypeDeclNode {
                        def_id,
                        name: *name,
                        span,
                        kind: TypeDeclKind::Struct {
                            plan,
                            type_params: type_params.clone(),
                        },
                    });
                }
            }
            _ => {}
        }
    }
    nodes
}

fn build_type_dep_graph(
    inputs: &CheckInputs<'_>,
    nodes: &[TypeDeclNode],
    def_to_node: &FastHashMap<DefId, usize>,
) -> (zed_ds::DiGraph, Vec<bool>) {
    let n = nodes.len();
    let mut gb = DiGraphBuilder::with_nodes(n);
    let mut self_edges = vec![false; n];
    let mut seen_stamp = vec![0u32; n];
    let mut stamp = 0u32;
    let mut work = Vec::new();

    for (u, node) in nodes.iter().enumerate() {
        stamp += 1;
        work.clear();
        match &node.kind {
            TypeDeclKind::Alias { ty, .. } => work.push(*ty),
            TypeDeclKind::Struct { plan, .. } => {
                work.extend(plan.raw_fields.iter().map(|f| f.ast_ty));
            }
        }
        while let Some(tid) = work.pop() {
            if let Some(Resolution::Single(def_id)) = inputs.resolved.type_resolution(tid)
                && let Some(&v) = def_to_node.get(def_id)
            {
                if v == u {
                    self_edges[u] = true;
                } else if seen_stamp[v] != stamp {
                    seen_stamp[v] = stamp;
                    gb.add_edge(DsNodeId(u as u32), DsNodeId(v as u32));
                }
            }
            push_ast_type_children(inputs.ast, tid, &mut work);
        }
    }
    (gb.build(), self_edges)
}

fn index_type_param_defs(resolved: &ResolvedUnit) -> FastHashMap<(SymId, Span), DefId> {
    let mut map = FastHashMap::default();
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if matches!(info.kind, DefKind::TypeParam) {
            map.insert((info.name, info.span), def_id);
        }
    }
    map
}

fn lower_acyclic_type_node(env: &mut TypeEnv, inputs: &CheckInputs<'_>, node: &TypeDeclNode) {
    match &node.kind {
        TypeDeclKind::Alias { ty, .. } => {
            let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
            env.lowered_aliases.insert(node.def_id, lowered);
        }
        TypeDeclKind::Struct { plan, .. } => {
            let field_tys: Vec<TypeId> = plan
                .raw_fields
                .iter()
                .map(|f| lower_type(env, inputs.ast, inputs.resolved, inputs.interner, f.ast_ty))
                .collect();
            let _ = finish_struct_lowering(env, inputs.interner, plan.clone(), field_tys);
        }
    }
}

fn lower_cyclic_type_scc(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    nodes: &[TypeDeclNode],
    idxs: &[usize],
    tparam_defs: &FastHashMap<(SymId, Span), DefId>,
) {
    let mut scc_local: FastHashMap<DefId, usize> = FastHashMap::default();
    for (local, &global) in idxs.iter().enumerate() {
        scc_local.insert(nodes[global].def_id, local);
    }
    if let Err(err) = validate_scc_regularity(env, inputs, nodes, idxs, &scc_local, tparam_defs) {
        emit_mu_error_and_poison_scc(env, nodes, idxs, &err);
        return;
    }

    let split = split_and_lower_acyclic_fields(env, inputs, nodes, idxs, &scc_local);
    let mut subst: FastHashMap<DefId, TypeId> = FastHashMap::default();
    for (local, &global) in idxs.iter().enumerate() {
        let var_ty = env.arena.mu_var(u32::try_from(local).unwrap_or(u32::MAX));
        subst.insert(nodes[global].def_id, var_ty);
    }

    let mut eqs: Vec<(Option<SymId>, TypeId)> = Vec::with_capacity(idxs.len());
    for (local, &global) in idxs.iter().enumerate() {
        let node = &nodes[global];
        let body = match &node.kind {
            TypeDeclKind::Alias { ty, .. } => lower_type_with_subst(
                env,
                inputs.ast,
                inputs.resolved,
                inputs.interner,
                *ty,
                &subst,
            ),
            TypeDeclKind::Struct { plan, .. } => {
                lower_struct_mu_body(env, inputs, plan, &split.acyclic_field_tys[local], &subst)
            }
        };
        eqs.push((Some(node.name), body));
    }

    match env.arena.mu_group(&eqs) {
        Ok(closed_tys) => commit_cyclic_scc(env, inputs, nodes, idxs, &closed_tys, split),
        Err(err) => emit_mu_error_and_poison_scc(env, nodes, idxs, &err),
    }
}

fn lower_struct_mu_body(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    plan: &StructLowerPlan,
    acyclic_tys: &[Option<TypeId>],
    subst: &FastHashMap<DefId, TypeId>,
) -> TypeId {
    let mut pairs: Vec<(SymId, TypeId)> = Vec::with_capacity(plan.raw_fields.len());
    let mut seen: FastHashSet<SymId> = FastHashSet::default();
    for (f_idx, raw) in plan.raw_fields.iter().enumerate() {
        let fty = match acyclic_tys.get(f_idx).copied().flatten() {
            Some(closed) => closed,
            None => lower_type_with_subst(
                env,
                inputs.ast,
                inputs.resolved,
                inputs.interner,
                raw.ast_ty,
                subst,
            ),
        };
        if seen.insert(raw.name) {
            pairs.push((raw.name, fty));
        }
    }
    env.arena.record(pairs)
}

fn commit_cyclic_scc(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    nodes: &[TypeDeclNode],
    idxs: &[usize],
    closed_tys: &[TypeId],
    split: FieldSplitResult,
) {
    let mut closed_subst: FastHashMap<DefId, TypeId> = FastHashMap::default();
    for (local, &global) in idxs.iter().enumerate() {
        let closed_ty = closed_tys.get(local).copied().unwrap_or(env.arena.never);
        closed_subst.insert(nodes[global].def_id, closed_ty);
    }

    let mut members = Vec::with_capacity(idxs.len());
    let mut any_neg = false;
    let mut all_fold = true;

    for (local, &global) in idxs.iter().enumerate() {
        let node = &nodes[global];
        let closed_ty = closed_tys.get(local).copied().unwrap_or(env.arena.never);
        members.push(node.def_id);

        match &node.kind {
            TypeDeclKind::Alias { .. } => {
                env.lowered_aliases.insert(node.def_id, closed_ty);
            }
            TypeDeclKind::Struct { plan, .. } => commit_cyclic_struct_member(
                env,
                inputs,
                plan,
                &split.acyclic_field_tys[local],
                &closed_subst,
                closed_ty,
            ),
        }

        let is_neg = has_negative_recursive_occurrence(&env.arena, closed_ty);
        let fold_ok = is_scc_member_fold_eligible(&env.arena, closed_ty);
        if is_neg {
            any_neg = true;
            env.rec.negative_rec_defs.insert(node.def_id);
        }
        if fold_ok {
            env.rec.fold_eligible_defs.insert(node.def_id);
        } else {
            all_fold = false;
        }
    }

    members.sort_unstable();
    env.rec.type_sccs.push(RecTypeSccInfo {
        members,
        is_recursive: true,
        has_negative_occurrence: any_neg,
        fold_eligible: all_fold,
        field_splits: split.split_infos,
    });
}

fn commit_cyclic_struct_member(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    plan: &StructLowerPlan,
    acyclic_tys: &[Option<TypeId>],
    closed_subst: &FastHashMap<DefId, TypeId>,
    closed_ty: TypeId,
) {
    let field_tys: Vec<TypeId> = plan
        .raw_fields
        .iter()
        .enumerate()
        .map(|(i, raw)| {
            acyclic_tys.get(i).copied().flatten().unwrap_or_else(|| {
                lower_type_with_subst(
                    env,
                    inputs.ast,
                    inputs.resolved,
                    inputs.interner,
                    raw.ast_ty,
                    closed_subst,
                )
            })
        })
        .collect();
    let _ =
        finish_recursive_struct_lowering(env, inputs.interner, plan.clone(), field_tys, closed_ty);
}

/// Checks `.fold` eligibility for any closed member of a cyclic type SCC,
/// including Bekič back-substituted non-head members (e.g. `OddList = #odd(int, Mu(EvenList))`)
/// whose outermost node is a strictly-positive value constructor wrapping a `Mu`.
pub(in crate::rec) fn is_scc_member_fold_eligible(arena: &TypeArena, root: TypeId) -> bool {
    if !arena.contains_mu(root) {
        return false;
    }
    if matches!(arena.get(root), Some(TypeNode::Mu { .. })) {
        return is_fold_eligible(arena, root);
    }
    let mut stack = vec![root];
    let mut visited: FastHashSet<TypeId> = FastHashSet::default();
    while let Some(id) = stack.pop() {
        if !arena.contains_mu(id) || !visited.insert(id) {
            continue;
        }
        match arena.get(id) {
            Some(TypeNode::Mu { .. }) => {
                if !is_fold_eligible(arena, id) {
                    return false;
                }
            }
            Some(TypeNode::Union(items) | TypeNode::Tuple(items)) => {
                stack.extend(items.iter().copied());
            }
            Some(TypeNode::Record(rec)) => stack.extend(rec.fields.iter().map(|f| f.ty)),
            Some(TypeNode::AtomPayload { payload, .. } | TypeNode::Array { elem: payload, .. }) => {
                stack.push(*payload);
            }
            Some(TypeNode::Morphism {
                guarantee,
                permission,
                val,
                finite,
            }) => {
                if arena.contains_mu(*guarantee)
                    || arena.contains_mu(*permission)
                    || (!(*finite || is_finite_type(arena, *permission)) && arena.contains_mu(*val))
                {
                    return false;
                }
                stack.push(*val);
            }
            _ => return false,
        }
    }
    true
}

fn emit_mu_error_and_poison_scc(
    env: &mut TypeEnv,
    nodes: &[TypeDeclNode],
    idxs: &[usize],
    err: &MuError,
) {
    let (code, msg) = match err {
        MuError::NonContractive { detail } | MuError::UnboundMuVar { detail } => {
            (E_REC_NON_CONTRACTIVE, detail.clone())
        }
        MuError::NonRegular { detail } => (E_REC_NON_REGULAR, detail.clone()),
        MuError::NonMonotoneEmptiness { detail } => (E_REC_NON_MONOTONE, detail.clone()),
        MuError::Refusal(r) => (E_REC_BUDGET_EXCEEDED, r.reason.clone()),
    };
    let span = nodes[idxs[0]].span;
    env.push_diag(DiagDoc::error(code, span, msg));
    for &global in idxs {
        let node = &nodes[global];
        env.lowered_aliases.insert(node.def_id, env.arena.never);
        if let TypeDeclKind::Struct { plan, .. } = &node.kind {
            env.set_def_type(plan.def_id, env.arena.never);
        }
    }
}
