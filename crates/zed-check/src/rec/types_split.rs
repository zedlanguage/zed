//! Field-wise SCC splitting for recursive `struct` declarations and iterative
//! regularity validation (`validate_regular_group`) backing [`super::types`].

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Type as AstType, TypeArg, TypeId as AstTypeId, TypeParamDecl};
use zed_types::{MuError, RecursiveApp, RecursiveParamDef, TypeId, validate_regular_group};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::ty_lower::lower_type;

use super::StructFieldSplitInfo;
use super::types::{TypeDeclKind, TypeDeclNode};

pub(super) struct FieldSplitResult {
    /// Per SCC-member index: for structs, per raw-field index `Some(closed_ty)` if acyclic,
    /// `None` if cyclic and must participate in `mu_group`.
    pub(super) acyclic_field_tys: Vec<Vec<Option<TypeId>>>,
    /// Recorded field-wise split metadata for every struct in the SCC.
    pub(super) split_infos: Vec<StructFieldSplitInfo>,
}

/// Decomposes a cyclic type SCC at the **field level** using `zed_ds::tarjan_scc`
/// so independent acyclic struct fields lower directly to plain closed types
/// before `TypeArena::mu_group` Bekič elimination runs on the genuinely cyclic core.
pub(super) fn split_and_lower_acyclic_fields(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    nodes: &[TypeDeclNode],
    idxs: &[usize],
    scc_local: &FastHashMap<DefId, usize>,
) -> FieldSplitResult {
    let m = idxs.len();
    if !idxs
        .iter()
        .any(|&g| matches!(nodes[g].kind, TypeDeclKind::Struct { .. }))
    {
        return FieldSplitResult {
            acyclic_field_tys: vec![Vec::new(); m],
            split_infos: Vec::new(),
        };
    }

    let (field_node_base, total_nodes) = compute_field_node_offsets(nodes, idxs);
    let (field_graph, self_loops) = build_field_dep_graph(
        inputs,
        nodes,
        idxs,
        scc_local,
        &field_node_base,
        total_nodes,
    );
    let field_sccs = tarjan_scc(&field_graph);
    let is_cyclic_v = mark_cyclic_vertices(&field_sccs.components, &self_loops, total_nodes);

    lower_acyclic_fields_from_mask(
        env,
        inputs,
        nodes,
        idxs,
        &field_node_base,
        &is_cyclic_v,
        field_sccs.components.len(),
    )
}

fn compute_field_node_offsets(nodes: &[TypeDeclNode], idxs: &[usize]) -> (Vec<usize>, usize) {
    let mut base = vec![0usize; idxs.len()];
    let mut total = idxs.len();
    for (local, &global) in idxs.iter().enumerate() {
        base[local] = total;
        if let TypeDeclKind::Struct { plan, .. } = &nodes[global].kind {
            total += plan.raw_fields.len();
        }
    }
    (base, total)
}

fn mark_cyclic_vertices(
    components: &[Vec<DsNodeId>],
    self_loops: &[bool],
    total_nodes: usize,
) -> Vec<bool> {
    let mut is_cyclic = vec![false; total_nodes];
    for comp in components {
        if comp.len() > 1 {
            for &v in comp {
                is_cyclic[v.0 as usize] = true;
            }
        } else if let Some(&v) = comp.first()
            && self_loops[v.0 as usize]
        {
            is_cyclic[v.0 as usize] = true;
        }
    }
    is_cyclic
}

fn lower_acyclic_fields_from_mask(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    nodes: &[TypeDeclNode],
    idxs: &[usize],
    field_node_base: &[usize],
    is_cyclic_v: &[bool],
    field_scc_count: usize,
) -> FieldSplitResult {
    let mut acyclic_field_tys = Vec::with_capacity(idxs.len());
    let mut split_infos = Vec::new();

    for (local, &global) in idxs.iter().enumerate() {
        let TypeDeclKind::Struct { plan, .. } = &nodes[global].kind else {
            acyclic_field_tys.push(Vec::new());
            continue;
        };
        let base = field_node_base[local];
        let mut per_field = Vec::with_capacity(plan.raw_fields.len());
        let mut acyclic_fields = Vec::new();
        let mut cyclic_fields = Vec::new();
        for (fi, raw) in plan.raw_fields.iter().enumerate() {
            if is_cyclic_v[base + fi] {
                per_field.push(None);
                cyclic_fields.push(raw.name);
            } else {
                let closed = lower_type(
                    env,
                    inputs.ast,
                    inputs.resolved,
                    inputs.interner,
                    raw.ast_ty,
                );
                per_field.push(Some(closed));
                acyclic_fields.push(raw.name);
            }
        }
        acyclic_field_tys.push(per_field);
        split_infos.push(StructFieldSplitInfo {
            struct_def: plan.def_id,
            acyclic_fields,
            cyclic_fields,
            field_scc_count,
        });
    }

    FieldSplitResult {
        acyclic_field_tys,
        split_infos,
    }
}

fn build_field_dep_graph(
    inputs: &CheckInputs<'_>,
    nodes: &[TypeDeclNode],
    idxs: &[usize],
    scc_local: &FastHashMap<DefId, usize>,
    field_node_base: &[usize],
    total_nodes: usize,
) -> (zed_ds::DiGraph, Vec<bool>) {
    let mut gb = DiGraphBuilder::with_nodes(total_nodes);
    let mut self_loops = vec![false; total_nodes];
    let mut work = Vec::new();

    for (local, &global) in idxs.iter().enumerate() {
        match &nodes[global].kind {
            TypeDeclKind::Alias { ty, .. } => {
                add_scc_edges(
                    inputs,
                    local,
                    *ty,
                    scc_local,
                    &mut gb,
                    &mut self_loops,
                    &mut work,
                );
            }
            TypeDeclKind::Struct { plan, .. } => {
                let base = field_node_base[local];
                for (fi, raw) in plan.raw_fields.iter().enumerate() {
                    let fnode = base + fi;
                    gb.add_edge(DsNodeId(local as u32), DsNodeId(fnode as u32));
                    add_scc_edges(
                        inputs,
                        fnode,
                        raw.ast_ty,
                        scc_local,
                        &mut gb,
                        &mut self_loops,
                        &mut work,
                    );
                }
            }
        }
    }
    (gb.build(), self_loops)
}

fn add_scc_edges(
    inputs: &CheckInputs<'_>,
    src_node: usize,
    root: AstTypeId,
    scc_local: &FastHashMap<DefId, usize>,
    gb: &mut DiGraphBuilder,
    self_loops: &mut [bool],
    work: &mut Vec<AstTypeId>,
) {
    work.clear();
    work.push(root);
    while let Some(tid) = work.pop() {
        if let Some(Resolution::Single(def_id)) = inputs.resolved.type_resolution(tid)
            && let Some(&dst_local) = scc_local.get(def_id)
        {
            if dst_local == src_node {
                self_loops[src_node] = true;
            } else {
                gb.add_edge(DsNodeId(src_node as u32), DsNodeId(dst_local as u32));
            }
        }
        push_ast_type_children(inputs.ast, tid, work);
    }
}

/// Validates regularity (`validate_regular_group`) for any parameterized type
/// or struct declarations inside a cyclic SCC.
pub(super) fn validate_scc_regularity(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    nodes: &[TypeDeclNode],
    idxs: &[usize],
    scc_local: &FastHashMap<DefId, usize>,
    tparam_defs: &FastHashMap<(SymId, Span), DefId>,
) -> Result<(), MuError> {
    if !idxs.iter().any(|&g| !nodes[g].type_params().is_empty()) {
        return Ok(());
    }
    let mut param_defs = Vec::with_capacity(idxs.len());
    for &global in idxs {
        let node = &nodes[global];
        let tps = node.type_params();
        let mut psubst: FastHashMap<DefId, TypeId> = FastHashMap::default();
        for (slot, tp) in tps.iter().enumerate() {
            if let Some(&pdef) = tparam_defs.get(&(tp.name, tp.span)) {
                psubst.insert(
                    pdef,
                    env.arena.mu_var(u32::try_from(slot).unwrap_or(u32::MAX)),
                );
            }
        }
        let mut roots = Vec::new();
        match &node.kind {
            TypeDeclKind::Alias { ty, .. } => roots.push(*ty),
            TypeDeclKind::Struct { plan, .. } => {
                roots.extend(plan.raw_fields.iter().map(|f| f.ast_ty));
            }
        }
        let mut apps = Vec::new();
        collect_recursive_apps(
            env, inputs, nodes, idxs, scc_local, &psubst, &mut roots, &mut apps,
        );
        param_defs.push(RecursiveParamDef {
            name: Some(node.name),
            param_count: u32::try_from(tps.len()).unwrap_or(u32::MAX),
            apps,
        });
    }
    validate_regular_group(&env.arena, &param_defs)
}

#[expect(
    clippy::too_many_arguments,
    reason = "regularity collector threads env, inputs, SCC tables, param subst, and worklist"
)]
fn collect_recursive_apps(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    nodes: &[TypeDeclNode],
    idxs: &[usize],
    scc_local: &FastHashMap<DefId, usize>,
    psubst: &FastHashMap<DefId, TypeId>,
    work: &mut Vec<AstTypeId>,
    apps: &mut Vec<RecursiveApp>,
) {
    while let Some(tid) = work.pop() {
        if let Some(AstType::Apply { args, .. }) = inputs.ast.ty(tid)
            && let Some(Resolution::Single(def_id)) = inputs.resolved.type_resolution(tid)
            && let Some(&target) = scc_local.get(def_id)
        {
            let target_tps = nodes[idxs[target]].type_params();
            let ordered = lower_ordered_rec_args(env, inputs, args, target_tps, psubst);
            apps.push(RecursiveApp {
                target,
                args: ordered,
            });
        }
        push_ast_type_children(inputs.ast, tid, work);
    }
}

fn lower_ordered_rec_args(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    args: &[TypeArg],
    target_tps: &[TypeParamDecl],
    psubst: &FastHashMap<DefId, TypeId>,
) -> Vec<TypeId> {
    let mut ordered = vec![env.arena.any; target_tps.len()];
    for (pos, arg) in args.iter().enumerate() {
        let slot = arg
            .name
            .and_then(|aname| target_tps.iter().position(|tp| tp.name == aname))
            .unwrap_or(pos);
        if slot < ordered.len() {
            ordered[slot] = lower_regularity_arg(env, inputs, arg.ty, psubst);
        }
    }
    ordered
}

/// Pure, side-effect-free regularity argument summary: returns bare `psubst[pdef]`
/// for a bare formal parameter `AstType::Name`, `env.arena.any` if no formal
/// parameter appears anywhere in `root`, or `Array(Union(vars))` (strictly
/// non-bare `MuVar`, marking every captured formal parameter as `growing = true`)
/// without invoking `lower_type` or mutating `env.lowered_aliases`/`env.diags`.
fn lower_regularity_arg(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    root: AstTypeId,
    psubst: &FastHashMap<DefId, TypeId>,
) -> TypeId {
    if let Some(AstType::Name(_)) = inputs.ast.ty(root)
        && let Some(Resolution::Single(def_id)) = inputs.resolved.type_resolution(root)
        && let Some(&var_ty) = psubst.get(def_id)
    {
        return var_ty;
    }
    let mut vars: Vec<TypeId> = Vec::new();
    let mut work = vec![root];
    while let Some(tid) = work.pop() {
        if let Some(Resolution::Single(def_id)) = inputs.resolved.type_resolution(tid)
            && let Some(&var_ty) = psubst.get(def_id)
        {
            vars.push(var_ty);
            continue;
        }
        push_ast_type_children(inputs.ast, tid, &mut work);
    }
    if vars.is_empty() {
        env.arena.any
    } else {
        let inner = env.arena.union(vars);
        env.arena.array(inner)
    }
}

pub(super) fn push_ast_type_children(ast: &AstArena, tid: AstTypeId, work: &mut Vec<AstTypeId>) {
    let Some(ty) = ast.ty(tid) else {
        return;
    };
    match ty {
        AstType::Apply { args, .. } | AstType::AtomApply { args, .. } => {
            work.extend(args.iter().map(|a| a.ty));
        }
        AstType::Range { base, .. } | AstType::Array(base) | AstType::Not(base) => {
            work.push(*base);
        }
        AstType::Tuple(items) | AstType::And(items) | AstType::Or(items) => {
            work.extend(items.iter().copied());
        }
        AstType::Record(fields) => work.extend(fields.iter().map(|f| f.ty)),
        AstType::Diff { base, without } => {
            work.push(*base);
            work.push(*without);
        }
        AstType::Arrow { params, ret, .. } => {
            work.extend(params.iter().map(|p| p.ty));
            work.push(*ret);
        }
        _ => {}
    }
}
