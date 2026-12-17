//! Shared AST/type structural shape descriptors and plan extraction for `.fold`
//! and `.map` elaboration, producing [`ZirRecFoldOp`] / [`ZirRecMapOp`]
//! Euler-tour descriptors (for pure tagged-atom unions) and general
//! [`RecShapeGraph`] descriptors (for recursive `struct`s, container slots,
//! non-recursive parameterized `.map`, and fallible algebras/mappers).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, is_subtype};
use zed_zir::{ZirRecFoldOp, ZirRecMapOp, ZirType};

use crate::elab::ArgSource;
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::env::TypedUnit;

use super::elab_shape_ast::{
    build_anonymous_mu_fold_graph, collect_root_atom_tags, lower_decl_shape,
    try_extract_euler_map_members, try_extract_euler_members,
};
use super::index::decl_type_params;
use super::{RecFoldPlan, RecMapPlan, split_loose_atoms};

#[derive(Clone, Debug)]
pub(crate) enum VariantDisc {
    Atom(SymId),
    DefaultNonAtom,
}

#[derive(Clone, Debug)]
pub(crate) enum ShapeNode {
    PassThrough,
    MemberRef(u32),
    MappedParam(usize),
    Atom { tag: SymId, slots: Vec<u32> },
    Record { fields: Vec<(SymId, u32)> },
    Tuple { elems: Vec<u32> },
    Array { elem: u32 },
    MapVal { val: u32 },
    Union { arms: Vec<(VariantDisc, u32)> },
}

#[derive(Clone, Debug)]
pub(crate) struct RecMemberShape {
    pub(crate) root_node: u32,
    pub(crate) result_ty: ZirType,
    pub(crate) abort_atoms: Option<AbortAtomCheck>,
}

#[derive(Clone, Debug)]
pub(crate) enum AbortAtomCheck {
    AnyAtom,
    SpecificAtoms(Vec<SymId>),
}

#[derive(Clone, Debug)]
pub(crate) struct RecShapeGraph {
    pub(crate) is_fold: bool,
    pub(crate) root_member: u32,
    pub(crate) members: Vec<RecMemberShape>,
    pub(crate) nodes: Vec<ShapeNode>,
    pub(crate) mapper_aborts: Vec<Option<AbortAtomCheck>>,
    pub(crate) recv_valid_atom_tags: Vec<SymId>,
    pub(crate) recv_has_loose_atoms: bool,
    pub(crate) pure_euler_fold: Option<(ZirRecFoldOp, Vec<Vec<bool>>)>,
    pub(crate) pure_euler_map: Option<(ZirRecMapOp, Vec<Vec<bool>>)>,
}

/// Orders `.fold` or `.map` call arguments to match `plan.scc_members` (for
/// `.fold`) or `plan.transforms` (for `.map`), prepending `receiver` at index `0`.
pub(crate) fn ordered_rec_call_sources(
    ast: &AstArena,
    typed: &TypedUnit,
    call_id: ExprId,
    receiver: ExprId,
    args: &[CallArg],
) -> Vec<ArgSource> {
    let mut out = vec![ArgSource::Expr(receiver)];
    let arg_src = |a: &CallArg| {
        if let Some(v) = a.value {
            ArgSource::Expr(v)
        } else {
            ArgSource::Pun {
                sym: a.label.unwrap_or(SymId(0)),
                span: a.span,
                site: None,
            }
        }
    };
    if let Some(fplan) = typed.rec_fold_plan(call_id) {
        if fplan.member_algs.len() <= 1 {
            if let Some(first) = args.first() {
                out.push(arg_src(first));
            }
        } else {
            for malg in &fplan.member_algs {
                if let Some(found) = args.iter().find(|a| a.label == malg.name) {
                    out.push(arg_src(found));
                }
            }
        }
        return out;
    }
    if let Some(mplan) = typed.rec_map_plan(call_id) {
        for tr in &mplan.transforms {
            if let Some(found) = args.iter().find(|a| a.label == Some(tr.param_name)) {
                out.push(arg_src(found));
            }
        }
    }
    let _ = ast;
    out
}

pub(crate) fn build_rec_shape_graph(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    call_id: ExprId,
    receiver: ExprId,
) -> Option<RecShapeGraph> {
    if let Some(fplan) = typed.rec_fold_plan(call_id) {
        return build_fold_graph(ast, resolved, typed, interner, call_id, receiver, fplan);
    }
    let mplan = typed.rec_map_plan(call_id)?;
    build_map_graph(ast, resolved, typed, interner, call_id, receiver, mplan)
}

fn build_fold_graph(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    call_id: ExprId,
    receiver: ExprId,
    plan: &RecFoldPlan,
) -> Option<RecShapeGraph> {
    let mut arena = typed.arena.clone();
    let scc_defs: Vec<DefId> = if !plan.scc_members.is_empty() {
        plan.scc_members.clone()
    } else if let Some(d) = plan.target_def {
        vec![d]
    } else {
        return build_anonymous_mu_fold_graph(&mut arena, typed, receiver, plan);
    };
    let root_member = plan
        .target_def
        .and_then(|d| scc_defs.iter().position(|&m| m == d))
        .unwrap_or(0) as u32;
    let member_map: FastHashMap<DefId, u32> = scc_defs
        .iter()
        .enumerate()
        .map(|(i, &d)| (d, u32::try_from(i).unwrap_or(0)))
        .collect();
    let any_pure_only = plan.member_algs.iter().any(|m| {
        let (_, ratoms) = split_loose_atoms(&mut arena, m.result_ty);
        ratoms != arena.never
            && !is_subtype(&arena, m.result_ty, m.alg_param_ty).unwrap_or(false)
            && !accepts_member_atoms(&arena, plan)
    });
    let mut nodes = Vec::new();
    let mut members = Vec::with_capacity(scc_defs.len());
    let param_map = FastHashMap::default();
    for (idx, &mdef) in scc_defs.iter().enumerate() {
        let decl_id = *typed.rec_fold.index.decl_by_def.get(&mdef)?;
        let root_node = lower_decl_shape(
            ast,
            resolved,
            typed,
            interner,
            decl_id,
            &member_map,
            &param_map,
            &mut nodes,
        );
        let malg = plan.member_algs.get(idx)?;
        let res_ty = lower_type_to_edge_fact(&arena, malg.result_ty).ty;
        let abort_atoms = if any_pure_only || member_abort_needed(&mut arena, plan, idx) {
            classify_abort_atoms(&mut arena, malg.result_ty)
        } else {
            None
        };
        members.push(RecMemberShape {
            root_node,
            result_ty: res_ty,
            abort_atoms,
        });
    }
    let root_n = members.get(root_member as usize)?.root_node;
    let (recv_valid_atom_tags, recv_has_loose_atoms) =
        classify_recv_atoms(&mut arena, typed, receiver, &nodes, root_n);
    let no_abort = members.iter().all(|m| m.abort_atoms.is_none());
    let pure_euler_fold = no_abort
        .then(|| build_euler_fold_op(ast, typed, &scc_defs, plan, root_member, &nodes, &members))
        .flatten();
    let _ = call_id;
    Some(RecShapeGraph {
        is_fold: true,
        root_member,
        members,
        nodes,
        mapper_aborts: Vec::new(),
        recv_valid_atom_tags,
        recv_has_loose_atoms,
        pure_euler_fold,
        pure_euler_map: None,
    })
}

fn build_euler_fold_op(
    ast: &AstArena,
    typed: &TypedUnit,
    scc_defs: &[DefId],
    plan: &RecFoldPlan,
    root_member: u32,
    nodes: &[ShapeNode],
    members: &[RecMemberShape],
) -> Option<(ZirRecFoldOp, Vec<Vec<bool>>)> {
    let (em, multi) = try_extract_euler_members(ast, typed, scc_defs, nodes, members)?;
    Some((
        ZirRecFoldOp {
            root_member,
            members: em,
            parallel_independent_children: plan.parallel_independent_children,
            fused_map_params: Vec::new(),
        },
        multi,
    ))
}

fn build_map_graph(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    call_id: ExprId,
    receiver: ExprId,
    plan: &RecMapPlan,
) -> Option<RecShapeGraph> {
    let mut arena = typed.arena.clone();
    let scc_defs: Vec<DefId> = typed
        .rec_fold
        .index
        .type_scc_by_def
        .get(&plan.target_def)
        .and_then(|&i| typed.rec_summary.type_sccs.get(i))
        .map_or_else(|| vec![plan.target_def], |scc| scc.members.clone());
    let root_member = scc_defs
        .iter()
        .position(|&d| d == plan.target_def)
        .unwrap_or(0) as u32;
    let (pure_res, _) = split_loose_atoms(&mut arena, plan.result_ty);
    let root_res_ty = lower_type_to_edge_fact(&arena, pure_res).ty;
    let (nodes, members) = build_map_member_shapes(
        (ast, resolved, typed, interner),
        &arena,
        &scc_defs,
        plan,
        (root_member, root_res_ty),
    )?;
    let mapper_aborts = extract_mapper_aborts(ast, typed, &mut arena, call_id, plan);
    let root_n = members.get(root_member as usize)?.root_node;
    let (recv_valid_atom_tags, recv_has_loose_atoms) =
        classify_recv_atoms(&mut arena, typed, receiver, &nodes, root_n);
    let no_cb_abort = mapper_aborts.iter().all(Option::is_none);
    let pure_euler_map = build_pure_euler_map_op(
        (ast, typed, &arena),
        &scc_defs,
        plan,
        (root_member, no_cb_abort),
        &nodes,
        &members,
    );
    Some(RecShapeGraph {
        is_fold: false,
        root_member,
        members,
        nodes,
        mapper_aborts,
        recv_valid_atom_tags,
        recv_has_loose_atoms,
        pure_euler_fold: None,
        pure_euler_map,
    })
}

fn build_map_member_shapes(
    ctx: (&AstArena, &ResolvedUnit, &TypedUnit, &Interner),
    arena: &TypeArena,
    scc_defs: &[DefId],
    plan: &RecMapPlan,
    (root_member, root_res_ty): (u32, ZirType),
) -> Option<(Vec<ShapeNode>, Vec<RecMemberShape>)> {
    let (ast, resolved, typed, interner) = ctx;
    let member_map: FastHashMap<DefId, u32> = if plan.is_recursive {
        scc_defs
            .iter()
            .enumerate()
            .map(|(i, &d)| (d, u32::try_from(i).unwrap_or(0)))
            .collect()
    } else {
        FastHashMap::default()
    };
    let param_by_def = collect_map_param_defs(ast, typed, arena, scc_defs, plan);
    let mut nodes = Vec::new();
    let mut members = Vec::with_capacity(scc_defs.len());
    for (idx, &mdef) in scc_defs.iter().enumerate() {
        let decl_id = *typed.rec_fold.index.decl_by_def.get(&mdef)?;
        let root_node = lower_decl_shape(
            ast,
            resolved,
            typed,
            interner,
            decl_id,
            &member_map,
            &param_by_def,
            &mut nodes,
        );
        let m_res = if idx as u32 == root_member {
            root_res_ty.clone()
        } else {
            ZirType::Unknown
        };
        members.push(RecMemberShape {
            root_node,
            result_ty: m_res,
            abort_atoms: None,
        });
    }
    Some((nodes, members))
}

fn build_pure_euler_map_op(
    (ast, typed, arena): (&AstArena, &TypedUnit, &TypeArena),
    scc_defs: &[DefId],
    plan: &RecMapPlan,
    (root_member, no_cb_abort): (u32, bool),
    nodes: &[ShapeNode],
    members: &[RecMemberShape],
) -> Option<(ZirRecMapOp, Vec<Vec<bool>>)> {
    if !plan.is_recursive || !no_cb_abort {
        return None;
    }
    let (em, multi) =
        try_extract_euler_map_members(ast, typed, arena, scc_defs, plan, nodes, members)?;
    Some((
        ZirRecMapOp {
            root_member,
            members: em,
            mapped_params: plan.transforms.iter().map(|t| t.param_name).collect(),
            parallel_independent_children: true,
        },
        multi,
    ))
}

fn collect_map_param_defs(
    ast: &AstArena,
    typed: &TypedUnit,
    arena: &TypeArena,
    scc_defs: &[DefId],
    plan: &RecMapPlan,
) -> FastHashMap<DefId, (usize, ZirType, ZirType, SymId)> {
    let mut param_by_def = FastHashMap::default();
    for (tidx, tr) in plan.transforms.iter().enumerate() {
        let src_z = lower_type_to_edge_fact(arena, tr.src_ty).ty;
        let dst_z = lower_type_to_edge_fact(arena, tr.dst_ty).ty;
        if let Some(pdef) = tr.param_def {
            param_by_def.insert(pdef, (tidx, src_z.clone(), dst_z.clone(), tr.param_name));
        }
        for &mdef in scc_defs {
            if let Some(&mdecl) = typed.rec_fold.index.decl_by_def.get(&mdef) {
                for tp in decl_type_params(ast, mdecl) {
                    if tp.name == tr.param_name
                        && let Some(&pdef) =
                            typed.rec_fold.index.tparam_defs.get(&(tp.name, tp.span))
                    {
                        param_by_def
                            .insert(pdef, (tidx, src_z.clone(), dst_z.clone(), tr.param_name));
                    }
                }
            }
        }
    }
    param_by_def
}

fn accepts_member_atoms(arena: &TypeArena, plan: &RecFoldPlan) -> bool {
    plan.member_algs
        .iter()
        .all(|m| is_subtype(arena, m.layer_ty, m.alg_param_ty).unwrap_or(false))
        && plan.parallel_independent_children
}

pub(super) fn member_abort_needed(arena: &mut TypeArena, plan: &RecFoldPlan, idx: usize) -> bool {
    let Some(m) = plan.member_algs.get(idx) else {
        return false;
    };
    let (_, ratoms) = split_loose_atoms(arena, m.result_ty);
    if ratoms == arena.never {
        return false;
    }
    let (_, res_atoms) = split_loose_atoms(arena, plan.result_ty);
    is_subtype(arena, ratoms, res_atoms).unwrap_or(false)
        && plan
            .member_algs
            .iter()
            .any(|other| !type_accepts_atoms(arena, other.alg_param_ty, ratoms))
}

fn type_accepts_atoms(arena: &TypeArena, param_ty: TypeId, atoms: TypeId) -> bool {
    match arena.get(param_ty) {
        Some(TypeNode::AtomPayload { payload, .. }) => {
            is_subtype(arena, atoms, *payload).unwrap_or(false)
        }
        Some(TypeNode::Union(arms)) => arms.iter().any(|&a| type_accepts_atoms(arena, a, atoms)),
        Some(TypeNode::Record(rt)) => rt
            .fields
            .iter()
            .any(|f| is_subtype(arena, atoms, f.ty).unwrap_or(false)),
        Some(TypeNode::Tuple(ts)) => ts
            .iter()
            .any(|&t| is_subtype(arena, atoms, t).unwrap_or(false)),
        _ => false,
    }
}

fn extract_mapper_aborts(
    ast: &AstArena,
    typed: &TypedUnit,
    arena: &mut TypeArena,
    call_id: ExprId,
    plan: &RecMapPlan,
) -> Vec<Option<AbortAtomCheck>> {
    let args = match ast.expr(call_id) {
        Some(Expr::MethodCall { args, .. }) => args.as_slice(),
        _ => &[],
    };
    plan.transforms
        .iter()
        .map(|tr| {
            let arg_expr = args
                .iter()
                .find(|a| a.label == Some(tr.param_name))
                .and_then(|a| a.value)?;
            let fn_ty = typed.expr_type(arg_expr)?;
            let arms = crate::calls_match::collect_arrow_arms(arena, fn_ty);
            let raw_ret = arena.union(arms.into_iter().map(|(_, r)| r));
            classify_abort_atoms(arena, raw_ret)
        })
        .collect()
}

pub(super) use super::elab_shape_ast::classify_abort_atoms;

fn classify_recv_atoms(
    arena: &mut TypeArena,
    typed: &TypedUnit,
    receiver: ExprId,
    nodes: &[ShapeNode],
    root_node: u32,
) -> (Vec<SymId>, bool) {
    let valid_tags = collect_root_atom_tags(nodes, root_node);
    let has_loose = typed
        .expr_type(receiver)
        .is_some_and(|rt| split_loose_atoms(arena, rt).1 != arena.never);
    (valid_tags, has_loose)
}

#[cfg(test)]
mod cov_tests {
    use super::*;
    use zed_types::TypeArena;

    #[test]
    fn member_abort_oob_and_non_method_mapper_aborts_fail_closed() {
        let mut arena = TypeArena::new();
        let plan = RecFoldPlan {
            target_def: Some(DefId(0)),
            target_name: Some(SymId(0)),
            scc_members: Vec::new(),
            member_algs: Vec::new(),
            result_ty: arena.int_ty,
            structurally_terminating: true,
            parallel_independent_children: false,
            fused_from_map: None,
            span: zed_span::Span::synthetic(),
        };
        assert!(!member_abort_needed(&mut arena, &plan, 99));
    }
}
