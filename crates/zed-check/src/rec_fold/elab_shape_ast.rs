//! AST/type-arena shape lowering and pure tagged-atom [`EulerMemberSpec`]
//! descriptor extraction backing [`super::elab_shape`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{
    AstArena, Decl, DeclId, ExprId, StructField, Type as AstType, TypeId as AstTypeId,
};
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_zir::{EulerMemberSpec, EulerSlotKind, EulerVariantSpec, ZirType};

use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::env::TypedUnit;

use super::elab_shape::{
    AbortAtomCheck, RecMemberShape, RecShapeGraph, ShapeNode, VariantDisc, member_abort_needed,
};
use super::index::{decl_name, decl_type_params};
use super::{RecFoldPlan, RecMapPlan, split_loose_atoms};

pub(super) fn build_anonymous_mu_fold_graph(
    arena: &mut TypeArena,
    typed: &TypedUnit,
    receiver: ExprId,
    plan: &RecFoldPlan,
) -> Option<RecShapeGraph> {
    let (Some(recv_ty), Some(malg)) = (typed.expr_type(receiver), plan.member_algs.first()) else {
        return None;
    };
    let (pure_recv, recv_atoms) = split_loose_atoms(arena, recv_ty);
    let Some(TypeNode::Mu { body, .. }) = arena.get(pure_recv).cloned() else {
        return None;
    };
    let mut nodes = Vec::new();
    let root_node = lower_type_node_shape(arena, body, &mut nodes);
    let res_ty = lower_type_to_edge_fact(arena, malg.result_ty).ty;
    let abort_atoms = member_abort_needed(arena, plan, 0)
        .then(|| classify_abort_atoms(arena, malg.result_ty))
        .flatten();
    let valid_tags = collect_root_atom_tags(&nodes, root_node);
    Some(RecShapeGraph {
        is_fold: true,
        root_member: 0,
        members: vec![RecMemberShape {
            root_node,
            result_ty: res_ty,
            abort_atoms,
        }],
        nodes,
        mapper_aborts: Vec::new(),
        recv_valid_atom_tags: valid_tags,
        recv_has_loose_atoms: recv_atoms != arena.never,
        pure_euler_fold: None,
        pure_euler_map: None,
    })
}

fn lower_type_node_shape(arena: &TypeArena, ty: TypeId, nodes: &mut Vec<ShapeNode>) -> u32 {
    match arena.get(ty).cloned() {
        Some(TypeNode::MuVar(0)) => push_shape(nodes, ShapeNode::MemberRef(0)),
        Some(TypeNode::Atom(tag)) => push_shape(
            nodes,
            ShapeNode::Atom {
                tag,
                slots: Vec::new(),
            },
        ),
        Some(TypeNode::AtomPayload { tag, payload }) => {
            let slots = match arena.get(payload).cloned() {
                Some(TypeNode::Tuple(ts)) => ts
                    .into_iter()
                    .map(|t| lower_type_node_shape(arena, t, nodes))
                    .collect(),
                _ => vec![lower_type_node_shape(arena, payload, nodes)],
            };
            push_shape(nodes, ShapeNode::Atom { tag, slots })
        }
        Some(TypeNode::Record(rt)) => {
            let fields = rt
                .fields
                .iter()
                .map(|f| (f.name, lower_type_node_shape(arena, f.ty, nodes)))
                .collect();
            push_shape(nodes, ShapeNode::Record { fields })
        }
        Some(TypeNode::Tuple(ts)) => {
            let elems = ts
                .into_iter()
                .map(|t| lower_type_node_shape(arena, t, nodes))
                .collect();
            push_shape(nodes, ShapeNode::Tuple { elems })
        }
        Some(TypeNode::Array { elem, .. }) => {
            let e = lower_type_node_shape(arena, elem, nodes);
            push_shape(nodes, ShapeNode::Array { elem: e })
        }
        Some(TypeNode::Union(items)) => {
            let mut arms = Vec::with_capacity(items.len());
            for item in items {
                let disc = match arena.get(item) {
                    Some(TypeNode::Atom(t) | TypeNode::AtomPayload { tag: t, .. }) => {
                        VariantDisc::Atom(*t)
                    }
                    _ => VariantDisc::DefaultNonAtom,
                };
                let sub = lower_type_node_shape(arena, item, nodes);
                arms.push((disc, sub));
            }
            push_shape(nodes, ShapeNode::Union { arms })
        }
        _ => push_shape(nodes, ShapeNode::PassThrough),
    }
}

pub(super) fn collect_root_atom_tags(nodes: &[ShapeNode], root_node: u32) -> Vec<SymId> {
    let mut tags = Vec::new();
    match nodes.get(root_node as usize) {
        Some(ShapeNode::Atom { tag, .. }) => tags.push(*tag),
        Some(ShapeNode::Union { arms }) => {
            let mut seen: FastHashSet<SymId> = FastHashSet::default();
            for (disc, _) in arms {
                if let VariantDisc::Atom(t) = disc
                    && seen.insert(*t)
                {
                    tags.push(*t);
                }
            }
        }
        _ => {}
    }
    tags
}

#[expect(
    clippy::too_many_arguments,
    reason = "AST declaration shape lowering threads arenas, SCC member map, mapped parameter map, and node pool"
)]
pub(super) fn lower_decl_shape(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    decl_id: DeclId,
    member_map: &FastHashMap<DefId, u32>,
    param_by_def: &FastHashMap<DefId, (usize, ZirType, ZirType, SymId)>,
    nodes: &mut Vec<ShapeNode>,
) -> u32 {
    let ctx = (ast, resolved, typed, interner);
    match ast.decl(decl_id) {
        Some(Decl::TypeAlias { ty, .. }) => {
            lower_ast_type_shape(ctx, *ty, member_map, param_by_def, nodes)
        }
        Some(Decl::Struct { fields, .. }) => {
            let mut f_nodes = Vec::new();
            for f in fields {
                if let StructField::Typed { name, ty, .. } = f {
                    let sub = lower_ast_type_shape(ctx, *ty, member_map, param_by_def, nodes);
                    f_nodes.push((*name, sub));
                }
            }
            f_nodes.sort_by_key(|(s, _)| s.0);
            push_shape(nodes, ShapeNode::Record { fields: f_nodes })
        }
        _ => push_shape(nodes, ShapeNode::PassThrough),
    }
}

fn lower_ast_type_shape(
    ctx: (&AstArena, &ResolvedUnit, &TypedUnit, &Interner),
    tid: AstTypeId,
    member_map: &FastHashMap<DefId, u32>,
    param_by_def: &FastHashMap<DefId, (usize, ZirType, ZirType, SymId)>,
    nodes: &mut Vec<ShapeNode>,
) -> u32 {
    let (ast, resolved, typed, interner) = ctx;
    if let Some(Resolution::Single(def_id)) = resolved.type_resolution(tid) {
        if let Some(&midx) = member_map.get(def_id) {
            return push_shape(nodes, ShapeNode::MemberRef(midx));
        }
        if let Some((idx, _, _, _)) = param_by_def.get(def_id) {
            return push_shape(nodes, ShapeNode::MappedParam(*idx));
        }
        if let Some(&alias_decl) = typed.rec_fold.index.decl_by_def.get(def_id)
            && decl_type_params(ast, alias_decl).is_empty()
        {
            return lower_decl_shape(
                ast,
                resolved,
                typed,
                interner,
                alias_decl,
                member_map,
                param_by_def,
                nodes,
            );
        }
    }
    let Some(ty) = ast.ty(tid) else {
        return push_shape(nodes, ShapeNode::PassThrough);
    };
    let lower_child = |ctid: AstTypeId, out: &mut Vec<ShapeNode>| {
        lower_ast_type_shape(ctx, ctid, member_map, param_by_def, out)
    };
    lower_ast_type_node(ty, interner, nodes, lower_child)
}

fn lower_ast_type_node<F>(
    ty: &AstType,
    interner: &Interner,
    nodes: &mut Vec<ShapeNode>,
    mut lower_child: F,
) -> u32
where
    F: FnMut(AstTypeId, &mut Vec<ShapeNode>) -> u32,
{
    match ty {
        AstType::Atom(tag) => push_shape(
            nodes,
            ShapeNode::Atom {
                tag: *tag,
                slots: Vec::new(),
            },
        ),
        AstType::AtomApply { name, args } => {
            let slots: Vec<u32> = args.iter().map(|a| lower_child(a.ty, nodes)).collect();
            push_shape(nodes, ShapeNode::Atom { tag: *name, slots })
        }
        AstType::Tuple(items) => {
            let elems: Vec<u32> = items.iter().map(|&it| lower_child(it, nodes)).collect();
            maybe_passthrough_compound(
                nodes,
                &elems,
                ShapeNode::Tuple {
                    elems: elems.clone(),
                },
            )
        }
        AstType::Record(fields) => {
            let mut fs: Vec<(SymId, u32)> = fields
                .iter()
                .map(|f| (f.name, lower_child(f.ty, nodes)))
                .collect();
            fs.sort_by_key(|(s, _)| s.0);
            let child_ids: Vec<u32> = fs.iter().map(|&(_, id)| id).collect();
            maybe_passthrough_compound(nodes, &child_ids, ShapeNode::Record { fields: fs })
        }
        AstType::Array(elem) => {
            let sub = lower_child(*elem, nodes);
            maybe_passthrough_compound(nodes, &[sub], ShapeNode::Array { elem: sub })
        }
        AstType::Apply { path, args } => {
            lower_ast_apply_node(path, args, interner, nodes, &mut lower_child)
        }
        AstType::Arrow {
            partial: true,
            params,
            ret,
        } if params.len() == 1 => {
            let sub = lower_child(*ret, nodes);
            maybe_passthrough_compound(nodes, &[sub], ShapeNode::MapVal { val: sub })
        }
        AstType::Or(items) => {
            let mut arms = Vec::with_capacity(items.len());
            for &it in items {
                let sub = lower_child(it, nodes);
                let disc = match nodes.get(sub as usize) {
                    Some(ShapeNode::Atom { tag, .. }) => VariantDisc::Atom(*tag),
                    _ => VariantDisc::DefaultNonAtom,
                };
                arms.push((disc, sub));
            }
            let child_ids: Vec<u32> = arms.iter().map(|&(_, id)| id).collect();
            maybe_passthrough_compound(nodes, &child_ids, ShapeNode::Union { arms })
        }
        _ => push_shape(nodes, ShapeNode::PassThrough),
    }
}

fn lower_ast_apply_node<F>(
    path: &[SymId],
    args: &[zed_syntax::ast::TypeArg],
    interner: &Interner,
    nodes: &mut Vec<ShapeNode>,
    lower_child: &mut F,
) -> u32
where
    F: FnMut(AstTypeId, &mut Vec<ShapeNode>) -> u32,
{
    let head = (path.len() == 1)
        .then(|| path.first().and_then(|&s| interner.resolve(s)))
        .flatten();
    match (head, args) {
        (Some("Vec"), [elem]) => {
            let sub = lower_child(elem.ty, nodes);
            maybe_passthrough_compound(nodes, &[sub], ShapeNode::Array { elem: sub })
        }
        (Some("Map"), [_, val]) => {
            let sub = lower_child(val.ty, nodes);
            maybe_passthrough_compound(nodes, &[sub], ShapeNode::MapVal { val: sub })
        }
        _ => push_shape(nodes, ShapeNode::PassThrough),
    }
}

fn maybe_passthrough_compound(nodes: &mut Vec<ShapeNode>, subs: &[u32], node: ShapeNode) -> u32 {
    if subs
        .iter()
        .all(|&id| matches!(nodes.get(id as usize), Some(ShapeNode::PassThrough)))
    {
        push_shape(nodes, ShapeNode::PassThrough)
    } else {
        push_shape(nodes, node)
    }
}

fn push_shape(nodes: &mut Vec<ShapeNode>, node: ShapeNode) -> u32 {
    let id = u32::try_from(nodes.len()).unwrap_or(u32::MAX);
    nodes.push(node);
    id
}

pub(super) fn try_extract_euler_members(
    ast: &AstArena,
    typed: &TypedUnit,
    scc_defs: &[DefId],
    nodes: &[ShapeNode],
    members: &[RecMemberShape],
) -> Option<(Vec<EulerMemberSpec>, Vec<Vec<bool>>)> {
    extract_euler_scc(ast, typed, scc_defs, nodes, members, None)
}

pub(super) fn try_extract_euler_map_members(
    ast: &AstArena,
    typed: &TypedUnit,
    arena: &TypeArena,
    scc_defs: &[DefId],
    plan: &RecMapPlan,
    nodes: &[ShapeNode],
    members: &[RecMemberShape],
) -> Option<(Vec<EulerMemberSpec>, Vec<Vec<bool>>)> {
    let tr_specs: Vec<(SymId, ZirType, ZirType)> = plan
        .transforms
        .iter()
        .map(|tr| {
            (
                tr.param_name,
                lower_type_to_edge_fact(arena, tr.src_ty).ty,
                lower_type_to_edge_fact(arena, tr.dst_ty).ty,
            )
        })
        .collect();
    extract_euler_scc(ast, typed, scc_defs, nodes, members, Some(&tr_specs))
}

fn extract_euler_scc(
    ast: &AstArena,
    typed: &TypedUnit,
    scc_defs: &[DefId],
    nodes: &[ShapeNode],
    members: &[RecMemberShape],
    tr_specs: Option<&[(SymId, ZirType, ZirType)]>,
) -> Option<(Vec<EulerMemberSpec>, Vec<Vec<bool>>)> {
    let mut out = Vec::with_capacity(scc_defs.len());
    let mut multi_flags = Vec::with_capacity(scc_defs.len());
    for (idx, &mdef) in scc_defs.iter().enumerate() {
        let (Some(&decl_id), Some(member)) = (
            typed.rec_fold.index.decl_by_def.get(&mdef),
            members.get(idx),
        ) else {
            return None;
        };
        let name = decl_name(ast, decl_id)?;
        let (variants, v_multi) = extract_euler_variants(nodes, member.root_node, tr_specs)?;
        out.push(EulerMemberSpec {
            name,
            variants,
            result_ty: member.result_ty.clone(),
        });
        multi_flags.push(v_multi);
    }
    Some((out, multi_flags))
}

fn extract_euler_variants(
    nodes: &[ShapeNode],
    root: u32,
    map_transforms: Option<&[(SymId, ZirType, ZirType)]>,
) -> Option<(Vec<EulerVariantSpec>, Vec<bool>)> {
    let arm_ids: Vec<u32> = match nodes.get(root as usize)? {
        ShapeNode::Atom { .. } => vec![root],
        ShapeNode::Union { arms } => arms.iter().map(|&(_, id)| id).collect(),
        _ => return None,
    };
    let mut variants = Vec::with_capacity(arm_ids.len());
    let mut multi = Vec::with_capacity(arm_ids.len());
    for aid in arm_ids {
        let ShapeNode::Atom { tag, slots } = nodes.get(aid as usize)? else {
            return None;
        };
        let mut eslots = Vec::with_capacity(slots.len());
        for &sid in slots {
            match nodes.get(sid as usize)? {
                ShapeNode::PassThrough => {
                    eslots.push(EulerSlotKind::ScalarPayload(ZirType::Unknown));
                }
                ShapeNode::MemberRef(m) => {
                    eslots.push(EulerSlotKind::RecursiveChild { member_idx: *m });
                }
                ShapeNode::MappedParam(idx) => {
                    let trs = map_transforms?;
                    let (param, src_ty, dst_ty) = trs.get(*idx)?;
                    eslots.push(EulerSlotKind::MappedParam {
                        param: *param,
                        src_ty: src_ty.clone(),
                        dst_ty: dst_ty.clone(),
                    });
                }
                _ => return None,
            }
        }
        multi.push(slots.len() > 1);
        variants.push(EulerVariantSpec {
            tag: *tag,
            slots: eslots,
        });
    }
    Some((variants, multi))
}

pub(super) fn classify_abort_atoms(
    arena: &mut TypeArena,
    full_ty: TypeId,
) -> Option<AbortAtomCheck> {
    let (pure_ty, loose) = split_loose_atoms(arena, full_ty);
    if loose == arena.never {
        return None;
    }
    if !type_has_any_atom(arena, pure_ty) {
        return Some(AbortAtomCheck::AnyAtom);
    }
    let mut tags = Vec::new();
    collect_atom_tags_in_type(arena, loose, &mut tags);
    (!tags.is_empty()).then_some(AbortAtomCheck::SpecificAtoms(tags))
}

fn type_has_any_atom(arena: &TypeArena, ty: TypeId) -> bool {
    let mut stack = vec![ty];
    let mut seen = FastHashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match arena.get(cur) {
            Some(TypeNode::Atom(_) | TypeNode::AtomPayload { .. } | TypeNode::AnyAtom) => {
                return true;
            }
            Some(TypeNode::Mu { body, .. }) => stack.push(*body),
            Some(TypeNode::Union(xs) | TypeNode::Inter(xs)) => stack.extend(xs.iter().copied()),
            _ => {}
        }
    }
    false
}

fn collect_atom_tags_in_type(arena: &TypeArena, ty: TypeId, out: &mut Vec<SymId>) {
    match arena.get(ty) {
        Some(TypeNode::Atom(t) | TypeNode::AtomPayload { tag: t, .. }) => {
            if !out.contains(t) {
                out.push(*t);
            }
        }
        Some(TypeNode::Union(xs)) => {
            for &x in xs {
                collect_atom_tags_in_type(arena, x, out);
            }
        }
        _ => {}
    }
}
