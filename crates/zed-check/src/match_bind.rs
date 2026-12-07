//! Iterative narrowed pattern binder typing and `L2.7b` or-pattern binder
//! consistency checking (`R2-02` `exhaust`).

use std::collections::{BTreeMap, BTreeSet};

use zed_domains::{Congruence, FiniteSet, IntDomain, Interval};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{Pat, PatField, PatId};
use zed_types::{
    PatArena, PatIdx, TypeArena, TypeId, TypeNode, narrow_union_type, project_atom_payload,
    project_record_field, project_tuple_elem,
};

use crate::diag::or_pat_binding_mismatch_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::match_or::{FlatAtomUnionIndex, pat_has_binders};
use crate::match_pat::LoweredArmPat;
use crate::narrow::lower_is_test_type;

/// Metadata captured for one `Pat::Or` site encountered inside an arm pattern.
#[derive(Clone, Debug)]
pub(crate) struct OrSiteInfo {
    pub(crate) ast_pat: PatId,
    pub(crate) pat_idx: PatIdx,
    pub(crate) span: Span,
    pub(crate) local_ctx_ty: TypeId,
    pub(crate) binds_names: bool,
    pub(crate) is_top_or_chain: bool,
}

type BindMap = BTreeMap<SymId, (Option<DefId>, Vec<TypeId>)>;

enum BindStep {
    Visit {
        pid: PatId,
        ty: TypeId,
        in_top_or_chain: bool,
    },
    StartOrAlt {
        alt_pid: PatId,
        parent_ty: TypeId,
        alt_pat_idx: PatIdx,
        in_top_or_chain: bool,
    },
    FinishOr {
        info: OrSiteInfo,
        alts_len: usize,
    },
}

/// Iteratively binds every pattern variable in `root_pid` with its exact narrowed
/// type (unioning across `Pat::Or` alternatives), checks `L2.7b` or-pattern binder
/// consistency, and collects all [`OrSiteInfo`] nodes for reachability & overlap checks.
pub(crate) fn bind_and_collect_or_sites(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pat_arena: &PatArena,
    lowered: &LoweredArmPat,
    root_pid: PatId,
    root_ty: TypeId,
) -> Vec<OrSiteInfo> {
    let mut scopes: Vec<BindMap> = vec![BTreeMap::new()];
    let mut or_sites: Vec<OrSiteInfo> = Vec::new();
    let atom_index = if matches!(inputs.ast.pat(root_pid), Some(Pat::Or(_))) {
        FlatAtomUnionIndex::try_build(&env.arena, root_ty)
    } else {
        None
    };
    let mut work = vec![BindStep::Visit {
        pid: root_pid,
        ty: root_ty,
        in_top_or_chain: true,
    }];
    while let Some(step) = work.pop() {
        match step {
            BindStep::Visit {
                pid,
                ty,
                in_top_or_chain,
            } => {
                visit_bind_pat(
                    env,
                    inputs,
                    lowered,
                    pid,
                    ty,
                    in_top_or_chain,
                    &mut scopes,
                    &mut work,
                );
            }
            BindStep::StartOrAlt {
                alt_pid,
                parent_ty,
                alt_pat_idx,
                in_top_or_chain,
            } => start_or_alt_step(
                env,
                inputs,
                pat_arena,
                atom_index.as_ref(),
                alt_pid,
                parent_ty,
                alt_pat_idx,
                in_top_or_chain,
                &mut scopes,
                &mut work,
            ),
            BindStep::FinishOr { mut info, alts_len } => {
                let start = scopes.len().saturating_sub(alts_len);
                let alt_maps: Vec<BindMap> = scopes.drain(start..).collect();
                info.binds_names =
                    merge_or_bindings(env, inputs.interner, info.span, alt_maps, &mut scopes);
                or_sites.push(info);
            }
        }
    }
    if let Some(root_map) = scopes.pop() {
        commit_root_bindings(env, root_map);
    }
    or_sites
}

fn commit_root_bindings(env: &mut TypeEnv, root_map: BindMap) {
    for (sym, (def_opt, tys)) in root_map {
        if let Some(def_id) = def_opt {
            let merged = env.arena.union(tys);
            env.set_def_type(def_id, merged);
            env.bind_scope_sym(sym, def_id);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "or-alternative setup step sharing env, inputs, pattern arena, scopes, and worklist"
)]
fn start_or_alt_step(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pat_arena: &PatArena,
    atom_index: Option<&FlatAtomUnionIndex>,
    alt_pid: PatId,
    parent_ty: TypeId,
    alt_pat_idx: PatIdx,
    in_top_or_chain: bool,
    scopes: &mut Vec<BindMap>,
    work: &mut Vec<BindStep>,
) {
    scopes.push(BTreeMap::new());
    let is_nested_top_or = in_top_or_chain && matches!(inputs.ast.pat(alt_pid), Some(Pat::Or(_)));
    let alt_ty = if !is_nested_top_or && pat_has_binders(inputs.ast, alt_pid, true) {
        let (accept_ty, _) = pat_arena.pat_types(&mut env.arena, alt_pat_idx);
        let fast = atom_index
            .filter(|idx| idx.source_ty() == parent_ty)
            .and_then(|idx| idx.narrow_atom(&mut env.arena, accept_ty));
        fast.unwrap_or_else(|| {
            narrow_union_type(&mut env.arena, parent_ty, accept_ty).unwrap_or(parent_ty)
        })
    } else {
        parent_ty
    };
    work.push(BindStep::Visit {
        pid: alt_pid,
        ty: alt_ty,
        in_top_or_chain,
    });
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative pattern binder visitor sharing env, AST inputs, lowered map, scopes, and worklist"
)]
fn visit_bind_pat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    lowered: &LoweredArmPat,
    pid: PatId,
    ty: TypeId,
    in_top_or_chain: bool,
    scopes: &mut [BindMap],
    work: &mut Vec<BindStep>,
) {
    let Some(pat) = inputs.ast.pat(pid) else {
        return;
    };
    let Some(cur_scope) = scopes.last_mut() else {
        return;
    };
    match pat {
        Pat::Name(sym) => {
            let def_id = match inputs.resolved.pat_resolution(pid) {
                Some(Resolution::Single(d)) => Some(*d),
                _ => None,
            };
            record_binding(cur_scope, *sym, def_id, ty);
        }
        Pat::Is {
            binder: Some(sym),
            ty: ast_ty,
        } => {
            let test_ty =
                lower_is_test_type(env, inputs.ast, inputs.resolved, inputs.interner, *ast_ty);
            let narrowed = narrow_union_type(&mut env.arena, ty, test_ty).unwrap_or(test_ty);
            let def_id = match inputs.resolved.pat_resolution(pid) {
                Some(Resolution::Single(d)) => Some(*d),
                _ => None,
            };
            record_binding(cur_scope, *sym, def_id, narrowed);
        }
        Pat::Tuple(items) => {
            let arity = items.len();
            for (i, &sub) in items.iter().enumerate().rev() {
                let elem_ty = project_tuple_elem(&mut env.arena, ty, arity, i);
                work.push(BindStep::Visit {
                    pid: sub,
                    ty: elem_ty,
                    in_top_or_chain: false,
                });
            }
        }
        Pat::Atom {
            name,
            fields,
            positional,
        } => bind_atom_in_pat(env, *name, fields, positional, ty, cur_scope, work),
        Pat::Record(fields) | Pat::Ctor { fields, .. } => {
            bind_fields_in_pat(env, fields, ty, cur_scope, work);
        }
        Pat::Or(alts) => visit_bind_or(inputs, lowered, pid, alts, ty, in_top_or_chain, work),
        Pat::List { items, rest } => {
            bind_list_in_pat(env, inputs, pid, items, *rest, ty, cur_scope, work);
        }
        _ => {}
    }
}

fn visit_bind_or(
    inputs: &CheckInputs<'_>,
    lowered: &LoweredArmPat,
    pid: PatId,
    alts: &[PatId],
    ty: TypeId,
    in_top_or_chain: bool,
    work: &mut Vec<BindStep>,
) {
    let or_span = inputs.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
    let or_pat_idx = lowered
        .ast_to_pat
        .get(&pid)
        .copied()
        .unwrap_or(lowered.root);
    work.push(BindStep::FinishOr {
        info: OrSiteInfo {
            ast_pat: pid,
            pat_idx: or_pat_idx,
            span: or_span,
            local_ctx_ty: ty,
            binds_names: false,
            is_top_or_chain: in_top_or_chain,
        },
        alts_len: alts.len(),
    });
    for &alt in alts.iter().rev() {
        let alt_pat_idx = lowered.ast_to_pat.get(&alt).copied().unwrap_or(or_pat_idx);
        work.push(BindStep::StartOrAlt {
            alt_pid: alt,
            parent_ty: ty,
            alt_pat_idx,
            in_top_or_chain,
        });
    }
}

fn bind_atom_in_pat(
    env: &mut TypeEnv,
    name: SymId,
    fields: &[PatField],
    positional: &[PatId],
    ty: TypeId,
    cur_scope: &mut BindMap,
    work: &mut Vec<BindStep>,
) {
    if fields.is_empty() && positional.is_empty() {
        return;
    }
    let pay_ty = project_atom_payload(&mut env.arena, ty, name);
    bind_fields_in_pat(env, fields, pay_ty, cur_scope, work);
    if positional.len() == 1 {
        work.push(BindStep::Visit {
            pid: positional[0],
            ty: pay_ty,
            in_top_or_chain: false,
        });
    } else {
        let arity = positional.len();
        for (i, &sub) in positional.iter().enumerate().rev() {
            let elem_ty = project_tuple_elem(&mut env.arena, pay_ty, arity, i);
            work.push(BindStep::Visit {
                pid: sub,
                ty: elem_ty,
                in_top_or_chain: false,
            });
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "list pattern binder helper sharing env, inputs, pattern fields, scope, and worklist"
)]
fn bind_list_in_pat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pid: PatId,
    items: &[PatId],
    rest: Option<SymId>,
    ty: TypeId,
    cur_scope: &mut BindMap,
    work: &mut Vec<BindStep>,
) {
    let elem_ty = extract_array_elem_ty(&env.arena, ty);
    if let Some(sym) = rest {
        let pat_span = inputs.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
        let rest_span = if items.is_empty() {
            pat_span
        } else {
            Span::new(pat_span.file, pat_span.end, pat_span.end)
        };
        let def_id = env.binder_defs.get(&(sym, rest_span)).copied();
        let rest_ty = shift_array_rest_ty(&mut env.arena, ty, items.len());
        record_binding(cur_scope, sym, def_id, rest_ty);
    }
    for &sub in items.iter().rev() {
        work.push(BindStep::Visit {
            pid: sub,
            ty: elem_ty,
            in_top_or_chain: false,
        });
    }
}

fn bind_fields_in_pat(
    env: &mut TypeEnv,
    fields: &[PatField],
    rec_ty: TypeId,
    cur_scope: &mut BindMap,
    work: &mut Vec<BindStep>,
) {
    for f in fields.iter().rev() {
        let f_ty = project_record_field(&mut env.arena, rec_ty, f.name);
        if let Some(sub) = f.pat {
            work.push(BindStep::Visit {
                pid: sub,
                ty: f_ty,
                in_top_or_chain: false,
            });
        } else {
            let def_id = env.binder_defs.get(&(f.name, f.span)).copied();
            record_binding(cur_scope, f.name, def_id, f_ty);
        }
    }
}

fn record_binding(map: &mut BindMap, sym: SymId, def_id: Option<DefId>, ty: TypeId) {
    let entry = map.entry(sym).or_insert_with(|| (def_id, Vec::new()));
    if entry.0.is_none() {
        entry.0 = def_id;
    }
    entry.1.push(ty);
}

fn merge_or_bindings(
    env: &mut TypeEnv,
    interner: &Interner,
    or_span: Span,
    alt_maps: Vec<BindMap>,
    scopes: &mut [BindMap],
) -> bool {
    let mut all_names: BTreeSet<SymId> = BTreeSet::new();
    for m in &alt_maps {
        all_names.extend(m.keys().copied());
    }
    if all_names.is_empty() {
        return false;
    }
    for &sym in &all_names {
        let mut bound_in = Vec::new();
        let mut missing_in = Vec::new();
        for (idx, m) in alt_maps.iter().enumerate() {
            if m.contains_key(&sym) {
                bound_in.push(idx);
            } else {
                missing_in.push(idx);
            }
        }
        if !missing_in.is_empty() {
            let name = interner.resolve(sym).unwrap_or("?");
            env.push_diag(or_pat_binding_mismatch_diag(
                or_span,
                name,
                &bound_in,
                &missing_in,
            ));
        }
    }
    if let Some(parent) = scopes.last_mut() {
        for m in alt_maps {
            for (sym, (def_opt, mut tys)) in m {
                let entry = parent.entry(sym).or_insert_with(|| (def_opt, Vec::new()));
                if entry.0.is_none() {
                    entry.0 = def_opt;
                }
                if tys.len() > entry.1.len() {
                    std::mem::swap(&mut entry.1, &mut tys);
                }
                entry.1.extend(tys);
            }
        }
    }
    true
}

fn shift_array_rest_ty(arena: &mut TypeArena, ty: TypeId, prefix_len: usize) -> TypeId {
    if prefix_len == 0 {
        return ty;
    }
    if let Some(shifted) = shift_single_seq(arena, ty, prefix_len) {
        return shifted;
    }
    if let Some(TypeNode::Union(members)) = arena.get(ty).cloned() {
        let shifted: Vec<TypeId> = members
            .into_iter()
            .filter_map(|m| shift_single_seq(arena, m, prefix_len))
            .collect();
        if !shifted.is_empty() {
            return arena.union(shifted);
        }
    }
    ty
}

fn shift_single_seq(arena: &mut TypeArena, ty: TypeId, prefix_len: usize) -> Option<TypeId> {
    match arena.get(ty).cloned() {
        Some(TypeNode::Array { elem, len }) => Some(match len {
            Some(dom) => {
                shift_int_dom(&dom, prefix_len).map_or(arena.never, |d| arena.array_len(elem, d))
            }
            None => arena.array(elem),
        }),
        Some(TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite,
        }) => {
            let g = shift_int_key(arena, guarantee, prefix_len);
            let p = shift_int_key(arena, permission, prefix_len);
            Some(arena.bounded_morphism(g, p, val, finite))
        }
        _ => None,
    }
}

fn shift_int_key(arena: &mut TypeArena, key_ty: TypeId, prefix_len: usize) -> TypeId {
    match arena.get(key_ty).cloned() {
        Some(TypeNode::Int(dom)) => {
            shift_int_dom(&dom, prefix_len).map_or(arena.never, |d| arena.int_domain(d))
        }
        _ => key_ty,
    }
}

fn shift_int_dom(dom: &IntDomain, prefix_len: usize) -> Option<IntDomain> {
    let k = Int::from(prefix_len as u64);
    let clamped_iv = dom.interval().meet(&Interval::at_least(k.clone()));
    let clamped = IntDomain::reduce(
        clamped_iv,
        dom.congruence().clone(),
        dom.finite_set().cloned(),
    )?;
    let iv = clamped.interval().sub(&Interval::singleton(k.clone()));
    let cong = clamped.congruence().sub(&Congruence::singleton(k.clone()));
    let fin = clamped
        .finite_set()
        .map(|s| FiniteSet::from_elements(s.iter().map(|v| v.sub(&k))));
    IntDomain::reduce(iv, cong, fin)
}

fn extract_array_elem_ty(arena: &TypeArena, ty: TypeId) -> TypeId {
    match arena.get(ty) {
        Some(TypeNode::Array { elem, .. }) => *elem,
        Some(TypeNode::Morphism { val, .. }) => *val,
        _ => arena.any,
    }
}
