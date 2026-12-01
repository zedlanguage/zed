//! Multi-tag `else` binder consistency/unioning and payload-preserving
//! failure-atom repair synthesis helpers for [`crate::failure`].

use std::collections::{BTreeMap, BTreeSet};

use zed_diag::{DiagDoc, RepairOption, RepairSafety, TextEdit};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Pat, PatId};
use zed_types::{
    FloatKind, TypeArena, TypeId, TypeNode, format_type, is_disjoint, is_subtype,
    project_atom_payload, project_tuple_elem,
};

use crate::diag::{E_INVALID_ELSE_PAT, or_pat_binding_mismatch_diag};
use crate::env::TypeEnv;
use crate::repairs::slice_span;

const MSG_BARE_ELSE_PAYLOAD: &str = "payload binder in `else` handler cannot match a bare payloadless atom; bind the atom and use `match`";
const MSG_REFUTABLE_ELSE_PAYLOAD: &str =
    "refutable payload pattern is not allowed in `else` handler; bind the payload and use `match`";

pub(crate) fn check_else_payload_irrefutable(
    env: &mut TypeEnv,
    ast: &AstArena,
    matching: &[PatId],
    tys: (TypeId, TypeId, TypeId),
    arm_span: Span,
) -> bool {
    if matching.is_empty() {
        return true;
    }
    let (remaining_atoms, bare_tag_ty, payload_ty) = tys;
    if is_disjoint(&env.arena, remaining_atoms, bare_tag_ty) != Ok(true) {
        env.push_diag(DiagDoc::error(
            E_INVALID_ELSE_PAT,
            arm_span,
            MSG_BARE_ELSE_PAYLOAD,
        ));
        return false;
    }
    let mut work: Vec<(PatId, TypeId)> = Vec::with_capacity(matching.len());
    if matching.len() == 1 {
        work.push((matching[0], payload_ty));
    } else if !check_else_tuple_arity(env, payload_ty, matching, arm_span, &mut work) {
        return false;
    }
    let mut ok = true;
    while let Some((pid, ty)) = work.pop() {
        let sp = ast.pat_span(pid).unwrap_or(arm_span);
        match ast.pat(pid) {
            Some(Pat::Wild | Pat::Name(_)) => {}
            Some(Pat::Tuple(items)) => {
                if !check_else_tuple_arity(env, ty, items, sp, &mut work) {
                    ok = false;
                }
            }
            _ => {
                env.push_diag(DiagDoc::error(
                    E_INVALID_ELSE_PAT,
                    sp,
                    MSG_REFUTABLE_ELSE_PAYLOAD,
                ));
                ok = false;
            }
        }
    }
    ok
}

fn check_else_tuple_arity(
    env: &mut TypeEnv,
    ty: TypeId,
    items: &[PatId],
    span: Span,
    work: &mut Vec<(PatId, TypeId)>,
) -> bool {
    let shape = env.arena.tuple(vec![env.arena.any; items.len()]);
    if is_subtype(&env.arena, ty, shape) != Ok(true) {
        env.push_diag(DiagDoc::error(
            E_INVALID_ELSE_PAT,
            span,
            MSG_REFUTABLE_ELSE_PAYLOAD,
        ));
        return false;
    }
    for (i, &sub) in items.iter().enumerate().rev() {
        let elem_ty = project_tuple_elem(&mut env.arena, ty, items.len(), i);
        work.push((sub, elem_ty));
    }
    true
}

pub(crate) fn format_else_tag_pat(interner: &Interner, tags: &[SymId]) -> String {
    if tags.len() <= 1 {
        let name = tags
            .first()
            .and_then(|&t| interner.resolve(t))
            .unwrap_or("error");
        return format!("#{name}");
    }
    let parts: Vec<String> = tags
        .iter()
        .map(|&t| format!("#{}", interner.resolve(t).unwrap_or("error")))
        .collect();
    format!("({})", parts.join(" | "))
}

pub(crate) fn build_return_widen_repair(
    interner: &Interner,
    source: Option<&str>,
    ret_sp: Span,
    tags: &[SymId],
    escaped_atom_strs: &[String],
) -> RepairOption {
    let mut suffix = String::new();
    if !escaped_atom_strs.is_empty() {
        for atom_str in escaped_atom_strs {
            suffix.push_str(" | ");
            suffix.push_str(atom_str);
        }
    } else {
        for &tag in tags {
            let name = interner.resolve(tag).unwrap_or("error");
            suffix.push_str(" | #");
            suffix.push_str(name);
        }
    }
    let needs_parens = source
        .and_then(|src| slice_span(src, ret_sp))
        .is_some_and(|txt| txt.contains("->") || txt.contains('\\'));
    let desc = format!("widen return type annotation with `{suffix}`");
    if needs_parens {
        let edits = vec![
            TextEdit {
                span: Span::new(ret_sp.file, ret_sp.start, ret_sp.start),
                replacement: "(".to_owned(),
            },
            TextEdit {
                span: Span::new(ret_sp.file, ret_sp.end, ret_sp.end),
                replacement: format!("){suffix}"),
            },
        ];
        RepairOption::multi(desc, edits)
    } else {
        let end_sp = Span::new(ret_sp.file, ret_sp.end, ret_sp.end);
        RepairOption::single(end_sp, suffix, desc)
    }
    .with_safety(RepairSafety::ApiChanging)
}

type ElseBindMap = BTreeMap<SymId, (Option<DefId>, Vec<TypeId>)>;

/// One tag alternative collected while checking an `else (#a(...) | #b(...))` arm.
pub(crate) struct ElseTagArmEntry {
    pub(crate) tag_present: bool,
    pub(crate) payload_ty: TypeId,
    pub(crate) matching: Vec<PatId>,
}

/// Validates identical binder sets across all tags in a multi-tag `else` arm,
/// unions each binder's types across tags, and binds the unified types in `env`.
pub(crate) fn bind_else_tag_entries(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    entries: &[ElseTagArmEntry],
    arm_span: Span,
) {
    let any_present = entries.iter().any(|e| e.tag_present);
    let mut tag_maps: Vec<ElseBindMap> = Vec::with_capacity(entries.len());
    for entry in entries {
        let effective_pay = if entries.len() > 1 && any_present && !entry.tag_present {
            env.arena.never
        } else {
            entry.payload_ty
        };
        let mut map = BTreeMap::new();
        if entry.matching.len() == 1 {
            collect_else_pat_bindings(
                &mut env.arena,
                ast,
                resolved,
                entry.matching[0],
                effective_pay,
                &mut map,
            );
        } else {
            let arity = entry.matching.len();
            for (i, &pid) in entry.matching.iter().enumerate() {
                let elem_ty = project_tuple_elem(&mut env.arena, effective_pay, arity, i);
                collect_else_pat_bindings(&mut env.arena, ast, resolved, pid, elem_ty, &mut map);
            }
        }
        tag_maps.push(map);
    }

    let mut all_names: BTreeSet<SymId> = BTreeSet::new();
    for map in &tag_maps {
        all_names.extend(map.keys().copied());
    }
    if all_names.is_empty() {
        return;
    }

    if tag_maps.len() > 1 {
        check_else_binder_sets(env, interner, &all_names, &tag_maps, arm_span);
    }

    let mut merged: ElseBindMap = BTreeMap::new();
    for map in tag_maps {
        for (sym, (def_opt, tys)) in map {
            let slot = merged.entry(sym).or_insert_with(|| (def_opt, Vec::new()));
            if slot.0.is_none() {
                slot.0 = def_opt;
            }
            slot.1.extend(tys);
        }
    }
    for (sym, (def_opt, tys)) in merged {
        if let Some(def_id) = def_opt {
            let union_ty = env.arena.union(tys);
            env.set_def_type(def_id, union_ty);
            env.bind_scope_sym(sym, def_id);
        }
    }
}

fn check_else_binder_sets(
    env: &mut TypeEnv,
    interner: &Interner,
    all_names: &BTreeSet<SymId>,
    tag_maps: &[ElseBindMap],
    arm_span: Span,
) {
    for &sym in all_names {
        let mut bound_in = Vec::new();
        let mut missing_in = Vec::new();
        for (idx, map) in tag_maps.iter().enumerate() {
            if map.contains_key(&sym) {
                bound_in.push(idx);
            } else {
                missing_in.push(idx);
            }
        }
        if !missing_in.is_empty() {
            let name = interner.resolve(sym).unwrap_or("?");
            env.push_diag(or_pat_binding_mismatch_diag(
                arm_span,
                name,
                &bound_in,
                &missing_in,
            ));
        }
    }
}

fn collect_else_pat_bindings(
    arena: &mut TypeArena,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    root: PatId,
    root_ty: TypeId,
    out: &mut ElseBindMap,
) {
    let mut stack = vec![(root, root_ty)];
    while let Some((pid, ty)) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym) => {
                let def_opt = match resolved.pat_resolution(pid) {
                    Some(Resolution::Single(d)) => Some(*d),
                    _ => None,
                };
                let entry = out.entry(*sym).or_insert_with(|| (def_opt, Vec::new()));
                if entry.0.is_none() {
                    entry.0 = def_opt;
                }
                entry.1.push(ty);
            }
            Pat::Tuple(items) => {
                let arity = items.len();
                for (i, &sub) in items.iter().enumerate().rev() {
                    let sub_ty = project_tuple_elem(arena, ty, arity, i);
                    stack.push((sub, sub_ty));
                }
            }
            _ => {}
        }
    }
}

/// Computes the concrete escaped tags and parseable Zed surface strings for
/// every bare or payload-carrying failure atom present in `found_atoms \ exp_atoms`.
pub(crate) fn collect_escaped_atom_repairs(
    arena: &mut TypeArena,
    interner: &Interner,
    found_atoms: TypeId,
    exp_atoms: TypeId,
    escaped: TypeId,
    candidate_tags: &[SymId],
) -> (Vec<SymId>, Vec<String>) {
    let mut actual_tags = Vec::new();
    let mut formatted = Vec::new();
    for &tag in candidate_tags {
        let bare = arena.atom(tag);
        let bare_escaped = is_disjoint(arena, escaped, bare) == Ok(false);
        let pay = project_atom_payload(arena, found_atoms, tag);
        let exp_pay = project_atom_payload(arena, exp_atoms, tag);
        let pay_escaped = pay != arena.never && is_subtype(arena, pay, exp_pay) != Ok(true);
        if !bare_escaped && !pay_escaped {
            continue;
        }
        actual_tags.push(tag);
        let name = interner.resolve(tag).unwrap_or("error");
        if bare_escaped {
            formatted.push(format!("#{name}"));
        }
        if pay_escaped {
            let widened = widen_repair_payload(arena, pay);
            if widened == arena.any {
                formatted.push(format!("#{name}(any)"));
            } else {
                let pay_str = format_type(arena, interner, widened);
                formatted.push(format!("#{name}({pay_str})"));
            }
        }
    }
    (actual_tags, formatted)
}

enum WidenStep {
    Enter(TypeId),
    FinishTuple(usize),
    FinishUnion(usize),
    FinishArray,
    FinishSet,
    FinishAtomPayload(SymId),
    FinishRecord(Vec<SymId>),
}

/// Iteratively widens literal singletons and non-parseable internal refinements
/// (e.g. finite integer sets or congruences) to valid parseable Zed surface types
/// that remain supertypes of `root`.
fn widen_repair_payload(arena: &mut TypeArena, root: TypeId) -> TypeId {
    let mut work = vec![WidenStep::Enter(root)];
    let mut vals: Vec<TypeId> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            WidenStep::Enter(id) => enter_widen_step(arena, id, &mut work, &mut vals),
            WidenStep::FinishTuple(n) => {
                let start = vals.len().saturating_sub(n);
                let items: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.tuple(items));
            }
            WidenStep::FinishUnion(n) => {
                let start = vals.len().saturating_sub(n);
                let items: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.union(items));
            }
            WidenStep::FinishArray => {
                let elem = vals.pop().unwrap_or(arena.any);
                vals.push(arena.array(elem));
            }
            WidenStep::FinishSet => {
                let elem = vals.pop().unwrap_or(arena.any);
                vals.push(arena.set(elem));
            }
            WidenStep::FinishAtomPayload(tag) => {
                let pay = vals.pop().unwrap_or(arena.any);
                vals.push(arena.atom_payload(tag, pay));
            }
            WidenStep::FinishRecord(names) => {
                let start = vals.len().saturating_sub(names.len());
                let field_tys: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(arena.record(names.into_iter().zip(field_tys)));
            }
        }
    }
    vals.pop().unwrap_or(root)
}

fn enter_widen_step(
    arena: &mut TypeArena,
    id: TypeId,
    work: &mut Vec<WidenStep>,
    vals: &mut Vec<TypeId>,
) {
    let Some(node) = arena.get(id).cloned() else {
        vals.push(id);
        return;
    };
    match node {
        TypeNode::Int(dom) => {
            if dom.finite_set().is_some() {
                vals.push(arena.int_ty);
            } else if !dom.congruence().is_top() {
                let widened = arena.int_interval(dom.interval().clone());
                vals.push(widened);
            } else {
                vals.push(id);
            }
        }
        TypeNode::BoolLit(_) => vals.push(arena.bool_ty),
        TypeNode::Float(fd) => {
            let base = match fd.kind() {
                FloatKind::F64 => arena.f64_ty,
                FloatKind::F32 => arena.f32_ty,
                FloatKind::F16 => arena.f16_ty,
                FloatKind::Bf16 => arena.bf16_ty,
            };
            vals.push(base);
        }
        TypeNode::Tuple(items) => {
            work.push(WidenStep::FinishTuple(items.len()));
            for &it in items.iter().rev() {
                work.push(WidenStep::Enter(it));
            }
        }
        TypeNode::Union(items) => {
            work.push(WidenStep::FinishUnion(items.len()));
            for &it in items.iter().rev() {
                work.push(WidenStep::Enter(it));
            }
        }
        TypeNode::Array { elem, .. } => {
            work.push(WidenStep::FinishArray);
            work.push(WidenStep::Enter(elem));
        }
        TypeNode::Set(elem) => {
            work.push(WidenStep::FinishSet);
            work.push(WidenStep::Enter(elem));
        }
        TypeNode::AtomPayload { tag, payload } => {
            work.push(WidenStep::FinishAtomPayload(tag));
            work.push(WidenStep::Enter(payload));
        }
        TypeNode::Record(rec) => {
            if rec.fields.is_empty() {
                vals.push(arena.any);
            } else {
                let names: Vec<SymId> = rec.fields.iter().map(|f| f.name).collect();
                work.push(WidenStep::FinishRecord(names));
                for f in rec.fields.iter().rev() {
                    work.push(WidenStep::Enter(f.ty));
                }
            }
        }
        _ => vals.push(id),
    }
}
