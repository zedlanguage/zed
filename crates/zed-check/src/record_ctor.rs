//! Struct constructor call checking (`Point(x: 1, y: 2)`), `with`-update path
//! tree builder, and deterministic `SpellingIndex` field-typo repair synthesis.

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{ExprId, FieldUpdate};
use zed_types::{
    Carrier, TypeArena, TypeId, TypeNode, atom_tags, extract_atoms, has_atoms, is_empty,
    is_subtype, without_atom_tag, without_atoms,
};

use crate::calls::ResolvedCallArg;
use crate::diag::{
    E_DUPLICATE_FIELD, E_MISSING_FIELD, E_POSITIONAL_CTOR, E_TYPE_MISMATCH, E_UNKNOWN_FIELD,
    MismatchDiag, type_mismatch_diag,
};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::record::{StructInfo, WithNode};
use crate::repairs::synthesize_positional_ctor_repairs;
pub(crate) use crate::repairs::{
    arg_label_span, field_ident_span, suggest_field_typo_repairs, with_path_segment_span,
};

/// Result of grouping flat `with` field-update paths into a prefix tree.
pub(crate) type WithTreeResult = Result<Vec<(SymId, WithNode)>, Vec<(Span, String)>>;

enum TempWithNode {
    Leaf { val_idx: usize, span: Span },
    Branch { children: Vec<usize>, span: Span },
}

struct WithTreeBuilder {
    nodes: Vec<(SymId, TempWithNode)>,
    child_index: FastHashMap<(usize, SymId), usize>,
    roots: Vec<usize>,
}

/// Groups flat dotted `FieldUpdate` paths (`c.x = 0, c.y = 1`) into a prefix
/// tree in `O(sum(|path|))` time, rejecting duplicate fields and overlapping
/// prefix paths (`c = ..., c.x = 1`).
pub(crate) fn build_with_tree(updates: &[FieldUpdate], interner: &Interner) -> WithTreeResult {
    let mut b = WithTreeBuilder {
        nodes: Vec::with_capacity(updates.len()),
        child_index: FastHashMap::default(),
        roots: Vec::new(),
    };
    let mut errors: Vec<(Span, String)> = Vec::new();
    for (val_idx, upd) in updates.iter().enumerate() {
        if upd.path.is_empty() {
            continue;
        }
        if let Err(msg) = insert_with_path(&mut b, &upd.path, val_idx, upd.span, interner) {
            errors.push((upd.span, msg));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(materialize_with_tree(&b.nodes, &b.roots))
}

fn insert_with_path(
    b: &mut WithTreeBuilder,
    path: &[SymId],
    val_idx: usize,
    span: Span,
    interner: &Interner,
) -> Result<(), String> {
    let last_idx = path.len().saturating_sub(1);
    let mut parent = usize::MAX;
    for (depth, &seg) in path.iter().enumerate() {
        let is_last = depth == last_idx;
        let existing = b.child_index.get(&(parent, seg)).copied();
        if is_last {
            if existing.is_some() {
                let pstr = format_path(path, interner);
                return Err(format!(
                    "duplicate or overlapping `with` field path `{pstr}`"
                ));
            }
            let idx = b.nodes.len();
            b.nodes.push((seg, TempWithNode::Leaf { val_idx, span }));
            b.child_index.insert((parent, seg), idx);
            push_temp_child(b, parent, idx);
            return Ok(());
        }
        let next = if let Some(idx) = existing {
            if matches!(b.nodes[idx].1, TempWithNode::Leaf { .. }) {
                let pstr = format_path(path, interner);
                return Err(format!("overlapping `with` field path `{pstr}`"));
            }
            idx
        } else {
            let idx = b.nodes.len();
            b.nodes.push((
                seg,
                TempWithNode::Branch {
                    children: Vec::new(),
                    span,
                },
            ));
            b.child_index.insert((parent, seg), idx);
            push_temp_child(b, parent, idx);
            idx
        };
        parent = next;
    }
    Ok(())
}

fn push_temp_child(b: &mut WithTreeBuilder, parent: usize, child: usize) {
    if parent == usize::MAX {
        b.roots.push(child);
    } else if let TempWithNode::Branch { children, .. } = &mut b.nodes[parent].1 {
        children.push(child);
    }
}

fn materialize_with_tree(
    nodes: &[(SymId, TempWithNode)],
    roots: &[usize],
) -> Vec<(SymId, WithNode)> {
    struct MatFrame<'a> {
        parent_sym: Option<(SymId, Span)>,
        child_ids: &'a [usize],
        next: usize,
        built: Vec<(SymId, WithNode)>,
    }
    let mut stack = vec![MatFrame {
        parent_sym: None,
        child_ids: roots,
        next: 0,
        built: Vec::with_capacity(roots.len()),
    }];
    while let Some(mut done) = stack.pop() {
        if done.next < done.child_ids.len() {
            let id = done.child_ids[done.next];
            done.next += 1;
            let (sym, node) = &nodes[id];
            match node {
                TempWithNode::Leaf { val_idx, span } => {
                    done.built.push((
                        *sym,
                        WithNode::Leaf {
                            val_idx: *val_idx,
                            span: *span,
                        },
                    ));
                    stack.push(done);
                }
                TempWithNode::Branch { children, span } => {
                    stack.push(done);
                    stack.push(MatFrame {
                        parent_sym: Some((*sym, *span)),
                        child_ids: children,
                        next: 0,
                        built: Vec::with_capacity(children.len()),
                    });
                }
            }
            continue;
        }
        let Some((sym, span)) = done.parent_sym else {
            return done.built;
        };
        if let Some(parent) = stack.last_mut() {
            parent.built.push((
                sym,
                WithNode::Branch {
                    children: done.built,
                    span,
                },
            ));
        }
    }
    Vec::new()
}

fn format_path(path: &[SymId], interner: &Interner) -> String {
    path.iter()
        .map(|&s| interner.resolve(s).unwrap_or("?"))
        .collect::<Vec<_>>()
        .join(".")
}

/// Typechecks a structural `struct` constructor call `StructName(f1: e1, f2:)`,
/// enforcing named arguments (with verified closed repairs for positional calls),
/// checking field types, filling declared defaults, and synthesizing a precise
/// canonical structural record type.
pub(crate) fn check_struct_ctor_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: zed_syntax::ast::ExprId,
    struct_def: DefId,
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    let Some(info) = env.struct_defs.get(&struct_def).cloned() else {
        return env.arena.never;
    };
    let sname = inputs.interner.resolve(info.name).unwrap_or("?");
    if args.iter().any(|a| a.label.is_none()) {
        let fnames: Vec<SymId> = info.fields.iter().map(|f| f.name).collect();
        let alabels: Vec<(Option<SymId>, Span)> = args.iter().map(|a| (a.label, a.span)).collect();
        let mut d = DiagDoc::error(
            E_POSITIONAL_CTOR,
            span,
            format!("struct constructor `{sname}` requires named field arguments"),
        );
        d.repairs = synthesize_positional_ctor_repairs(
            inputs.interner,
            inputs.source,
            sname,
            &fnames,
            &alabels,
            span,
        );
        env.push_diag(d);
        env.set_selected_call(call_id, struct_def);
        return info.record_ty;
    }

    let (supplied, bubbled_atoms) =
        collect_supplied_ctor_fields(env, inputs, call_id, &info, sname, args);

    let mut result_fields: Vec<(SymId, TypeId)> = Vec::with_capacity(info.fields.len());
    for field in &info.fields {
        if let Some(&(ty, _)) = supplied.get(&field.name) {
            result_fields.push((field.name, ty));
        } else if field.default.is_some() {
            result_fields.push((field.name, field.ty));
        } else {
            let fname = inputs.interner.resolve(field.name).unwrap_or("?");
            env.push_diag(DiagDoc::error(
                E_MISSING_FIELD,
                span,
                format!("missing required field `{fname}` in `{sname}` constructor"),
            ));
            result_fields.push((field.name, field.ty));
        }
    }

    env.set_selected_call(call_id, struct_def);
    let rec_ty = env.arena.record(result_fields);
    if bubbled_atoms.is_empty() {
        rec_ty
    } else {
        let atoms = env.arena.union(bubbled_atoms);
        env.arena.union([rec_ty, atoms])
    }
}

fn collect_supplied_ctor_fields(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    info: &StructInfo,
    sname: &str,
    args: &[ResolvedCallArg],
) -> (FastHashMap<SymId, (TypeId, Span)>, Vec<TypeId>) {
    let mut field_names_cache: Option<Vec<SymId>> = None;
    let mut supplied: FastHashMap<SymId, (TypeId, Span)> = FastHashMap::default();
    let mut bubbled_atoms: Vec<TypeId> = Vec::new();
    for arg in args {
        let Some(label) = arg.label else {
            continue;
        };
        let lname = inputs.interner.resolve(label).unwrap_or("?");
        let Some(&fidx) = info.field_index.get(&label) else {
            let field_names = field_names_cache
                .get_or_insert_with(|| info.fields.iter().map(|f| f.name).collect());
            let replace_span = arg_label_span(inputs.source, arg.span, lname);
            let mut d = DiagDoc::error(
                E_UNKNOWN_FIELD,
                arg.span,
                format!("struct `{sname}` has no field named `{lname}`"),
            );
            d.repairs = suggest_field_typo_repairs(
                inputs.interner,
                inputs.source,
                label,
                replace_span,
                field_names,
            );
            env.push_diag(d);
            continue;
        };
        if supplied.contains_key(&label) {
            env.push_diag(DiagDoc::error(
                E_DUPLICATE_FIELD,
                arg.span,
                format!("field `{lname}` supplied more than once in `{sname}` constructor"),
            ));
            continue;
        }
        let field = &info.fields[fidx];
        let checked_ty = check_ctor_field_arg(env, inputs, call_id, field, arg, &mut bubbled_atoms);
        supplied.insert(label, (checked_ty, arg.span));
    }
    (supplied, bubbled_atoms)
}

/// Runtime atom-bubbling policy for a single struct constructor argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum CtorAtomBubble {
    /// No runtime guard required (`arg_ty <: field_ty`).
    None,
    /// Bubble only atoms whose tag is in this sorted deduplicated set.
    OnlyTags(Vec<SymId>),
    /// Bubble any atom whose tag is not in this sorted deduplicated allowed set.
    AllExcept(Vec<SymId>),
}

fn check_ctor_field_arg(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    field: &crate::record::StructFieldInfo,
    arg: &ResolvedCallArg,
    bubbled_atoms: &mut Vec<TypeId>,
) -> TypeId {
    if is_subtype(&env.arena, arg.ty, field.ty).unwrap_or(false) {
        return arg.ty;
    }
    if let Some((kept, disallowed, bubble)) = split_ctor_arg_atoms(&mut env.arena, arg.ty, field.ty)
    {
        if bubble != CtorAtomBubble::None {
            env.ctor_arg_bubbles.insert((call_id, field.name), bubble);
        }
        bubbled_atoms.push(disallowed);
        return kept;
    }
    let d = type_mismatch_diag(
        &env.arena,
        inputs.interner,
        MismatchDiag {
            code: E_TYPE_MISMATCH,
            span: arg.span,
            expected: field.ty,
            found: arg.ty,
            context: "struct constructor field type mismatch",
            expected_span: field.ty_span,
            repairs: Vec::new(),
        },
    );
    env.push_diag(d);
    field.ty
}

fn has_any_atom_carrier(arena: &TypeArena, ty: TypeId) -> bool {
    let mut stack = vec![ty];
    let mut seen: FastHashSet<TypeId> = FastHashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) || !arena.carriers(cur).contains(Carrier::Atom) {
            continue;
        }
        match arena.get(cur) {
            Some(TypeNode::AnyAtom | TypeNode::Any | TypeNode::Neg(_)) => return true,
            Some(TypeNode::Union(items) | TypeNode::Inter(items)) => {
                stack.extend(items.iter().copied());
            }
            Some(TypeNode::Diff(lhs, _)) => stack.push(*lhs),
            _ => {}
        }
    }
    false
}

fn atom_tag_universe(arena: &mut TypeArena, tag: SymId) -> TypeId {
    let bare = arena.atom(tag);
    let pay = arena.atom_any_payload(tag);
    arena.union([bare, pay])
}

/// Tag-level constructor atom split shared by typechecking, ZIR, and kernel lowering:
/// tag `t` is kept iff every atom of tag `t` in `arg_ty` is accepted by `expected_ty`;
/// otherwise the entire tag `t` bubbles out unchanged.
fn split_ctor_arg_atoms(
    arena: &mut TypeArena,
    arg_ty: TypeId,
    expected_ty: TypeId,
) -> Option<(TypeId, TypeId, CtorAtomBubble)> {
    if !has_atoms(arena, arg_ty) {
        return None;
    }
    let arg_atoms = extract_atoms(arena, arg_ty);
    if arg_atoms == arena.never {
        return None;
    }
    let pure = without_atoms(arena, arg_ty);
    if !is_subtype(arena, pure, expected_ty).unwrap_or(false) {
        return None;
    }
    let exp_atoms = extract_atoms(arena, expected_ty);
    let has_any = has_any_atom_carrier(arena, arg_atoms);
    if exp_atoms == arena.never {
        let bubble = if has_any {
            CtorAtomBubble::AllExcept(Vec::new())
        } else {
            CtorAtomBubble::OnlyTags(atom_tags(arena, arg_atoms))
        };
        return Some((pure, arg_atoms, bubble));
    }
    if has_any {
        split_any_atom_arg(arena, pure, arg_atoms, exp_atoms, expected_ty)
    } else {
        split_tagged_atom_arg(arena, pure, arg_atoms, exp_atoms, expected_ty)
    }
}

fn finish_atom_split(
    arena: &mut TypeArena,
    pure: TypeId,
    kept_atoms: Vec<TypeId>,
    disallowed: TypeId,
    expected_ty: TypeId,
    bubble: CtorAtomBubble,
) -> Option<(TypeId, TypeId, CtorAtomBubble)> {
    let kept = if kept_atoms.is_empty() {
        pure
    } else {
        let ka = arena.union(kept_atoms);
        arena.union([pure, ka])
    };
    is_subtype(arena, kept, expected_ty)
        .unwrap_or(false)
        .then_some((kept, disallowed, bubble))
}

fn split_any_atom_arg(
    arena: &mut TypeArena,
    pure: TypeId,
    arg_atoms: TypeId,
    exp_atoms: TypeId,
    expected_ty: TypeId,
) -> Option<(TypeId, TypeId, CtorAtomBubble)> {
    let (mut allowed, mut kept_atoms, mut disallowed) = (Vec::new(), Vec::new(), arg_atoms);
    for tag in atom_tags(arena, exp_atoms) {
        let tag_all = atom_tag_universe(arena, tag);
        let at_tag = arena.inter([arg_atoms, tag_all]);
        if !is_empty(arena, at_tag).unwrap_or(true)
            && is_subtype(arena, at_tag, exp_atoms).unwrap_or(false)
        {
            allowed.push(tag);
            kept_atoms.push(at_tag);
            disallowed = without_atom_tag(arena, disallowed, tag);
        }
    }
    if is_empty(arena, disallowed).unwrap_or(true) {
        return None;
    }
    finish_atom_split(
        arena,
        pure,
        kept_atoms,
        disallowed,
        expected_ty,
        CtorAtomBubble::AllExcept(allowed),
    )
}

fn split_tagged_atom_arg(
    arena: &mut TypeArena,
    pure: TypeId,
    arg_atoms: TypeId,
    exp_atoms: TypeId,
    expected_ty: TypeId,
) -> Option<(TypeId, TypeId, CtorAtomBubble)> {
    let (mut kept_atoms, mut bad_atoms, mut bad_tags) = (Vec::new(), Vec::new(), Vec::new());
    for tag in atom_tags(arena, arg_atoms) {
        let tag_all = atom_tag_universe(arena, tag);
        let at_tag = arena.inter([arg_atoms, tag_all]);
        if is_empty(arena, at_tag).unwrap_or(true) {
            continue;
        }
        if is_subtype(arena, at_tag, exp_atoms).unwrap_or(false) {
            kept_atoms.push(at_tag);
        } else {
            bad_atoms.push(at_tag);
            bad_tags.push(tag);
        }
    }
    if bad_tags.is_empty() {
        return None;
    }
    let disallowed = arena.union(bad_atoms);
    finish_atom_split(
        arena,
        pure,
        kept_atoms,
        disallowed,
        expected_ty,
        CtorAtomBubble::OnlyTags(bad_tags),
    )
}
