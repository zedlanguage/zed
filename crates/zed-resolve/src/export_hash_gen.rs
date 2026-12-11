//! Alpha-normalized hashing and local-helper reference collection for
//! generation `loop`, `initial`, keyed push, `IndexedDef`, `*.` mutating call,
//! and `with facet(...)` AST nodes.

use zed_hash::Hasher;
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{
    ArrowParam, AstArena, BindTarget, BoundaryItem, CallArg, Expr, ExprId, ForGen, IndexKey,
    InitTarget, PushTarget, TypeId,
};

use crate::export_hash::{HashWork, LocalHashEnv};
use crate::export_hash_expr::hash_ident_ref;
use crate::export_hash_refs::{RefWork, push_unshadowed};
use crate::export_hash_ty::{AlphaScope, hash_call_args, hash_sym_slice};

/// Hashes an `IndexedDef` declaration or statement (self-referential when
/// `bind_in_alpha` is set).
#[expect(
    clippy::too_many_arguments,
    reason = "indexed-def alpha-hasher frames name, keys, value, and boundary clauses"
)]
pub(crate) fn hash_indexed_def(
    tag: u8,
    local: bool,
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    include_name: bool,
    bind_in_alpha: bool,
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_tag(tag);
    if bind_in_alpha && local {
        h.write_tag(0x37);
    }
    if include_name {
        h.write_str(interner.resolve_or_empty(name));
    }
    write_index_key_tags(keys, h);
    h.write_u64(u64::try_from(boundaries.len()).unwrap_or(u64::MAX));
    for b in boundaries {
        h.write_tag(0x76);
        write_index_key_tags(&b.keys, h);
    }
    for b in boundaries.iter().rev() {
        push_scoped_index_hash(&b.keys, b.value, work);
    }
    push_scoped_index_hash(keys, value, work);
    if bind_in_alpha {
        work.push(HashWork::BindLocal(name));
    }
}

/// Hashes a `Stmt::Initial` declaration with full target framing and binder
/// introduction matching [`crate::walk_gen::push_initial`].
#[expect(
    clippy::too_many_arguments,
    reason = "initial alpha-hasher frames target variants, loop refs, and scoped keys"
)]
pub(crate) fn hash_stmt_initial(
    target: &InitTarget,
    value: ExprId,
    carry_forward: bool,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    alpha: &AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_tag(0x38);
    h.write_bool(carry_forward);
    match target {
        InitTarget::Typed { name, ty } => {
            h.write_tag(0x70);
            work.push(HashWork::BindLocal(*name));
            work.push(HashWork::Expr(value));
            work.push(HashWork::Type(*ty));
        }
        InitTarget::Names(names) => {
            h.write_tag(0x71);
            h.write_u64(u64::try_from(names.len()).unwrap_or(u64::MAX));
            for &name in names.iter().rev() {
                work.push(HashWork::BindLocal(name));
            }
            work.push(HashWork::Expr(value));
        }
        InitTarget::FrameBoundary {
            loop_name,
            facet,
            keys,
            field,
        } => {
            h.write_tag(0x72);
            hash_ident_ref(*loop_name, interner, local_env, alpha, h);
            h.write_str(interner.resolve_or_empty(*facet));
            h.write_str(interner.resolve_or_empty(*field));
            write_index_key_tags(keys, h);
            push_scoped_index_hash(keys, value, work);
        }
        InitTarget::Indexed { name, keys } => {
            h.write_tag(0x73);
            hash_ident_ref(*name, interner, local_env, alpha, h);
            write_index_key_tags(keys, h);
            push_scoped_index_hash(keys, value, work);
        }
    }
}

/// Hashes a `Stmt::Push` or `Decl::Push` target (path, keys, port) and value.
#[expect(
    clippy::too_many_arguments,
    reason = "push alpha-hasher frames path root, field path, port, keys, and value"
)]
pub(crate) fn hash_push(
    tag: u8,
    target: &PushTarget,
    value: ExprId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    alpha: &AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_tag(tag);
    if let Some((&first, rest)) = target.path.split_first() {
        hash_ident_ref(first, interner, local_env, alpha, h);
        hash_sym_slice(rest, interner, h);
    }
    h.write_bool(target.port.is_some());
    if let Some(p) = target.port {
        h.write_str(interner.resolve_or_empty(p));
    }
    h.write_u64(u64::try_from(target.keys.len()).unwrap_or(u64::MAX));
    work.push(HashWork::Expr(value));
    for &key in target.keys.iter().rev() {
        work.push(HashWork::Expr(key));
    }
}

/// Hashes `Expr::Else`, `Expr::Match`, `Expr::For`, `Expr::Loop`, and `Expr::Error`.
pub(crate) fn hash_step_expr_match_for(expr: &Expr, h: &mut Hasher, work: &mut Vec<HashWork>) {
    match expr {
        Expr::Else { expr, arms } => {
            h.write_tag(0x5E);
            h.write_u64(u64::try_from(arms.len()).unwrap_or(u64::MAX));
            for arm in arms.iter().rev() {
                h.write_bool(arm.pat.is_some());
                work.push(HashWork::PopScope);
                work.push(HashWork::Expr(arm.body));
                if let Some(p) = arm.pat {
                    work.push(HashWork::Pat(p));
                }
                work.push(HashWork::PushScope);
            }
            work.push(HashWork::Expr(*expr));
        }
        Expr::Match { scrutinee, arms } => {
            h.write_tag(0x5F);
            h.write_u64(u64::try_from(arms.len()).unwrap_or(u64::MAX));
            for arm in arms.iter().rev() {
                h.write_bool(arm.guard.is_some());
                work.push(HashWork::PopScope);
                work.push(HashWork::Expr(arm.body));
                if let Some(g) = arm.guard {
                    work.push(HashWork::Expr(g));
                }
                work.push(HashWork::Pat(arm.pat));
                work.push(HashWork::PushScope);
            }
            work.push(HashWork::Expr(*scrutinee));
        }
        Expr::For { gens, guard, body } => {
            h.write_tag(0x60);
            h.write_u64(u64::try_from(gens.len()).unwrap_or(u64::MAX));
            h.write_bool(guard.is_some());
            work.push(HashWork::PopScope);
            work.push(HashWork::Expr(*body));
            if let Some(g) = guard {
                work.push(HashWork::Expr(*g));
            }
            for g in gens.iter().rev() {
                h.write_u64(u64::try_from(g.binders.len()).unwrap_or(u64::MAX));
                for b in g.binders.iter().rev() {
                    match b {
                        BindTarget::Name(sym) => {
                            h.write_tag(0x35);
                            work.push(HashWork::BindLocal(*sym));
                        }
                        BindTarget::Wild => h.write_tag(0x36),
                    }
                }
                work.push(HashWork::Expr(g.iter));
            }
            work.push(HashWork::PushScope);
        }
        Expr::Loop { step_var, body } => hash_loop_expr(*step_var, *body, h, work),
        Expr::Hole => h.write_tag(0xF1),
        Expr::Error => h.write_tag(0x61),
        _ => {}
    }
}

/// Hashes `Expr::Loop { step_var, body }`.
pub(crate) fn hash_loop_expr(
    step_var: Option<SymId>,
    body: ExprId,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_tag(0x63);
    h.write_bool(step_var.is_some());
    work.push(HashWork::PopScope);
    work.push(HashWork::Expr(body));
    if let Some(step) = step_var {
        work.push(HashWork::BindLocal(step));
    }
    work.push(HashWork::PushScope);
}

/// Hashes `Expr::WithFacet { base, facet, args }`.
pub(crate) fn hash_with_facet_expr(
    base: ExprId,
    facet: SymId,
    args: &[CallArg],
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_tag(0x65);
    h.write_str(interner.resolve_or_empty(facet));
    hash_call_args(args, interner, h, work);
    work.push(HashWork::Expr(base));
}

fn write_index_key_tags(keys: &[IndexKey], h: &mut Hasher) {
    h.write_u64(u64::try_from(keys.len()).unwrap_or(u64::MAX));
    for key in keys {
        match key {
            IndexKey::Bound { .. } => h.write_tag(0x74),
            IndexKey::Expr { .. } => h.write_tag(0x75),
        }
    }
}

fn push_scoped_index_hash(keys: &[IndexKey], value: ExprId, work: &mut Vec<HashWork>) {
    work.push(HashWork::PopScope);
    work.push(HashWork::Expr(value));
    for key in keys.iter().rev() {
        match *key {
            IndexKey::Bound { name, iter, .. } => {
                work.push(HashWork::BindLocal(name));
                work.push(HashWork::Expr(iter));
            }
            IndexKey::Expr { expr, .. } => work.push(HashWork::Expr(expr)),
        }
    }
    work.push(HashWork::PushScope);
}

/// Schedules local-helper symbol reference collection for `IndexedDef`.
pub(crate) fn push_ref_indexed_def(
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    bind_nested: bool,
    work: &mut Vec<RefWork>,
) {
    for b in boundaries.iter().rev() {
        push_ref_scoped_index(&b.keys, b.value, work);
    }
    push_ref_scoped_index(keys, value, work);
    if bind_nested {
        work.push(RefWork::Bind(name));
    }
}

/// Schedules local-helper symbol reference collection for `Stmt::Initial`.
pub(crate) fn push_ref_initial(
    target: &InitTarget,
    value: ExprId,
    alpha: &AlphaScope,
    out: &mut Vec<SymId>,
    work: &mut Vec<RefWork>,
) {
    match target {
        InitTarget::Typed { name, ty } => {
            work.push(RefWork::Bind(*name));
            work.push(RefWork::Expr(value));
            work.push(RefWork::Type(*ty));
        }
        InitTarget::Names(names) => {
            for &name in names.iter().rev() {
                work.push(RefWork::Bind(name));
            }
            work.push(RefWork::Expr(value));
        }
        InitTarget::FrameBoundary {
            loop_name, keys, ..
        } => {
            push_unshadowed(*loop_name, alpha, out);
            push_ref_scoped_index(keys, value, work);
        }
        InitTarget::Indexed { name, keys } => {
            push_unshadowed(*name, alpha, out);
            push_ref_scoped_index(keys, value, work);
        }
    }
}

/// Schedules local-helper symbol reference collection for `Stmt::Push` / `Decl::Push`.
pub(crate) fn push_ref_push(
    target: &PushTarget,
    value: ExprId,
    alpha: &AlphaScope,
    out: &mut Vec<SymId>,
    work: &mut Vec<RefWork>,
) {
    if let Some(&first) = target.path.first() {
        push_unshadowed(first, alpha, out);
    }
    work.push(RefWork::Expr(value));
    for &key in target.keys.iter().rev() {
        work.push(RefWork::Expr(key));
    }
}

/// Schedules local-helper symbol reference collection for `Expr::For`.
pub(crate) fn push_ref_for(
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    work: &mut Vec<RefWork>,
) {
    work.push(RefWork::PopScope);
    work.push(RefWork::Expr(body));
    work.extend(guard.map(RefWork::Expr));
    for g in gens.iter().rev() {
        for target in g.binders.iter().rev() {
            if let BindTarget::Name(sym) = target {
                work.push(RefWork::Bind(*sym));
            }
        }
        work.push(RefWork::Expr(g.iter));
    }
    work.push(RefWork::PushScope);
}

/// Schedules local-helper symbol reference collection for `Expr::Loop`.
pub(crate) fn push_ref_loop(step_var: Option<SymId>, body: ExprId, work: &mut Vec<RefWork>) {
    work.push(RefWork::PopScope);
    work.push(RefWork::Expr(body));
    if let Some(step) = step_var {
        work.push(RefWork::Bind(step));
    }
    work.push(RefWork::PushScope);
}

fn push_ref_scoped_index(keys: &[IndexKey], value: ExprId, work: &mut Vec<RefWork>) {
    work.push(RefWork::PopScope);
    work.push(RefWork::Expr(value));
    for key in keys.iter().rev() {
        match *key {
            IndexKey::Bound { name, iter, .. } => {
                work.push(RefWork::Bind(name));
                work.push(RefWork::Expr(iter));
            }
            IndexKey::Expr { expr, .. } => work.push(RefWork::Expr(expr)),
        }
    }
    work.push(RefWork::PushScope);
}

/// Hashes optional type side-table metadata (`type_facets`, `type_bounds`,
/// `type_matching_grammar`, `is_any_tuple_type`, `is_any_payload_atom`) before
/// the base `Type` tag. Emits zero bytes when none is present.
pub(crate) fn hash_type_side_tables_prefix(
    arena: &AstArena,
    id: TypeId,
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    let facets = arena.type_facets(id);
    let bounds = arena.type_bounds(id);
    let grammar = arena.type_matching_grammar(id);
    let any_tuple = arena.is_any_tuple_type(id);
    let any_payload = arena.is_any_payload_atom(id);
    crate::export_hash_expr::hash_type_refines(arena, id, h, work);
    if facets.is_none() && bounds.is_none() && grammar.is_none() && !any_tuple && !any_payload {
        return;
    }
    h.write_tag(0x87);
    h.write_bool(any_tuple);
    h.write_bool(any_payload);
    h.write_bool(grammar.is_some());
    if let Some(g) = grammar {
        h.write_str(interner.resolve_or_empty(g));
    }
    let facets_slice = facets.unwrap_or(&[]);
    h.write_u64(u64::try_from(facets_slice.len()).unwrap_or(u64::MAX));
    for f in facets_slice {
        h.write_str(interner.resolve_or_empty(f.facet));
        hash_call_args(&f.args, interner, h, work);
    }
    let bounds_slice = bounds.unwrap_or(&[]);
    h.write_u64(u64::try_from(bounds_slice.len()).unwrap_or(u64::MAX));
    for b in bounds_slice {
        h.write_str(interner.resolve_or_empty(b.name));
    }
    for b in bounds_slice.iter().rev() {
        work.push(HashWork::Type(b.bound));
    }
}

/// Hashes `Type::Arrow`, preserving tag `0x83` for ordinary arrows and using
/// tag `0x86` plus `arrow_domain_upper` for bounded morphism `L .. U -> R`.
pub(crate) fn hash_arrow_type(
    arena: &AstArena,
    id: TypeId,
    sig: (&[ArrowParam], bool, TypeId),
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    let (params, partial, ret) = sig;
    let upper = arena.arrow_domain_upper(id);
    h.write_tag(if upper.is_some() { 0x86 } else { 0x83 });
    h.write_bool(partial);
    h.write_u64(u64::try_from(params.len()).unwrap_or(u64::MAX));
    for p in params {
        h.write_bool(p.name.is_some());
        if let Some(name) = p.name {
            h.write_str(interner.resolve_or_empty(name));
        }
    }
    work.push(HashWork::Type(ret));
    if let Some(u) = upper {
        work.push(HashWork::Type(u));
    }
    for p in params.iter().rev() {
        work.push(HashWork::Type(p.ty));
    }
}

/// Collects symbol references from parser type side tables (`array_type_dims`,
/// `arrow_domain_upper`, `type_bounds`, `type_facets`, `type_matching_grammar`).
pub(crate) fn push_ref_type_side_tables(
    arena: &AstArena,
    id: TypeId,
    alpha: &AlphaScope,
    out: &mut Vec<SymId>,
    work: &mut Vec<RefWork>,
) {
    if let Some(dims) = arena.array_type_dims(id) {
        for d in dims.iter().rev() {
            if let Some(ext) = d.extent {
                work.push(RefWork::Expr(ext));
            }
        }
    }
    if let Some(upper) = arena.arrow_domain_upper(id) {
        work.push(RefWork::Type(upper));
    }
    if let Some(bounds) = arena.type_bounds(id) {
        for b in bounds.iter().rev() {
            work.push(RefWork::Type(b.bound));
        }
    }
    if let Some(facets) = arena.type_facets(id) {
        for f in facets.iter().rev() {
            for a in f.args.iter().rev() {
                if let Some(v) = a.value {
                    work.push(RefWork::Expr(v));
                } else if let Some(lbl) = a.label {
                    push_unshadowed(lbl, alpha, out);
                }
            }
        }
    }
    crate::export_hash_expr::push_ref_type_refines(arena, id, work);
}
