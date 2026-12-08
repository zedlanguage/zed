//! Lexical arrow-type dependency propagation, struct-field arrow membership,
//! and unsupplied struct-default purity/origin queries for `@erased`.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_syntax::ast::{
    AstArena, CallArg, DeclId, DisplayExpr, Expr, ExprId, RecordField, Stmt, Type, TypeArg, TypeId,
};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::struct_import::{ScopedStructMap, UnitStructTable};

use super::supplied_struct_fields;
use super::walk::origin::{CallableOrigin, captured_vars_origin};
use super::walk::{ErasedIndex, WalkState};
use super::walk_step::push_nested_decl_exprs;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ArrowNode {
    Alias(SymId),
    Struct(DeclId),
}

/// Resolves chained function type aliases and arrow-bearing struct declarations
/// (both top-level and block-local) in `O(V + E)` via reverse-dependency
/// worklist using each struct field's lexical declaration scope (`R6-R8-U2`).
pub(super) fn resolve_fn_type_aliases(
    ast: &AstArena,
    struct_table: &UnitStructTable<'_>,
    index: &mut ErasedIndex,
    aliases: &[(SymId, TypeId)],
    struct_fields: &[(DeclId, DeclId, SymId, TypeId)],
) {
    let mut rev_deps: FastHashMap<ArrowNode, Vec<ArrowNode>> = FastHashMap::default();
    let mut work: Vec<ArrowNode> = Vec::new();
    let mut direct_refs: Vec<SymId> = Vec::new();

    for &(owner, ty_id) in aliases {
        seed_arrow_alias_deps(
            ast,
            index,
            owner,
            ty_id,
            &mut direct_refs,
            &mut rev_deps,
            &mut work,
        );
    }
    for &(decl_id, owner_decl, field_name, field_ty) in struct_fields {
        index.struct_declared_fields.insert((decl_id, field_name));
        direct_refs.clear();
        if collect_type_arrow_deps(ast, field_ty, &mut direct_refs) {
            if index.arrow_struct_decls.insert(decl_id) {
                work.push(ArrowNode::Struct(decl_id));
            }
        } else {
            for &dep in &direct_refs {
                let dep_node = struct_table
                    .resolve_field_type_struct(owner_decl, dep)
                    .map_or(ArrowNode::Alias(dep), ArrowNode::Struct);
                rev_deps
                    .entry(dep_node)
                    .or_default()
                    .push(ArrowNode::Struct(decl_id));
            }
        }
    }
    while let Some(node) = work.pop() {
        let Some(dependents) = rev_deps.get(&node) else {
            continue;
        };
        for &dep in dependents {
            let inserted = match dep {
                ArrowNode::Alias(sym) => index.fn_type_aliases.insert(sym),
                ArrowNode::Struct(did) => index.arrow_struct_decls.insert(did),
            };
            if inserted {
                work.push(dep);
            }
        }
    }
    for &(decl_id, owner_decl, field_name, field_ty) in struct_fields {
        direct_refs.clear();
        if field_type_contains_arrow(
            ast,
            index,
            struct_table,
            owner_decl,
            field_ty,
            &mut direct_refs,
        ) {
            index.arrow_fields.insert((decl_id, field_name));
        }
    }
}

fn seed_arrow_alias_deps(
    ast: &AstArena,
    index: &mut ErasedIndex,
    owner: SymId,
    ty_id: TypeId,
    direct_refs: &mut Vec<SymId>,
    rev_deps: &mut FastHashMap<ArrowNode, Vec<ArrowNode>>,
    work: &mut Vec<ArrowNode>,
) {
    direct_refs.clear();
    if collect_type_arrow_deps(ast, ty_id, direct_refs) {
        if index.fn_type_aliases.insert(owner) {
            work.push(ArrowNode::Alias(owner));
        }
        return;
    }
    for &dep in direct_refs.iter() {
        if let Some(&top_did) = index.top_structs.get(&dep) {
            rev_deps
                .entry(ArrowNode::Struct(top_did))
                .or_default()
                .push(ArrowNode::Alias(owner));
        }
        rev_deps
            .entry(ArrowNode::Alias(dep))
            .or_default()
            .push(ArrowNode::Alias(owner));
    }
}

fn field_type_contains_arrow(
    ast: &AstArena,
    index: &ErasedIndex,
    struct_table: &UnitStructTable<'_>,
    owner_decl: DeclId,
    field_ty: TypeId,
    refs: &mut Vec<SymId>,
) -> bool {
    if collect_type_arrow_deps(ast, field_ty, refs) {
        return true;
    }
    refs.iter().any(|&dep| {
        if let Some(did) = struct_table.resolve_field_type_struct(owner_decl, dep) {
            index.arrow_struct_decls.contains(&did)
        } else {
            index.fn_type_aliases.contains(&dep)
        }
    })
}

/// Returns `true` iff `root` is or contains a function arrow type (`Type::Arrow`)
/// or inferred placeholder (`Type::Infer`), resolving unit/scoped struct types
/// and type aliases iteratively.
pub(super) fn type_contains_arrow(
    ast: &AstArena,
    index: &ErasedIndex,
    struct_scope: Option<&ScopedStructMap>,
    root: TypeId,
) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        match ty {
            Type::Arrow { .. } | Type::Infer => return true,
            Type::Name(path) => {
                if name_has_arrow(index, struct_scope, path.last().copied()) {
                    return true;
                }
            }
            Type::Apply { path, args } => {
                if name_has_arrow(index, struct_scope, path.last().copied()) {
                    return true;
                }
                push_type_args(args, &mut stack);
            }
            Type::AtomApply { args, .. } => push_type_args(args, &mut stack),
            Type::Array(inner) | Type::Not(inner) | Type::Range { base: inner, .. } => {
                stack.push(*inner);
            }
            Type::Tuple(items) | Type::And(items) | Type::Or(items) => {
                stack.extend(items.iter().copied());
            }
            Type::Record(fields) => {
                for f in fields {
                    stack.push(f.ty);
                }
            }
            Type::Diff { base, without } => {
                stack.push(*base);
                stack.push(*without);
            }
            _ => {}
        }
    }
    false
}

fn name_has_arrow(
    index: &ErasedIndex,
    struct_scope: Option<&ScopedStructMap>,
    sym: Option<SymId>,
) -> bool {
    let Some(s) = sym else {
        return false;
    };
    if let Some(scope) = struct_scope
        && let Some(did) = scope.get(s)
    {
        return index.arrow_struct_decls.contains(&did);
    }
    index.fn_type_aliases.contains(&s)
}

fn push_type_args(args: &[TypeArg], stack: &mut Vec<TypeId>) {
    for a in args {
        stack.push(a.ty);
    }
}

fn collect_type_arrow_deps(ast: &AstArena, root: TypeId, refs: &mut Vec<SymId>) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        match ty {
            Type::Arrow { .. } | Type::Infer => return true,
            Type::Name(path) => refs.extend(path.last().copied()),
            Type::Apply { path, args } => {
                refs.extend(path.last().copied());
                push_type_args(args, &mut stack);
            }
            Type::AtomApply { args, .. } => push_type_args(args, &mut stack),
            Type::Array(inner) | Type::Not(inner) | Type::Range { base: inner, .. } => {
                stack.push(*inner);
            }
            Type::Tuple(items) | Type::And(items) | Type::Or(items) => {
                stack.extend(items.iter().copied());
            }
            Type::Record(fields) => {
                for f in fields {
                    stack.push(f.ty);
                }
            }
            Type::Diff { base, without } => {
                stack.push(*base);
                stack.push(*without);
            }
            _ => {}
        }
    }
    false
}

fn default_is_impure_in_scope(state: &WalkState<'_>, struct_decl: DeclId, field: SymId) -> bool {
    if state
        .index
        .impure_struct_defaults
        .get(&struct_decl)
        .is_some_and(|s| s.contains(&field))
    {
        return true;
    }
    let Some(caps) = state
        .index
        .struct_default_captured_vars
        .get(&(struct_decl, field))
    else {
        return false;
    };
    match captured_vars_origin(state, Some(caps)) {
        CallableOrigin::Impure => true,
        CallableOrigin::UnknownFn => state
            .index
            .struct_default_has_call
            .contains(&(struct_decl, field)),
        CallableOrigin::KnownPure | CallableOrigin::UnknownParam => false,
    }
}

/// Returns the first unsupplied field of `struct_decl` whose default is impure
/// or invokes a captured outer `UnknownFn`/`Impure` binding (`R6-R8-U2`).
pub(super) fn first_unsupplied_impure_default(
    state: &WalkState<'_>,
    struct_decl: DeclId,
    args: &[CallArg],
) -> Option<SymId> {
    let order = state
        .index
        .struct_field_order
        .get(&struct_decl)
        .map_or(&[][..], Vec::as_slice);
    let supplied = supplied_struct_fields(order, args);
    order
        .iter()
        .copied()
        .find(|&f| !supplied.contains(&f) && default_is_impure_in_scope(state, struct_decl, f))
}

/// Record-literal counterpart of [`first_unsupplied_impure_default`].
pub(super) fn first_omitted_record_impure_default(
    state: &WalkState<'_>,
    struct_decl: DeclId,
    fields: &[RecordField],
) -> Option<SymId> {
    let order = state
        .index
        .struct_field_order
        .get(&struct_decl)
        .map_or(&[][..], Vec::as_slice);
    order.iter().copied().find(|&f| {
        !fields.iter().any(|rf| rf.name == f) && default_is_impure_in_scope(state, struct_decl, f)
    })
}

fn unsupplied_field_origin(
    state: &WalkState<'_>,
    struct_decl: DeclId,
    field: SymId,
) -> CallableOrigin {
    let is_arrow = state.index.arrow_fields.contains(&(struct_decl, field));
    if is_arrow
        && state
            .index
            .impure_struct_defaults
            .get(&struct_decl)
            .is_some_and(|s| s.contains(&field))
    {
        return CallableOrigin::Impure;
    }
    if is_arrow
        || state
            .index
            .struct_default_has_call
            .contains(&(struct_decl, field))
    {
        return captured_vars_origin(
            state,
            state
                .index
                .struct_default_captured_vars
                .get(&(struct_decl, field)),
        );
    }
    CallableOrigin::KnownPure
}

/// Computes the combined [`CallableOrigin`] contributed by unsupplied default
/// fields of struct constructor `struct_decl(args...)`.
pub(super) fn unsupplied_ctor_default_origin(
    state: &WalkState<'_>,
    struct_decl: DeclId,
    args: &[CallArg],
) -> CallableOrigin {
    let order = state
        .index
        .struct_field_order
        .get(&struct_decl)
        .map_or(&[][..], Vec::as_slice);
    let supplied = supplied_struct_fields(order, args);
    let mut acc = CallableOrigin::KnownPure;
    for &f in order {
        if !supplied.contains(&f) {
            acc = acc.join(unsupplied_field_origin(state, struct_decl, f));
            if acc == CallableOrigin::Impure {
                return acc;
            }
        }
    }
    acc
}

/// Record-literal counterpart of [`unsupplied_ctor_default_origin`].
pub(super) fn omitted_record_default_origin(
    state: &WalkState<'_>,
    struct_decl: DeclId,
    fields: &[RecordField],
) -> CallableOrigin {
    let order = state
        .index
        .struct_field_order
        .get(&struct_decl)
        .map_or(&[][..], Vec::as_slice);
    let mut acc = CallableOrigin::KnownPure;
    for &f in order {
        if !fields.iter().any(|rf| rf.name == f) {
            acc = acc.join(unsupplied_field_origin(state, struct_decl, f));
            if acc == CallableOrigin::Impure {
                return acc;
            }
        }
    }
    acc
}

/// Computes the combined [`CallableOrigin`] of omitted defaults on a record
/// literal or empty block targeting `explicit_struct`.
pub(super) fn record_target_default_origin(
    state: &WalkState<'_>,
    explicit_struct: Option<DeclId>,
    value: ExprId,
) -> CallableOrigin {
    let Some(d) = explicit_struct else {
        return CallableOrigin::KnownPure;
    };
    match state.ast.expr(value) {
        Some(Expr::Record(fields)) => omitted_record_default_origin(state, d, fields),
        Some(Expr::Display(DisplayExpr::Empty)) => omitted_record_default_origin(state, d, &[]),
        Some(Expr::Block { stmts, tail: None }) if stmts.is_empty() => {
            omitted_record_default_origin(state, d, &[])
        }
        _ => CallableOrigin::KnownPure,
    }
}

/// Bounded `O(1)` scan checking whether `root` references any symbol in `syms`.
pub(super) fn expr_references_any_sym(ast: &AstArena, root: ExprId, syms: &[SymId]) -> bool {
    const MAX_SCAN: usize = 64;
    let mut stack = vec![root];
    let mut kids = Vec::new();
    let mut steps = 0usize;
    while let Some(eid) = stack.pop() {
        if steps >= MAX_SCAN {
            return true;
        }
        steps += 1;
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Name(s) if syms.contains(s) => return true,
            Expr::Call { args, .. }
            | Expr::MethodCall { args, .. }
            | Expr::MutMethodCall { args, .. }
                if args
                    .iter()
                    .any(|a| a.value.is_none() && a.label.is_some_and(|l| syms.contains(&l))) =>
            {
                return true;
            }
            Expr::Record(fs)
                if fs
                    .iter()
                    .any(|f| f.value.is_none() && syms.contains(&f.name)) =>
            {
                return true;
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                        push_nested_decl_exprs(ast, *did, &mut stack);
                    } else {
                        push_stmt_body_exprs(ast, sid, &mut stack);
                    }
                }
                continue;
            }
            Expr::Lambda { params, body } => {
                stack.push(*body);
                stack.extend(params.iter().filter_map(|p| p.default));
                continue;
            }
            _ => {}
        }
        kids.clear();
        push_non_block_children(expr, &mut kids);
        stack.extend(kids.iter().copied());
    }
    false
}
