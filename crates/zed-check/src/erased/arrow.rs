//! Lexical `DeclId`-keyed arrow-type dependency propagation, struct-field arrow
//! membership, declaration-site struct-default purity/origin queries, and
//! unbounded visited-guarded symbol reference scans for `@erased` (`R6-R9-U2`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_syntax::ast::{
    AstArena, CallArg, DeclId, DisplayExpr, Expr, ExprId, RecordField, Type, TypeArg, TypeId,
};

use crate::struct_import::UnitStructTable;

use super::supplied_struct_fields;
use super::type_scope::{ScopedTypeAliasMap, TypeTarget, UnitTypeAliasTable};
use super::walk::origin::{CallableOrigin, captured_vars_origin};
use super::walk::{ErasedIndex, WalkState};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ArrowNode {
    Alias(DeclId),
    Struct(DeclId),
}

/// Resolves chained `Decl::TypeAlias` and arrow-bearing `Decl::Struct`
/// declarations (both top-level and block-local) in `O(V + E)` via reverse-
/// dependency worklist keyed strictly by canonical inner `DeclId` (`R6-R9-U2`).
pub(super) fn resolve_fn_type_aliases(
    ast: &AstArena,
    struct_table: &UnitStructTable<'_>,
    type_table: &UnitTypeAliasTable,
    index: &mut ErasedIndex,
    struct_fields: &[(DeclId, DeclId, SymId, TypeId)],
) {
    let mut rev_deps: FastHashMap<ArrowNode, Vec<ArrowNode>> = FastHashMap::default();
    let mut work: Vec<ArrowNode> = Vec::new();
    let mut direct_refs: Vec<SymId> = Vec::new();

    for &(alias_decl, ty_id) in &type_table.alias_decls {
        seed_arrow_alias_deps(
            ast,
            type_table,
            index,
            alias_decl,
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
                if let Some(target) =
                    resolve_struct_field_ref(type_table, struct_table, owner_decl, dep)
                {
                    let dep_node = target_to_arrow_node(target);
                    rev_deps
                        .entry(dep_node)
                        .or_default()
                        .push(ArrowNode::Struct(decl_id));
                }
            }
        }
    }
    while let Some(node) = work.pop() {
        let Some(dependents) = rev_deps.get(&node) else {
            continue;
        };
        for &dep in dependents {
            let inserted = match dep {
                ArrowNode::Alias(did) => index.arrow_alias_decls.insert(did),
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
            type_table,
            owner_decl,
            field_ty,
            &mut direct_refs,
        ) {
            index.arrow_fields.insert((decl_id, field_name));
        }
    }
}

fn resolve_struct_field_ref(
    type_table: &UnitTypeAliasTable,
    struct_table: &UnitStructTable<'_>,
    owner_decl: DeclId,
    dep: SymId,
) -> Option<TypeTarget> {
    let fallback = struct_table
        .resolve_field_type_struct(owner_decl, dep)
        .map(TypeTarget::Struct);
    type_table.resolve_ref(owner_decl, dep).or(fallback)
}

const fn target_to_arrow_node(target: TypeTarget) -> ArrowNode {
    match target {
        TypeTarget::Struct(did) => ArrowNode::Struct(did),
        TypeTarget::Alias(did) => ArrowNode::Alias(did),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "worklist seeder threads AST, lexical alias table, index, and reverse-dependency graph"
)]
fn seed_arrow_alias_deps(
    ast: &AstArena,
    type_table: &UnitTypeAliasTable,
    index: &mut ErasedIndex,
    alias_decl: DeclId,
    ty_id: TypeId,
    direct_refs: &mut Vec<SymId>,
    rev_deps: &mut FastHashMap<ArrowNode, Vec<ArrowNode>>,
    work: &mut Vec<ArrowNode>,
) {
    direct_refs.clear();
    if collect_type_arrow_deps(ast, ty_id, direct_refs) {
        if index.arrow_alias_decls.insert(alias_decl) {
            work.push(ArrowNode::Alias(alias_decl));
        }
        return;
    }
    for &dep in direct_refs.iter() {
        if let Some(target) = type_table.resolve_ref(alias_decl, dep) {
            rev_deps
                .entry(target_to_arrow_node(target))
                .or_default()
                .push(ArrowNode::Alias(alias_decl));
        }
    }
}

fn field_type_contains_arrow(
    ast: &AstArena,
    index: &ErasedIndex,
    struct_table: &UnitStructTable<'_>,
    type_table: &UnitTypeAliasTable,
    owner_decl: DeclId,
    field_ty: TypeId,
    refs: &mut Vec<SymId>,
) -> bool {
    if collect_type_arrow_deps(ast, field_ty, refs) {
        return true;
    }
    refs.iter().any(|&dep| {
        match resolve_struct_field_ref(type_table, struct_table, owner_decl, dep) {
            Some(TypeTarget::Struct(did)) => index.arrow_struct_decls.contains(&did),
            Some(TypeTarget::Alias(did)) => index.arrow_alias_decls.contains(&did),
            None => false,
        }
    })
}

/// Returns `true` iff `root` is or contains a function arrow type (`Type::Arrow`)
/// or inferred placeholder (`Type::Infer`), resolving lexical struct types and
/// `DeclId`-keyed type aliases iteratively.
pub(super) fn type_contains_arrow(
    ast: &AstArena,
    index: &ErasedIndex,
    type_scope: Option<&ScopedTypeAliasMap<'_>>,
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
                if name_has_arrow(index, type_scope, path.last().copied()) {
                    return true;
                }
            }
            Type::Apply { path, args } => {
                if name_has_arrow(index, type_scope, path.last().copied()) {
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
    type_scope: Option<&ScopedTypeAliasMap<'_>>,
    sym: Option<SymId>,
) -> bool {
    let Some(s) = sym else {
        return false;
    };
    let target = match type_scope {
        Some(scope) => scope.get(s),
        None => index.top_type_targets.get(&s).copied(),
    };
    match target {
        Some(TypeTarget::Struct(did)) => index.arrow_struct_decls.contains(&did),
        Some(TypeTarget::Alias(did)) => index.arrow_alias_decls.contains(&did),
        None => false,
    }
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

/// Resolves the captured-variable [`CallableOrigin`] of `(struct_decl, field)`
/// from its declaration-site snapshot (falling back to live captures only when
/// evaluated before the declaring block has been walked).
pub(super) fn struct_default_captured_origin(
    state: &WalkState<'_>,
    struct_decl: DeclId,
    field: SymId,
) -> CallableOrigin {
    let owner = state.index.field_owner_decl(struct_decl, field);
    if let Some(&snap) = state.struct_default_origins.get(&(owner, field)) {
        return snap;
    }
    captured_vars_origin(
        state,
        state
            .index
            .struct_default_captured_vars
            .get(&(owner, field)),
    )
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
    match struct_default_captured_origin(state, struct_decl, field) {
        CallableOrigin::Impure => true,
        CallableOrigin::UnknownFn => state
            .index
            .struct_default_has_call
            .contains(&(struct_decl, field)),
        CallableOrigin::KnownPure | CallableOrigin::UnknownParam => false,
    }
}

/// Returns the first unsupplied field of `struct_decl` whose default is impure
/// or invokes a captured outer `UnknownFn`/`Impure` binding (`R6-R9-U2`).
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
    let supplied: FastHashSet<SymId> = fields.iter().map(|rf| rf.name).collect();
    order
        .iter()
        .copied()
        .find(|&f| !supplied.contains(&f) && default_is_impure_in_scope(state, struct_decl, f))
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
        return struct_default_captured_origin(state, struct_decl, field);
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
    let supplied: FastHashSet<SymId> = fields.iter().map(|rf| rf.name).collect();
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
