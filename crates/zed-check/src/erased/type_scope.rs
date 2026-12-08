//! Lexically scoped `DeclId`-keyed `Decl::TypeAlias` and `Decl::Struct`
//! resolution for `@erased` arrow tracking and structural-record coercion
//! auditing (`R6-R9-U2`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_syntax::ast::{
    AstArena, Decl, DeclId, Expr, ExprId, Stmt, StmtId, StructField, Type, TypeArg, TypeId,
};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::recv::RecvKind;
use super::walk::ErasedIndex;

/// Canonical lexical type-namespace target (`struct` or `type` alias) keyed by
/// its inner [`DeclId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum TypeTarget {
    Struct(DeclId),
    Alias(DeclId),
}

/// Undo-logged lexical `SymId -> TypeTarget` map tracking both `Decl::Struct`
/// and `Decl::TypeAlias` declarations across unit and block scopes in `O(1)`
/// per binding with zero cloning of top-level targets (`R6-R9-U5`).
#[derive(Clone, Debug, Default)]
pub(super) struct ScopedTypeAliasMap<'a> {
    base: Option<&'a FastHashMap<SymId, TypeTarget>>,
    overlay: FastHashMap<SymId, TypeTarget>,
    undo: Vec<(SymId, Option<TypeTarget>)>,
    marks: Vec<usize>,
}

impl<'a> ScopedTypeAliasMap<'a> {
    pub(super) fn from_top(top: &'a FastHashMap<SymId, TypeTarget>) -> Self {
        Self {
            base: Some(top),
            overlay: FastHashMap::default(),
            undo: Vec::new(),
            marks: Vec::new(),
        }
    }

    pub(super) fn push_scope(&mut self) {
        self.marks.push(self.undo.len());
    }

    pub(super) fn pop_scope(&mut self) -> bool {
        let Some(mark) = self.marks.pop() else {
            return false;
        };
        let changed = self.undo.len() > mark;
        while self.undo.len() > mark {
            if let Some((sym, prev)) = self.undo.pop() {
                match prev {
                    Some(t) => {
                        self.overlay.insert(sym, t);
                    }
                    None => {
                        self.overlay.remove(&sym);
                    }
                }
            }
        }
        changed
    }

    pub(super) fn bind_struct(&mut self, name: SymId, decl_id: DeclId) {
        let prev = self.overlay.insert(name, TypeTarget::Struct(decl_id));
        self.undo.push((name, prev));
    }

    pub(super) fn bind_alias(&mut self, name: SymId, decl_id: DeclId) {
        let prev = self.overlay.insert(name, TypeTarget::Alias(decl_id));
        self.undo.push((name, prev));
    }

    pub(super) fn in_nested_scope(&self) -> bool {
        !self.marks.is_empty()
    }

    pub(super) fn get(&self, name: SymId) -> Option<TypeTarget> {
        self.overlay
            .get(&name)
            .copied()
            .or_else(|| self.base.and_then(|b| b.get(&name).copied()))
    }
}

/// Unit-wide lexically scoped index of all top-level and nested
/// `Decl::TypeAlias` and `Decl::Struct` type references keyed by canonical
/// inner `DeclId`.
pub(super) struct UnitTypeAliasTable {
    pub(super) top_targets: FastHashMap<SymId, TypeTarget>,
    pub(super) alias_decls: Vec<(DeclId, TypeId)>,
    pub(super) alias_rhs: FastHashMap<DeclId, TypeId>,
    pub(super) owner_ty_refs: FastHashMap<(DeclId, SymId), TypeTarget>,
}

enum TypeCollectTask {
    Decl(DeclId),
    Expr(ExprId),
    PopScope,
}

impl UnitTypeAliasTable {
    pub(super) fn from_unit(ast: &AstArena, top_decls: &[DeclId]) -> Self {
        let mut top_targets: FastHashMap<SymId, TypeTarget> = FastHashMap::default();
        let mut alias_decls: Vec<(DeclId, TypeId)> = Vec::new();
        let mut alias_rhs: FastHashMap<DeclId, TypeId> = FastHashMap::default();
        let mut owner_ty_refs: FastHashMap<(DeclId, SymId), TypeTarget> = FastHashMap::default();
        let mut scope = ScopedTypeAliasMap::default();

        for &raw_id in top_decls {
            let inner = peel_decl_annots(ast, raw_id);
            match ast.decl(inner) {
                Some(Decl::Struct { name, .. }) => {
                    top_targets.insert(*name, TypeTarget::Struct(inner));
                    scope.bind_struct(*name, inner);
                }
                Some(Decl::TypeAlias { name, .. }) => {
                    top_targets.insert(*name, TypeTarget::Alias(inner));
                    scope.bind_alias(*name, inner);
                }
                _ => {}
            }
        }

        let mut stack: Vec<TypeCollectTask> = top_decls
            .iter()
            .rev()
            .map(|&d| TypeCollectTask::Decl(d))
            .collect();
        let mut kids: Vec<ExprId> = Vec::new();
        while let Some(task) = stack.pop() {
            match task {
                TypeCollectTask::PopScope => {
                    let _ = scope.pop_scope();
                }
                TypeCollectTask::Decl(raw_id) => {
                    step_collect_decl(
                        ast,
                        raw_id,
                        &mut scope,
                        &mut alias_decls,
                        &mut alias_rhs,
                        &mut owner_ty_refs,
                        &mut stack,
                    );
                }
                TypeCollectTask::Expr(eid) => {
                    step_collect_expr(ast, eid, &mut scope, &mut stack, &mut kids);
                }
            }
        }

        Self {
            top_targets,
            alias_decls,
            alias_rhs,
            owner_ty_refs,
        }
    }

    pub(super) fn resolve_ref(&self, owner_decl: DeclId, sym: SymId) -> Option<TypeTarget> {
        self.owner_ty_refs.get(&(owner_decl, sym)).copied()
    }
}

fn peel_decl_annots(ast: &AstArena, mut cur: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
        cur = *decl;
    }
    cur
}

fn step_collect_decl(
    ast: &AstArena,
    raw_id: DeclId,
    scope: &mut ScopedTypeAliasMap<'_>,
    alias_decls: &mut Vec<(DeclId, TypeId)>,
    alias_rhs: &mut FastHashMap<DeclId, TypeId>,
    owner_ty_refs: &mut FastHashMap<(DeclId, SymId), TypeTarget>,
    stack: &mut Vec<TypeCollectTask>,
) {
    let inner = peel_decl_annots(ast, raw_id);
    let Some(decl) = ast.decl(inner) else {
        return;
    };
    match decl {
        Decl::Struct { name, fields, .. } => {
            if scope.in_nested_scope() {
                scope.bind_struct(*name, inner);
            }
            for f in fields {
                if let StructField::Typed { ty, .. } = f {
                    collect_type_refs(ast, *ty, scope, inner, owner_ty_refs);
                }
            }
            for f in fields.iter().rev() {
                if let StructField::Typed {
                    default: Some(d), ..
                } = f
                {
                    stack.push(TypeCollectTask::Expr(*d));
                }
            }
        }
        Decl::TypeAlias { name, ty, .. } => {
            collect_type_refs(ast, *ty, scope, inner, owner_ty_refs);
            alias_rhs.insert(inner, *ty);
            alias_decls.push((inner, *ty));
            if scope.in_nested_scope() {
                scope.bind_alias(*name, inner);
            }
        }
        Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
            stack.push(TypeCollectTask::Expr(*body));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    stack.push(TypeCollectTask::Expr(d));
                }
            }
        }
        Decl::Bind { value, .. }
        | Decl::Expr(value)
        | Decl::Push { value, .. }
        | Decl::IndexedDef { value, .. } => stack.push(TypeCollectTask::Expr(*value)),
        _ => {}
    }
}

fn step_collect_expr(
    ast: &AstArena,
    eid: ExprId,
    scope: &mut ScopedTypeAliasMap<'_>,
    stack: &mut Vec<TypeCollectTask>,
    kids: &mut Vec<ExprId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Block { stmts, tail } => {
            scope.push_scope();
            stack.push(TypeCollectTask::PopScope);
            if let Some(t) = tail {
                stack.push(TypeCollectTask::Expr(*t));
            }
            for &sid in stmts.iter().rev() {
                push_stmt_tasks(ast, sid, stack, kids);
            }
        }
        Expr::Lambda { params, body } => {
            stack.push(TypeCollectTask::Expr(*body));
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    stack.push(TypeCollectTask::Expr(d));
                }
            }
        }
        _ => {
            kids.clear();
            push_non_block_children(expr, kids);
            stack.extend(kids.iter().rev().copied().map(TypeCollectTask::Expr));
        }
    }
}

fn push_stmt_tasks(
    ast: &AstArena,
    sid: StmtId,
    stack: &mut Vec<TypeCollectTask>,
    kids: &mut Vec<ExprId>,
) {
    if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
        stack.push(TypeCollectTask::Decl(*did));
        return;
    }
    kids.clear();
    push_stmt_body_exprs(ast, sid, kids);
    stack.extend(kids.iter().rev().copied().map(TypeCollectTask::Expr));
}

fn collect_type_refs(
    ast: &AstArena,
    root: TypeId,
    scope: &ScopedTypeAliasMap<'_>,
    owner_decl: DeclId,
    out: &mut FastHashMap<(DeclId, SymId), TypeTarget>,
) {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        match ty {
            Type::Name(path) => {
                if let Some(&sym) = path.last()
                    && let Some(target) = scope.get(sym)
                {
                    out.insert((owner_decl, sym), target);
                }
            }
            Type::Apply { path, args } => {
                if let Some(&sym) = path.last()
                    && let Some(target) = scope.get(sym)
                {
                    out.insert((owner_decl, sym), target);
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
            Type::Record(fields) => stack.extend(fields.iter().map(|f| f.ty)),
            Type::Diff { base, without } => stack.extend([*base, *without]),
            Type::Arrow { params, ret, .. } => {
                stack.push(*ret);
                stack.extend(params.iter().map(|p| p.ty));
            }
            _ => {}
        }
    }
}

fn push_type_args(args: &[TypeArg], out: &mut Vec<TypeId>) {
    for a in args {
        out.push(a.ty);
    }
}

pub(super) fn resolve_type_target(
    index: &ErasedIndex,
    live_scope: Option<&ScopedTypeAliasMap<'_>>,
    owner_decl: Option<DeclId>,
    sym: SymId,
) -> Option<TypeTarget> {
    if let Some(owner) = owner_decl {
        index.type_owner_refs.get(&(owner, sym)).copied()
    } else if let Some(scope) = live_scope {
        scope.get(sym)
    } else {
        index.top_type_targets.get(&sym).copied()
    }
}

/// Resolves `ty_id` to a [`RecvKind`] by iteratively expanding lexical
/// `Decl::TypeAlias` chains with a cycle-safe visited set (zero depth caps).
pub(super) fn resolve_type_kind_in(
    ast: &AstArena,
    index: &ErasedIndex,
    live_scope: Option<&ScopedTypeAliasMap<'_>>,
    start_owner: Option<DeclId>,
    ty_id: TypeId,
) -> Option<RecvKind> {
    let mut visited: FastHashSet<DeclId> = FastHashSet::default();
    let mut cur_ty = ty_id;
    let mut cur_owner = start_owner;
    let mut in_array = false;
    loop {
        match ast.ty(cur_ty)? {
            Type::Array(elem) => {
                if in_array {
                    return None;
                }
                in_array = true;
                cur_ty = *elem;
            }
            Type::Record(_) => return (!in_array).then_some(RecvKind::AnonRecord),
            Type::Name(path) | Type::Apply { path, .. } => {
                let sym = *path.last()?;
                match resolve_type_target(index, live_scope, cur_owner, sym)? {
                    TypeTarget::Struct(d) => {
                        return Some(if in_array {
                            RecvKind::ArrayOf(d)
                        } else {
                            RecvKind::Struct(d)
                        });
                    }
                    TypeTarget::Alias(alias_did) => {
                        if !visited.insert(alias_did) {
                            return None;
                        }
                        cur_ty = *index.type_alias_rhs.get(&alias_did)?;
                        cur_owner = Some(alias_did);
                    }
                }
            }
            _ => return None,
        }
    }
}

/// Collects field names exposed by structural `Type::Record` components of
/// `root_ty`, iteratively expanding lexical `Decl::TypeAlias` references.
pub(super) fn collect_structural_record_fields(
    ast: &AstArena,
    index: &ErasedIndex,
    live_scope: Option<&ScopedTypeAliasMap<'_>>,
    start_owner: Option<DeclId>,
    root_ty: TypeId,
    out: &mut Vec<SymId>,
) {
    let mut stack = vec![(root_ty, start_owner)];
    let mut visited: FastHashSet<DeclId> = FastHashSet::default();
    while let Some((tid, cur_owner)) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        match ty {
            Type::Record(fields) => out.extend(fields.iter().map(|f| f.name)),
            Type::Name(path) | Type::Apply { path, .. } => {
                if let Some(&sym) = path.last()
                    && let Some(TypeTarget::Alias(alias_did)) =
                        resolve_type_target(index, live_scope, cur_owner, sym)
                    && visited.insert(alias_did)
                    && let Some(&rhs) = index.type_alias_rhs.get(&alias_did)
                {
                    stack.push((rhs, Some(alias_did)));
                }
            }
            Type::And(items) | Type::Or(items) => {
                for &item in items {
                    stack.push((item, cur_owner));
                }
            }
            Type::Diff { base, .. } => stack.push((*base, cur_owner)),
            _ => {}
        }
    }
}
