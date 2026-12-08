//! Strictly iterative, lexically scoped, cycle-safe `StructField::Import`
//! structural flattening keyed by canonical `DeclId` and shared across
//! `@erased`, `callLocation`, and `taint` passes (`design/04-01 §4.2`).

#![forbid(unsafe_code)]

mod collect;
mod raw;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, ExprId, StructField, TypeId};

use self::collect::{
    collect_field_type_structs, peel_annots, push_decl_exprs, resolve_direct_imports,
    step_collect_expr,
};
pub(crate) use self::raw::{
    RawStructField, StructLowerPlan, collect_raw_fields, collect_raw_struct_fields,
    merge_field_spans,
};

/// Single flattened `struct` field after iterative `StructField::Import` expansion.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FlattenedStructField {
    /// Canonical inner `Decl::Struct` ID that directly owns this field and default.
    pub(crate) owner_decl: DeclId,
    /// Struct name of `owner_decl`.
    pub(crate) owner_struct: SymId,
    /// Whether declared `local`.
    pub(crate) local: bool,
    /// Field identifier.
    pub(crate) name: SymId,
    /// Field AST type.
    pub(crate) ty: TypeId,
    /// Optional default initializer expression owned by `owner_decl`.
    pub(crate) default: Option<ExprId>,
    /// Source span of the field declaration.
    pub(crate) span: Span,
    /// `true` iff inherited transitively through `StructField::Import`.
    pub(crate) from_import: bool,
}

/// Undo-logged lexical `SymId -> DeclId` map tracking in-scope `Decl::Struct`
/// declarations across unit and block scopes in `O(1)` per binding.
#[derive(Clone, Debug, Default)]
pub(crate) struct ScopedStructMap {
    map: FastHashMap<SymId, DeclId>,
    undo: Vec<(SymId, Option<DeclId>)>,
    marks: Vec<usize>,
}

impl ScopedStructMap {
    /// Seeds a lexical struct scope from unit top-level `Decl::Struct` declarations.
    #[must_use]
    pub(crate) fn from_top(top_by_name: &FastHashMap<SymId, DeclId>) -> Self {
        Self {
            map: top_by_name.clone(),
            undo: Vec::new(),
            marks: Vec::new(),
        }
    }

    pub(crate) fn push_scope(&mut self) {
        self.marks.push(self.undo.len());
    }

    pub(crate) fn pop_scope(&mut self) -> bool {
        let Some(mark) = self.marks.pop() else {
            return false;
        };
        let changed = self.undo.len() > mark;
        while self.undo.len() > mark {
            if let Some((sym, prev)) = self.undo.pop() {
                match prev {
                    Some(d) => {
                        self.map.insert(sym, d);
                    }
                    None => {
                        self.map.remove(&sym);
                    }
                }
            }
        }
        changed
    }

    pub(crate) fn bind(&mut self, name: SymId, decl_id: DeclId) {
        let prev = self.map.insert(name, decl_id);
        self.undo.push((name, prev));
    }

    #[must_use]
    pub(crate) fn in_nested_scope(&self) -> bool {
        !self.marks.is_empty()
    }

    #[must_use]
    pub(crate) fn get(&self, name: SymId) -> Option<DeclId> {
        self.map.get(&name).copied()
    }
}

/// Peels any `Decl::Annotated` wrappers and returns `(struct_name, inner_decl_id)`
/// when the inner declaration is `Decl::Struct`.
#[must_use]
pub(crate) fn peel_struct_decl_name(ast: &AstArena, mut cur: DeclId) -> Option<(SymId, DeclId)> {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
        cur = *decl;
    }
    match ast.decl(cur) {
        Some(Decl::Struct { name, .. }) => Some((*name, cur)),
        _ => None,
    }
}

struct StructEntry<'a> {
    name: SymId,
    annots: Vec<Annot>,
    fields: &'a [StructField],
    import_slots: Vec<Option<DeclId>>,
    direct_imports: Vec<DeclId>,
}

/// Unit-wide lexically scoped index of all top-level and nested `Decl::Struct`
/// declarations keyed by canonical inner `DeclId`.
pub(crate) struct UnitStructTable<'a> {
    entries: FastHashMap<DeclId, StructEntry<'a>>,
    top_by_name: FastHashMap<SymId, DeclId>,
    decl_order: Vec<DeclId>,
    field_ty_structs: FastHashMap<(DeclId, SymId), DeclId>,
}

enum CollectTask {
    Decl(DeclId),
    Expr(ExprId),
    PopScope,
}

impl<'a> UnitStructTable<'a> {
    /// Indexes every top-level and block-local `Decl::Struct` in `top_decls`,
    /// resolving each `StructField::Import` in its lexical declaration scope.
    #[must_use]
    pub(crate) fn from_unit(ast: &'a AstArena, top_decls: &[DeclId]) -> Self {
        let mut entries: FastHashMap<DeclId, StructEntry<'a>> = FastHashMap::default();
        let mut top_by_name: FastHashMap<SymId, DeclId> = FastHashMap::default();
        let mut decl_order: Vec<DeclId> = Vec::new();
        let mut field_ty_structs: FastHashMap<(DeclId, SymId), DeclId> = FastHashMap::default();
        let mut scope = ScopedStructMap::default();

        for &raw_id in top_decls {
            if let Some((name, inner_id)) = peel_struct_decl_name(ast, raw_id) {
                top_by_name.insert(name, inner_id);
                scope.bind(name, inner_id);
            }
        }

        let mut stack: Vec<CollectTask> = top_decls
            .iter()
            .rev()
            .map(|&d| CollectTask::Decl(d))
            .collect();
        let mut kids: Vec<ExprId> = Vec::new();

        while let Some(task) = stack.pop() {
            match task {
                CollectTask::PopScope => {
                    let _ = scope.pop_scope();
                }
                CollectTask::Decl(raw_id) => {
                    let (annots, inner_id) = peel_annots(ast, raw_id);
                    let Some(decl) = ast.decl(inner_id) else {
                        continue;
                    };
                    if let Decl::Struct { name, fields, .. } = decl {
                        if scope.in_nested_scope() {
                            scope.bind(*name, inner_id);
                        }
                        let (import_slots, direct_imports) = resolve_direct_imports(fields, &scope);
                        collect_field_type_structs(
                            ast,
                            inner_id,
                            fields,
                            &scope,
                            &mut field_ty_structs,
                        );
                        if !entries.contains_key(&inner_id) {
                            decl_order.push(inner_id);
                        }
                        entries.insert(
                            inner_id,
                            StructEntry {
                                name: *name,
                                annots,
                                fields,
                                import_slots,
                                direct_imports,
                            },
                        );
                    }
                    push_decl_exprs(decl, &mut stack);
                }
                CollectTask::Expr(eid) => {
                    step_collect_expr(ast, eid, &mut scope, &mut stack, &mut kids);
                }
            }
        }

        Self {
            entries,
            top_by_name,
            decl_order,
            field_ty_structs,
        }
    }

    /// Resolves a struct type name referenced in `owner_decl`'s field types
    /// within `owner_decl`'s lexical `ScopedStructMap` (`R6-R8-U2`).
    #[must_use]
    pub(crate) fn resolve_field_type_struct(
        &self,
        owner_decl: DeclId,
        sym: SymId,
    ) -> Option<DeclId> {
        self.field_ty_structs.get(&(owner_decl, sym)).copied()
    }

    #[must_use]
    pub(crate) fn decl_order(&self) -> &[DeclId] {
        &self.decl_order
    }

    #[must_use]
    pub(crate) fn top_by_name(&self) -> &FastHashMap<SymId, DeclId> {
        &self.top_by_name
    }

    #[must_use]
    pub(crate) fn name(&self, decl_id: DeclId) -> Option<SymId> {
        self.entries.get(&decl_id).map(|e| e.name)
    }

    /// Returns the leading annotations attached to `decl_id`, if declared.
    #[must_use]
    pub(crate) fn annots(&self, decl_id: DeclId) -> &[Annot] {
        self.entries
            .get(&decl_id)
            .map_or(&[][..], |e| e.annots.as_slice())
    }

    /// Returns direct single-segment `StructField::Import` target `DeclId`s
    /// resolved in `decl_id`'s lexical scope.
    #[must_use]
    pub(crate) fn direct_imports(&self, decl_id: DeclId) -> &[DeclId] {
        self.entries
            .get(&decl_id)
            .map_or(&[][..], |e| e.direct_imports.as_slice())
    }

    /// Iteratively expands `StructField::Import` chains for `root_decl` bottom-up
    /// in canonical declaration order matching `record.rs`, guarding cycles/diamonds.
    #[must_use]
    pub(crate) fn expand_fields(&self, root_decl: DeclId) -> Vec<FlattenedStructField> {
        if !self.entries.contains_key(&root_decl) {
            return Vec::new();
        }
        let mut resolved: FastHashMap<DeclId, Vec<FlattenedStructField>> = FastHashMap::default();
        let mut active: FastHashSet<DeclId> = FastHashSet::default();
        let mut work = vec![(root_decl, false)];

        while let Some((did, ready)) = work.pop() {
            if resolved.contains_key(&did) {
                continue;
            }
            if !ready {
                if !active.insert(did) {
                    continue;
                }
                work.push((did, true));
                if let Some(entry) = self.entries.get(&did) {
                    for &imp in entry.direct_imports.iter().rev() {
                        if self.entries.contains_key(&imp)
                            && !resolved.contains_key(&imp)
                            && !active.contains(&imp)
                        {
                            work.push((imp, false));
                        }
                    }
                }
                continue;
            }
            active.remove(&did);
            let flat = self.build_single_struct_fields(did, &resolved);
            resolved.insert(did, flat);
        }
        resolved.remove(&root_decl).unwrap_or_default()
    }

    fn build_single_struct_fields(
        &self,
        decl_id: DeclId,
        resolved: &FastHashMap<DeclId, Vec<FlattenedStructField>>,
    ) -> Vec<FlattenedStructField> {
        let mut seen: FastHashMap<SymId, usize> = FastHashMap::default();
        let mut out: Vec<FlattenedStructField> = Vec::new();
        let Some(entry) = self.entries.get(&decl_id) else {
            return out;
        };
        let mut imp_cursor = 0usize;
        for field in entry.fields {
            match field {
                StructField::Typed {
                    local,
                    name: fname,
                    ty,
                    default,
                    span,
                } => merge_flat_field(
                    &mut seen,
                    &mut out,
                    FlattenedStructField {
                        owner_decl: decl_id,
                        owner_struct: entry.name,
                        local: *local,
                        name: *fname,
                        ty: *ty,
                        default: *default,
                        span: *span,
                        from_import: false,
                    },
                ),
                StructField::Import { path, .. } if path.len() == 1 => {
                    let slot = entry.import_slots.get(imp_cursor).copied().flatten();
                    imp_cursor += 1;
                    if let Some(imp_decl) = slot
                        && let Some(imp_fields) = resolved.get(&imp_decl)
                    {
                        for ff in imp_fields {
                            let mut imported = *ff;
                            imported.from_import = true;
                            merge_flat_field(&mut seen, &mut out, imported);
                        }
                    }
                }
                StructField::Import { .. } => {}
            }
        }
        out
    }
}

fn merge_flat_field(
    seen: &mut FastHashMap<SymId, usize>,
    out: &mut Vec<FlattenedStructField>,
    ff: FlattenedStructField,
) {
    if let Some(&idx) = seen.get(&ff.name) {
        let existing = &mut out[idx];
        if !ff.from_import {
            existing.from_import = false;
            existing.local = ff.local;
            existing.ty = ff.ty;
            existing.span = ff.span;
        }
        if ff.default.is_some() && (!ff.from_import || existing.default.is_none()) {
            existing.default = ff.default;
            existing.owner_decl = ff.owner_decl;
            existing.owner_struct = ff.owner_struct;
        }
    } else {
        seen.insert(ff.name, out.len());
        out.push(ff);
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::{ast::DeclId, parse_module};

    use super::UnitStructTable;

    #[test]
    fn unit_struct_table_handles_missing_duplicate_diamond_shadow_and_cycle() {
        let src = r#"
@erased(sec)
struct Base { sec: int = 1, base_v: int = 2 }
struct Left { import Base, dup: int = 3 }
struct Right { import Base, dup: int = 4, extra: int = 5 }
struct Combined { import Missing, import Left, import Right, base_v: int = 9 }
struct CycA { import CycB, a: int = 1 }
struct CycB { import CycA, b: int = 2 }
other() -> int = { struct Base { w: int = 0 } Base().w };
"#;
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let table = UnitStructTable::from_unit(&parsed.arena, &parsed.top_decls);

        let missing = DeclId(u32::MAX);
        assert!(table.annots(missing).is_empty());
        assert!(table.expand_fields(missing).is_empty());

        let base_sym = interner.intern("Base");
        let base_decl = table.top_by_name().get(&base_sym).copied();
        assert!(base_decl.is_some());
        if let Some(d) = base_decl {
            assert_eq!(table.annots(d).len(), 1);
            assert_eq!(table.name(d), Some(base_sym));
        }

        let combined_decl = table
            .top_by_name()
            .get(&interner.intern("Combined"))
            .copied();
        assert!(combined_decl.is_some());
        if let Some(cd) = combined_decl {
            let combined_fields = table.expand_fields(cd);
            let names: Vec<&str> = combined_fields
                .iter()
                .filter_map(|f| interner.resolve(f.name))
                .collect();
            assert_eq!(names, vec!["sec", "base_v", "dup", "extra"]);
            assert_eq!(combined_fields[1].owner_decl, cd);
            assert!(!combined_fields[1].from_import);
        }

        let cyc_a = table.top_by_name().get(&interner.intern("CycA")).copied();
        assert!(cyc_a.is_some());
        if let Some(ca) = cyc_a {
            let cyc_names: Vec<&str> = table
                .expand_fields(ca)
                .into_iter()
                .filter_map(|f| interner.resolve(f.name))
                .collect();
            assert_eq!(cyc_names, vec!["b", "a"]);
        }
    }
}
