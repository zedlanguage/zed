//! Strictly iterative, lexically scoped, cycle-safe `StructField::Import`
//! structural flattening keyed by canonical `DeclId` and shared across
//! `@erased`, `callLocation`, and `taint` passes (`design/04-01 §4.2`).

#![forbid(unsafe_code)]

mod collect;
mod raw;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, ExprId, StructField};

pub(crate) use self::collect::{FlattenedStructField, ScopedStructMap, peel_struct_decl_name};
use self::collect::{
    collect_field_type_structs, merge_flat_field, peel_annots, push_decl_exprs,
    resolve_direct_imports, step_collect_expr,
};
pub(crate) use self::raw::{
    RawStructField, StructImportCache, StructLowerPlan, collect_raw_fields,
    collect_raw_struct_fields, merge_field_spans,
};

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
    flat_pool: Vec<FlattenedStructField>,
    flat_spans: FastHashMap<DeclId, (usize, usize)>,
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

        let mut table = Self {
            entries,
            top_by_name,
            decl_order,
            field_ty_structs,
            flat_pool: Vec::new(),
            flat_spans: FastHashMap::default(),
        };
        table.precompute_acyclic_fields();
        table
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

    /// Returns flattened `StructField::Import` fields for `root_decl` in
    /// canonical declaration order matching `record.rs`, serving acyclic
    /// structs in `O(|fields|)` from the unit-wide precomputed arena while
    /// preserving per-root cycle semantics (`R6-R9-U5`).
    #[must_use]
    pub(crate) fn expand_fields(&self, root_decl: DeclId) -> Vec<FlattenedStructField> {
        if let Some(&(start, len)) = self.flat_spans.get(&root_decl) {
            return self.flat_pool[start..start + len].to_vec();
        }
        if !self.entries.contains_key(&root_decl) {
            return Vec::new();
        }
        self.expand_cyclic_fields(root_decl)
    }

    fn precompute_acyclic_fields(&mut self) {
        let mut active: FastHashSet<DeclId> = FastHashSet::default();
        let mut local: FastHashMap<DeclId, Vec<FlattenedStructField>> = FastHashMap::default();
        let mut frame_cyclic: Vec<bool> = Vec::new();
        let mut work: Vec<(DeclId, bool)> = Vec::new();
        let mut scratch: Vec<FlattenedStructField> = Vec::new();
        for idx in 0..self.decl_order.len() {
            let root = self.decl_order[idx];
            if self.flat_spans.contains_key(&root) {
                continue;
            }
            work.push((root, false));
            while let Some((did, ready)) = work.pop() {
                if self.flat_spans.contains_key(&did) {
                    continue;
                }
                if local.contains_key(&did) {
                    mark_top_cyclic(&mut frame_cyclic);
                    continue;
                }
                if !ready {
                    active.insert(did);
                    work.push((did, true));
                    frame_cyclic.push(false);
                    self.push_precompute_deps(did, &active, &local, &mut frame_cyclic, &mut work);
                    continue;
                }
                active.remove(&did);
                let hit_cycle = frame_cyclic.pop().unwrap_or(false);
                if hit_cycle {
                    mark_top_cyclic(&mut frame_cyclic);
                }
                self.build_single_struct_fields(did, &local, &mut scratch);
                if hit_cycle {
                    local.insert(did, scratch.clone());
                } else {
                    let start = self.flat_pool.len();
                    self.flat_pool.extend_from_slice(&scratch);
                    self.flat_spans.insert(did, (start, scratch.len()));
                }
            }
            if !local.is_empty() {
                local.clear();
            }
        }
    }

    fn push_precompute_deps(
        &self,
        did: DeclId,
        active: &FastHashSet<DeclId>,
        local: &FastHashMap<DeclId, Vec<FlattenedStructField>>,
        frame_cyclic: &mut [bool],
        work: &mut Vec<(DeclId, bool)>,
    ) {
        let Some(entry) = self.entries.get(&did) else {
            return;
        };
        for &imp in entry.direct_imports.iter().rev() {
            if !self.entries.contains_key(&imp) || self.flat_spans.contains_key(&imp) {
                continue;
            }
            if active.contains(&imp) || local.contains_key(&imp) {
                mark_top_cyclic(frame_cyclic);
            } else {
                work.push((imp, false));
            }
        }
    }

    fn expand_cyclic_fields(&self, root_decl: DeclId) -> Vec<FlattenedStructField> {
        let mut local: FastHashMap<DeclId, Vec<FlattenedStructField>> = FastHashMap::default();
        let mut active: FastHashSet<DeclId> = FastHashSet::default();
        let mut work = vec![(root_decl, false)];
        let mut scratch: Vec<FlattenedStructField> = Vec::new();
        while let Some((did, ready)) = work.pop() {
            if local.contains_key(&did) || self.flat_spans.contains_key(&did) {
                continue;
            }
            if !ready {
                active.insert(did);
                work.push((did, true));
                if let Some(entry) = self.entries.get(&did) {
                    for &imp in entry.direct_imports.iter().rev() {
                        if self.entries.contains_key(&imp)
                            && !self.flat_spans.contains_key(&imp)
                            && !local.contains_key(&imp)
                            && !active.contains(&imp)
                        {
                            work.push((imp, false));
                        }
                    }
                }
                continue;
            }
            active.remove(&did);
            self.build_single_struct_fields(did, &local, &mut scratch);
            local.insert(did, scratch.clone());
        }
        local.remove(&root_decl).unwrap_or_default()
    }

    fn lookup_flat_slice<'b>(
        &'b self,
        decl_id: DeclId,
        local: &'b FastHashMap<DeclId, Vec<FlattenedStructField>>,
    ) -> Option<&'b [FlattenedStructField]> {
        if let Some(&(start, len)) = self.flat_spans.get(&decl_id) {
            return Some(&self.flat_pool[start..start + len]);
        }
        local.get(&decl_id).map(Vec::as_slice)
    }

    fn build_single_struct_fields(
        &self,
        decl_id: DeclId,
        local: &FastHashMap<DeclId, Vec<FlattenedStructField>>,
        out: &mut Vec<FlattenedStructField>,
    ) {
        out.clear();
        let Some(entry) = self.entries.get(&decl_id) else {
            return;
        };
        let needs_dedup = entry.fields.len() > 1;
        let mut seen: FastHashMap<SymId, usize> = FastHashMap::default();
        let mut imp_cursor = 0usize;
        for field in entry.fields {
            match field {
                StructField::Typed {
                    local: is_local,
                    name: fname,
                    ty,
                    default,
                    span,
                } => {
                    let ff = FlattenedStructField {
                        owner_decl: decl_id,
                        owner_struct: entry.name,
                        local: *is_local,
                        name: *fname,
                        ty: *ty,
                        default: *default,
                        span: *span,
                        from_import: false,
                    };
                    if needs_dedup {
                        merge_flat_field(&mut seen, out, ff);
                    } else {
                        out.push(ff);
                    }
                }
                StructField::Import { path, .. } if path.len() == 1 => {
                    let slot = entry.import_slots.get(imp_cursor).copied().flatten();
                    imp_cursor += 1;
                    if let Some(imp_decl) = slot
                        && let Some(imp_fields) = self.lookup_flat_slice(imp_decl, local)
                    {
                        for ff in imp_fields {
                            let mut imported = *ff;
                            imported.from_import = true;
                            if needs_dedup {
                                merge_flat_field(&mut seen, out, imported);
                            } else {
                                out.push(imported);
                            }
                        }
                    }
                }
                StructField::Import { .. } => {}
            }
        }
    }
}

fn mark_top_cyclic(frame_cyclic: &mut [bool]) {
    if let Some(top) = frame_cyclic.last_mut() {
        *top = true;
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
        let cyc_b = table.top_by_name().get(&interner.intern("CycB")).copied();
        assert!(cyc_a.is_some() && cyc_b.is_some());
        if let Some(ca) = cyc_a {
            let cyc_names: Vec<&str> = table
                .expand_fields(ca)
                .into_iter()
                .filter_map(|f| interner.resolve(f.name))
                .collect();
            assert_eq!(cyc_names, vec!["b", "a"]);
        }
        if let Some(cb) = cyc_b {
            let cyc_names: Vec<&str> = table
                .expand_fields(cb)
                .into_iter()
                .filter_map(|f| interner.resolve(f.name))
                .collect();
            assert_eq!(cyc_names, vec!["a", "b"]);
        }
    }

    #[test]
    fn unit_struct_table_handles_reverse_chain_and_cyclic_diamond() {
        let src = r#"
struct Rev2 { import Rev1 }
struct Rev1 { import Rev0 }
struct Rev0 { f: int = 7 }
struct DupImp { import Rev0, import Rev0 }
struct CycDiam { import Cyc1, import Cyc2, import Rev0 }
struct Cyc1 { import Cyc2, c1: int = 1 }
struct Cyc2 { import Cyc1, c2: int = 2 }
"#;
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let table = UnitStructTable::from_unit(&parsed.arena, &parsed.top_decls);
        for (sname, want) in [
            ("Rev2", vec!["f"]),
            ("DupImp", vec!["f"]),
            ("CycDiam", vec!["c2", "c1", "f"]),
            ("Cyc1", vec!["c2", "c1"]),
            ("Cyc2", vec!["c1", "c2"]),
        ] {
            let d = table.top_by_name().get(&interner.intern(sname)).copied();
            assert!(d.is_some(), "missing {sname}");
            if let Some(did) = d {
                let got: Vec<&str> = table
                    .expand_fields(did)
                    .into_iter()
                    .filter_map(|f| interner.resolve(f.name))
                    .collect();
                assert_eq!(got, want, "wrong fields for {sname}");
            }
        }
    }
}
