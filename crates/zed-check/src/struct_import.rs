//! Strictly iterative, cycle-safe `StructField::Import` structural flattening
//! shared across `@erased`, `callLocation`, and `taint` passes (`design/04-01 §4.2`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, CallArg, Decl, DeclId, ExprId, Param, StructField, TypeId};

/// Single flattened `struct` field after iterative `StructField::Import` expansion.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FlattenedStructField {
    /// Struct declaration that directly owns this typed field and its default.
    pub(crate) owner_struct: SymId,
    /// Whether declared `local`.
    pub(crate) local: bool,
    /// Field identifier.
    pub(crate) name: SymId,
    /// Field AST type.
    pub(crate) ty: TypeId,
    /// Optional default initializer expression owned by `owner_struct`.
    pub(crate) default: Option<ExprId>,
    /// Source span of the field declaration.
    pub(crate) span: Span,
    /// `true` iff inherited transitively through `StructField::Import`.
    pub(crate) from_import: bool,
}

struct StructEntry<'a> {
    annots: Vec<Annot>,
    fields: &'a [StructField],
}

/// Unit-wide index of top-level `Decl::Struct` declarations supporting
/// iterative, cycle-safe `O(V + E)` structural import expansion.
pub(crate) struct UnitStructTable<'a> {
    entries: FastHashMap<SymId, StructEntry<'a>>,
}

impl<'a> UnitStructTable<'a> {
    /// Indexes every top-level `Decl::Struct` declaration in `top_decls`.
    #[must_use]
    pub(crate) fn from_top_decls(ast: &'a AstArena, top_decls: &[DeclId]) -> Self {
        let mut entries = FastHashMap::default();
        for &raw_id in top_decls {
            let mut annots = Vec::new();
            let mut cur = raw_id;
            while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(cur) {
                annots.extend(a.iter().cloned());
                cur = *decl;
            }
            if let Some(Decl::Struct { name, fields, .. }) = ast.decl(cur) {
                entries.insert(*name, StructEntry { annots, fields });
            }
        }
        Self { entries }
    }

    /// Returns the leading annotations attached to `struct_name`, if declared.
    #[must_use]
    pub(crate) fn annots(&self, struct_name: SymId) -> &[Annot] {
        self.entries
            .get(&struct_name)
            .map_or(&[][..], |e| e.annots.as_slice())
    }

    /// Returns direct single-segment `StructField::Import` targets declared on
    /// `struct_name` that resolve to a struct in this table.
    #[must_use]
    pub(crate) fn direct_imports(&self, struct_name: SymId) -> Vec<SymId> {
        let Some(entry) = self.entries.get(&struct_name) else {
            return Vec::new();
        };
        entry
            .fields
            .iter()
            .filter_map(|f| match f {
                StructField::Import { path, .. }
                    if path.len() == 1 && self.entries.contains_key(&path[0]) =>
                {
                    Some(path[0])
                }
                _ => None,
            })
            .collect()
    }

    /// Iteratively expands `StructField::Import` chains for `root_name` in
    /// canonical first-seen declaration order (`record.rs:313-339, 378`),
    /// resolving each imported struct's own direct overrides before merging into
    /// its importer while guarding cycles and diamonds.
    #[must_use]
    pub(crate) fn expand_fields(&self, root_name: SymId) -> Vec<FlattenedStructField> {
        if !self.entries.contains_key(&root_name) {
            return Vec::new();
        }
        let mut resolved: FastHashMap<SymId, Vec<FlattenedStructField>> = FastHashMap::default();
        let mut active: FastHashSet<SymId> = FastHashSet::default();
        let mut work = vec![(root_name, false)];

        while let Some((name, ready)) = work.pop() {
            if resolved.contains_key(&name) {
                continue;
            }
            if !ready {
                if !active.insert(name) {
                    continue;
                }
                work.push((name, true));
                if let Some(entry) = self.entries.get(&name) {
                    for field in entry.fields.iter().rev() {
                        if let StructField::Import { path, .. } = field
                            && path.len() == 1
                        {
                            let imp = path[0];
                            if self.entries.contains_key(&imp)
                                && !resolved.contains_key(&imp)
                                && !active.contains(&imp)
                            {
                                work.push((imp, false));
                            }
                        }
                    }
                }
                continue;
            }
            active.remove(&name);
            let flat = self.build_single_struct_fields(name, &resolved);
            resolved.insert(name, flat);
        }
        resolved.remove(&root_name).unwrap_or_default()
    }

    fn build_single_struct_fields(
        &self,
        name: SymId,
        resolved: &FastHashMap<SymId, Vec<FlattenedStructField>>,
    ) -> Vec<FlattenedStructField> {
        let mut seen: FastHashMap<SymId, usize> = FastHashMap::default();
        let mut out: Vec<FlattenedStructField> = Vec::new();
        let Some(entry) = self.entries.get(&name) else {
            return out;
        };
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
                        owner_struct: name,
                        local: *local,
                        name: *fname,
                        ty: *ty,
                        default: *default,
                        span: *span,
                        from_import: false,
                    },
                ),
                StructField::Import { path, .. } => {
                    if path.len() == 1
                        && let Some(imp_fields) = resolved.get(&path[0])
                    {
                        for ff in imp_fields {
                            let mut imported = *ff;
                            imported.from_import = true;
                            merge_flat_field(&mut seen, &mut out, imported);
                        }
                    }
                }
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
            existing.owner_struct = ff.owner_struct;
        }
    } else {
        seen.insert(ff.name, out.len());
        out.push(ff);
    }
}

/// Assigns explicit `args` to `params` using canonical named-before-positional
/// slot matching (`crate::calls::assign_arg_slots`): labeled arguments bind
/// their named parameter first, and unlabeled arguments fill remaining unbound
/// parameter slots left-to-right in `O(P + A)`.
#[must_use]
pub(crate) fn assign_param_call_args<'a>(
    params: &[Param],
    args: &'a [CallArg],
) -> Vec<Option<&'a CallArg>> {
    let mut slots: Vec<Option<&'a CallArg>> = vec![None; params.len()];
    if args.iter().any(|a| a.label.is_some()) {
        let mut by_name: FastHashMap<SymId, usize> = FastHashMap::default();
        for (idx, p) in params.iter().enumerate() {
            by_name.entry(p.name).or_insert(idx);
        }
        for arg in args {
            if let Some(lbl) = arg.label
                && let Some(&idx) = by_name.get(&lbl)
                && slots[idx].is_none()
            {
                slots[idx] = Some(arg);
            }
        }
    }
    let mut next_free = 0usize;
    for arg in args {
        if arg.label.is_some() {
            continue;
        }
        while next_free < slots.len() && slots[next_free].is_some() {
            next_free += 1;
        }
        if next_free < slots.len() {
            slots[next_free] = Some(arg);
            next_free += 1;
        }
    }
    slots
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::parse_module;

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
"#;
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let table = UnitStructTable::from_top_decls(&parsed.arena, &parsed.top_decls);

        let missing = interner.intern("NoSuchStruct");
        assert!(table.annots(missing).is_empty());
        assert!(table.expand_fields(missing).is_empty());

        let base = interner.intern("Base");
        assert_eq!(table.annots(base).len(), 1);

        let combined = interner.intern("Combined");
        let combined_fields = table.expand_fields(combined);
        let names: Vec<&str> = combined_fields
            .iter()
            .filter_map(|f| interner.resolve(f.name))
            .collect();
        assert_eq!(names, vec!["sec", "base_v", "dup", "extra"]);
        assert_eq!(combined_fields[1].owner_struct, combined);
        assert!(!combined_fields[1].from_import);

        let cyc_a = interner.intern("CycA");
        let cyc_names: Vec<&str> = table
            .expand_fields(cyc_a)
            .into_iter()
            .filter_map(|f| interner.resolve(f.name))
            .collect();
        assert_eq!(cyc_names, vec!["b", "a"]);
    }
}
