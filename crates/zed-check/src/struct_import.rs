//! Strictly iterative, cycle-safe `StructField::Import` structural flattening
//! shared across `@erased`, `callLocation`, and `taint` passes (`design/04-01 §4.2`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, ExprId, StructField, TypeId};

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

enum ExpandFrame {
    Enter { name: SymId, from_import: bool },
    Emit(FlattenedStructField),
    Exit(SymId),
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

    /// Iteratively expands `StructField::Import` chains for `root_name` in
    /// declaration order, guarding cycles and diamonds while allowing direct
    /// fields on `root_name` to shadow imported fields of the same name.
    #[must_use]
    pub(crate) fn expand_fields(&self, root_name: SymId) -> Vec<FlattenedStructField> {
        let Some(root_entry) = self.entries.get(&root_name) else {
            return Vec::new();
        };
        let direct_names: FastHashSet<SymId> = root_entry
            .fields
            .iter()
            .filter_map(|f| match f {
                StructField::Typed { name, .. } => Some(*name),
                StructField::Import { .. } => None,
            })
            .collect();

        let mut active: FastHashSet<SymId> = FastHashSet::default();
        let mut visited_imports: FastHashSet<SymId> = FastHashSet::default();
        let mut emitted: FastHashSet<SymId> = FastHashSet::default();
        let mut stack = vec![ExpandFrame::Enter {
            name: root_name,
            from_import: false,
        }];
        let mut out = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                ExpandFrame::Enter { name, from_import } => {
                    if !active.insert(name) {
                        continue;
                    }
                    if from_import && !visited_imports.insert(name) {
                        active.remove(&name);
                        continue;
                    }
                    stack.push(ExpandFrame::Exit(name));
                    if let Some(entry) = self.entries.get(&name) {
                        for field in entry.fields.iter().rev() {
                            match field {
                                StructField::Typed {
                                    local,
                                    name: fname,
                                    ty,
                                    default,
                                    span,
                                } => stack.push(ExpandFrame::Emit(FlattenedStructField {
                                    owner_struct: name,
                                    local: *local,
                                    name: *fname,
                                    ty: *ty,
                                    default: *default,
                                    span: *span,
                                    from_import,
                                })),
                                StructField::Import { path, .. } => {
                                    if path.len() == 1 && self.entries.contains_key(&path[0]) {
                                        stack.push(ExpandFrame::Enter {
                                            name: path[0],
                                            from_import: true,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
                ExpandFrame::Emit(ff) => {
                    if ff.from_import && direct_names.contains(&ff.name) {
                        continue;
                    }
                    if emitted.insert(ff.name) {
                        out.push(ff);
                    }
                }
                ExpandFrame::Exit(name) => {
                    active.remove(&name);
                }
            }
        }
        out
    }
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
        let names: Vec<&str> = table
            .expand_fields(combined)
            .into_iter()
            .filter_map(|f| interner.resolve(f.name))
            .collect();
        assert_eq!(names, vec!["sec", "dup", "extra", "base_v"]);

        let cyc_a = interner.intern("CycA");
        let cyc_names: Vec<&str> = table
            .expand_fields(cyc_a)
            .into_iter()
            .filter_map(|f| interner.resolve(f.name))
            .collect();
        assert_eq!(cyc_names, vec!["b", "a"]);
    }
}
