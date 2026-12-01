//! Canonical structural record types (`{ f1: T1, ... }`), open/closed width
//! subtyping, set-theoretic intersection, iterative field projection, and
//! functional `with`-update type algebra.

use std::cmp::Ordering;

use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
pub use crate::record_ops::{
    record_field_type, record_fields, record_with_field, record_with_fields,
};

/// A single canonical field entry inside a [`RecordType`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RecordField {
    /// Interned field name (`SymId`).
    pub name: SymId,
    /// Non-empty field value type.
    pub ty: TypeId,
}

/// Canonical structural record type (`open` = `{ f: T, ... }`, closed = `{| f: T, ... |}`).
///
/// Invariants maintained by [`TypeArena::record`] and [`TypeArena::closed_record`]:
/// - `fields` are strictly sorted by `name` with no duplicate field names.
/// - No field has type `TypeArena::never` (empty-field records collapse to `never`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RecordType {
    /// Sorted canonical field entries.
    pub fields: Box<[RecordField]>,
    /// `true` for open width-subtyped records (`{ x: int }`), `false` for exact closed records.
    pub open: bool,
}

impl RecordType {
    /// Looks up `name` in `O(log k)` via binary search.
    #[must_use]
    pub fn field(&self, name: SymId) -> Option<TypeId> {
        self.fields
            .binary_search_by_key(&name, |f| f.name)
            .ok()
            .map(|idx| self.fields[idx].ty)
    }

    /// Returns `true` when this node is the universal open record `{..}`.
    #[must_use]
    pub fn is_any_struct(&self) -> bool {
        self.open && self.fields.is_empty()
    }
}

impl TypeArena {
    /// Interns an open structural record type `{ f1: T1, ... }` (width-subtyped).
    ///
    /// Duplicate field names are intersected; any `never` field collapses the
    /// entire record to `self.never`.
    pub fn record(&mut self, fields: impl IntoIterator<Item = (SymId, TypeId)>) -> TypeId {
        self.intern_record_vec(fields.into_iter().collect(), true)
    }

    /// Interns an exact closed structural record type `{| f1: T1, ... |}`.
    ///
    /// Duplicate field names are intersected; any `never` field collapses the
    /// entire record to `self.never`.
    pub fn closed_record(&mut self, fields: impl IntoIterator<Item = (SymId, TypeId)>) -> TypeId {
        self.intern_record_vec(fields.into_iter().collect(), false)
    }

    fn intern_record_vec(&mut self, mut raw: Vec<(SymId, TypeId)>, open: bool) -> TypeId {
        if raw.is_empty() {
            return if open {
                self.any_struct
            } else {
                self.intern_raw(TypeNode::Record(RecordType {
                    fields: Box::new([]),
                    open: false,
                }))
            };
        }
        let Some(canon) = normalize_record_fields(self, &mut raw) else {
            return self.never;
        };
        self.intern_raw(TypeNode::Record(RecordType {
            fields: canon,
            open,
        }))
    }
}

/// Sorts `raw` by `SymId`, intersects duplicate field names, and rejects `never`.
pub(crate) fn normalize_record_fields(
    arena: &mut TypeArena,
    raw: &mut [(SymId, TypeId)],
) -> Option<Box<[RecordField]>> {
    raw.sort_unstable_by_key(|(name, _)| *name);
    let mut out: Vec<RecordField> = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        let name = raw[i].0;
        let mut ty = raw[i].1;
        if ty == arena.never {
            return None;
        }
        let mut j = i + 1;
        if j < raw.len() && raw[j].0 == name {
            let mut parts = vec![ty];
            while j < raw.len() && raw[j].0 == name {
                if raw[j].1 == arena.never {
                    return None;
                }
                parts.push(raw[j].1);
                j += 1;
            }
            ty = arena.inter(parts);
            if ty == arena.never {
                return None;
            }
        }
        out.push(RecordField { name, ty });
        i = j;
    }
    Some(out.into_boxed_slice())
}

/// Exact set-theoretic intersection of a non-empty list of positive records.
///
/// Flattens all fields into a single buffer and normalizes in one pass
/// (`O(F log F)` time and `O(F)` heap bytes on `F` total fields instead of
/// `O(k * F)` left-fold copying).
/// Returns `None` when the intersection is provably empty (mismatched closed
/// field sets, open record requiring a field absent from a closed record, or a
/// field intersection collapsing to `never`).
pub(crate) fn intersect_records(
    arena: &mut TypeArena,
    records: &[RecordType],
) -> Option<RecordType> {
    if records.is_empty() {
        return None;
    }
    if records.len() == 1 {
        return Some(records[0].clone());
    }
    if records.len() == 2 {
        return intersect_two_records(arena, &records[0], &records[1]);
    }
    let closed_ref = records.iter().find(|r| !r.open);
    let total_fields: usize = records.iter().map(|r| r.fields.len()).sum();
    let mut raw: Vec<(SymId, TypeId)> = Vec::with_capacity(total_fields);
    if let Some(cref) = closed_ref {
        for r in records {
            if !r.open && r.fields.len() != cref.fields.len() {
                return None;
            }
            for f in &r.fields {
                cref.field(f.name)?;
                raw.push((f.name, f.ty));
            }
        }
    } else {
        for r in records {
            raw.extend(r.fields.iter().map(|f| (f.name, f.ty)));
        }
    }
    let fields = if raw.is_empty() {
        Box::new([])
    } else {
        normalize_record_fields(arena, &mut raw)?
    };
    Some(RecordType {
        fields,
        open: closed_ref.is_none(),
    })
}

fn intersect_two_records(
    arena: &mut TypeArena,
    lhs: &RecordType,
    rhs: &RecordType,
) -> Option<RecordType> {
    let out_open = lhs.open && rhs.open;
    let mut out: Vec<RecordField> = Vec::with_capacity(lhs.fields.len().max(rhs.fields.len()));
    let (mut i, mut j) = (0usize, 0usize);
    while i < lhs.fields.len() && j < rhs.fields.len() {
        let lf = lhs.fields[i];
        let rf = rhs.fields[j];
        match lf.name.cmp(&rf.name) {
            Ordering::Equal => {
                let ty = arena.inter([lf.ty, rf.ty]);
                if ty == arena.never {
                    return None;
                }
                out.push(RecordField { name: lf.name, ty });
                i += 1;
                j += 1;
            }
            Ordering::Less => {
                if !rhs.open {
                    return None;
                }
                out.push(lf);
                i += 1;
            }
            Ordering::Greater => {
                if !lhs.open {
                    return None;
                }
                out.push(rf);
                j += 1;
            }
        }
    }
    while i < lhs.fields.len() {
        if !rhs.open {
            return None;
        }
        out.push(lhs.fields[i]);
        i += 1;
    }
    while j < rhs.fields.len() {
        if !lhs.open {
            return None;
        }
        out.push(rhs.fields[j]);
        j += 1;
    }
    Some(RecordType {
        fields: out.into_boxed_slice(),
        open: out_open,
    })
}
