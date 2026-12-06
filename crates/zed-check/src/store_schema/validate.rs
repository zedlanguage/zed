//! Compile-time pinned `store(...)` schema validator and canonical fingerprint
//! computation (`design/03-06 §6.8`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{KeyValidity, TypeArena};

use super::E_STORE_SCHEMA_INVALID;
use super::types::{
    StoreColumnSpec, StoreFieldType, UniqueIndexSpec, ValidatedStoreSchema, VersionedStoreSchema,
    splitmix64, sym_name,
};

const LIVE_URI_PREFIXES: &[&str] = &[
    "postgres://",
    "postgresql://",
    "mysql://",
    "sqlite://",
    "redis://",
    "mongodb://",
    "http://",
    "https://",
    "ws://",
    "wss://",
    "tcp://",
];

/// Validates a compile-time pinned [`VersionedStoreSchema`] in `O(|cols| + |indexes|)`
/// time, enforcing primary-key presence, `NOT NULL` primary keys, unique names,
/// positive width bounds, valid key types (rejecting `NaN`-capable floats and
/// `Fn`-bearing key types), and valid composite unique indexes.
pub fn validate_store_schema(
    schema: &VersionedStoreSchema,
    arena: &TypeArena,
    interner: &Interner,
) -> Result<ValidatedStoreSchema, Vec<DiagDoc>> {
    let mut diags = Vec::new();
    let sname = sym_name(interner, schema.name);
    validate_schema_header(schema, sname, &mut diags);

    let (col_index, pk_indices, unique_col_indices) =
        validate_columns(schema, sname, arena, interner, &mut diags);
    let idx_index = validate_unique_indexes(schema, sname, &col_index, arena, interner, &mut diags);

    if !diags.is_empty() {
        return Err(diags);
    }

    let fingerprint = compute_schema_fingerprint(schema, interner);
    Ok(ValidatedStoreSchema {
        raw: schema.clone(),
        col_index,
        idx_index,
        pk_indices,
        unique_col_indices,
        fingerprint,
    })
}

fn validate_schema_header(schema: &VersionedStoreSchema, sname: &str, diags: &mut Vec<DiagDoc>) {
    if sname.trim().is_empty() {
        diags.push(DiagDoc::error(
            E_STORE_SCHEMA_INVALID,
            schema.span,
            "store schema name must not be empty",
        ));
    }
    if schema.version == 0 {
        diags.push(DiagDoc::error(
            E_STORE_SCHEMA_INVALID,
            schema.span,
            format!("store schema `{sname}` version must be >= 1"),
        ));
    }
    let artifact = schema.schema_artifact.trim();
    if artifact.is_empty() {
        diags.push(DiagDoc::error(
            E_STORE_SCHEMA_INVALID,
            schema.span,
            format!("store schema `{sname}` must reference a compile-time pinned schema artifact"),
        ));
    } else {
        let lower = artifact.to_ascii_lowercase();
        if LIVE_URI_PREFIXES.iter().any(|p| lower.starts_with(p)) {
            diags.push(
                DiagDoc::error(
                    E_STORE_SCHEMA_INVALID,
                    schema.span,
                    format!(
                        "store schema `{sname}` artifact `{artifact}` appears to be a live database URI"
                    ),
                )
                .with_note("pin a local schema artifact file at compile time rather than querying a live database (`design/03-06 §6.8`)"),
            );
        }
    }
}

fn validate_columns(
    schema: &VersionedStoreSchema,
    sname: &str,
    arena: &TypeArena,
    interner: &Interner,
    diags: &mut Vec<DiagDoc>,
) -> (FastHashMap<SymId, usize>, Vec<usize>, Vec<usize>) {
    let mut col_index =
        FastHashMap::with_capacity_and_hasher(schema.columns.len(), Default::default());
    let mut pk_indices = Vec::with_capacity(1);
    let mut unique_col_indices = Vec::with_capacity(schema.columns.len() / 4);

    for (idx, col) in schema.columns.iter().enumerate() {
        let cname = sym_name(interner, col.name);
        if cname.trim().is_empty() {
            diags.push(DiagDoc::error(
                E_STORE_SCHEMA_INVALID,
                col.span,
                format!("empty column name in store schema `{sname}`"),
            ));
            continue;
        }
        if col_index.insert(col.name, idx).is_some() {
            diags.push(DiagDoc::error(
                E_STORE_SCHEMA_INVALID,
                col.span,
                format!("duplicate column `{cname}` in store schema `{sname}`"),
            ));
            continue;
        }
        validate_column_width(col, cname, diags);
        if col.primary_key {
            if col.nullable {
                diags.push(DiagDoc::error(
                    E_STORE_SCHEMA_INVALID,
                    col.span,
                    format!("primary key column `{cname}` in `{sname}` must be NOT NULL"),
                ));
            }
            validate_key_col_type(col.field_type, cname, "primary key", col.span, arena, diags);
            pk_indices.push(idx);
        }
        if col.unique {
            validate_key_col_type(
                col.field_type,
                cname,
                "unique column",
                col.span,
                arena,
                diags,
            );
            unique_col_indices.push(idx);
        }
    }

    if pk_indices.is_empty() {
        diags.push(DiagDoc::error(
            E_STORE_SCHEMA_INVALID,
            schema.span,
            format!("store schema `{sname}` must declare at least one non-null primary key column"),
        ));
    }

    (col_index, pk_indices, unique_col_indices)
}

fn validate_column_width(col: &StoreColumnSpec, cname: &str, diags: &mut Vec<DiagDoc>) {
    match col.field_type {
        StoreFieldType::Utf8String { max_len: Some(0) }
        | StoreFieldType::Bytes { max_len: Some(0) } => {
            diags.push(DiagDoc::error(
                E_STORE_SCHEMA_INVALID,
                col.span,
                format!("column `{cname}` declares zero maximum length; width must be >= 1"),
            ));
        }
        _ => {}
    }
}

fn validate_key_col_type(
    field_type: StoreFieldType,
    col_name: &str,
    role: &str,
    span: Span,
    arena: &TypeArena,
    diags: &mut Vec<DiagDoc>,
) {
    match field_type.key_validity(arena) {
        KeyValidity::Valid => {}
        KeyValidity::MayContainNan(kind) => {
            diags.push(
                DiagDoc::error(
                    E_STORE_SCHEMA_INVALID,
                    span,
                    format!(
                        "{role} column `{col_name}` has NaN-capable floating-point type `{kind:?}`"
                    ),
                )
                .with_note(
                    "store keys and unique indexes require total canonical equality without IEEE NaN",
                ),
            );
        }
        KeyValidity::ContainsFunction => {
            diags.push(
                DiagDoc::error(
                    E_STORE_SCHEMA_INVALID,
                    span,
                    format!("{role} column `{col_name}` contains a non-keyable function/open type"),
                )
                .with_note("store keys and unique indexes must admit deterministic total equality"),
            );
        }
    }
}

fn validate_unique_indexes(
    schema: &VersionedStoreSchema,
    sname: &str,
    col_index: &FastHashMap<SymId, usize>,
    arena: &TypeArena,
    interner: &Interner,
    diags: &mut Vec<DiagDoc>,
) -> FastHashMap<SymId, usize> {
    let mut idx_index =
        FastHashMap::with_capacity_and_hasher(schema.unique_indexes.len(), Default::default());
    for (pos, idx) in schema.unique_indexes.iter().enumerate() {
        let iname = sym_name(interner, idx.name);
        if iname.trim().is_empty() {
            diags.push(DiagDoc::error(
                E_STORE_SCHEMA_INVALID,
                idx.span,
                format!("unique index name in `{sname}` must not be empty"),
            ));
            continue;
        }
        if idx_index.insert(idx.name, pos).is_some() {
            diags.push(DiagDoc::error(
                E_STORE_SCHEMA_INVALID,
                idx.span,
                format!("duplicate unique index `{iname}` in store schema `{sname}`"),
            ));
            continue;
        }
        validate_single_unique_index(schema, idx, iname, col_index, arena, interner, diags);
    }
    idx_index
}

fn validate_single_unique_index(
    schema: &VersionedStoreSchema,
    idx: &UniqueIndexSpec,
    iname: &str,
    col_index: &FastHashMap<SymId, usize>,
    arena: &TypeArena,
    interner: &Interner,
    diags: &mut Vec<DiagDoc>,
) {
    if idx.columns.is_empty() {
        diags.push(DiagDoc::error(
            E_STORE_SCHEMA_INVALID,
            idx.span,
            format!("unique index `{iname}` must reference at least one column"),
        ));
        return;
    }
    let mut seen_cols = FastHashSet::default();
    for &col_sym in &idx.columns {
        let cname = sym_name(interner, col_sym);
        if !seen_cols.insert(col_sym) {
            diags.push(DiagDoc::error(
                E_STORE_SCHEMA_INVALID,
                idx.span,
                format!("unique index `{iname}` lists column `{cname}` more than once"),
            ));
            continue;
        }
        match col_index.get(&col_sym).and_then(|&i| schema.columns.get(i)) {
            Some(col) => validate_key_col_type(
                col.field_type,
                cname,
                "unique index",
                idx.span,
                arena,
                diags,
            ),
            None => diags.push(DiagDoc::error(
                E_STORE_SCHEMA_INVALID,
                idx.span,
                format!("unique index `{iname}` references unknown column `{cname}`"),
            )),
        }
    }
}

fn compute_schema_fingerprint(schema: &VersionedStoreSchema, interner: &Interner) -> u64 {
    let mut h = splitmix64(schema.kind.fingerprint_seed() ^ schema.version);
    let mut col_order: Vec<(&str, &StoreColumnSpec)> = Vec::with_capacity(schema.columns.len());
    for c in &schema.columns {
        col_order.push((sym_name(interner, c.name), c));
    }
    col_order.sort_unstable_by(|a, b| a.0.cmp(b.0));

    for (name, col) in col_order {
        h = hash_str(h, name);
        let flags = u64::from(col.nullable)
            | (u64::from(col.has_default) << 1)
            | (u64::from(col.primary_key) << 2)
            | (u64::from(col.unique) << 3);
        h = splitmix64(h ^ col.field_type.discriminant_tag() ^ (flags << 48));
    }

    let mut idx_order: Vec<(&str, &UniqueIndexSpec)> =
        Vec::with_capacity(schema.unique_indexes.len());
    for idx in &schema.unique_indexes {
        idx_order.push((sym_name(interner, idx.name), idx));
    }
    idx_order.sort_unstable_by(|a, b| a.0.cmp(b.0));

    for (name, idx) in idx_order {
        h = hash_str(h ^ 0xA5A5_5A5A, name);
        for &col in &idx.columns {
            h = hash_str(h, sym_name(interner, col));
        }
    }
    h
}

fn hash_str(mut h: u64, s: &str) -> u64 {
    h = splitmix64(h ^ (s.len() as u64));
    for &b in s.as_bytes() {
        h = splitmix64(h ^ u64::from(b));
    }
    h
}
