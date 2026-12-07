//! Versioned runtime store schema wrapping [`StoreSchema`] with composite
//! unique indexes and canonical BLAKE3-256 schema hashing (`design/03-06 §6.8`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::store_schema::{StoreColType, StoreSchema};

use super::error::PersistError;

/// Named single-column or composite unique index enforced on every commit and migration.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct UniqueIndexDef {
    /// Unique index identifier.
    pub name: String,
    /// Ordered non-empty list of column names participating in this unique index.
    pub columns: Vec<String>,
}

impl UniqueIndexDef {
    /// Constructs a named unique index over `columns`.
    #[must_use]
    pub fn new(name: impl Into<String>, columns: Vec<String>) -> Self {
        Self {
            name: name.into(),
            columns,
        }
    }
}

/// Versioned schema pinned to a [`crate::persist_store::PersistStore`].
///
/// Combines a validated [`StoreSchema`] with a strictly positive monotonic
/// `version` (`>= 1`), optional composite [`UniqueIndexDef`]s, and a canonical
/// BLAKE3-256 schema digest embedded in snapshots and WAL headers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VersionedSchema {
    version: u64,
    schema: StoreSchema,
    composite_unique_indexes: Vec<UniqueIndexDef>,
    all_unique_indexes: Vec<UniqueIndexDef>,
    schema_hash: [u8; 32],
}

impl VersionedSchema {
    /// Validates and constructs a [`VersionedSchema`] at `version >= 1`.
    pub fn new(
        version: u64,
        schema: StoreSchema,
        mut composite_unique_indexes: Vec<UniqueIndexDef>,
    ) -> Result<Self, PersistError> {
        if version == 0 {
            return Err(PersistError::InvalidSchema {
                detail: "versioned store schema version must be >= 1".to_owned(),
            });
        }
        validate_key_col_types(&schema)?;
        composite_unique_indexes.sort_by(|a, b| a.name.cmp(&b.name));
        validate_composite_indexes(&schema, &composite_unique_indexes)?;

        let all_unique_indexes = build_all_unique_indexes(&schema, &composite_unique_indexes);
        let schema_hash =
            compute_versioned_schema_hash(version, &schema, &composite_unique_indexes);

        Ok(Self {
            version,
            schema,
            composite_unique_indexes,
            all_unique_indexes,
            schema_hash,
        })
    }

    /// Monotonic schema version (`>= 1`).
    #[must_use]
    pub const fn version(&self) -> u64 {
        self.version
    }

    /// Underlying declarative [`StoreSchema`].
    #[must_use]
    pub const fn schema(&self) -> &StoreSchema {
        &self.schema
    }

    /// Sorted composite unique index declarations.
    #[must_use]
    pub fn composite_unique_indexes(&self) -> &[UniqueIndexDef] {
        &self.composite_unique_indexes
    }

    /// Unified list of all enforced unique indexes (single-column + composite).
    #[must_use]
    pub fn all_unique_indexes(&self) -> &[UniqueIndexDef] {
        &self.all_unique_indexes
    }

    /// Canonical BLAKE3-256 hash covering version, kind, commit strength, columns, and unique indexes.
    #[must_use]
    pub const fn schema_hash(&self) -> [u8; 32] {
        self.schema_hash
    }
}

fn validate_key_col_types(schema: &StoreSchema) -> Result<(), PersistError> {
    for (name, col) in schema.columns() {
        if (col.primary_key || col.unique) && matches!(col.col_type, StoreColType::F64) {
            return Err(PersistError::InvalidSchema {
                detail: format!(
                    "key/unique column `{name}` cannot use NaN-capable floating-point type `F64`"
                ),
            });
        }
        if matches!(
            col.col_type,
            StoreColType::Utf8String { max_len: Some(0) }
                | StoreColType::Bytes { max_len: Some(0) }
        ) {
            return Err(PersistError::InvalidSchema {
                detail: format!("column `{name}` width limit must be >= 1"),
            });
        }
    }
    Ok(())
}

fn validate_composite_indexes(
    schema: &StoreSchema,
    indexes: &[UniqueIndexDef],
) -> Result<(), PersistError> {
    let mut seen_names = BTreeSet::new();
    for idx in indexes {
        if idx.name.trim().is_empty() {
            return Err(PersistError::InvalidSchema {
                detail: "composite unique index name cannot be empty".to_owned(),
            });
        }
        if !seen_names.insert(idx.name.as_str()) {
            return Err(PersistError::InvalidSchema {
                detail: format!("duplicate composite unique index `{}`", idx.name),
            });
        }
        if idx.columns.is_empty() {
            return Err(PersistError::InvalidSchema {
                detail: format!(
                    "composite unique index `{}` must have >= 1 column",
                    idx.name
                ),
            });
        }
        let mut seen_cols = BTreeSet::new();
        for col_name in &idx.columns {
            if !seen_cols.insert(col_name.as_str()) {
                return Err(PersistError::InvalidSchema {
                    detail: format!(
                        "composite unique index `{}` repeats column `{col_name}`",
                        idx.name
                    ),
                });
            }
            let Some(col) = schema.columns().get(col_name) else {
                return Err(PersistError::InvalidSchema {
                    detail: format!(
                        "composite unique index `{}` references unknown column `{col_name}`",
                        idx.name
                    ),
                });
            };
            if matches!(col.col_type, StoreColType::F64) {
                return Err(PersistError::InvalidSchema {
                    detail: format!(
                        "composite unique index `{}` column `{col_name}` cannot be `F64`",
                        idx.name
                    ),
                });
            }
        }
    }
    Ok(())
}

fn build_all_unique_indexes(
    schema: &StoreSchema,
    composites: &[UniqueIndexDef],
) -> Vec<UniqueIndexDef> {
    let pk = schema.primary_key_cols();
    let pk_already_unique = pk.len() == 1 && schema.unique_cols().iter().any(|col| col == &pk[0]);
    let add_pk = usize::from(!pk.is_empty() && !pk_already_unique);
    let mut all = Vec::with_capacity(add_pk + schema.unique_cols().len() + composites.len());
    if add_pk == 1 {
        all.push(UniqueIndexDef {
            name: "pk".to_owned(),
            columns: pk.to_vec(),
        });
    }
    for col in schema.unique_cols() {
        all.push(UniqueIndexDef {
            name: format!("col:{col}"),
            columns: vec![col.clone()],
        });
    }
    for idx in composites {
        all.push(idx.clone());
    }
    all
}

fn compute_versioned_schema_hash(
    version: u64,
    schema: &StoreSchema,
    composites: &[UniqueIndexDef],
) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ZEDPSCH1");
    hasher.update(&version.to_le_bytes());
    hasher.update(&(schema.name().len() as u32).to_le_bytes());
    hasher.update(schema.name().as_bytes());
    hasher.update(&schema.fingerprint().to_le_bytes());
    hasher.update(&[match schema.commit_strength() {
        crate::port_types::CommitStrength::Raw => 0,
        crate::port_types::CommitStrength::Idempotent => 1,
        crate::port_types::CommitStrength::Transactional => 2,
    }]);
    hasher.update(&(composites.len() as u32).to_le_bytes());
    for idx in composites {
        hasher.update(&(idx.name.len() as u32).to_le_bytes());
        hasher.update(idx.name.as_bytes());
        hasher.update(&(idx.columns.len() as u32).to_le_bytes());
        for col in &idx.columns {
            hasher.update(&(col.len() as u32).to_le_bytes());
            hasher.update(col.as_bytes());
        }
    }
    *hasher.finalize().as_bytes()
}
