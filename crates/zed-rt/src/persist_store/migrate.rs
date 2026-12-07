//! Transactional all-or-nothing runtime schema migration runner for
//! [`crate::persist_store::PersistStore`] (`design/03-06 §6.8`, `R7-03b/persist-store`).
//!
//! Refuses silent field drops, silent type narrowings, silent `NULL -> NOT NULL`
//! tightenings, and silent unique-index collisions before touching live data or
//! persisted snapshots.

#![forbid(unsafe_code)]

use crate::store_schema::{StoreColType, StoreRow, StoreValue};

use super::error::PersistError;
use super::migrate_checks::{
    IndexedRuntimePlan, check_evolution_headers, check_evolution_safety, index_runtime_plan,
};
use super::schema::VersionedSchema;
use super::table::VersionedTable;

/// Deterministic value transformation executed on existing rows during migration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValueTransform {
    /// Preserve the existing value verbatim (e.g. type widening `Int32 -> Int64`).
    Identity,
    /// Replace `StoreValue::Null` (or missing column) with `fallback`.
    CoalesceNull {
        /// Non-null replacement value.
        fallback: StoreValue,
    },
    /// Convert `StoreValue::Int(n)` into its canonical decimal `StoreValue::Utf8`.
    IntToUtf8,
    /// Convert `StoreValue::Bool(b)` into `StoreValue::Int(0 | 1)`.
    BoolToInt,
    /// Explicit narrowing: truncate UTF-8 strings to at most `max_chars` Unicode scalars.
    TruncateUtf8 {
        /// Maximum retained Unicode scalar count.
        max_chars: u32,
    },
    /// Explicit narrowing: clamp 64-bit integer to signed 32-bit range (`i32::MIN..=i32::MAX`).
    ClampInt32,
}

impl ValueTransform {
    /// Applies this transformation deterministically to an optional source value.
    pub fn apply(&self, input: Option<&StoreValue>) -> Result<StoreValue, PersistError> {
        match self {
            Self::Identity => Ok(input.cloned().unwrap_or(StoreValue::Null)),
            Self::CoalesceNull { fallback } => match input {
                None | Some(StoreValue::Null) => Ok(fallback.clone()),
                Some(v) => Ok(v.clone()),
            },
            Self::IntToUtf8 => match input {
                Some(StoreValue::Int(n)) => Ok(StoreValue::Utf8(n.to_string())),
                Some(StoreValue::Null) | None => Ok(StoreValue::Null),
                other => Err(PersistError::MigrationRejected {
                    detail: format!("IntToUtf8 expected Int or Null, found {other:?}"),
                }),
            },
            Self::BoolToInt => match input {
                Some(StoreValue::Bool(b)) => Ok(StoreValue::Int(i64::from(*b))),
                Some(StoreValue::Null) | None => Ok(StoreValue::Null),
                other => Err(PersistError::MigrationRejected {
                    detail: format!("BoolToInt expected Bool or Null, found {other:?}"),
                }),
            },
            Self::TruncateUtf8 { max_chars } => match input {
                Some(StoreValue::Utf8(s)) => {
                    let truncated: String = s.chars().take(*max_chars as usize).collect();
                    Ok(StoreValue::Utf8(truncated))
                }
                Some(StoreValue::Null) | None => Ok(StoreValue::Null),
                other => Err(PersistError::MigrationRejected {
                    detail: format!("TruncateUtf8 expected Utf8 or Null, found {other:?}"),
                }),
            },
            Self::ClampInt32 => match input {
                Some(StoreValue::Int(n)) => {
                    let clamped = (*n).clamp(i64::from(i32::MIN), i64::from(i32::MAX));
                    Ok(StoreValue::Int(clamped))
                }
                Some(StoreValue::Null) | None => Ok(StoreValue::Null),
                other => Err(PersistError::MigrationRejected {
                    detail: format!("ClampInt32 expected Int or Null, found {other:?}"),
                }),
            },
        }
    }
}

/// Explicit runtime step authorizing and describing how rows transform during migration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RuntimeMigrationStep {
    /// Rename column `from` to `to` (preserving values).
    RenameColumn {
        /// Source column name.
        from: String,
        /// Target column name.
        to: String,
    },
    /// Populate a newly added required column with `default_value`.
    BackfillColumn {
        /// Target column name.
        to: String,
        /// Backfilled value written to all existing rows.
        default_value: StoreValue,
    },
    /// Convert column `from` into `to` via deterministic [`ValueTransform`].
    ConvertColumn {
        /// Source column name.
        from: String,
        /// Target column name.
        to: String,
        /// Value conversion rule.
        transform: ValueTransform,
    },
    /// Explicitly drop `column`, optionally copying its old value into `archive_into`.
    DropColumn {
        /// Source column to drop.
        column: String,
        /// Optional archive column in the target schema.
        archive_into: Option<String>,
    },
    /// Explicitly authorize a new unique constraint/index (still enforced against all live rows).
    AuthorizeUniqueIndex {
        /// Name of the new unique column or composite unique index.
        name: String,
    },
}

/// Ordered migration plan passed to [`crate::persist_store::PersistStore::apply_migration`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RuntimeMigrationPlan {
    /// Explicit transformation steps.
    pub steps: Vec<RuntimeMigrationStep>,
}

impl RuntimeMigrationPlan {
    /// Creates an empty plan (sufficient for strictly additive nullable/default or widening evolutions).
    #[must_use]
    pub const fn empty() -> Self {
        Self { steps: Vec::new() }
    }

    /// Appends a [`RuntimeMigrationStep`] and returns `self`.
    #[must_use]
    pub fn with_step(mut self, step: RuntimeMigrationStep) -> Self {
        self.steps.push(step);
        self
    }
}

/// Verified outcome returned after a successful transactional migration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeMigrationReport {
    /// Previous schema version.
    pub from_version: u64,
    /// New active schema version.
    pub to_version: u64,
    /// Commit generation stamped on the post-migration snapshot.
    pub new_generation: u64,
    /// Total live rows migrated and re-validated.
    pub migrated_rows: usize,
    /// Snapshot page count written with fresh BLAKE3 checksums.
    pub snapshot_pages: u32,
}

/// Validates schema evolution rules and builds a fully validated migrated
/// [`VersionedTable`] without mutating `current_table` on failure.
pub(crate) fn execute_migration(
    current: &VersionedSchema,
    target: &VersionedSchema,
    current_table: &VersionedTable,
    plan: &RuntimeMigrationPlan,
    new_generation: u64,
) -> Result<(VersionedTable, usize), PersistError> {
    check_evolution_headers(current, target)?;
    let indexed = index_runtime_plan(current, target, plan)?;
    check_evolution_safety(current, target, &indexed)?;

    let live = current_table.live_rows_sorted();
    let mut new_table = VersionedTable::new(target.all_unique_indexes().len());
    for (key, _old_gen, old_row) in &live {
        let new_row = transform_row(old_row, target, &indexed)?;
        new_table.insert_recovered_row(
            target,
            new_generation,
            (*key).to_owned(),
            new_generation,
            new_row,
        )?;
    }
    Ok((new_table, live.len()))
}

fn transform_row(
    old_row: &StoreRow,
    target: &VersionedSchema,
    idx: &IndexedRuntimePlan<'_>,
) -> Result<StoreRow, PersistError> {
    let mut new_row = StoreRow::new();
    for (name, tcol) in target.schema().columns() {
        let key = name.as_str();
        if let Some(&(src_col, transform)) = idx.converts_by_to.get(key) {
            let val = transform.apply(old_row.get(src_col))?;
            new_row.set(name.clone(), val);
            continue;
        }
        if let Some(&src_col) = idx.archive_sources.get(key) {
            let val = old_row.get(src_col).cloned().unwrap_or(StoreValue::Null);
            new_row.set(name.clone(), val);
            continue;
        }
        if let Some(&default_val) = idx.backfills_by_to.get(key) {
            new_row.set(name.clone(), default_val.clone());
            continue;
        }
        let existing_opt = if let Some(&renamed_src) = idx.renames_by_to.get(key) {
            old_row.get(renamed_src)
        } else if !idx.source_consumers.contains(key) {
            old_row.get(key)
        } else {
            None
        };
        if let Some(existing) = existing_opt {
            new_row.set(name.clone(), existing.clone());
        } else if tcol.nullable {
            new_row.set(name.clone(), StoreValue::Null);
        } else if tcol.has_default {
            new_row.set(name.clone(), default_sentinel_for(tcol.col_type));
        }
    }
    Ok(new_row)
}

fn default_sentinel_for(ty: StoreColType) -> StoreValue {
    match ty {
        StoreColType::Bool => StoreValue::Bool(false),
        StoreColType::Int | StoreColType::Int32 | StoreColType::Int64 => StoreValue::Int(0),
        StoreColType::F64 => StoreValue::f64(0.0),
        StoreColType::Utf8String { .. } => StoreValue::Utf8(String::new()),
        StoreColType::Bytes { .. } => StoreValue::Bytes(Vec::new()),
        StoreColType::Timestamp => StoreValue::Timestamp(0),
    }
}
