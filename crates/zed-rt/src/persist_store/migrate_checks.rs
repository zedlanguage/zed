//! Static migration plan indexing, overwrite/conflict guards, `ValueTransform`
//! type/nullability checking, and unique-index authorization for
//! [`super::migrate::execute_migration`] (`design/03-06 §6.8`, `R7-03b/persist-store`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::port_types::CommitStrength;
use crate::store_schema::{StoreColType, StoreColumn, StoreValue};

use super::error::PersistError;
use super::migrate::{RuntimeMigrationPlan, RuntimeMigrationStep, ValueTransform};
use super::schema::VersionedSchema;

#[derive(Default)]
pub(crate) struct IndexedRuntimePlan<'a> {
    pub(crate) renames_by_from: BTreeMap<&'a str, &'a str>,
    pub(crate) renames_by_to: BTreeMap<&'a str, &'a str>,
    pub(crate) backfills_by_to: BTreeMap<&'a str, &'a StoreValue>,
    pub(crate) converts_by_to: BTreeMap<&'a str, (&'a str, &'a ValueTransform)>,
    pub(crate) converts_by_from: BTreeSet<&'a str>,
    pub(crate) drops_by_from: BTreeMap<&'a str, Option<&'a str>>,
    pub(crate) archive_sources: BTreeMap<&'a str, &'a str>,
    pub(crate) source_consumers: BTreeSet<&'a str>,
    pub(crate) authorized_uniques: BTreeSet<&'a str>,
}

pub(crate) fn check_evolution_headers(
    current: &VersionedSchema,
    target: &VersionedSchema,
) -> Result<(), PersistError> {
    if target.version() <= current.version() {
        return Err(reject(format!(
            "target schema version {} must exceed current version {}",
            target.version(),
            current.version()
        )));
    }
    if target.schema().kind() != current.schema().kind() {
        return Err(reject(format!(
            "cannot change store kind during migration ({:?} -> {:?})",
            current.schema().kind(),
            target.schema().kind()
        )));
    }
    if commit_rank(target.schema().commit_strength())
        < commit_rank(current.schema().commit_strength())
    {
        return Err(reject(
            "cannot downgrade store commit strength during migration".to_owned(),
        ));
    }
    if target.schema().primary_key_cols() != current.schema().primary_key_cols() {
        return Err(reject(format!(
            "primary key columns cannot change silently ({:?} -> {:?})",
            current.schema().primary_key_cols(),
            target.schema().primary_key_cols()
        )));
    }
    Ok(())
}

pub(crate) fn index_runtime_plan<'a>(
    current: &VersionedSchema,
    target: &VersionedSchema,
    plan: &'a RuntimeMigrationPlan,
) -> Result<IndexedRuntimePlan<'a>, PersistError> {
    let mut idx = IndexedRuntimePlan::default();
    let mut target_writers: BTreeSet<&'a str> = BTreeSet::new();
    let cur_cols = current.schema().columns();
    let tgt_cols = target.schema().columns();

    for step in &plan.steps {
        match step {
            RuntimeMigrationStep::RenameColumn { from, to } => {
                let _fcol = lookup_col(cur_cols, from, "source")?;
                let _tcol = lookup_col(tgt_cols, to, "target")?;
                claim_source(&mut idx.source_consumers, from.as_str())?;
                claim_target(&mut target_writers, to.as_str())?;
                idx.renames_by_from.insert(from.as_str(), to.as_str());
                idx.renames_by_to.insert(to.as_str(), from.as_str());
            }
            RuntimeMigrationStep::BackfillColumn { to, default_value } => {
                let tcol = lookup_col(tgt_cols, to, "target")?;
                if cur_cols.contains_key(to) {
                    return Err(reject(format!(
                        "`BackfillColumn` cannot overwrite existing column `{to}`"
                    )));
                }
                validate_backfill_value(to, tcol, default_value)?;
                claim_target(&mut target_writers, to.as_str())?;
                idx.backfills_by_to.insert(to.as_str(), default_value);
            }
            RuntimeMigrationStep::ConvertColumn {
                from,
                to,
                transform,
            } => {
                let fcol = lookup_col(cur_cols, from, "source")?;
                let tcol = lookup_col(tgt_cols, to, "target")?;
                claim_source(&mut idx.source_consumers, from.as_str())?;
                claim_target(&mut target_writers, to.as_str())?;
                validate_value_transform(from, to, fcol, tcol, transform)?;
                idx.converts_by_to
                    .insert(to.as_str(), (from.as_str(), transform));
                idx.converts_by_from.insert(from.as_str());
            }
            RuntimeMigrationStep::DropColumn {
                column,
                archive_into,
            } => {
                let fcol = lookup_col(cur_cols, column, "source")?;
                if fcol.primary_key {
                    return Err(reject(format!(
                        "`DropColumn` cannot drop primary key column `{column}`"
                    )));
                }
                claim_source(&mut idx.source_consumers, column.as_str())?;
                if let Some(arch) = archive_into {
                    let acol = lookup_col(tgt_cols, arch, "target archive")?;
                    claim_target(&mut target_writers, arch.as_str())?;
                    validate_column_compat(arch, fcol, acol)?;
                    idx.archive_sources.insert(arch.as_str(), column.as_str());
                }
                idx.drops_by_from
                    .insert(column.as_str(), archive_into.as_deref());
            }
            RuntimeMigrationStep::AuthorizeUniqueIndex { name } => {
                idx.authorized_uniques.insert(name.as_str());
            }
        }
    }
    Ok(idx)
}

pub(crate) fn check_evolution_safety(
    current: &VersionedSchema,
    target: &VersionedSchema,
    idx: &IndexedRuntimePlan<'_>,
) -> Result<(), PersistError> {
    let cur_cols = current.schema().columns();
    let tgt_cols = target.schema().columns();

    check_no_silent_overwrites(cur_cols, idx)?;
    for &dropped in idx.drops_by_from.keys() {
        let has_replacement = idx.renames_by_to.contains_key(dropped)
            || idx.converts_by_to.contains_key(dropped)
            || idx.archive_sources.contains_key(dropped)
            || idx.backfills_by_to.contains_key(dropped);
        if tgt_cols.contains_key(dropped) && !has_replacement {
            return Err(reject(format!(
                "column `{dropped}` marked `DropColumn` cannot remain in target schema \
                 without an explicit replacement step"
            )));
        }
    }
    for name in cur_cols.keys() {
        let key = name.as_str();
        if !tgt_cols.contains_key(key) && !idx.source_consumers.contains(key) {
            return Err(reject(format!(
                "column `{key}` dropped without explicit `DropColumn` or `RenameColumn` step"
            )));
        }
    }

    for (name, tcol) in tgt_cols {
        let key = name.as_str();
        let src_col = if let Some(&(src, _)) = idx.converts_by_to.get(key) {
            cur_cols.get(src)
        } else if let Some(&src) = idx.archive_sources.get(key) {
            cur_cols.get(src)
        } else {
            let src_name = idx.renames_by_to.get(key).copied().unwrap_or(key);
            if let Some(fcol) = cur_cols.get(src_name) {
                validate_column_compat(key, fcol, tcol)?;
                Some(fcol)
            } else {
                if tcol.is_required_for_write() && !idx.backfills_by_to.contains_key(key) {
                    return Err(reject(format!(
                        "new required NOT NULL column `{key}` requires `BackfillColumn` step"
                    )));
                }
                None
            }
        };
        let was_unique = src_col.is_some_and(|f| f.unique);
        if !was_unique && tcol.unique && !idx.authorized_uniques.contains(key) {
            return Err(reject(format!(
                "adding UNIQUE on `{key}` requires explicit `AuthorizeUniqueIndex`"
            )));
        }
    }

    check_new_composite_uniques(current, target, idx)
}

fn check_no_silent_overwrites(
    cur_cols: &BTreeMap<String, StoreColumn>,
    idx: &IndexedRuntimePlan<'_>,
) -> Result<(), PersistError> {
    let overwritten = idx
        .renames_by_to
        .iter()
        .map(|(&to, &src)| (to, src))
        .chain(idx.converts_by_to.iter().map(|(&to, &(src, _))| (to, src)))
        .chain(idx.archive_sources.iter().map(|(&to, &src)| (to, src)));
    for (to, src) in overwritten {
        if src != to && cur_cols.contains_key(to) && !idx.source_consumers.contains(to) {
            return Err(reject(format!(
                "migration step overwrites existing column `{to}` without explicitly \
                 renaming, converting, or dropping it"
            )));
        }
    }
    Ok(())
}

fn validate_backfill_value(
    col: &str,
    tcol: &StoreColumn,
    val: &StoreValue,
) -> Result<(), PersistError> {
    if val.is_null() {
        if !tcol.nullable {
            return Err(reject(format!(
                "`BackfillColumn` on NOT NULL `{col}` cannot use Null default"
            )));
        }
        return Ok(());
    }
    if !tcol.col_type.matches_value(val) {
        return Err(reject(format!(
            "`BackfillColumn` default value does not match target type {:?} of `{col}`",
            tcol.col_type
        )));
    }
    Ok(())
}

fn validate_column_compat(
    key: &str,
    fcol: &StoreColumn,
    tcol: &StoreColumn,
) -> Result<(), PersistError> {
    if !fcol.col_type.is_subtype_of(tcol.col_type) {
        return Err(reject(format!(
            "lossy narrowing on `{key}` ({:?} -> {:?}) requires explicit `ConvertColumn`",
            fcol.col_type, tcol.col_type
        )));
    }
    if fcol.nullable && !tcol.nullable {
        return Err(reject(format!(
            "tightening `{key}` from NULLABLE to NOT NULL requires explicit `ConvertColumn` (`CoalesceNull`)"
        )));
    }
    Ok(())
}

fn validate_value_transform(
    from: &str,
    to: &str,
    fcol: &StoreColumn,
    tcol: &StoreColumn,
    transform: &ValueTransform,
) -> Result<(), PersistError> {
    match transform {
        ValueTransform::Identity => validate_column_compat(to, fcol, tcol),
        ValueTransform::CoalesceNull { fallback } => {
            if !fcol.col_type.is_subtype_of(tcol.col_type) {
                return Err(reject(format!(
                    "`CoalesceNull` on `{from}` -> `{to}` cannot narrow {:?} to {:?}",
                    fcol.col_type, tcol.col_type
                )));
            }
            validate_backfill_value(to, tcol, fallback)
        }
        ValueTransform::IntToUtf8 => {
            require_null_safe(to, fcol, tcol)?;
            if !is_int_col(fcol.col_type)
                || !matches!(tcol.col_type, StoreColType::Utf8String { .. })
            {
                return Err(reject(format!(
                    "`IntToUtf8` on `{from}` -> `{to}` requires integer source and Utf8String target"
                )));
            }
            Ok(())
        }
        ValueTransform::BoolToInt => {
            require_null_safe(to, fcol, tcol)?;
            if fcol.col_type != StoreColType::Bool || !is_int_col(tcol.col_type) {
                return Err(reject(format!(
                    "`BoolToInt` on `{from}` -> `{to}` requires Bool source and integer target"
                )));
            }
            Ok(())
        }
        ValueTransform::TruncateUtf8 { max_chars } => {
            require_null_safe(to, fcol, tcol)?;
            let ok = matches!(fcol.col_type, StoreColType::Utf8String { .. })
                && matches!(
                    tcol.col_type,
                    StoreColType::Utf8String { max_len } if max_len.is_none_or(|m| *max_chars <= m)
                );
            if !ok {
                return Err(reject(format!(
                    "`TruncateUtf8({max_chars})` on `{from}` -> `{to}` incompatible with {:?} -> {:?}",
                    fcol.col_type, tcol.col_type
                )));
            }
            Ok(())
        }
        ValueTransform::ClampInt32 => {
            require_null_safe(to, fcol, tcol)?;
            if !is_int_col(fcol.col_type) || !is_int_col(tcol.col_type) {
                return Err(reject(format!(
                    "`ClampInt32` on `{from}` -> `{to}` requires integer source and target"
                )));
            }
            Ok(())
        }
    }
}

fn require_null_safe(to: &str, fcol: &StoreColumn, tcol: &StoreColumn) -> Result<(), PersistError> {
    if fcol.nullable && !tcol.nullable {
        return Err(reject(format!(
            "transform on `{to}` cannot tighten NULLABLE to NOT NULL without `CoalesceNull`"
        )));
    }
    Ok(())
}

const fn is_int_col(ty: StoreColType) -> bool {
    matches!(
        ty,
        StoreColType::Int | StoreColType::Int32 | StoreColType::Int64
    )
}

fn check_new_composite_uniques(
    current: &VersionedSchema,
    target: &VersionedSchema,
    idx: &IndexedRuntimePlan<'_>,
) -> Result<(), PersistError> {
    let cur_map: BTreeMap<&str, &[String]> = current
        .composite_unique_indexes()
        .iter()
        .map(|u| (u.name.as_str(), u.columns.as_slice()))
        .collect();
    for tidx in target.composite_unique_indexes() {
        let unchanged = cur_map
            .get(tidx.name.as_str())
            .is_some_and(|cols| *cols == tidx.columns.as_slice());
        if !unchanged && !idx.authorized_uniques.contains(tidx.name.as_str()) {
            return Err(reject(format!(
                "new or modified composite unique index `{}` requires `AuthorizeUniqueIndex`",
                tidx.name
            )));
        }
    }
    Ok(())
}

fn lookup_col<'a>(
    cols: &'a BTreeMap<String, StoreColumn>,
    name: &str,
    side: &str,
) -> Result<&'a StoreColumn, PersistError> {
    cols.get(name).ok_or_else(|| {
        reject(format!(
            "migration step references unknown {side} column `{name}`"
        ))
    })
}

fn claim_source<'a>(set: &mut BTreeSet<&'a str>, col: &'a str) -> Result<(), PersistError> {
    if !set.insert(col) {
        return Err(reject(format!(
            "conflicting migration steps both consume source column `{col}`"
        )));
    }
    Ok(())
}

fn claim_target<'a>(set: &mut BTreeSet<&'a str>, col: &'a str) -> Result<(), PersistError> {
    if !set.insert(col) {
        return Err(reject(format!(
            "conflicting migration steps both write target column `{col}`"
        )));
    }
    Ok(())
}

const fn commit_rank(c: CommitStrength) -> u8 {
    match c {
        CommitStrength::Raw => 0,
        CommitStrength::Idempotent => 1,
        CommitStrength::Transactional => 2,
    }
}

fn reject(detail: String) -> PersistError {
    PersistError::MigrationRejected { detail }
}
