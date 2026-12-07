//! Deterministic structural record field-name migration (`SchemaMigratePlan`,
//! `design/05-08 §3.2(1)`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_rt::{OwnedWord, RtHeap};

use crate::live_patch::reconcile::release_word;
use crate::live_patch::types::{FieldTypeTag, LivePatchError, LivePatchReport};

/// Structural record field specification for deterministic [`SchemaMigratePlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaFieldSpec {
    /// Structural field name.
    pub name: String,
    /// Semantic field type tag.
    pub ty: FieldTypeTag,
    /// Default scalar initializer when a field is newly added (ignored for surviving fields).
    pub default_int: Option<i64>,
}

/// Deterministic structural record migration plan (`design/05-08 §3.2(1)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaMigratePlan {
    /// Old schema identifier.
    pub old_schema_id: u64,
    /// New schema identifier.
    pub new_schema_id: u64,
    /// Ordered field definitions of the target schema.
    pub target_fields: Vec<SchemaFieldSpec>,
}

/// Live structural record holding named Perceus-RC [`OwnedWord`] fields.
#[derive(Debug)]
pub struct LiveRecordValue {
    /// Current schema identifier.
    pub schema_id: u64,
    /// Named fields carrying exact semantic type tags and owned `RtHeap` values.
    pub fields: BTreeMap<String, (FieldTypeTag, OwnedWord)>,
}

/// Outcome of applying a [`SchemaMigratePlan`] to a [`LiveRecordValue`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MigrateOutcome {
    /// Migration succeeded: surviving fields moved in `O(1)`, dropped fields released.
    Migrated {
        /// Count of surviving fields transferred with zero deep copy.
        fields_transferred: usize,
        /// Count of newly added fields initialized.
        fields_added: usize,
        /// Count of removed fields immediately released via Perceus RC.
        fields_dropped: usize,
    },
    /// Migration failed closed (original record left intact for frame rewind).
    Incompatible {
        /// Offending field name.
        field: String,
        /// Incompatibility explanation.
        reason: String,
    },
}

/// Validates field-name uniqueness, type subtyping, and default initializers before mutating `rec`.
pub(crate) fn validate_migration_compatibility(
    old_fields: &BTreeMap<String, (FieldTypeTag, OwnedWord)>,
    plan: &SchemaMigratePlan,
) -> Option<(String, String)> {
    let mut seen = BTreeSet::new();
    for spec in &plan.target_fields {
        if !seen.insert(spec.name.as_str()) {
            return Some((spec.name.clone(), "duplicate target field name".to_owned()));
        }
        if let Some((old_ty, _)) = old_fields.get(&spec.name) {
            if !old_ty.is_subtype_of(&spec.ty) {
                return Some((
                    spec.name.clone(),
                    format!("incompatible type change from {old_ty:?} to {:?}", spec.ty),
                ));
            }
        } else if spec.default_int.is_none() {
            return Some((
                spec.name.clone(),
                "new field lacks deterministic default initializer".to_owned(),
            ));
        } else if !FieldTypeTag::Int.is_subtype_of(&spec.ty) {
            return Some((
                spec.name.clone(),
                format!(
                    "integer default incompatible with target type {:?}",
                    spec.ty
                ),
            ));
        }
    }
    None
}

/// Applies `plan` in place on `rec`, moving surviving fields with zero deep copy
/// and releasing removed fields immediately via Perceus RC (`RtHeap::release`).
pub(crate) fn apply_record_migration(
    heap: &mut RtHeap,
    rec: &mut LiveRecordValue,
    plan: &SchemaMigratePlan,
    report: &mut LivePatchReport,
) -> Result<MigrateOutcome, LivePatchError> {
    if rec.schema_id != plan.old_schema_id {
        return Ok(MigrateOutcome::Incompatible {
            field: "<schema>".to_owned(),
            reason: format!(
                "expected schema {}, found {}",
                plan.old_schema_id, rec.schema_id
            ),
        });
    }
    if let Some((field, reason)) = validate_migration_compatibility(&rec.fields, plan) {
        return Ok(MigrateOutcome::Incompatible { field, reason });
    }
    let mut old_fields = std::mem::take(&mut rec.fields);
    let mut next_fields = BTreeMap::new();
    let mut transferred = 0usize;
    let mut added = 0usize;
    for spec in &plan.target_fields {
        if let Some((_, existing_word)) = old_fields.remove(&spec.name) {
            next_fields.insert(spec.name.clone(), (spec.ty.clone(), existing_word));
            transferred += 1;
        } else {
            let init_w = OwnedWord::int(spec.default_int.unwrap_or(0));
            next_fields.insert(spec.name.clone(), (spec.ty.clone(), init_w));
            added += 1;
        }
    }
    let dropped = old_fields.len();
    // Commit surviving fields before releasing dropped ones so an error cannot leak survivors.
    rec.schema_id = plan.new_schema_id;
    rec.fields = next_fields;
    for (_, (_, removed_word)) in old_fields {
        release_word(heap, removed_word)?;
        report.values_dropped_perceus += 1;
    }
    report.values_migrated += 1;
    Ok(MigrateOutcome::Migrated {
        fields_transferred: transferred,
        fields_added: added,
        fields_dropped: dropped,
    })
}
