//! Column, primary-key, nullability, and unique-index evolution checks for
//! [`super::migration::check_validated_migration`] (`design/03-06 §6.8`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_types::TypeArena;

use super::migration::{MigrationChange, MigrationChangeKind, MigrationMode};
use super::migration_plan::IndexedPlan;
use super::types::{StoreColumnSpec, ValidatedStoreSchema, sym_name};
use super::{E_STORE_MIGRATION_BREAKING, E_STORE_MIGRATION_LOSSY};

pub(crate) fn check_primary_key_evolution(
    from: &ValidatedStoreSchema,
    to: &ValidatedStoreSchema,
    indexed: &IndexedPlan,
    _mode: MigrationMode,
    interner: &Interner,
    _changes: &mut Vec<MigrationChange>,
    diags: &mut Vec<DiagDoc>,
) {
    let from_pks: Vec<SymId> = from
        .pk_indices
        .iter()
        .map(|&i| from.raw.columns[i].name)
        .collect();
    let to_pks: Vec<SymId> = to
        .pk_indices
        .iter()
        .map(|&i| to.raw.columns[i].name)
        .collect();
    if from_pks == to_pks {
        return;
    }
    match indexed.pk_rebuild {
        Some(_) => {
            diags.push(DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                to.raw.span,
                "primary-key rebuild is not supported by the R7-03b runtime (`RuntimeMigrationStep` has no RebuildPrimaryKey)",
            ));
        }
        None => {
            let sname = sym_name(interner, to.raw.name);
            diags.push(
                DiagDoc::error(
                    E_STORE_MIGRATION_BREAKING,
                    to.raw.span,
                    format!(
                        "primary key columns of `{sname}` changed without an explicit `RebuildPrimaryKey` transform"
                    ),
                )
                .with_note(
                    "declare `MigrationTransformKind::RebuildPrimaryKey` to authorize primary-key migration",
                ),
            );
        }
    }
}

pub(crate) fn check_column_evolution(
    from: &ValidatedStoreSchema,
    to: &ValidatedStoreSchema,
    indexed: &IndexedPlan,
    arena: &TypeArena,
    interner: &Interner,
    changes: &mut Vec<MigrationChange>,
    diags: &mut Vec<DiagDoc>,
) {
    check_dropped_columns(from, to, indexed, interner, changes, diags);
    for tcol in &to.raw.columns {
        if let Some((src_sym, lossless, _)) = indexed.convert_by_to.get(&tcol.name) {
            if let Some(fcol) = from.column(*src_sym) {
                changes.push(MigrationChange {
                    kind: MigrationChangeKind::ColumnConverted,
                    subject: tcol.name,
                    lossless: *lossless,
                });
                check_nullability_and_unique_step(fcol, tcol, indexed, interner, changes, diags);
            }
            continue;
        }
        if let Some((src_sym, _)) = indexed.rename_by_to.get(&tcol.name) {
            if let Some(fcol) = from.column(*src_sym) {
                changes.push(MigrationChange {
                    kind: MigrationChangeKind::ColumnRenamed,
                    subject: tcol.name,
                    lossless: true,
                });
                check_col_type_compat(fcol, tcol, arena, interner, changes, diags);
                check_nullability_and_unique_step(fcol, tcol, indexed, interner, changes, diags);
            }
            continue;
        }
        if let Some((src_sym, _)) = indexed.archive_by_to.get(&tcol.name) {
            if let Some(fcol) = from.column(*src_sym) {
                check_col_type_compat(fcol, tcol, arena, interner, changes, diags);
                check_nullability_and_unique_step(fcol, tcol, indexed, interner, changes, diags);
            }
            continue;
        }
        if let Some(fcol) = from.column(tcol.name) {
            check_col_type_compat(fcol, tcol, arena, interner, changes, diags);
            check_nullability_and_unique_step(fcol, tcol, indexed, interner, changes, diags);
            continue;
        }
        check_added_column(tcol, indexed, interner, changes, diags);
    }
}

fn check_dropped_columns(
    from: &ValidatedStoreSchema,
    to: &ValidatedStoreSchema,
    indexed: &IndexedPlan,
    interner: &Interner,
    changes: &mut Vec<MigrationChange>,
    diags: &mut Vec<DiagDoc>,
) {
    for fcol in &from.raw.columns {
        if to.column(fcol.name).is_some()
            || indexed.rename_by_from.contains_key(&fcol.name)
            || indexed.convert_by_from.contains_key(&fcol.name)
        {
            continue;
        }
        if let Some((_, lossless, _)) = indexed.drop_by_from.get(&fcol.name) {
            changes.push(MigrationChange {
                kind: MigrationChangeKind::ColumnDroppedWithTransform,
                subject: fcol.name,
                lossless: *lossless,
            });
        } else {
            let cname = sym_name(interner, fcol.name);
            diags.push(
                DiagDoc::error(
                    E_STORE_MIGRATION_LOSSY,
                    to.raw.span,
                    format!(
                        "column `{cname}` dropped in v{} -> v{} without an explicit migration transform",
                        from.version(),
                        to.version()
                    ),
                )
                .with_note("declare `Rename`, `ConvertType`, or `DropWithTransform` to account for removed fields"),
            );
        }
    }
}

fn check_col_type_compat(
    fcol: &StoreColumnSpec,
    tcol: &StoreColumnSpec,
    arena: &TypeArena,
    interner: &Interner,
    changes: &mut Vec<MigrationChange>,
    diags: &mut Vec<DiagDoc>,
) {
    if fcol.field_type == tcol.field_type {
        return;
    }
    if fcol.field_type.is_subtype_of(tcol.field_type, arena) {
        changes.push(MigrationChange {
            kind: MigrationChangeKind::ColumnWidened,
            subject: tcol.name,
            lossless: true,
        });
    } else {
        let cname = sym_name(interner, tcol.name);
        diags.push(
            DiagDoc::error(
                E_STORE_MIGRATION_LOSSY,
                tcol.span,
                format!(
                    "lossy column type narrowing/change on `{cname}` (`{:?}` -> `{:?}`) without explicit `ConvertType` transform",
                    fcol.field_type, tcol.field_type
                ),
            )
            .with_note("widen the column type or provide an explicit `ConvertType` migration step"),
        );
    }
}

fn check_nullability_and_unique_step(
    fcol: &StoreColumnSpec,
    tcol: &StoreColumnSpec,
    indexed: &IndexedPlan,
    interner: &Interner,
    changes: &mut Vec<MigrationChange>,
    diags: &mut Vec<DiagDoc>,
) {
    if fcol.nullable && !tcol.nullable {
        if indexed.coalesce_by_col.contains_key(&tcol.name) {
            changes.push(MigrationChange {
                kind: MigrationChangeKind::ColumnNullsCoalesced,
                subject: tcol.name,
                lossless: true,
            });
        } else {
            let cname = sym_name(interner, tcol.name);
            diags.push(
                DiagDoc::error(
                    E_STORE_MIGRATION_LOSSY,
                    tcol.span,
                    format!(
                        "column `{cname}` tightened from NULLABLE to NOT NULL without explicit `CoalesceNull` transform"
                    ),
                )
                .with_note("provide a `CoalesceNull` migration step to eliminate existing NULL rows"),
            );
        }
    } else if !fcol.nullable && tcol.nullable {
        changes.push(MigrationChange {
            kind: MigrationChangeKind::ColumnNullabilityWidened,
            subject: tcol.name,
            lossless: true,
        });
    }

    if !fcol.unique && tcol.unique {
        if indexed.dedup_by_idx.contains_key(&tcol.name) {
            changes.push(MigrationChange {
                kind: MigrationChangeKind::UniqueConstraintAdded,
                subject: tcol.name,
                lossless: true,
            });
        } else {
            let cname = sym_name(interner, tcol.name);
            diags.push(DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                tcol.span,
                format!(
                    "column `{cname}` adds UNIQUE constraint without explicit `DeduplicateUnique` step"
                ),
            ));
        }
    } else if fcol.unique && !tcol.unique {
        changes.push(MigrationChange {
            kind: MigrationChangeKind::UniqueConstraintDropped,
            subject: tcol.name,
            lossless: true,
        });
    }
}

fn check_added_column(
    tcol: &StoreColumnSpec,
    indexed: &IndexedPlan,
    interner: &Interner,
    changes: &mut Vec<MigrationChange>,
    diags: &mut Vec<DiagDoc>,
) {
    if !tcol.is_required_for_write() {
        changes.push(MigrationChange {
            kind: MigrationChangeKind::ColumnAddedSafe,
            subject: tcol.name,
            lossless: true,
        });
    } else if indexed.backfill_by_to.contains_key(&tcol.name) {
        changes.push(MigrationChange {
            kind: MigrationChangeKind::ColumnAddedBackfilled,
            subject: tcol.name,
            lossless: true,
        });
    } else {
        let cname = sym_name(interner, tcol.name);
        diags.push(
            DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                tcol.span,
                format!(
                    "new required NOT NULL column `{cname}` (without default) requires an explicit `BackfillRequired` transform"
                ),
            )
            .with_note("make the column nullable, supply a default, or declare `BackfillRequired`"),
        );
    }
    if tcol.unique {
        if indexed.dedup_by_idx.contains_key(&tcol.name) {
            changes.push(MigrationChange {
                kind: MigrationChangeKind::UniqueConstraintAdded,
                subject: tcol.name,
                lossless: true,
            });
        } else {
            let cname = sym_name(interner, tcol.name);
            diags.push(DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                tcol.span,
                format!(
                    "new UNIQUE column `{cname}` requires an explicit `DeduplicateUnique` step"
                ),
            ));
        }
    }
}

pub(crate) fn check_unique_index_evolution(
    from: &ValidatedStoreSchema,
    to: &ValidatedStoreSchema,
    indexed: &IndexedPlan,
    interner: &Interner,
    changes: &mut Vec<MigrationChange>,
    diags: &mut Vec<DiagDoc>,
) {
    for fidx in &from.raw.unique_indexes {
        if to.unique_index(fidx.name).is_none() {
            changes.push(MigrationChange {
                kind: MigrationChangeKind::UniqueConstraintDropped,
                subject: fidx.name,
                lossless: true,
            });
        }
    }
    for tidx in &to.raw.unique_indexes {
        let unchanged = from
            .unique_index(tidx.name)
            .is_some_and(|fidx| fidx.columns == tidx.columns);
        if unchanged {
            continue;
        }
        if indexed.dedup_by_idx.contains_key(&tidx.name) {
            changes.push(MigrationChange {
                kind: MigrationChangeKind::UniqueConstraintAdded,
                subject: tidx.name,
                lossless: true,
            });
        } else {
            let iname = sym_name(interner, tidx.name);
            diags.push(DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                tidx.span,
                format!(
                    "added or changed unique index `{iname}` requires an explicit `DeduplicateUnique` migration step"
                ),
            ));
        }
    }
}
