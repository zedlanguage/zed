//! Versioned `store(...)` schema evolution types and top-level migration
//! verification entrypoints (`design/03-06 §6.8`, `R7-03b/persist-store`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::TypeArena;

use crate::ports::PortCommitStrength;

use super::E_STORE_MIGRATION_BREAKING;
use super::migration_checks::{
    check_column_evolution, check_primary_key_evolution, check_unique_index_evolution,
};
use super::migration_plan::index_plan_steps;
use super::types::{ValidatedStoreSchema, VersionedStoreSchema, sym_name};
use super::validate::validate_store_schema;

/// Strictness policy for schema evolution checks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum MigrationMode {
    /// Rejects any transform declared `lossless: false` (default).
    #[default]
    StrictLossless,
    /// Permits explicit lossy transforms when explicitly documented in [`MigrationPlan`].
    AllowExplicitLossy,
}

/// Explicit column/index migration transform declared in a [`MigrationPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MigrationTransformKind {
    /// Losslessly renames `from_col` in the source schema to `to_col` in the target schema.
    Rename {
        /// Existing column name in source schema.
        from_col: SymId,
        /// New column name in target schema.
        to_col: SymId,
    },
    /// Backfills a newly added `NOT NULL` column without default using an explicit transform.
    BackfillRequired {
        /// New required target column name.
        to_col: SymId,
        /// Source columns read by the backfill transform (may be empty for constant backfill).
        source_cols: Vec<SymId>,
        /// Named migration transform identifier.
        transform_name: SymId,
    },
    /// Converts `from_col` into `to_col` across incompatible or narrower types.
    ConvertType {
        /// Source column name.
        from_col: SymId,
        /// Target column name (may equal `from_col` for in-place type change).
        to_col: SymId,
        /// Whether the conversion is declared bijective/lossless.
        lossless: bool,
        /// Named migration transform identifier.
        transform_name: SymId,
    },
    /// Coalesces existing `NULL` values so a column can tighten from `NULL` to `NOT NULL`.
    CoalesceNull {
        /// Target column name being tightened.
        column: SymId,
        /// Named migration transform identifier.
        transform_name: SymId,
    },
    /// Explicitly drops `from_col`, optionally archiving its payload into `archive_col`.
    DropWithTransform {
        /// Dropped column name in source schema.
        from_col: SymId,
        /// Optional archive column in target schema preserving the dropped data.
        archive_col: Option<SymId>,
        /// `true` only when the drop preserves information (e.g. archived into another column).
        lossless: bool,
        /// Named migration transform identifier.
        transform_name: SymId,
    },
    /// Deduplicates existing rows before introducing a new unique column or unique index.
    DeduplicateUnique {
        /// Name of the new unique column or named composite unique index.
        index_name: SymId,
        /// Named deduplication transform identifier.
        transform_name: SymId,
    },
    /// Explicitly rebuilds the primary key structure across schema versions.
    RebuildPrimaryKey {
        /// Named key-rebuild transform identifier.
        transform_name: SymId,
        /// Must be `true` under [`MigrationMode::StrictLossless`] to guarantee no key collapse.
        injective: bool,
    },
}

/// One positioned migration step inside a [`MigrationPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MigrationStep {
    /// Migration transform payload.
    pub kind: MigrationTransformKind,
    /// Source span of the migration declaration.
    pub span: Span,
}

/// Declared evolution plan transitioning `from_version -> to_version`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MigrationPlan {
    /// Expected source schema version.
    pub from_version: u64,
    /// Expected target schema version.
    pub to_version: u64,
    /// Ordered migration steps covering non-trivial schema changes.
    pub steps: Vec<MigrationStep>,
    /// Strictness mode (`StrictLossless` default).
    pub mode: MigrationMode,
    /// Source span of the migration plan.
    pub span: Span,
}

impl MigrationPlan {
    /// Constructs an empty strict-lossless plan between `from_version` and `to_version`.
    #[must_use]
    pub const fn empty(from_version: u64, to_version: u64, span: Span) -> Self {
        Self {
            from_version,
            to_version,
            steps: Vec::new(),
            mode: MigrationMode::StrictLossless,
            span,
        }
    }
}

/// Classification of each verified schema change in [`MigrationReport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MigrationChangeKind {
    /// Added nullable or defaulted column (automatically lossless).
    ColumnAddedSafe,
    /// Added required `NOT NULL` column with explicit backfill transform.
    ColumnAddedBackfilled,
    /// Column renamed via explicit `Rename` transform.
    ColumnRenamed,
    /// Column type widened losslessly (`from <: to`).
    ColumnWidened,
    /// Column type changed via explicit `ConvertType` transform.
    ColumnConverted,
    /// Column tightened from `NULL` to `NOT NULL` via explicit `CoalesceNull`.
    ColumnNullsCoalesced,
    /// Column relaxed from `NOT NULL` to `NULL` (automatically lossless).
    ColumnNullabilityWidened,
    /// Column dropped via explicit `DropWithTransform`.
    ColumnDroppedWithTransform,
    /// New unique constraint/index introduced with explicit `DeduplicateUnique`.
    UniqueConstraintAdded,
    /// Existing unique constraint/index dropped.
    UniqueConstraintDropped,
    /// Primary key rebuilt via explicit `RebuildPrimaryKey`.
    PrimaryKeyRebuilt,
}

/// One verified schema evolution change entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MigrationChange {
    /// Change classification.
    pub kind: MigrationChangeKind,
    /// Affected column or index symbol.
    pub subject: SymId,
    /// Whether this individual change is lossless.
    pub lossless: bool,
}

/// Verified report returned by [`check_schema_migration`] / [`check_validated_migration`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MigrationReport {
    /// Source schema version.
    pub from_version: u64,
    /// Target schema version.
    pub to_version: u64,
    /// `true` iff every change in this transition is lossless.
    pub is_lossless: bool,
    /// Canonical sorted list of verified changes.
    pub changes: Vec<MigrationChange>,
    /// Canonical fingerprint of the source schema.
    pub from_fingerprint: u64,
    /// Canonical fingerprint of the target schema.
    pub to_fingerprint: u64,
}

/// Validates both schemas and checks the transition `from -> to` governed by `plan`.
pub fn check_schema_migration(
    from: &VersionedStoreSchema,
    to: &VersionedStoreSchema,
    plan: &MigrationPlan,
    arena: &TypeArena,
    interner: &Interner,
) -> Result<MigrationReport, Vec<DiagDoc>> {
    let v_from = validate_store_schema(from, arena, interner)?;
    let v_to = validate_store_schema(to, arena, interner)?;
    check_validated_migration(&v_from, &v_to, plan, arena, interner)
}

/// Checks an evolution step between two already-validated schemas in
/// `O(|from| + |to| + |plan.steps|)` time.
pub fn check_validated_migration(
    from: &ValidatedStoreSchema,
    to: &ValidatedStoreSchema,
    plan: &MigrationPlan,
    arena: &TypeArena,
    interner: &Interner,
) -> Result<MigrationReport, Vec<DiagDoc>> {
    let mut diags = Vec::new();
    let mut changes = Vec::new();

    check_migration_headers(from, to, plan, interner, &mut diags);
    let indexed = index_plan_steps(from, to, plan, interner, &mut diags);
    check_primary_key_evolution(
        from,
        to,
        &indexed,
        plan.mode,
        interner,
        &mut changes,
        &mut diags,
    );
    check_column_evolution(
        from,
        to,
        &indexed,
        arena,
        interner,
        &mut changes,
        &mut diags,
    );
    check_unique_index_evolution(from, to, &indexed, interner, &mut changes, &mut diags);

    if !diags.is_empty() {
        return Err(diags);
    }

    changes.sort_unstable_by(|a, b| {
        sym_name(interner, a.subject)
            .cmp(sym_name(interner, b.subject))
            .then_with(|| (a.kind as u8).cmp(&(b.kind as u8)))
    });
    let is_lossless = changes.iter().all(|c| c.lossless);
    Ok(MigrationReport {
        from_version: from.version(),
        to_version: to.version(),
        is_lossless,
        changes,
        from_fingerprint: from.fingerprint(),
        to_fingerprint: to.fingerprint(),
    })
}

/// Iteratively verifies a linear chain of schema versions `[v0, v1, ..., vk]`
/// paired with `plans.len() == schemas.len() - 1`.
pub fn check_migration_chain(
    schemas: &[VersionedStoreSchema],
    plans: &[MigrationPlan],
    arena: &TypeArena,
    interner: &Interner,
) -> Result<Vec<MigrationReport>, Vec<DiagDoc>> {
    if schemas.len() < 2 {
        return Err(vec![DiagDoc::error(
            E_STORE_MIGRATION_BREAKING,
            Span::synthetic(),
            "migration chain requires at least two schema versions",
        )]);
    }
    if plans.len() + 1 != schemas.len() {
        return Err(vec![DiagDoc::error(
            E_STORE_MIGRATION_BREAKING,
            Span::synthetic(),
            format!(
                "migration chain expected {} plans for {} schemas, found {}",
                schemas.len() - 1,
                schemas.len(),
                plans.len()
            ),
        )]);
    }

    let mut validated = Vec::with_capacity(schemas.len());
    for schema in schemas {
        validated.push(validate_store_schema(schema, arena, interner)?);
    }

    let mut reports = Vec::with_capacity(plans.len());
    for (idx, plan) in plans.iter().enumerate() {
        let rep =
            check_validated_migration(&validated[idx], &validated[idx + 1], plan, arena, interner)?;
        reports.push(rep);
    }
    Ok(reports)
}

fn check_migration_headers(
    from: &ValidatedStoreSchema,
    to: &ValidatedStoreSchema,
    plan: &MigrationPlan,
    interner: &Interner,
    diags: &mut Vec<DiagDoc>,
) {
    if to.version() <= from.version() {
        diags.push(DiagDoc::error(
            E_STORE_MIGRATION_BREAKING,
            to.raw.span,
            format!(
                "schema version must strictly increase: {} -> {}",
                from.version(),
                to.version()
            ),
        ));
    }
    if plan.from_version != from.version() || plan.to_version != to.version() {
        diags.push(DiagDoc::error(
            E_STORE_MIGRATION_BREAKING,
            plan.span,
            format!(
                "migration plan versions ({} -> {}) do not match schemas ({} -> {})",
                plan.from_version,
                plan.to_version,
                from.version(),
                to.version()
            ),
        ));
    }
    if from.raw.kind != to.raw.kind {
        diags.push(DiagDoc::error(
            E_STORE_MIGRATION_BREAKING,
            to.raw.span,
            format!(
                "store backend kind cannot change during migration ({} -> {})",
                from.raw.kind.as_name(),
                to.raw.kind.as_name()
            ),
        ));
    }
    if commit_rank(to.raw.commit_strength) < commit_rank(from.raw.commit_strength) {
        let name = sym_name(interner, to.raw.name);
        diags.push(DiagDoc::error(
            E_STORE_MIGRATION_BREAKING,
            to.raw.span,
            format!(
                "store `{name}` cannot downgrade commit strength from `{:?}` to `{:?}`",
                from.raw.commit_strength, to.raw.commit_strength
            ),
        ));
    }
}

const fn commit_rank(c: PortCommitStrength) -> u8 {
    match c {
        PortCommitStrength::Raw => 0,
        PortCommitStrength::Idempotent => 1,
        PortCommitStrength::Transactional => 2,
    }
}
