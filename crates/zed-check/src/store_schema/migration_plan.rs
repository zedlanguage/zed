//! `O(|steps|)` migration-plan step indexer and transform target validator
//! (`design/03-06 §6.8`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;

use super::migration::{MigrationMode, MigrationPlan, MigrationStep, MigrationTransformKind};
use super::types::{ValidatedStoreSchema, sym_name};
use super::{E_STORE_MIGRATION_BREAKING, E_STORE_MIGRATION_LOSSY};

#[derive(Default)]
pub(crate) struct IndexedPlan {
    pub(crate) rename_by_from: FastHashMap<SymId, (SymId, Span)>,
    pub(crate) rename_by_to: FastHashMap<SymId, (SymId, Span)>,
    pub(crate) backfill_by_to: FastHashMap<SymId, Span>,
    pub(crate) convert_by_to: FastHashMap<SymId, (SymId, bool, Span)>,
    pub(crate) convert_by_from: FastHashMap<SymId, SymId>,
    pub(crate) coalesce_by_col: FastHashMap<SymId, Span>,
    pub(crate) drop_by_from: FastHashMap<SymId, (Option<SymId>, bool, Span)>,
    pub(crate) archive_by_to: FastHashMap<SymId, (SymId, Span)>,
    pub(crate) source_consumers: FastHashSet<SymId>,
    pub(crate) dedup_by_idx: FastHashMap<SymId, Span>,
    pub(crate) pk_rebuild: Option<(bool, Span)>,
}

pub(crate) fn index_plan_steps(
    from: &ValidatedStoreSchema,
    to: &ValidatedStoreSchema,
    plan: &MigrationPlan,
    interner: &Interner,
    diags: &mut Vec<DiagDoc>,
) -> IndexedPlan {
    let mut ctx = PlanIndexCtx {
        from,
        to,
        mode: plan.mode,
        interner,
        indexed: IndexedPlan::default(),
        target_writers: FastHashSet::default(),
        diags,
    };
    for step in &plan.steps {
        ctx.index_step(step);
    }
    ctx.check_overwritten_targets();
    ctx.indexed
}

struct PlanIndexCtx<'a> {
    from: &'a ValidatedStoreSchema,
    to: &'a ValidatedStoreSchema,
    mode: MigrationMode,
    interner: &'a Interner,
    indexed: IndexedPlan,
    target_writers: FastHashSet<SymId>,
    diags: &'a mut Vec<DiagDoc>,
}

impl PlanIndexCtx<'_> {
    fn index_step(&mut self, step: &MigrationStep) {
        match &step.kind {
            MigrationTransformKind::Rename { from_col, to_col } => {
                self.index_rename(*from_col, *to_col, step.span);
            }
            MigrationTransformKind::BackfillRequired {
                to_col,
                source_cols,
                transform_name,
            } => {
                self.index_backfill(*to_col, source_cols, *transform_name, step.span);
            }
            MigrationTransformKind::ConvertType {
                from_col,
                to_col,
                lossless,
                transform_name,
            } => {
                self.index_convert(*from_col, *to_col, *lossless, *transform_name, step.span);
            }
            MigrationTransformKind::CoalesceNull {
                column,
                transform_name,
            } => {
                self.require_non_empty_transform(*transform_name, step.span);
                self.require_col_in(self.to, *column, "target", step.span);
                let _ = self.indexed.coalesce_by_col.insert(*column, step.span);
            }
            MigrationTransformKind::DropWithTransform {
                from_col,
                archive_col,
                lossless,
                transform_name,
            } => {
                self.index_drop(
                    *from_col,
                    *archive_col,
                    *lossless,
                    *transform_name,
                    step.span,
                );
            }
            MigrationTransformKind::DeduplicateUnique {
                index_name,
                transform_name,
            } => {
                self.index_dedup(*index_name, *transform_name, step.span);
            }
            MigrationTransformKind::RebuildPrimaryKey {
                transform_name,
                injective,
            } => {
                self.index_pk_rebuild(*transform_name, *injective, step.span);
            }
        }
    }

    fn index_rename(&mut self, from_col: SymId, to_col: SymId, span: Span) {
        self.require_col_in(self.from, from_col, "source", span);
        self.require_col_in(self.to, to_col, "target", span);
        self.record_source_consumer(from_col, span);
        self.record_target_writer(to_col, span);
        let _ = self.indexed.rename_by_from.insert(from_col, (to_col, span));
        let _ = self.indexed.rename_by_to.insert(to_col, (from_col, span));
    }

    fn index_backfill(
        &mut self,
        to_col: SymId,
        source_cols: &[SymId],
        transform_name: SymId,
        span: Span,
    ) {
        self.require_non_empty_transform(transform_name, span);
        self.require_col_in(self.to, to_col, "target", span);
        if self.from.column(to_col).is_some() {
            self.diags.push(DiagDoc::error(
                E_STORE_MIGRATION_LOSSY,
                span,
                format!(
                    "`BackfillRequired` cannot overwrite existing column `{}`",
                    sym_name(self.interner, to_col)
                ),
            ));
        }
        for &src in source_cols {
            self.require_col_in(self.from, src, "source", span);
        }
        self.record_target_writer(to_col, span);
        let _ = self.indexed.backfill_by_to.insert(to_col, span);
    }

    fn index_convert(
        &mut self,
        from_col: SymId,
        to_col: SymId,
        lossless: bool,
        transform_name: SymId,
        span: Span,
    ) {
        self.require_non_empty_transform(transform_name, span);
        self.require_col_in(self.from, from_col, "source", span);
        self.require_col_in(self.to, to_col, "target", span);
        self.record_source_consumer(from_col, span);
        self.record_target_writer(to_col, span);
        self.check_lossy_allowed(lossless, to_col, span);
        let _ = self
            .indexed
            .convert_by_to
            .insert(to_col, (from_col, lossless, span));
        let _ = self.indexed.convert_by_from.insert(from_col, to_col);
    }

    fn index_drop(
        &mut self,
        from_col: SymId,
        archive_col: Option<SymId>,
        lossless: bool,
        transform_name: SymId,
        span: Span,
    ) {
        self.require_non_empty_transform(transform_name, span);
        self.require_col_in(self.from, from_col, "source", span);
        self.record_source_consumer(from_col, span);
        if let Some(arch) = archive_col {
            self.require_col_in(self.to, arch, "target archive", span);
            self.record_target_writer(arch, span);
            let _ = self.indexed.archive_by_to.insert(arch, (from_col, span));
        }
        let effective_lossless = lossless && archive_col.is_some();
        self.check_lossy_allowed(effective_lossless, from_col, span);
        let _ = self
            .indexed
            .drop_by_from
            .insert(from_col, (archive_col, effective_lossless, span));
    }

    fn index_dedup(&mut self, index_name: SymId, transform_name: SymId, span: Span) {
        self.require_non_empty_transform(transform_name, span);
        let exists_in_to =
            self.to.unique_index(index_name).is_some() || self.to.is_unique_column(index_name);
        if !exists_in_to {
            self.diags.push(DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                span,
                format!(
                    "deduplication step targets unknown unique column/index `{}`",
                    sym_name(self.interner, index_name)
                ),
            ));
        }
        let _ = self.indexed.dedup_by_idx.insert(index_name, span);
    }

    fn index_pk_rebuild(&mut self, transform_name: SymId, injective: bool, span: Span) {
        self.require_non_empty_transform(transform_name, span);
        if self.indexed.pk_rebuild.is_some() {
            self.diags.push(DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                span,
                "duplicate `RebuildPrimaryKey` step in migration plan",
            ));
        }
        if !injective && self.mode == MigrationMode::StrictLossless {
            self.diags.push(DiagDoc::error(
                E_STORE_MIGRATION_LOSSY,
                span,
                "primary key rebuild must be injective under `StrictLossless` migration mode",
            ));
        }
        self.indexed.pk_rebuild = Some((injective, span));
    }

    fn check_overwritten_targets(&mut self) {
        let mut overwritten = Vec::new();
        for (&to_col, &(src_col, span)) in &self.indexed.rename_by_to {
            if src_col != to_col
                && self.from.column(to_col).is_some()
                && !self.indexed.source_consumers.contains(&to_col)
            {
                overwritten.push((to_col, span));
            }
        }
        for (&to_col, &(src_col, _, span)) in &self.indexed.convert_by_to {
            if src_col != to_col
                && self.from.column(to_col).is_some()
                && !self.indexed.source_consumers.contains(&to_col)
            {
                overwritten.push((to_col, span));
            }
        }
        for (&to_col, &(src_col, span)) in &self.indexed.archive_by_to {
            if src_col != to_col
                && self.from.column(to_col).is_some()
                && !self.indexed.source_consumers.contains(&to_col)
            {
                overwritten.push((to_col, span));
            }
        }
        overwritten.sort_unstable_by_key(|&(col, _)| sym_name(self.interner, col));
        for (to_col, span) in overwritten {
            self.diags.push(DiagDoc::error(
                E_STORE_MIGRATION_LOSSY,
                span,
                format!(
                    "migration step overwrites existing column `{}` without explicitly renaming, converting, or dropping it",
                    sym_name(self.interner, to_col)
                ),
            ));
        }
    }

    fn record_source_consumer(&mut self, col: SymId, span: Span) {
        if !self.indexed.source_consumers.insert(col) {
            self.diags.push(DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                span,
                format!(
                    "conflicting migration steps both consume source column `{}`",
                    sym_name(self.interner, col)
                ),
            ));
        }
    }

    fn require_col_in(
        &mut self,
        schema: &ValidatedStoreSchema,
        col: SymId,
        side: &str,
        span: Span,
    ) {
        if schema.column(col).is_none() {
            self.diags.push(DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                span,
                format!(
                    "migration step references missing {side} column `{}`",
                    sym_name(self.interner, col)
                ),
            ));
        }
    }

    fn require_non_empty_transform(&mut self, sym: SymId, span: Span) {
        if sym_name(self.interner, sym).trim().is_empty() {
            self.diags.push(DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                span,
                "migration transform name must not be empty",
            ));
        }
    }

    fn record_target_writer(&mut self, col: SymId, span: Span) {
        if !self.target_writers.insert(col) {
            self.diags.push(DiagDoc::error(
                E_STORE_MIGRATION_BREAKING,
                span,
                format!(
                    "conflicting migration steps both write target column `{}`",
                    sym_name(self.interner, col)
                ),
            ));
        }
    }

    fn check_lossy_allowed(&mut self, lossless: bool, col: SymId, span: Span) {
        if !lossless && self.mode == MigrationMode::StrictLossless {
            self.diags.push(
                DiagDoc::error(
                    E_STORE_MIGRATION_LOSSY,
                    span,
                    format!(
                        "lossy migration transform on `{}` rejected under `StrictLossless` mode",
                        sym_name(self.interner, col)
                    ),
                )
                .with_note("supply a lossless transform (or archive dropped data) or switch to `AllowExplicitLossy`"),
            );
        }
    }
}
