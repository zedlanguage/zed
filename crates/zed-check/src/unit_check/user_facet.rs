//! End-to-end user-facet law verification, `#semantic`/`#evidence`/`#hint` kind
//! ceiling enforcement, compile-time-only `::` evidence reads, `without`
//! removability (`units`/`names`/`order` only in prelude), and content-addressed
//! reduction integration (`design/04-04 §2.1–§2.5`).

#![forbid(unsafe_code)]

use std::fmt::Display;

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_types::{
    AttachOutcome, FacetArg, FacetAttachment, FacetId, FacetKind, FacetRegistry, FacetSet,
    FacetTarget, ReductionDef, ReductionId, TypeArena, TypeId,
};

use crate::facet::{
    AttachmentResolution, CheckerStageProfile, FiniteFacetSpec, ProofGrade, ReductionReport,
    apply_reductions, apply_without_checked, attach_checked, check_extension_stage,
    evidence_licenses_rewrite, verify_facet_laws, verify_reduction_laws,
};

use super::E_UNIT_USER_FACET_LAW;

/// Evaluation stage at which a `::facet` read occurs (`design/04-04 §2.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FacetReadStage {
    /// Compile-time stage (permitted for `#semantic`, `#evidence`, and `#hint`).
    CompileTime,
    /// Runtime stage (forbidden for `#evidence` facets per `§2.1`).
    Runtime,
}

/// Verified kind-ceiling and proof-grade summary for a registered facet (`§2.1–§2.3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedFacetRecord {
    /// Content-addressed BLAKE3 identifier.
    pub id: FacetId,
    /// Canonical facet name.
    pub name: String,
    /// Normative kind (`#semantic`, `#evidence`, `#hint`).
    pub kind: FacetKind,
    /// Verification-ladder proof grade achieved by the facet's soundness laws.
    pub grade: ProofGrade,
    /// True iff facts of this facet may license check elimination or optimization rewrites.
    pub licenses_rewrite: bool,
    /// True iff facts of this facet enter value equality (`#semantic` except `order`).
    pub enters_value_equality: bool,
    /// True iff `::` reads of this facet are compile-time-stage only (`#evidence`).
    pub compile_time_only_read: bool,
    /// True iff `x without name(args)` is permitted (`units`, `names`, `order` only in prelude).
    pub removable: bool,
    /// True iff multiple distinct facts of this facet combine into an unordered set.
    pub repeatable: bool,
}

/// End-to-end user-facet and reduction checker enforcing all `§2.1–§2.5` laws.
#[derive(Clone, Debug, Default)]
pub struct UserFacetChecker {
    records: FastHashMap<FacetId, VerifiedFacetRecord>,
}

impl UserFacetChecker {
    /// Seeds a [`UserFacetChecker`] with verified records for all registered
    /// prelude facets in `reg` (`design/04-04 §2.4`).
    #[must_use]
    pub fn with_prelude(reg: &FacetRegistry) -> Self {
        let mut checker = Self::default();
        const PRELUDE_NAMES: &[&str] = &[
            "units",
            "assumedUnits",
            "taint",
            "inexact",
            "precision",
            "order",
            "names",
            "reducer",
            "bits",
            "endian",
            "layout",
            "store",
            "mustConsume",
            "associative",
            "commutative",
            "idempotent",
            "injective",
            "cost",
            "fused",
            "memoized",
            "memoizationArena",
            "noalloc",
            "preallocated",
            "stack",
        ];
        for &name in PRELUDE_NAMES {
            if let Some(def) = reg.get_by_name(name) {
                let rec = build_record(def, ProofGrade::Proved);
                checker.records.insert(def.id, rec);
            }
        }
        checker
    }

    /// Returns the verified kind-ceiling record for `id`, if registered.
    #[must_use]
    pub fn record(&self, id: FacetId) -> Option<&VerifiedFacetRecord> {
        self.records.get(&id)
    }

    /// Verifies and registers a user-defined `Facet(E, V)` (`§2.1–§2.2`):
    /// 1. Checker-stage totality, no ports, definite verdict, no `Axiom`.
    /// 2. Exhaustive 9-law `FiniteLattice` + transfer/projection monotonicity +
    ///    `#evidence` concretization soundness (`verify_facet_laws`).
    /// 3. Kind-ceiling computation (`#semantic` / `#evidence` / `#hint`).
    /// 4. Idempotent BLAKE3 registration into `reg`.
    pub fn register_user_facet<V: PartialEq + Display>(
        &mut self,
        reg: &mut FacetRegistry,
        spec: &FiniteFacetSpec<V>,
        stage: &CheckerStageProfile,
    ) -> Result<VerifiedFacetRecord, Vec<DiagDoc>> {
        let stage_grade = check_extension_stage(stage)?;
        let law_grade =
            verify_facet_laws(spec).map_err(|ce| vec![ce.to_diag(&spec.def.name, stage.span)])?;
        let effective_grade = combine_evidence_grade(spec.def.kind, stage, stage_grade, law_grade);
        let id = reg.register_facet(spec.def.clone()).map_err(|err| {
            vec![DiagDoc::error(
                E_UNIT_USER_FACET_LAW,
                stage.span,
                err.to_string(),
            )]
        })?;
        let rec = build_record(&spec.def, effective_grade);
        self.records.insert(id, rec.clone());
        Ok(rec)
    }

    /// Verifies and registers a user-defined `Reduction(E, R, V)` (`§2.2`):
    /// 1. Checker-stage rules (`check_extension_stage`).
    /// 2. Exhaustive `reduceMono` and (for `#evidence`) `reduceSound` (`verify_reduction_laws`).
    /// 3. Reductivity (`of.le(reduce(e, r), e)` for all `(e, r)`).
    /// 4. Registration in canonical ascending BLAKE3 [`ReductionId`] order.
    pub fn register_user_reduction<V: PartialEq + Display>(
        &self,
        reg: &mut FacetRegistry,
        red: ReductionDef,
        of: &FiniteFacetSpec<V>,
        from: &FiniteFacetSpec<V>,
        stage: &CheckerStageProfile,
    ) -> Result<(ReductionId, ProofGrade), Vec<DiagDoc>> {
        let stage_grade = check_extension_stage(stage)?;
        let law_grade = verify_reduction_laws(&red, of, from)
            .map_err(|ce| vec![ce.to_diag(&red.name, stage.span)])?;
        check_reductivity(&red, of, stage.span)?;
        let effective_grade = combine_evidence_grade(of.def.kind, stage, stage_grade, law_grade);
        let rid = reg.register_reduction(red).map_err(|err| {
            vec![DiagDoc::error(
                E_UNIT_USER_FACET_LAW,
                stage.span,
                err.to_string(),
            )]
        })?;
        Ok((rid, effective_grade))
    }

    /// Enforces `§2.1` `::` read-stage ceilings (`#evidence` facts are readable at
    /// compile-time stage ONLY and rejected at runtime stage).
    pub fn check_read_stage(
        &self,
        reg: &FacetRegistry,
        facet_name: &str,
        stage: FacetReadStage,
        span: Span,
    ) -> Result<&VerifiedFacetRecord, Box<DiagDoc>> {
        let Some(id) = reg.id_by_name(facet_name) else {
            return Err(Box::new(DiagDoc::error(
                E_UNIT_USER_FACET_LAW,
                span,
                format!("unknown facet `{facet_name}` in `::{facet_name}` read"),
            )));
        };
        let Some(rec) = self.records.get(&id) else {
            return Err(Box::new(DiagDoc::error(
                E_UNIT_USER_FACET_LAW,
                span,
                format!("facet `{facet_name}` has not passed law verification"),
            )));
        };
        if stage == FacetReadStage::Runtime && rec.compile_time_only_read {
            return Err(Box::new(
                DiagDoc::error(
                    E_UNIT_USER_FACET_LAW,
                    span,
                    format!(
                        "`#evidence` facet `{facet_name}` cannot be read via `::{facet_name}` at runtime stage"
                    ),
                )
                .with_note(
                    "evidence facets never enter value equality and their `::` reads are compile-time-stage only (§2.1)",
                ),
            ));
        }
        Ok(rec)
    }

    /// Validates and attaches a fact (including curried function-result forwarding
    /// for `@units("m")` and duplicate/derived conflict checks, `§2.3.2–§2.3.3`).
    #[expect(
        clippy::too_many_arguments,
        reason = "forwards attachment validation context to zed_check::facet::attach_checked"
    )]
    pub fn check_attach_facet(
        &self,
        reg: &FacetRegistry,
        arena: &TypeArena,
        set: &mut FacetSet,
        att: FacetAttachment,
        written_target: FacetTarget,
        target_ty: Option<TypeId>,
        span: Span,
    ) -> Result<(AttachmentResolution, AttachOutcome), Box<DiagDoc>> {
        attach_checked(reg, arena, set, att, written_target, target_ty, span)
    }

    /// Enforces `§2.3.5` `without` removability rules (`units`, `names`, and `order`
    /// ONLY in prelude; value expressions only; exact carried argument required).
    pub fn check_without_facet(
        &self,
        reg: &FacetRegistry,
        set: &mut FacetSet,
        facet_name: &str,
        exact_arg: &FacetArg,
        on_type: bool,
        span: Span,
    ) -> Result<(), Box<DiagDoc>> {
        let Some(fid) = reg.id_by_name(facet_name) else {
            return Err(Box::new(DiagDoc::error(
                E_UNIT_USER_FACET_LAW,
                span,
                format!("unknown facet `{facet_name}` in `without`"),
            )));
        };
        apply_without_checked(reg, set, fid, exact_arg, on_type, span).map_err(|mut doc| {
            if facet_name == "taint" {
                *doc = doc.clone().with_repair(
                    RepairOption::single(
                        span,
                        "@sanitizer",
                        "lower `taint` explicitly through a `@sanitizer` boundary",
                    )
                    .with_safety(RepairSafety::CapabilityOrTargetChanging),
                );
            }
            doc
        })
    }

    /// Executes all active verified reductions in deterministic ascending BLAKE3
    /// [`ReductionId`] order until fixpoint stabilization (`§2.2`).
    pub fn run_reductions(
        &self,
        reg: &FacetRegistry,
        initial: &FastHashMap<FacetId, u16>,
        span: Span,
    ) -> Result<ReductionReport, Box<DiagDoc>> {
        apply_reductions(reg, initial, span)
    }
}

fn combine_evidence_grade(
    kind: FacetKind,
    stage: &CheckerStageProfile,
    stage_grade: ProofGrade,
    law_grade: ProofGrade,
) -> ProofGrade {
    if kind == FacetKind::Evidence {
        stage_grade.max(stage.soundness_grade).max(law_grade)
    } else {
        ProofGrade::Proved
    }
}

fn build_record(def: &zed_types::FacetDef, grade: ProofGrade) -> VerifiedFacetRecord {
    let is_order = def.name == "order";
    let licenses_rewrite = def.kind == FacetKind::Evidence && evidence_licenses_rewrite(grade);
    VerifiedFacetRecord {
        id: def.id,
        name: def.name.clone(),
        kind: def.kind,
        grade,
        licenses_rewrite,
        enters_value_equality: def.kind.enters_value_equality(is_order),
        compile_time_only_read: def.kind.is_compile_time_only_read(),
        removable: def.removable,
        repeatable: def.repeatable,
    }
}

fn check_reductivity<V>(
    red: &ReductionDef,
    of: &FiniteFacetSpec<V>,
    span: Span,
) -> Result<(), Vec<DiagDoc>> {
    for e in 0..red.of_len {
        for r in 0..red.from_len {
            if let Some(out) = red.apply(e, r)
                && !of.def.lattice.le(out, e)
            {
                return Err(vec![DiagDoc::error(
                    E_UNIT_USER_FACET_LAW,
                    span,
                    format!(
                        "reduction `{}` is not reductive: reduce({e}, {r}) = {out} is not <= {e}",
                        red.name
                    ),
                )]);
            }
        }
    }
    Ok(())
}
