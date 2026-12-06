//! Typed errors and verified diagnostic/repair renderers for algebraic
//! `theory`/`model` checking, operator elaboration, morphisms, and `#chain`.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_diag::{DiagDoc, RepairOption};
use zed_span::Span;

use super::model::TheoryId;
use super::{
    E_CHAIN_INVALID_STEP, E_MODEL_MISSING_MEMBER, E_MODEL_TYPE_MISMATCH, E_MODEL_UNPROVED_LAW,
    E_THEORY_DUPLICATE_MEMBER, E_THEORY_FORWARD_REF, E_THEORY_IMPORT_CYCLE,
    E_THEORY_MORPHISM_INVALID, E_THEORY_NO_LAWS, E_THEORY_OP_AMBIGUOUS,
    E_THEORY_OP_REFUTED_CARRIER, E_THEORY_OP_REQUIRES_COMM, E_THEORY_UNKNOWN_BASE,
};

/// Typed errors emitted by algebraic theory registration, model checking,
/// operator elaboration, theory morphisms, and `#chain` verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TheoryError {
    /// Theory declares zero own or inherited `law` members.
    #[error("theory `{theory}` must declare or import at least one `law` member")]
    NoLaws {
        /// Theory name.
        theory: String,
        /// Declaration span.
        span: Span,
    },
    /// Cyclic theory import chain detected.
    #[error("cyclic theory import detected: {cycle}")]
    ImportCycle {
        /// Formatted cycle path.
        cycle: String,
        /// Declaration span.
        span: Span,
    },
    /// Imported base theory identifier does not exist.
    #[error("theory `{theory}` imports unknown base theory `{base:?}`")]
    UnknownBaseTheory {
        /// Importing theory name.
        theory: String,
        /// Missing base handle.
        base: TheoryId,
        /// Import clause span.
        span: Span,
    },
    /// Duplicate or conflicting member inside a theory declaration.
    #[error("duplicate or conflicting member `{member}` in theory `{theory}`: {detail}")]
    DuplicateMember {
        /// Theory name.
        theory: String,
        /// Conflicting member name.
        member: String,
        /// Detail explanation.
        detail: String,
        /// Member span.
        span: Span,
    },
    /// Partial operation references a later operation in the same theory.
    #[error("operation `{op}` in theory `{theory}` forward-references later operation `{target}`")]
    ForwardRef {
        /// Theory name.
        theory: String,
        /// Operation with forward reference.
        op: String,
        /// Later operation referenced prematurely.
        target: String,
        /// Operation span.
        span: Span,
    },
    /// Model omits a required operation or `@erased` predicate.
    #[error("model `{model}` is missing required {kind} `{member}` of theory `{theory}`")]
    MissingMember {
        /// Model name.
        model: String,
        /// Theory name.
        theory: String,
        /// `"operation"` or `"@erased predicate"`.
        kind: &'static str,
        /// Missing member name.
        member: String,
        /// Model span.
        span: Span,
    },
    /// Model operation fails signature/partial-arrow checking or `@erased` predicate is impure.
    #[error("model `{model}.{member}` violates contract of theory `{theory}`: {detail}")]
    MemberMismatch {
        /// Model name.
        model: String,
        /// Theory name.
        theory: String,
        /// Violating member name.
        member: String,
        /// Detailed reason.
        detail: String,
        /// Member span.
        span: Span,
    },
    /// Model failed to prove a law at proof grade or carrier refuted an axiom.
    #[error("model `{model}` failed law `{law}` of theory `{theory}`: {detail}")]
    UnprovedLaw {
        /// Model name.
        model: String,
        /// Theory name.
        theory: String,
        /// Unproved or refuted law name.
        law: String,
        /// Detailed explanation or counterexample.
        detail: String,
        /// Span.
        span: Span,
    },
    /// `+` or `/` operator notation requires an explicit commutativity law.
    #[error("operator `{op}` on theory `{theory}` requires commutativity law on `{required_op}`")]
    OpRequiresCommutativity {
        /// Surface operator (`"+"` or `"/"`).
        op: &'static str,
        /// Theory name.
        theory: String,
        /// Required commutative operation (`"add"` or `"mul"`).
        required_op: &'static str,
        /// Expression span.
        span: Span,
    },
    /// Two theory parameters over the same carrier supply the same field.
    #[error(
        "ambiguous operator `{op}` (field `{field}`) across theory parameters `{first}` and `{second}`"
    )]
    AmbiguousTheoryOp {
        /// Surface operator string.
        op: &'static str,
        /// Ambiguous field name.
        field: String,
        /// First candidate parameter name.
        first: String,
        /// Second candidate parameter name.
        second: String,
        /// Expression span.
        span: Span,
    },
    /// Theory with `inv` used on a carrier with refuted carrier axioms.
    #[error(
        "theory `{theory}` with `inv` cannot be elaborated on carrier `{carrier}` with refuted axioms"
    )]
    RefutedCarrierForInv {
        /// Theory name.
        theory: String,
        /// Carrier name.
        carrier: String,
        /// Expression span.
        span: Span,
    },
    /// Invalid theory morphism mapping.
    #[error(
        "theory morphism `{morphism}` from `{source_theory}` to `{target_theory}` is invalid: {detail}"
    )]
    InvalidMorphism {
        /// Morphism name.
        morphism: String,
        /// Source theory name.
        source_theory: String,
        /// Target theory name.
        target_theory: String,
        /// Detailed explanation.
        detail: String,
        /// Span.
        span: Span,
    },
    /// Invalid `#chain` equational or ordered derivation step.
    #[error("invalid `#chain` derivation at step {step}: {detail}")]
    ChainInvalidStep {
        /// Zero-based failing step index.
        step: usize,
        /// Detailed reason.
        detail: String,
        /// Step span.
        span: Span,
    },
}

impl TheoryError {
    /// Returns the permanent diagnostic code for this error.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::NoLaws { .. } => E_THEORY_NO_LAWS,
            Self::ImportCycle { .. } => E_THEORY_IMPORT_CYCLE,
            Self::UnknownBaseTheory { .. } => E_THEORY_UNKNOWN_BASE,
            Self::DuplicateMember { .. } => E_THEORY_DUPLICATE_MEMBER,
            Self::ForwardRef { .. } => E_THEORY_FORWARD_REF,
            Self::MissingMember { .. } => E_MODEL_MISSING_MEMBER,
            Self::MemberMismatch { .. } => E_MODEL_TYPE_MISMATCH,
            Self::UnprovedLaw { .. } => E_MODEL_UNPROVED_LAW,
            Self::OpRequiresCommutativity { .. } => E_THEORY_OP_REQUIRES_COMM,
            Self::AmbiguousTheoryOp { .. } => E_THEORY_OP_AMBIGUOUS,
            Self::RefutedCarrierForInv { .. } => E_THEORY_OP_REFUTED_CARRIER,
            Self::InvalidMorphism { .. } => E_THEORY_MORPHISM_INVALID,
            Self::ChainInvalidStep { .. } => E_CHAIN_INVALID_STEP,
        }
    }

    /// Renders this error into a structured [`DiagDoc`] with verified repairs where applicable.
    #[must_use]
    pub fn to_diag(&self) -> DiagDoc {
        match self {
            Self::AmbiguousTheoryOp {
                field,
                first,
                second,
                span,
                ..
            } => DiagDoc::error(self.code(), *span, self.to_string())
                .with_repair(RepairOption::single(
                    *span,
                    format!("{first}.{field}(a, b)"),
                    format!("qualify call using `{first}.{field}`"),
                ))
                .with_repair(RepairOption::single(
                    *span,
                    format!("{second}.{field}(a, b)"),
                    format!("qualify call using `{second}.{field}`"),
                )),
            Self::OpRequiresCommutativity {
                required_op, span, ..
            } => DiagDoc::error(self.code(), *span, self.to_string()).with_note(format!(
                "declare a commutativity law on `{required_op}` or invoke `{required_op}(a, b)` explicitly"
            )),
            Self::NoLaws { span, .. }
            | Self::ImportCycle { span, .. }
            | Self::UnknownBaseTheory { span, .. }
            | Self::DuplicateMember { span, .. }
            | Self::ForwardRef { span, .. }
            | Self::MissingMember { span, .. }
            | Self::MemberMismatch { span, .. }
            | Self::UnprovedLaw { span, .. }
            | Self::RefutedCarrierForInv { span, .. }
            | Self::InvalidMorphism { span, .. }
            | Self::ChainInvalidStep { span, .. } => {
                DiagDoc::error(self.code(), *span, self.to_string())
            }
        }
    }
}
