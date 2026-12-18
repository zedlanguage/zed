//! Machine-applicable verified surface repair edits and typed patch errors.

use std::fmt;

use thiserror::Error;
use zed_span::{FileId, Span};

/// Closed 7-variant semantic safety classification for verified surface repairs
/// (`design/04-07 §4.3`), ordered from least invasive (`FormatOnly`) to most
/// invasive (`ProofWaiver`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RepairSafety {
    /// Changes whitespace, canonical layout, encoding hygiene, or punctuation only.
    FormatOnly,
    /// Preserves runtime behavior identically for every accepted input.
    #[default]
    BehaviorPreserving,
    /// Introduces explicit local error handling or runtime guard without changing exported types.
    LocalControlOrFallback,
    /// Modifies an exported function signature, struct field, or return union.
    ApiChanging,
    /// Alters manifest capability grants, port signatures, or target requirements.
    CapabilityOrTargetChanging,
    /// Opts into bounded approximation, unordered reduction, or quantized carriers.
    PrecisionOrOrderRelaxing,
    /// Introduces an explicit unchecked assumption site (rejected under `--strict`).
    ProofWaiver,
}

impl RepairSafety {
    /// All seven closed [`RepairSafety`] variants ordered from safest to riskiest.
    pub const ALL: [Self; 7] = [
        Self::FormatOnly,
        Self::BehaviorPreserving,
        Self::LocalControlOrFallback,
        Self::ApiChanging,
        Self::CapabilityOrTargetChanging,
        Self::PrecisionOrOrderRelaxing,
        Self::ProofWaiver,
    ];

    /// Returns the canonical kebab-case identifier used in JSON and CLI output.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::FormatOnly => "format-only",
            Self::BehaviorPreserving => "behavior-preserving",
            Self::LocalControlOrFallback => "local-control-or-fallback",
            Self::ApiChanging => "api-changing",
            Self::CapabilityOrTargetChanging => "capability-or-target-changing",
            Self::PrecisionOrOrderRelaxing => "precision-or-order-relaxing",
            Self::ProofWaiver => "proof-waiver",
        }
    }

    /// Returns a concise human-readable summary of this safety class.
    #[must_use]
    pub const fn description(self) -> &'static str {
        match self {
            Self::FormatOnly => "formatting or syntactic punctuation only",
            Self::BehaviorPreserving => "preserves runtime behavior on all accepted inputs",
            Self::LocalControlOrFallback => "adds local fallback or guard without API changes",
            Self::ApiChanging => "changes a declared or exported signature/type",
            Self::CapabilityOrTargetChanging => "changes capability grants, ports, or target mode",
            Self::PrecisionOrOrderRelaxing => "relaxes numeric precision or reduction order",
            Self::ProofWaiver => "introduces an unchecked assumption site",
        }
    }

    /// Parses a [`RepairSafety`] tier from kebab-case, snake_case, or PascalCase text.
    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim() {
            "format-only" | "format_only" | "FormatOnly" => Some(Self::FormatOnly),
            "behavior-preserving" | "behavior_preserving" | "BehaviorPreserving" => {
                Some(Self::BehaviorPreserving)
            }
            "local-control-or-fallback"
            | "local_control_or_fallback"
            | "LocalControlOrFallback" => Some(Self::LocalControlOrFallback),
            "api-changing" | "api_changing" | "ApiChanging" => Some(Self::ApiChanging),
            "capability-or-target-changing"
            | "capability_or_target_changing"
            | "CapabilityOrTargetChanging" => Some(Self::CapabilityOrTargetChanging),
            "precision-or-order-relaxing"
            | "precision_or_order_relaxing"
            | "PrecisionOrOrderRelaxing" => Some(Self::PrecisionOrOrderRelaxing),
            "proof-waiver" | "proof_waiver" | "ProofWaiver" => Some(Self::ProofWaiver),
            _ => None,
        }
    }
}

impl fmt::Display for RepairSafety {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Typed errors returned when validating or applying [`RepairOption`] edits.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DiagError {
    /// An edit targets a different file than the source text being patched.
    #[error("repair edit targets file {found:?}, expected {expected:?}")]
    FileMismatch {
        /// Expected target file.
        expected: FileId,
        /// File named by the edit span.
        found: FileId,
    },
    /// An edit span has `start > end` (constructed directly without `Span::new`).
    #[error(
        "repair edit span {}..{} is inverted (start > end)",
        span.start.0,
        span.end.0
    )]
    InvertedSpan {
        /// Inverted edit span.
        span: Span,
    },
    /// An edit span exceeds the byte length of the source text.
    #[error(
        "repair edit span {}..{} exceeds source length {len}",
        span.start.0,
        span.end.0
    )]
    OutOfBounds {
        /// Out-of-bounds edit span.
        span: Span,
        /// Source text byte length.
        len: usize,
    },
    /// An edit span starts or ends inside a multi-byte UTF-8 character.
    #[error(
        "repair edit span {}..{} splits a UTF-8 character boundary",
        span.start.0,
        span.end.0
    )]
    InvalidCharBoundary {
        /// Misaligned edit span.
        span: Span,
    },
    /// Two edits in the same repair option overlap.
    #[error(
        "repair edits overlap: {}..{} and {}..{}",
        first.start.0,
        first.end.0,
        second.start.0,
        second.end.0
    )]
    OverlappingEdits {
        /// Earlier edit span.
        first: Span,
        /// Overlapping later edit span.
        second: Span,
    },
}

/// Single machine-applicable text edit replacing `span` with `replacement`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TextEdit {
    /// Source byte span to replace.
    pub span: Span,
    /// Replacement UTF-8 text.
    pub replacement: String,
}

/// Single-span candidate repair edit (backwards-compatible shorthand for [`RepairOption`]).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Repair {
    /// Span replaced by `replacement`.
    pub span: Span,
    /// Replacement source text.
    pub replacement: String,
    /// Human-readable description of the repair.
    pub description: String,
}

/// Candidate machine-applicable surface repair consisting of one or more verified edits.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RepairOption {
    /// Plain-English description of the repair action.
    pub description: String,
    /// Non-overlapping text edits applied together.
    pub edits: Vec<TextEdit>,
    /// Normative semantic safety tier (`design/04-07 §4.3`).
    pub safety: RepairSafety,
}

impl RepairOption {
    /// Creates a repair option with a single replacement span (defaulting to
    /// [`RepairSafety::BehaviorPreserving`]; refine via [`Self::with_safety`]).
    #[must_use]
    pub fn single(
        span: Span,
        replacement: impl Into<String>,
        description: impl Into<String>,
    ) -> Self {
        Self {
            description: description.into(),
            edits: vec![TextEdit {
                span,
                replacement: replacement.into(),
            }],
            safety: RepairSafety::BehaviorPreserving,
        }
    }

    /// Creates a coordinated multi-edit repair option (defaulting to
    /// [`RepairSafety::BehaviorPreserving`]; refine via [`Self::with_safety`]).
    #[must_use]
    pub fn multi(description: impl Into<String>, edits: Vec<TextEdit>) -> Self {
        Self {
            description: description.into(),
            edits,
            safety: RepairSafety::BehaviorPreserving,
        }
    }

    /// Attaches an explicit [`RepairSafety`] classification to this repair.
    #[must_use]
    pub const fn with_safety(mut self, safety: RepairSafety) -> Self {
        self.safety = safety;
        self
    }

    /// Returns `true` iff this repair option carries at least one machine-applicable
    /// source text edit (`A1-19`, `design/04-07 §1`).
    #[must_use]
    pub fn is_machine_applicable(&self) -> bool {
        !self.edits.is_empty()
    }

    /// Validates all edits against `source` (in `file`) and produces the patched
    /// source text in `O(n + e log e)` without mutating `source`.
    pub fn apply(&self, source: &str, file: FileId) -> Result<String, DiagError> {
        if let [edit] = self.edits.as_slice() {
            validate_single_edit(edit, source, file)?;
            let start = edit.span.start.as_usize();
            let end = edit.span.end.as_usize();
            let cap = source
                .len()
                .saturating_sub(end - start)
                .saturating_add(edit.replacement.len());
            let mut out = String::with_capacity(cap);
            out.push_str(&source[..start]);
            out.push_str(&edit.replacement);
            out.push_str(&source[end..]);
            return Ok(out);
        }
        let mut ordered: Vec<&TextEdit> = self.edits.iter().collect();
        if !ordered.is_sorted_by_key(|e| (e.span.start, e.span.end)) {
            ordered.sort_by_key(|e| (e.span.start, e.span.end));
        }

        let mut prev: Option<Span> = None;
        let mut delta_add = 0usize;
        let mut delta_sub = 0usize;
        for edit in &ordered {
            validate_single_edit(edit, source, file)?;
            if let Some(prev_span) = prev
                && edit.span.start < prev_span.end
            {
                return Err(DiagError::OverlappingEdits {
                    first: prev_span,
                    second: edit.span,
                });
            }
            delta_add = delta_add.saturating_add(edit.replacement.len());
            delta_sub = delta_sub.saturating_add(edit.span.len() as usize);
            prev = Some(edit.span);
        }

        let cap = source
            .len()
            .saturating_sub(delta_sub)
            .saturating_add(delta_add);
        let mut out = String::with_capacity(cap);
        let mut cursor = 0usize;
        for edit in ordered {
            let start = edit.span.start.as_usize();
            let end = edit.span.end.as_usize();
            if let Some(unchanged) = source.get(cursor..start) {
                out.push_str(unchanged);
            }
            out.push_str(&edit.replacement);
            cursor = end;
        }
        if let Some(tail) = source.get(cursor..) {
            out.push_str(tail);
        }
        Ok(out)
    }
}

impl From<Repair> for RepairOption {
    fn from(r: Repair) -> Self {
        Self::single(r.span, r.replacement, r.description)
    }
}

#[inline]
fn validate_single_edit(edit: &TextEdit, source: &str, file: FileId) -> Result<(), DiagError> {
    if edit.span.file != file {
        return Err(DiagError::FileMismatch {
            expected: file,
            found: edit.span.file,
        });
    }
    let start = edit.span.start.as_usize();
    let end = edit.span.end.as_usize();
    if start > end {
        return Err(DiagError::InvertedSpan { span: edit.span });
    }
    if end > source.len() {
        return Err(DiagError::OutOfBounds {
            span: edit.span,
            len: source.len(),
        });
    }
    if !source.is_char_boundary(start) || !source.is_char_boundary(end) {
        return Err(DiagError::InvalidCharBoundary { span: edit.span });
    }
    Ok(())
}
