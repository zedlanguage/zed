//! Core model types, layout erasure plans, interface-predicate contracts, and
//! structured [`DiagDoc`] + [`RepairOption`] synthesis for `@erased`.

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;

use super::{
    E_ERASED_IMPURE_EXPR, E_ERASED_INTERFACE_VIOLATION, E_ERASED_INVALID_ANNOT,
    E_ERASED_RUNTIME_READ, ERASED_INTERFACE_HASH_TAG, ERASED_LAYOUT_HASH_TAG,
};

/// Specification vs runtime evaluation context enforced on every AST node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpecContext {
    /// Executable runtime code: reading any `@erased` field or binding is forbidden.
    Runtime,
    /// `law` / `@law(...)` proposition context.
    Law,
    /// `@ensure(...)` postcondition context.
    Ensure,
    /// `@invariant(...)` invariant context.
    Invariant,
    /// `proof` / `@proof(...)` justification context.
    Proof,
    /// Body or initializer of another `@erased` field or predicate.
    ErasedExpr,
}

impl SpecContext {
    /// Returns `true` iff `@erased` reads are permitted in this context.
    #[must_use]
    pub const fn allows_erased_read(self) -> bool {
        !matches!(self, Self::Runtime)
    }

    /// Returns `true` iff pure-expression discipline is enforced (all `@erased`
    /// definitions and specification predicates).
    #[must_use]
    pub const fn requires_pure_expr(self) -> bool {
        !matches!(self, Self::Runtime)
    }
}

/// Metadata for a single `@erased` struct field (`design/04-06 §5`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ErasedFieldSpec {
    /// Owning struct name.
    pub struct_name: SymId,
    /// Field name.
    pub field_name: SymId,
    /// `true` when declared `@erased local ...` (module-private ghost state).
    pub is_local: bool,
    /// Rendered field type spelling.
    pub ty_name: String,
    /// Declaration span of the field.
    pub span: Span,
}

/// One field entry inside an [`ErasedLayoutPlan`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ErasedLayoutField {
    /// Field name.
    pub name: SymId,
    /// `true` iff this field is `@erased` (guaranteed `runtime_bytes == 0`).
    pub is_erased: bool,
    /// `true` iff this field was marked `local`.
    pub is_local: bool,
    /// Runtime memory size in bytes (`0` for every `@erased` field).
    pub runtime_bytes: u64,
    /// Byte offset inside the runtime struct (`None` for every `@erased` field).
    pub runtime_offset: Option<u64>,
}

/// Post-erasure runtime memory layout plan for a struct before `ResidualZir`,
/// memory layout, `@noalloc`, `@preallocated`, and `@cost` accounting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasedLayoutPlan {
    /// Owning struct name.
    pub struct_name: SymId,
    /// All fields in declaration order with exact runtime vs erased accounting.
    pub fields: Vec<ErasedLayoutField>,
    /// Strictly filtered runtime-only fields passed to codegen & cost accounting.
    pub runtime_fields: Vec<SymId>,
    /// Erased ghost fields stripped prior to `ResidualZir`.
    pub erased_fields: Vec<SymId>,
    /// Total runtime byte footprint across non-erased fields only.
    pub total_runtime_bytes: u64,
    /// Total runtime byte footprint contributed by `@erased` fields (always `0`).
    pub erased_runtime_bytes: u64,
    /// Canonical BLAKE3 digest over ONLY runtime fields — strictly invariant
    /// under adding, removing, or modifying `@erased` fields.
    pub runtime_layout_digest: Digest,
}

impl ErasedLayoutPlan {
    /// Computes the canonical BLAKE3 digest over runtime-only field layouts.
    #[must_use]
    pub fn compute_runtime_digest(
        struct_name: SymId,
        fields: &[ErasedLayoutField],
        interner: &Interner,
    ) -> Digest {
        let mut h = Hasher::new(Domain::Type);
        h.write_str(ERASED_LAYOUT_HASH_TAG);
        h.write_str(interner.resolve(struct_name).unwrap_or("_"));
        let runtime_count = fields.iter().filter(|f| !f.is_erased).count();
        h.write_u64(runtime_count as u64);
        for field in fields {
            if field.is_erased {
                continue;
            }
            h.write_str(interner.resolve(field.name).unwrap_or("_"));
            h.write_u64(field.runtime_bytes);
            h.write_u64(field.runtime_offset.unwrap_or(0));
        }
        h.finish()
    }
}

/// Abstract `@erased` specification predicate declared inside an `interface`
/// (`design/04-01 §4.2(7)`, `design/04-06 §5`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ErasedInterfacePredicate {
    /// Predicate name (e.g., `contains`, `model_size`, `sorted`).
    pub name: SymId,
    /// Positional parameter names in signature order.
    pub param_names: Vec<SymId>,
    /// Canonical BLAKE3 digest of the predicate signature.
    pub signature_digest: Digest,
    /// Declaration span.
    pub span: Span,
}

/// Interface specification combining runtime members, `@erased` abstract
/// specification predicates, and abstract `law` obligations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasedInterfaceSpec {
    /// Interface name (e.g., `Map`, `Seq`, `Hasher`).
    pub name: SymId,
    /// Runtime member names exposed by every conforming provider.
    pub runtime_members: Vec<SymId>,
    /// Abstract `@erased` specification predicates required of every provider.
    pub erased_predicates: Vec<ErasedInterfacePredicate>,
    /// Abstract `law` obligations `(law_name, canonical_law_digest)`.
    pub law_obligations: Vec<(String, Digest)>,
}

impl ErasedInterfaceSpec {
    /// Computes the canonical interface signature digest used for interface-pinned
    /// caller proof reuse (`design/04-06 §4.3(3)`).
    ///
    /// Depends ONLY on the interface contract (runtime member names, `@erased`
    /// predicate signatures, and law digests) — NEVER on any provider's private
    /// implementation digest.
    #[must_use]
    pub fn interface_digest(&self, interner: &Interner) -> Digest {
        let mut h = Hasher::new(Domain::Type);
        h.write_str(ERASED_INTERFACE_HASH_TAG);
        h.write_str(interner.resolve(self.name).unwrap_or("_"));

        let mut rt_names: Vec<&str> = self
            .runtime_members
            .iter()
            .map(|&s| interner.resolve(s).unwrap_or("_"))
            .collect();
        rt_names.sort_unstable();
        h.write_u64(rt_names.len() as u64);
        for name in rt_names {
            h.write_str(name);
        }

        let mut pred_sigs: Vec<(&str, Digest)> = self
            .erased_predicates
            .iter()
            .map(|p| (interner.resolve(p.name).unwrap_or("_"), p.signature_digest))
            .collect();
        pred_sigs.sort_unstable();
        h.write_u64(pred_sigs.len() as u64);
        for (name, sig) in pred_sigs {
            h.write_str(name);
            h.write_digest(sig);
        }

        let mut laws: Vec<(&str, Digest)> = self
            .law_obligations
            .iter()
            .map(|(n, d)| (n.as_str(), *d))
            .collect();
        laws.sort_unstable();
        h.write_u64(laws.len() as u64);
        for (name, dig) in laws {
            h.write_str(name);
            h.write_digest(dig);
        }
        h.finish()
    }
}

/// Concrete provider model checked against an [`ErasedInterfaceSpec`] (e.g.
/// `LinearMap` or `PamMap` implementing `Map`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErasedProviderSpec {
    /// Provider type name.
    pub name: SymId,
    /// Private implementation digest (intentionally excluded from interface signatures).
    pub impl_digest: Digest,
    /// Runtime members supplied by this provider.
    pub runtime_members: Vec<SymId>,
    /// Concrete implementations of `@erased` interface predicates `(name, is_pure, span)`.
    pub erased_predicate_impls: Vec<(SymId, bool, Span)>,
    /// Law obligation digests proved by this provider.
    pub proved_laws: Vec<Digest>,
    /// Declaration span of the provider.
    pub span: Span,
}

/// Structured fail-closed refusal emitted by `@erased` checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ErasedRefusal {
    /// Attempted to read an `@erased` field or declaration from runtime code.
    RuntimeRead {
        /// Exact span of the forbidden runtime read.
        span: Span,
        /// Owning struct name (or `"unit"` for top-level `@erased` items).
        owner: String,
        /// Name of the `@erased` field or declaration read at runtime.
        field: String,
        /// Whether the target is a struct field (`true`) or a top-level item (`false`).
        is_field: bool,
    },
    /// Effectful/impure operation inside an `@erased` field initializer or predicate.
    ImpureExpr {
        /// Exact span of the impure expression or statement.
        span: Span,
        /// Description of the forbidden effectful construct.
        construct: String,
    },
    /// Malformed `@erased(...)` annotation (unknown field, non-identifier arg, etc.).
    InvalidAnnot {
        /// Span of the annotation or bad argument.
        span: Span,
        /// Plain-English explanation.
        detail: String,
    },
    /// Concrete provider failed to satisfy an [`ErasedInterfaceSpec`] obligation.
    InterfaceViolation {
        /// Provider or predicate span.
        span: Span,
        /// Plain-English violation detail.
        detail: String,
    },
}

impl ErasedRefusal {
    /// Returns the permanent diagnostic code for this refusal.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::RuntimeRead { .. } => E_ERASED_RUNTIME_READ,
            Self::ImpureExpr { .. } => E_ERASED_IMPURE_EXPR,
            Self::InvalidAnnot { .. } => E_ERASED_INVALID_ANNOT,
            Self::InterfaceViolation { .. } => E_ERASED_INTERFACE_VIOLATION,
        }
    }

    /// Renders this refusal as a structured [`DiagDoc`] with verified closed
    /// [`RepairOption`]s.
    #[must_use]
    pub fn to_diag(&self) -> DiagDoc {
        match self {
            Self::RuntimeRead {
                span,
                owner,
                field,
                is_field,
            } => {
                let kind = if *is_field { "field" } else { "declaration" };
                let diag = DiagDoc::error(
                    E_ERASED_RUNTIME_READ,
                    *span,
                    format!(
                        "cannot read `@erased` {kind} `{owner}.{field}` in runtime code; `@erased` members erase to 0 runtime bytes"
                    ),
                )
                .with_note(
                    "reads of `@erased` members are permitted exclusively inside `law`, `@ensure`, `@invariant`, `proof`, and other `@erased` expressions",
                );
                diag.with_repair(RepairOption::single(
                    *span,
                    format!("@ensure({field})"),
                    "move this read into a specification context (`@ensure`, `@invariant`, `law`, or `proof`)",
                ))
            }
            Self::ImpureExpr { span, construct } => DiagDoc::error(
                E_ERASED_IMPURE_EXPR,
                *span,
                format!(
                    "`@erased` specification expression cannot perform effectful `{construct}`"
                ),
            )
            .with_note("`@erased` fields and predicates must be pure Zed expressions"),
            Self::InvalidAnnot { span, detail } => {
                DiagDoc::error(E_ERASED_INVALID_ANNOT, *span, detail.clone())
            }
            Self::InterfaceViolation { span, detail } => {
                DiagDoc::error(E_ERASED_INTERFACE_VIOLATION, *span, detail.clone())
            }
        }
    }
}
