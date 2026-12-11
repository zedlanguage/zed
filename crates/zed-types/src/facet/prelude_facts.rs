//! Complete table of the 35 normative language-defined facts
//! (`design/04-04 §2.4`, `design/05-09 §2`).

#![forbid(unsafe_code)]

use super::FacetTarget;

/// Normative category of a language-defined fact (`design/04-04 §2.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LangFactCategory {
    /// `@assume`, `@fair`, `@sanitizer`, `@cryptosafe`, `@foreign`, `@stateless`, `@borrowed`.
    Trust,
    /// `@hash`, `@export`, `@name`, `@deprecated`, `@docHidden`.
    Build,
    /// `@measure`, `@fuel`, `@decides`, `@exhaustive`, `@exact`, `@ensure`, `@invariant`, `@equivalent`.
    Proof,
    /// `@approx`, `@checked`, `@exactEmulate`.
    Numerics,
    /// `@log`, `@nonblocking`, `@timeout`, `@durable`, `@target`, `@require`, `@thread`, `@after`, `@retry`, `@recovery`, `@concurrency`, `@idempotentWrite`.
    Effects,
}

/// Static descriptor of one language-defined fact (`design/04-04 §2.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LangFactDef {
    /// Fact identifier without leading `@`.
    pub name: &'static str,
    /// Language-defined fact category.
    pub category: LangFactCategory,
    /// Allowed attachment target categories.
    pub targets: FacetTarget,
    /// Whether repeated facts form an unordered set (`true` ONLY for `@export`).
    pub repeatable: bool,
    /// Optional atom name unioned onto evaluation result type (e.g. `Some("timeout")`).
    pub union_result_atom: Option<&'static str>,
}

macro_rules! lf {
    ($name:expr, $category:expr, $targets:expr, $repeatable:expr, $union_atom:expr $(,)?) => {
        LangFactDef {
            name: $name,
            category: $category,
            targets: $targets,
            repeatable: $repeatable,
            union_result_atom: $union_atom,
        }
    };
}

const LANG_FACTS: &[LangFactDef] = &[
    // Trust (7)
    lf!(
        "assume",
        LangFactCategory::Trust,
        FacetTarget::ALL,
        false,
        None,
    ),
    lf!(
        "fair",
        LangFactCategory::Trust,
        FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        false,
        None,
    ),
    lf!(
        "sanitizer",
        LangFactCategory::Trust,
        FacetTarget::FUNCTION,
        false,
        None,
    ),
    lf!(
        "cryptosafe",
        LangFactCategory::Trust,
        FacetTarget::FUNCTION.union(FacetTarget::DECL),
        false,
        None,
    ),
    lf!(
        "foreign",
        LangFactCategory::Trust,
        FacetTarget::FUNCTION.union(FacetTarget::DECL),
        false,
        None,
    ),
    lf!(
        "stateless",
        LangFactCategory::Trust,
        FacetTarget::FUNCTION.union(FacetTarget::DECL),
        false,
        None,
    ),
    lf!(
        "borrowed",
        LangFactCategory::Trust,
        FacetTarget::VALUE.union(FacetTarget::TYPE),
        false,
        None,
    ),
    // Build (5) — `@export` is the SOLE repeatable language-defined fact (§2.3.3)
    lf!(
        "hash",
        LangFactCategory::Build,
        FacetTarget::DECL,
        false,
        None,
    ),
    lf!(
        "export",
        LangFactCategory::Build,
        FacetTarget::FUNCTION.union(FacetTarget::DECL),
        true,
        None,
    ),
    lf!(
        "name",
        LangFactCategory::Build,
        FacetTarget::DECL.union(FacetTarget::FUNCTION),
        false,
        None,
    ),
    lf!(
        "deprecated",
        LangFactCategory::Build,
        FacetTarget::DECL.union(FacetTarget::FUNCTION),
        false,
        None,
    ),
    lf!(
        "docHidden",
        LangFactCategory::Build,
        FacetTarget::DECL.union(FacetTarget::FUNCTION),
        false,
        None,
    ),
    // Proof & Verification (8)
    lf!(
        "measure",
        LangFactCategory::Proof,
        FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        false,
        None,
    ),
    lf!(
        "fuel",
        LangFactCategory::Proof,
        FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        false,
        None,
    ),
    lf!(
        "decides",
        LangFactCategory::Proof,
        FacetTarget::FUNCTION,
        false,
        None,
    ),
    lf!(
        "exhaustive",
        LangFactCategory::Proof,
        FacetTarget::EVAL.union(FacetTarget::FUNCTION),
        false,
        None,
    ),
    lf!(
        "exact",
        LangFactCategory::Proof,
        FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        false,
        None,
    ),
    lf!(
        "ensure",
        LangFactCategory::Proof,
        FacetTarget::FUNCTION.union(FacetTarget::DECL),
        false,
        None,
    ),
    lf!(
        "invariant",
        LangFactCategory::Proof,
        FacetTarget::TYPE.union(FacetTarget::EVAL),
        false,
        None,
    ),
    lf!(
        "equivalent",
        LangFactCategory::Proof,
        FacetTarget::FUNCTION.union(FacetTarget::DECL),
        false,
        None,
    ),
    // Numerics & Approximation (3)
    lf!(
        "approx",
        LangFactCategory::Numerics,
        FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        false,
        None,
    ),
    lf!(
        "checked",
        LangFactCategory::Numerics,
        FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        false,
        None,
    ),
    lf!(
        "exactEmulate",
        LangFactCategory::Numerics,
        FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        false,
        None,
    ),
    // Effects & Runtime (12)
    lf!(
        "idempotentWrite",
        LangFactCategory::Effects,
        FacetTarget::FUNCTION
            .union(FacetTarget::EVAL)
            .union(FacetTarget::PORT)
            .union(FacetTarget::DECL),
        false,
        None,
    ),
    lf!(
        "log",
        LangFactCategory::Effects,
        FacetTarget::PORT.union(FacetTarget::EVAL),
        false,
        None,
    ),
    lf!(
        "nonblocking",
        LangFactCategory::Effects,
        FacetTarget::FUNCTION.union(FacetTarget::PORT),
        false,
        None,
    ),
    lf!(
        "timeout",
        LangFactCategory::Effects,
        FacetTarget::EVAL
            .union(FacetTarget::FUNCTION)
            .union(FacetTarget::PORT),
        false,
        Some("timeout"),
    ),
    lf!(
        "durable",
        LangFactCategory::Effects,
        FacetTarget::PORT.union(FacetTarget::VALUE),
        false,
        None,
    ),
    lf!(
        "target",
        LangFactCategory::Effects,
        FacetTarget::FUNCTION
            .union(FacetTarget::EVAL)
            .union(FacetTarget::DECL),
        false,
        None,
    ),
    lf!(
        "require",
        LangFactCategory::Effects,
        FacetTarget::ALL,
        false,
        None,
    ),
    lf!(
        "thread",
        LangFactCategory::Effects,
        FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        false,
        None,
    ),
    lf!(
        "after",
        LangFactCategory::Effects,
        FacetTarget::EVAL.union(FacetTarget::PORT),
        false,
        None,
    ),
    lf!(
        "retry",
        LangFactCategory::Effects,
        FacetTarget::EVAL.union(FacetTarget::PORT),
        false,
        None,
    ),
    lf!(
        "recovery",
        LangFactCategory::Effects,
        FacetTarget::FUNCTION
            .union(FacetTarget::EVAL)
            .union(FacetTarget::PORT),
        false,
        None,
    ),
    lf!(
        "concurrency",
        LangFactCategory::Effects,
        FacetTarget::FUNCTION.union(FacetTarget::EVAL),
        false,
        None,
    ),
];

/// Returns the static table of all 35 language-defined facts (`design/04-04 §2.4`, `design/05-09 §2`).
#[must_use]
pub const fn language_defined_facts() -> &'static [LangFactDef] {
    LANG_FACTS
}
