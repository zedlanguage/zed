//! Sensitive taint sinks (SQL query text, command executables, markup templates,
//! regex patterns), auditable `@sanitizer` trust-point reporting, `without taint`
//! rejection, and structured diagnostic synthesis (`design/04-04 §2.3.5 & §6.1`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_resolve::DefId;
use zed_span::Span;
use zed_types::{FacetArg, FacetRegistry, FacetSet};

use crate::facet::apply_without_checked;

use super::lattice::{TaintLattice, TaintSet};
use super::{
    E_TAINT_NOT_REMOVABLE, E_TAINT_PARAM_VIOLATION, E_TAINT_RETURN_VIOLATION,
    E_TAINT_SINK_VIOLATION,
};

/// Category of sensitive taint sink enforced by [`TaintConfig`] (`design/04-04 §6.1(3)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TaintSinkKind {
    /// SQL query text sink (bound parameters accept arbitrary taint).
    SqlQuery,
    /// Child-process executable path sink (`spawn`/`run` never invoke a shell).
    CommandExec,
    /// HTML / markup template sink (escaping slots accept arbitrary taint).
    MarkupTemplate,
    /// Compiled regular-expression pattern sink (matched subject accepts arbitrary taint).
    RegexPattern,
    /// User-configured domain-specific clean sink.
    Custom,
}

impl TaintSinkKind {
    /// Concise category label for diagnostics.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::SqlQuery => "SQL query sink",
            Self::CommandExec => "command executable sink",
            Self::MarkupTemplate => "markup template sink",
            Self::RegexPattern => "regex pattern sink",
            Self::Custom => "clean taint sink",
        }
    }
}

/// Declarative rule describing which argument slots of a sink demand `#clean`
/// while leaving structured parameter slots open to arbitrary taint (`§6.1(3)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaintSinkRule {
    /// Function or method name matched at call sites.
    pub name: String,
    /// Semantic sink category for diagnostics and audit reports.
    pub kind: TaintSinkKind,
    /// Positional argument indices (0-based after receiver on methods) demanding `#clean`.
    pub clean_arg_slots: Vec<usize>,
    /// Named argument labels demanding `#clean` regardless of position.
    pub clean_arg_labels: Vec<String>,
    /// When `true` (e.g., `spawn(argv)`), an array-literal argument `[exe, args...]`
    /// checks only element `0` (`exe`) as `#clean` while allowing tainted trailing args.
    pub check_first_array_elem: bool,
    /// `true` iff this rule applies to UFCS/method call receivers (`db.query(...)`).
    pub allow_method_call: bool,
}

impl TaintSinkRule {
    /// Returns `true` iff positional index `slot` or argument label `label` demands `#clean`.
    ///
    /// Unrecognized labels fail closed (returning `true`) regardless of positional slot so
    /// reordered named arguments cannot bypass a clean-only sink.
    #[must_use]
    pub fn demands_clean_arg(&self, slot: usize, label: Option<&str>) -> bool {
        if let Some(lbl) = label {
            if self.clean_arg_labels.iter().any(|l| l == lbl) {
                return true;
            }
            return !self.is_known_non_clean_label(lbl);
        }
        self.clean_arg_slots.contains(&slot)
    }

    fn is_known_non_clean_label(&self, lbl: &str) -> bool {
        match self.kind {
            TaintSinkKind::SqlQuery => matches!(lbl, "params" | "bindings" | "values"),
            TaintSinkKind::CommandExec => matches!(lbl, "env" | "cwd" | "stdin"),
            TaintSinkKind::MarkupTemplate => {
                matches!(lbl, "data" | "ctx" | "context" | "params" | "values")
            }
            TaintSinkKind::RegexPattern => {
                matches!(lbl, "subject" | "text" | "input" | "haystack")
            }
            TaintSinkKind::Custom => false,
        }
    }

    /// `true` for handle-receiver methods (`db.query(sql)`, `db.exec(sql)`,
    /// `proc.run(argv)`, `proc.spawn(argv)`, `proc.osSpawn(argv)`) whose
    /// receiver is a handle when slot 0 is supplied by a positional or clean-labeled arg.
    pub(super) fn is_handle_receiver_method(&self) -> bool {
        matches!(
            self.name.as_str(),
            "query" | "exec" | "run" | "spawn" | "osSpawn"
        )
    }
}

/// Configuration controlling sink rules, prelude sanitizers, and `@cryptosafe`
/// secret preservation (`design/04-04 §6.1 & §7.1`).
#[derive(Clone, Debug)]
pub struct TaintConfig {
    /// Registered sensitive clean-only sink rules.
    pub sinks: Vec<TaintSinkRule>,
    /// Prelude sanitizer names accepted ONLY when unresolved/prelude (never shadowed).
    pub prelude_sanitizers: Vec<String>,
    /// When `true`, `@sanitizer` does not erase `#secret` timing tracking inside `@cryptosafe`.
    pub strict_cryptosafe_secrets: bool,
    /// Optional pre-configured custom taint lattice (defaults to `#clean < #untrusted`).
    pub base_lattice: TaintLattice,
}

impl Default for TaintConfig {
    fn default() -> Self {
        Self::standard()
    }
}

impl TaintConfig {
    /// Builds the normative standard taint configuration covering SQL, command,
    /// markup, regex sinks and prelude `sanitize`/`htmlEscape` (`design/04-04 §6.1`).
    #[must_use]
    pub fn standard() -> Self {
        Self {
            sinks: standard_sinks(),
            prelude_sanitizers: vec![
                "sanitize".to_owned(),
                "htmlEscape".to_owned(),
                "escapeHtml".to_owned(),
            ],
            strict_cryptosafe_secrets: true,
            base_lattice: TaintLattice::standard(),
        }
    }

    /// Appends a custom sink rule to this configuration.
    #[must_use]
    pub fn with_sink(mut self, rule: TaintSinkRule) -> Self {
        self.sinks.push(rule);
        self
    }

    /// Replaces the starting [`TaintLattice`] (for custom partial-order lattices).
    #[must_use]
    pub fn with_lattice(mut self, lattice: TaintLattice) -> Self {
        self.base_lattice = lattice;
        self
    }

    /// Finds the first matching sink rule for `name` (filtering method calls).
    #[must_use]
    pub fn find_sink(&self, name: &str, is_method: bool) -> Option<&TaintSinkRule> {
        self.sinks
            .iter()
            .find(|r| r.name == name && (!is_method || r.allow_method_call))
    }

    /// Returns `true` iff `name` is a configured prelude sanitizer.
    #[must_use]
    pub fn is_prelude_sanitizer(&self, name: &str) -> bool {
        self.prelude_sanitizers.iter().any(|s| s == name)
    }
}

/// Auditable trust-point record emitted for every `@sanitizer` boundary (`§6.1(3)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SanitizerAuditEntry {
    /// Definition handle (`None` for prelude sanitizers without a local declaration).
    pub def_id: Option<DefId>,
    /// Canonical sanitizer name.
    pub name: String,
    /// Declaration span (or first live call span for prelude sanitizers).
    pub span: Span,
    /// Joined taint across all live arguments observed entering this sanitizer.
    pub observed_input_taint: TaintSet,
    /// Declared lowered output taint (`#clean` by default).
    pub output_taint: TaintSet,
    /// Count of live call sites invoking this sanitizer.
    pub call_count: usize,
    /// `true` iff this entry represents a standard-prelude sanitizer.
    pub is_prelude: bool,
}

/// Classification of a statically detected taint safety violation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TaintViolationKind {
    /// Tainted data reached a clean-only sink argument (`sqlQuery`, `spawn`, etc.).
    Sink {
        /// Sink function or method name.
        sink_name: String,
        /// Sink category.
        kind: TaintSinkKind,
        /// Violating positional argument index.
        arg_slot: usize,
    },
    /// Non-`@sanitizer` function returned data more tainted than its declared return facet.
    Return {
        /// Enclosing function or method name.
        fn_name: String,
    },
    /// Call site passed data more tainted than the callee parameter's declared taint bound.
    Param {
        /// Callee name.
        callee_name: String,
        /// Violating parameter index.
        param_idx: usize,
    },
    /// Attempted to strip `taint` via `without taint(...)` (`design/04-04 §2.3.5`).
    NonRemovableWithout,
    /// Malformed or capacity-exceeding `taint(...)` / `@secret` lattice facet.
    InvalidFacet,
}

/// Structured taint safety violation paired with its formatted [`DiagDoc`].
#[derive(Clone, Debug)]
pub struct TaintViolation {
    /// Specific violation category.
    pub kind: TaintViolationKind,
    /// Computed live taint reaching the boundary.
    pub actual: TaintSet,
    /// Maximum taint allowed at the boundary.
    pub expected_max: TaintSet,
    /// Primary offending source span.
    pub span: Span,
    /// Optional secondary span of the boundary declaration.
    pub boundary_span: Option<Span>,
    /// Structured compiler diagnostic with actionable repair options.
    pub diag: DiagDoc,
}

/// Validates and deterministically rejects `without taint(...)` using the
/// canonical prelude `FacetRegistry` (`design/04-04 §2.3.5`: `taint` is
/// non-removable and may be lowered exclusively by `@sanitizer`).
pub fn check_taint_without_rejected(
    label_name: &str,
    on_type: bool,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let reg = FacetRegistry::with_prelude();
    let clean = label_name.trim_start_matches('#');
    if let Some(taint_id) = reg.id_by_name("taint") {
        let mut set = FacetSet::new();
        let arg = FacetArg::Atom(clean.to_owned());
        let _ = apply_without_checked(&reg, &mut set, taint_id, &arg, on_type, span);
    }
    Err(Box::new(
        DiagDoc::error(
            E_TAINT_NOT_REMOVABLE,
            span,
            format!(
                "`without taint(#{clean})` is forbidden: `taint` is non-removable and can be lowered \
                    only by a `@sanitizer` function",
            ),
        )
        .with_note("pass the value through a `@sanitizer`-annotated boundary instead of `without \
            taint(...)`"),
    ))
}

pub(super) fn make_sink_violation(
    rule: &TaintSinkRule,
    arg_slot: usize,
    actual: TaintSet,
    span: Span,
    lattice: &TaintLattice,
) -> TaintViolation {
    let actual_str = lattice.format_set(actual);
    let hint = match rule.kind {
        TaintSinkKind::SqlQuery => {
            "pass tainted values in bound SQL parameter slots or sanitize through a `@sanitizer`"
        }
        TaintSinkKind::CommandExec => {
            "keep the executable path `#clean` and pass user data as separate argv elements"
        }
        _ => "pass tainted values through an explicit `@sanitizer` function (e.g. `sanitize(...)`)",
    };
    let insert = Span::new(span.file, span.start, span.start);
    let diag = DiagDoc::error(
        E_TAINT_SINK_VIOLATION,
        span,
        format!(
            "{} `{}` argument {} demands `taint(#clean)`, but received `taint({actual_str})`",
            rule.kind.label(),
            rule.name,
            arg_slot
        ),
    )
    .with_note(hint)
    .with_repair(
        RepairOption::single(
            insert,
            "sanitize(",
            "lower taint explicitly through a `@sanitizer` call",
        )
        .with_safety(RepairSafety::LocalControlOrFallback),
    );
    TaintViolation {
        kind: TaintViolationKind::Sink {
            sink_name: rule.name.clone(),
            kind: rule.kind,
            arg_slot,
        },
        actual,
        expected_max: TaintSet::CLEAN,
        span,
        boundary_span: None,
        diag,
    }
}

pub(super) fn make_return_violation(
    fn_name: &str,
    actual: TaintSet,
    expected_max: TaintSet,
    body_span: Span,
    decl_span: Span,
    lattice: &TaintLattice,
) -> TaintViolation {
    let actual_str = lattice.format_set(actual);
    let exp_str = lattice.format_set(expected_max);
    let diag = DiagDoc::error(
        E_TAINT_RETURN_VIOLATION,
        body_span,
        format!(
            "function `{fn_name}` declares return `taint({exp_str})`, but live return expression \
                carries `taint({actual_str})`"
        ),
    )
    .with_secondary_label(decl_span, format!("`{fn_name}` return taint declared here"))
    .with_note(
        "only a `@sanitizer` function may lower taint; wrap tainted values with `sanitize(...)` \
        or annotate the boundary `@sanitizer`",
    );
    TaintViolation {
        kind: TaintViolationKind::Return {
            fn_name: fn_name.to_owned(),
        },
        actual,
        expected_max,
        span: body_span,
        boundary_span: Some(decl_span),
        diag,
    }
}

pub(super) fn make_param_violation(
    callee_name: &str,
    param_idx: usize,
    actual: TaintSet,
    expected_max: TaintSet,
    arg_span: Span,
    param_span: Span,
    lattice: &TaintLattice,
) -> TaintViolation {
    let actual_str = lattice.format_set(actual);
    let exp_str = lattice.format_set(expected_max);
    let diag = DiagDoc::error(
        E_TAINT_PARAM_VIOLATION,
        arg_span,
        format!(
            "call to `{callee_name}` parameter {param_idx} expects `taint({exp_str})`, but argument \
                carries `taint({actual_str})`"
        ),
    )
    .with_secondary_label(param_span, "parameter taint bound declared here")
    .with_note("sanitize the argument through a `@sanitizer` function before passing it");
    TaintViolation {
        kind: TaintViolationKind::Param {
            callee_name: callee_name.to_owned(),
            param_idx,
        },
        actual,
        expected_max,
        span: arg_span,
        boundary_span: Some(param_span),
        diag,
    }
}

const STANDARD_SINK_SPECS: &[(&str, TaintSinkKind, &[&str], bool, bool)] = &[
    (
        "sqlQuery",
        TaintSinkKind::SqlQuery,
        &["sql", "query"],
        false,
        true,
    ),
    (
        "executeSql",
        TaintSinkKind::SqlQuery,
        &["sql", "query"],
        false,
        true,
    ),
    (
        "sqlExec",
        TaintSinkKind::SqlQuery,
        &["sql", "query"],
        false,
        true,
    ),
    (
        "query",
        TaintSinkKind::SqlQuery,
        &["sql", "query"],
        false,
        true,
    ),
    (
        "exec",
        TaintSinkKind::SqlQuery,
        &["sql", "query", "cmd"],
        false,
        true,
    ),
    (
        "spawn",
        TaintSinkKind::CommandExec,
        &["argv", "cmd", "exe", "program"],
        true,
        true,
    ),
    (
        "run",
        TaintSinkKind::CommandExec,
        &["argv", "cmd", "exe", "program"],
        true,
        true,
    ),
    (
        "osSpawn",
        TaintSinkKind::CommandExec,
        &["argv", "cmd", "exe", "program"],
        true,
        true,
    ),
    (
        "renderHtml",
        TaintSinkKind::MarkupTemplate,
        &["html", "template", "markup"],
        false,
        true,
    ),
    (
        "htmlTemplate",
        TaintSinkKind::MarkupTemplate,
        &["html", "template", "markup"],
        false,
        true,
    ),
    (
        "compileRegex",
        TaintSinkKind::RegexPattern,
        &["pattern", "regex"],
        false,
        true,
    ),
    (
        "regex",
        TaintSinkKind::RegexPattern,
        &["pattern", "regex"],
        false,
        true,
    ),
];

fn standard_sinks() -> Vec<TaintSinkRule> {
    STANDARD_SINK_SPECS
        .iter()
        .map(
            |&(name, kind, labels, first_elem, allow_method)| TaintSinkRule {
                name: name.to_owned(),
                kind,
                clean_arg_slots: vec![0],
                clean_arg_labels: labels.iter().map(|&s| s.to_owned()).collect(),
                check_first_array_elem: first_elem,
                allow_method_call: allow_method,
            },
        )
        .collect()
}
