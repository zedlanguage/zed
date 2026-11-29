//! Structured compiler diagnostics, verified surface repairs, and deterministic rendering.

use std::fmt::Write as _;

use zed_span::{LineIndex, Span};

/// Severity of a compiler diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Severity {
    /// Prevents compilation from succeeding.
    Error,
    /// Reports a non-fatal hazard.
    Warning,
    /// Adds contextual explanation.
    Note,
}

/// Source-attached annotation on a diagnostic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    /// Highlighted source span.
    pub span: Span,
    /// Plain-English explanation at this span.
    pub message: String,
    /// Whether this label is the primary failure site.
    pub primary: bool,
}

/// Candidate surface-language repair edit attached to a diagnostic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Repair {
    /// Span replaced by `replacement`.
    pub span: Span,
    /// Replacement source text.
    pub replacement: String,
    /// Human-readable description of the repair.
    pub description: String,
}

/// Complete compiler diagnostic with headline, labels, notes, and repairs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// Stable diagnostic identifier (for suppression and testing).
    pub code: &'static str,
    /// Diagnostic severity.
    pub severity: Severity,
    /// Primary plain-English message.
    pub headline: String,
    /// Source-attached labels.
    pub labels: Vec<Label>,
    /// Supporting derivation or explanation notes.
    pub notes: Vec<String>,
    /// Verified surface-language repairs.
    pub repairs: Vec<Repair>,
}

impl Diagnostic {
    /// Creates an error diagnostic with a primary span.
    #[must_use]
    pub fn error(code: &'static str, span: Span, headline: impl Into<String>) -> Self {
        Self {
            code,
            severity: Severity::Error,
            headline: headline.into(),
            labels: vec![Label {
                span,
                message: String::new(),
                primary: true,
            }],
            notes: Vec::new(),
            repairs: Vec::new(),
        }
    }

    /// Adds a secondary or primary label.
    #[must_use]
    pub fn with_label(mut self, span: Span, message: impl Into<String>, primary: bool) -> Self {
        self.labels.push(Label {
            span,
            message: message.into(),
            primary,
        });
        self
    }

    /// Adds an explanatory note.
    #[must_use]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Adds a surface-language repair suggestion.
    #[must_use]
    pub fn with_repair(mut self, repair: Repair) -> Self {
        self.repairs.push(repair);
        self
    }

    /// Returns the primary span, if any.
    #[must_use]
    pub fn primary_span(&self) -> Option<Span> {
        self.labels
            .iter()
            .find(|l| l.primary)
            .or_else(|| self.labels.first())
            .map(|l| l.span)
    }
}

/// Deterministic collector of diagnostics emitted during compilation.
#[derive(Clone, Debug, Default)]
pub struct DiagnosticBag {
    items: Vec<Diagnostic>,
}

impl DiagnosticBag {
    /// Creates an empty diagnostic bag.
    #[must_use]
    pub const fn new() -> Self {
        Self { items: Vec::new() }
    }

    /// Appends a diagnostic.
    pub fn push(&mut self, diag: Diagnostic) {
        self.items.push(diag);
    }

    /// Returns `true` if any error-severity diagnostic was recorded.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Error)
    }

    /// Returns the recorded diagnostics in insertion order.
    #[must_use]
    pub fn as_slice(&self) -> &[Diagnostic] {
        &self.items
    }

    /// Consumes the bag and returns diagnostics sorted deterministically by
    /// `(primary_span, code, headline)`.
    #[must_use]
    pub fn into_sorted(mut self) -> Vec<Diagnostic> {
        self.items.sort_by(|a, b| {
            a.primary_span()
                .cmp(&b.primary_span())
                .then_with(|| a.code.cmp(b.code))
                .then_with(|| a.headline.cmp(&b.headline))
        });
        self.items
    }
}

/// Renders a single diagnostic against a source file name and contents.
#[must_use]
pub fn render(diag: &Diagnostic, file_name: &str, source: &str) -> String {
    let mut out = String::new();
    let kind = match diag.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Note => "note",
    };
    let _ = writeln!(out, "{kind}[{}]: {}", diag.code, diag.headline);
    let lines = LineIndex::new(source);
    for label in &diag.labels {
        let loc = lines.line_col(label.span.start);
        let _ = writeln!(out, "  --> {file_name}:{loc}");
        if let Some((start, end)) = lines.line_byte_range(source, loc.line)
            && let Some(line_text) = source.get(start..end)
        {
            let _ = writeln!(out, "   | {line_text}");
            let pad = loc.col.saturating_sub(1) as usize;
            let carets = (label.span.len() as usize).max(1);
            let _ = write!(out, "   | {}{}", " ".repeat(pad), "^".repeat(carets));
            if !label.message.is_empty() {
                let _ = write!(out, " {}", label.message);
            }
            out.push('\n');
        }
    }
    for note in &diag.notes {
        let _ = writeln!(out, "  note: {note}");
    }
    for repair in &diag.repairs {
        let _ = writeln!(
            out,
            "  try: {} (`{}`)",
            repair.description, repair.replacement
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use zed_span::{BytePos, FileId};

    use super::*;

    #[test]
    fn renders_headline_snippet_note_and_repair() {
        let src = "x = 1 / 0;\n";
        let span = Span::new(FileId(0), BytePos(4), BytePos(9));
        let diag = Diagnostic::error("E0001", span, "division by zero")
            .with_label(span, "zero divisor here", false)
            .with_note("divisor is proved equal to 0")
            .with_repair(Repair {
                span,
                replacement: "if d != 0 { 1 / d } else { 0 }".to_owned(),
                description: "guard the divisor".to_owned(),
            });
        let rendered = render(&diag, "main.zed", src);
        assert!(rendered.contains("error[E0001]: division by zero"));
        assert!(rendered.contains("zero divisor here"));
        assert!(rendered.contains("main.zed:1:5"));
        assert!(rendered.contains("^^^^^"));
        assert!(rendered.contains("note: divisor is proved equal to 0"));
        assert!(rendered.contains("try: guard the divisor"));

        let mut warn = Diagnostic::error("W0001", span, "unused");
        warn.severity = Severity::Warning;
        assert!(render(&warn, "main.zed", src).starts_with("warning[W0001]"));
        warn.severity = Severity::Note;
        assert!(render(&warn, "main.zed", src).starts_with("note[W0001]"));
    }

    #[test]
    fn bag_sorts_deterministically_by_span() {
        let mut bag = DiagnosticBag::new();
        bag.push(Diagnostic::error(
            "E2",
            Span::new(FileId(0), BytePos(10), BytePos(12)),
            "later",
        ));
        bag.push(Diagnostic::error(
            "E1",
            Span::new(FileId(0), BytePos(2), BytePos(4)),
            "earlier",
        ));
        assert!(bag.has_errors());
        assert_eq!(bag.as_slice().len(), 2);
        let sorted = bag.into_sorted();
        assert_eq!(sorted[0].code, "E1");
        assert_eq!(sorted[1].code, "E2");
    }
}
