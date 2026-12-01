//! Structured `TargetBlocker` contract for non-fallback target and backend
//! rejections (`design/05-04 §5` & `design/04-07 §7`).

use std::fmt;

use zed_span::Span;

use crate::model::DiagDoc;
use crate::render_json::write_json_str;

/// Stable diagnostic code emitted whenever target/backend buildability is refused.
pub const E_TARGET_BLOCKED: &str = "E_TARGET_BLOCKED";

/// Closed six-stage pipeline classification for [`TargetBlocker`] refusals
/// (`design/05-04 §5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetBlockerStage {
    /// Explicit `--backend` choice is unavailable or unsupported.
    BackendSelection,
    /// Explicit `--target` choice is unsupported or invalid for the selected backend.
    TargetSelection,
    /// Language or IR construct cannot be lowered for the requested target.
    Lower,
    /// Port, capability, or feature matrix rejects the unit for the target.
    Buildability,
    /// Required external linker or target toolchain component is missing.
    Toolchain,
    /// Machine-code, object, or artifact emission failed for the target.
    Emit,
}

impl TargetBlockerStage {
    /// All six closed [`TargetBlockerStage`] variants in pipeline order.
    pub const ALL: [Self; 6] = [
        Self::BackendSelection,
        Self::TargetSelection,
        Self::Lower,
        Self::Buildability,
        Self::Toolchain,
        Self::Emit,
    ];

    /// Canonical kebab-case stage name matching `design/05-04 §5`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BackendSelection => "backend-selection",
            Self::TargetSelection => "target-selection",
            Self::Lower => "lower",
            Self::Buildability => "buildability",
            Self::Toolchain => "toolchain",
            Self::Emit => "emit",
        }
    }

    /// Parses a [`TargetBlockerStage`] from kebab-case, snake_case, or PascalCase text.
    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim() {
            "backend-selection" | "backend_selection" | "BackendSelection" => {
                Some(Self::BackendSelection)
            }
            "target-selection" | "target_selection" | "TargetSelection" => {
                Some(Self::TargetSelection)
            }
            "lower" | "Lower" => Some(Self::Lower),
            "buildability" | "Buildability" => Some(Self::Buildability),
            "toolchain" | "Toolchain" => Some(Self::Toolchain),
            "emit" | "Emit" => Some(Self::Emit),
            _ => None,
        }
    }
}

impl fmt::Display for TargetBlockerStage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Structured non-fallback target/backend rejection payload (`design/05-04 §5`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TargetBlocker {
    /// Requested target name (e.g. `#cpu`, `#wasm`, `#gpu`, `#mcu`, `#hdl`).
    pub target: String,
    /// Requested backend name (e.g. `cranelift`, `llvm`, `pure-zed`).
    pub backend: String,
    /// Pipeline stage where buildability was rejected.
    pub stage: TargetBlockerStage,
    /// Specific feature, port kind, or toolchain prerequisite that blocked the build.
    pub unsupported_feature: String,
    /// Optional target/backend mode or prerequisite required to unblock compilation.
    pub required_mode: Option<String>,
}

impl TargetBlocker {
    /// Constructs a [`TargetBlocker`] without a required-mode hint.
    #[must_use]
    pub fn new(
        target: impl Into<String>,
        backend: impl Into<String>,
        stage: TargetBlockerStage,
        unsupported_feature: impl Into<String>,
    ) -> Self {
        Self {
            target: target.into(),
            backend: backend.into(),
            stage,
            unsupported_feature: unsupported_feature.into(),
            required_mode: None,
        }
    }

    /// Attaches the required target/backend mode or toolchain prerequisite.
    #[must_use]
    pub fn with_required_mode(mut self, mode: impl Into<String>) -> Self {
        self.required_mode = Some(mode.into());
        self
    }

    /// Converts this refusal into a canonical [`E_TARGET_BLOCKED`] [`DiagDoc`].
    #[must_use]
    pub fn to_diag(&self, span: Span) -> DiagDoc {
        let headline = format!(
            "target `{}` with backend `{}` blocked at {}: `{}` is unsupported",
            self.target,
            self.backend,
            self.stage.as_str(),
            self.unsupported_feature,
        );
        let mut doc = DiagDoc::error(E_TARGET_BLOCKED, span, headline)
            .with_target_blocker(self.clone())
            .with_note("explicit targets and backends never fall back silently");
        if let Some(req) = &self.required_mode {
            doc = doc.with_note(format!("required mode or prerequisite: {req}"));
        }
        doc
    }

    /// Renders this [`TargetBlocker`] as a deterministic RFC 8259 JSON object.
    #[must_use]
    pub fn render_json(&self) -> String {
        let mut out = String::with_capacity(160);
        write_target_blocker_json(&mut out, self);
        out
    }
}

pub(crate) fn write_target_blocker_json(out: &mut String, tb: &TargetBlocker) {
    out.push_str("{\"target\":");
    write_json_str(out, &tb.target);
    out.push_str(",\"backend\":");
    write_json_str(out, &tb.backend);
    out.push_str(",\"stage\":");
    write_json_str(out, tb.stage.as_str());
    out.push_str(",\"unsupported_feature\":");
    write_json_str(out, &tb.unsupported_feature);
    out.push_str(",\"required_mode\":");
    match &tb.required_mode {
        Some(mode) => write_json_str(out, mode),
        None => out.push_str("null"),
    }
    out.push('}');
}
