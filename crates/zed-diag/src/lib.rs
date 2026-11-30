//! Structured compiler diagnostics, verified surface repairs, and deterministic renderers.
//!
//! Diagnostics are pure immutable data ([`DiagDoc`]) with zero Unicode sentinel
//! protocols, zero global state, and deterministic plain-text, ANSI, and JSON
//! rendering against a [`zed_span::SourceMap`].

mod model;
mod render_json;
mod render_sections;
mod render_text;
mod repair;
mod sanitize;

#[cfg(test)]
mod tests;

pub use model::{DerivationStep, DiagBag, DiagCode, DiagDoc, Label, LabelStyle, Severity};
pub use render_json::{render_json, render_json_batch};
pub use render_text::{
    RenderStyle, render, render_ansi, render_ansi_batch, render_plain, render_plain_batch,
};
pub use repair::{DiagError, Repair, RepairOption, TextEdit};

/// Backwards-compatible alias for [`DiagDoc`].
pub type Diagnostic = DiagDoc;

/// Backwards-compatible alias for [`DiagBag`].
pub type DiagnosticBag = DiagBag;
