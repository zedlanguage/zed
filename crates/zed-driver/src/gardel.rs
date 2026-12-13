//! Gardel Tier-A deterministic developer & agent tooling library facade:
//! semantic API/ABI compatibility diff, canonical JSONL trace/replay verifier,
//! `relevant_laws` query engine, visibility-safe `Cursor` traversal, and
//! `--black-box` test isolation.

#![forbid(unsafe_code)]

/// Resolved black-box test isolation verifier (`zedc test --black-box`).
pub mod black_box;
/// Semantic API/ABI compatibility checker (`zedc diff --compat`).
pub mod compat_diff;
mod compat_diff_compare;
mod compat_diff_decls;
mod compat_diff_extract;
/// Structural API/ABI type and refinement-domain model.
pub mod compat_diff_types;
/// Visibility-safe structured AST and value traversal cursors.
pub mod cursor;
/// Active algebraic, refinement, and security law query engine.
pub mod relevant_laws;
mod relevant_laws_scan;
/// Canonical JSONL trace recorder and deterministic `MockPortHost` replay verifier.
pub mod trace_replay;
mod trace_replay_codec;
mod value_cursor;

pub use black_box::{
    BlackBoxReport, BlackBoxViolation, E_BLACK_BOX_PRIVATE_ACCESS, check_black_box_unit,
    is_public_top_symbol, render_black_box_report,
};
pub use compat_diff::{
    CompatChange, CompatClass, CompatDiffReport, CompatType, diff_compat_paths,
    diff_compat_sources, diff_compat_units, render_compat_diff_json, render_compat_diff_plain,
};
pub use compat_diff_types::{compat_is_subtype, fixed_int_bounds, lower_ast_compat_type};
pub use cursor::{AstCursor, AstCursorNode, ValueCursor, ValuePathStep};
pub use relevant_laws::{
    LawCategory, RelevantLaw, RelevantLawsReport, query_relevant_laws, render_relevant_laws,
};
pub use trace_replay::{
    CanonicalTrace, TraceCheckReport, TraceDivergence, TraceEventRecord, build_canonical_trace,
    compute_trace_digest, decode_and_verify_trace_jsonl, encode_trace_jsonl, record_trace_unit,
    render_trace_check_json, render_trace_check_plain, replay_check_trace,
};
