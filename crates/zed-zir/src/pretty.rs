//! Deterministic human-readable ZIR printer and round-trip parser facade.
//!
//! Delegates canonical lossless formatting and parsing to [`crate::codec_text`]
//! and exposes concise inspection summaries for diagnostics and tooling.

use std::fmt::Write as _;

use zed_intern::Interner;

use crate::codec_text::{decode_text, encode_text};
use crate::error::CodecError;
use crate::hash::alpha_hash_module;
use crate::ir::ZirModule;

/// Formats `module` in deterministic canonical S-expression ZIR text form.
pub fn format_module(module: &ZirModule, interner: &Interner) -> Result<String, CodecError> {
    encode_text(module, interner)
}

/// Parses and validates a [`ZirModule`] from canonical S-expression ZIR text form.
pub fn parse_module(input: &str, interner: &mut Interner) -> Result<ZirModule, CodecError> {
    decode_text(input, interner)
}

/// Produces a concise human-readable module summary including its α-invariant content digest.
pub fn format_summary(module: &ZirModule, interner: &Interner) -> Result<String, CodecError> {
    let digest = alpha_hash_module(module, interner)?;
    let mut out = String::new();
    let _ = writeln!(
        out,
        "zir-module digest={} funcs={} regions={} nodes={} values={} consts={}",
        digest.to_short_hex(),
        module.funcs.len(),
        module.regions.len(),
        module.nodes.len(),
        module.values.len(),
        module.consts.len(),
    );
    for (fid, func) in module.funcs.iter_enumerated() {
        let name = interner.resolve_or_empty(func.name);
        let vis = if func.exported { "export" } else { "local" };
        let is_entry = if module.entry == Some(fid) {
            " [entry]"
        } else {
            ""
        };
        let _ = writeln!(out, "  {fid} {vis} `{name}` body={}{is_entry}", func.body);
    }
    Ok(out)
}
