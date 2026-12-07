//! Deterministic, lossless S-expression text serializer for [`ZirModule`].
//!
//! Covers all RVSDG nodes, explicit [`EdgeFact`]s, `Utf8String` (`\u{...}`
//! escapes), `Bytes` (`#x...`), arbitrary-precision `Int`/`Rat`, and canonical
//! `f64`/`f32` including `nanf64`, `inff64`, `-inff64`, `nanf32`, `inff32`,
//! `-inff32`, and `-0.0`. Strictly iterative (zero native recursion).

use std::fmt::Write as _;

use zed_intern::Interner;
use zed_span::Span;

use crate::codec_text_ops::{
    write_const_val, write_escaped_str, write_int_text, write_node_kind, write_zir_type,
};
use crate::codec_text_parse::decode_text_impl;
use crate::ddg_text::{write_attached_plans_section, write_ddg_ranks_section};
use crate::error::{CodecError, ZirError};
use crate::facts::{AliasClass, CostHint, DomainSummary, EdgeFact, Purity};
use crate::ir::{RegionKind, ValueDef, ValueOrigin, ZirModule};
use crate::keypath_text::write_keypaths_section;
use crate::remap_text::write_remaps_section;

/// Current text format version emitted by [`encode_text`].
pub const TEXT_FORMAT_VERSION: u32 = 1;

/// Serializes `module` into its canonical deterministic S-expression text representation.
pub fn encode_text(module: &ZirModule, interner: &Interner) -> Result<String, CodecError> {
    if module.edge_facts.len() != module.values.len() {
        return Err(CodecError::Validation(ZirError::EdgeFactTableMismatch {
            values: module.values.len(),
            facts: module.edge_facts.len(),
        }));
    }
    if module.node_spans.len() != module.nodes.len() {
        return Err(CodecError::Validation(ZirError::NodeSpanTableMismatch {
            nodes: module.nodes.len(),
            spans: module.node_spans.len(),
        }));
    }

    let mut out = String::with_capacity(
        128 + module.nodes.len() * 64 + module.values.len() * 48 + module.consts.len() * 24,
    );
    let _ = writeln!(out, "(zir-module (version {TEXT_FORMAT_VERSION})");
    match module.entry {
        Some(fid) => {
            let _ = writeln!(out, "  (entry f{})", fid.0);
        }
        None => out.push_str("  (entry none)\n"),
    }

    write_consts_section(&mut out, module, interner);
    write_values_section(&mut out, module, interner);
    write_nodes_section(&mut out, module, interner)?;
    write_regions_section(&mut out, module);
    write_funcs_section(&mut out, module, interner);
    write_keypaths_section(&mut out, module, interner);
    write_remaps_section(&mut out, module, interner);
    write_ddg_ranks_section(&mut out, module);
    write_attached_plans_section(&mut out, module, interner);
    out.push_str(")\n");
    Ok(out)
}

/// Parses and structurally validates a [`ZirModule`] from canonical S-expression text.
pub fn decode_text(input: &str, interner: &mut Interner) -> Result<ZirModule, CodecError> {
    decode_text_impl(input, interner)
}

fn write_consts_section(out: &mut String, module: &ZirModule, interner: &Interner) {
    out.push_str("  (consts");
    for (cid, val) in module.consts.iter_enumerated() {
        let _ = write!(out, "\n    (c{} ", cid.0);
        write_const_val(out, val, interner);
        out.push(')');
    }
    out.push_str(")\n");
}

fn write_values_section(out: &mut String, module: &ZirModule, interner: &Interner) {
    out.push_str("  (values");
    for (vid, def) in module.values.iter_enumerated() {
        let _ = write!(out, "\n    (v{} ", vid.0);
        write_value_def(out, def, interner);
        out.push(' ');
        if let Some(fact) = module.edge_fact(vid) {
            write_edge_fact(out, fact, interner);
        }
        out.push(')');
    }
    out.push_str(")\n");
}

fn write_value_def(out: &mut String, def: &ValueDef, interner: &Interner) {
    let _ = write!(out, "(region r{}) ", def.region.0);
    match def.origin {
        ValueOrigin::RegionParam { region, index } => {
            let _ = write!(out, "(origin param r{} {index})", region.0);
        }
        ValueOrigin::NodeOutput { node, index } => {
            let _ = write!(out, "(origin output n{} {index})", node.0);
        }
    }
    match def.name {
        Some(sym) => {
            out.push_str(" (name ");
            write_escaped_str(out, interner.resolve_or_empty(sym));
            out.push(')');
        }
        None => out.push_str(" (name none)"),
    }
}

fn write_edge_fact(out: &mut String, fact: &EdgeFact, interner: &Interner) {
    out.push_str("(fact (ty ");
    write_zir_type(out, &fact.ty, interner);
    out.push(')');
    if let Some(dom) = &fact.domain {
        out.push(' ');
        write_domain(out, dom);
    }
    out.push_str(" (alias ");
    match fact.alias {
        AliasClass::Unknown => out.push_str("unknown"),
        AliasClass::Unique => out.push_str("unique"),
        AliasClass::Shared => out.push_str("shared"),
        AliasClass::Borrowed => out.push_str("borrowed"),
        AliasClass::Region(rid) => {
            let _ = write!(out, "(region r{})", rid.0);
        }
    }
    out.push_str(") (purity ");
    match fact.purity {
        Purity::Pure => out.push_str("pure"),
        Purity::ReadOnly => out.push_str("read-only"),
        Purity::Impure => out.push_str("impure"),
    }
    out.push_str(") (cost ");
    match fact.cost {
        CostHint::Unknown => out.push_str("unknown"),
        CostHint::Constant(c) => {
            let _ = write!(out, "(const {c})");
        }
        CostHint::Linear => out.push_str("linear"),
        CostHint::LinearLog => out.push_str("linear-log"),
        CostHint::Bounded { work, alloc_bytes } => {
            let _ = write!(out, "(bounded {work} {alloc_bytes})");
        }
        CostHint::WorkSpan {
            work_lb,
            work_ub,
            depth_ub,
            alloc_bytes_ub,
            super_constant,
        } => {
            let sc = u8::from(super_constant);
            let _ = write!(
                out,
                "(work-span {work_lb} {work_ub} {depth_ub} {alloc_bytes_ub} {sc})"
            );
        }
    }
    out.push(')');
    if let Some(addr) = fact.fact_addr {
        let _ = write!(out, " (addr \"{}\")", addr.0.to_hex());
    }
    out.push(')');
}

fn write_domain(out: &mut String, dom: &DomainSummary) {
    out.push_str("(domain");
    if dom.is_bottom {
        out.push_str(" bottom");
    }
    if let Some(iv) = &dom.interval {
        out.push_str(" (interval ");
        match &iv.lo {
            Some(lo) => write_int_text(out, lo),
            None => out.push_str("none"),
        }
        out.push(' ');
        match &iv.hi {
            Some(hi) => write_int_text(out, hi),
            None => out.push_str("none"),
        }
        out.push(')');
    }
    if let Some(c) = &dom.congruence {
        out.push_str(" (congruence ");
        write_int_text(out, &c.rem);
        out.push(' ');
        write_int_text(out, &c.modulus);
        out.push(')');
    }
    if let Some(set) = &dom.finite_set {
        out.push_str(" (set");
        for item in set {
            out.push(' ');
            write_int_text(out, item);
        }
        out.push(')');
    }
    out.push(')');
}

fn write_nodes_section(
    out: &mut String,
    module: &ZirModule,
    interner: &Interner,
) -> Result<(), CodecError> {
    out.push_str("  (nodes");
    for (nid, node) in module.nodes.iter_enumerated() {
        let span = module.node_span(nid).unwrap_or_else(Span::synthetic);
        let inputs = module.node_inputs(nid).ok_or(CodecError::Validation(
            ZirError::PoolRangeOutOfBounds {
                pool: "value_pool",
                start: node.inputs.start,
                len: node.inputs.len,
                pool_len: module.value_pool.len(),
            },
        ))?;
        let outputs = module.node_outputs(nid).ok_or(CodecError::Validation(
            ZirError::PoolRangeOutOfBounds {
                pool: "value_pool",
                start: node.outputs.start,
                len: node.outputs.len,
                pool_len: module.value_pool.len(),
            },
        ))?;
        let _ = write!(out, "\n    (n{} (region r{}) ", nid.0, node.region.0);
        write_span(out, span);
        out.push_str(" (inputs");
        for &inp in inputs {
            let _ = write!(out, " v{}", inp.0);
        }
        out.push_str(") (outputs");
        for &o in outputs {
            let _ = write!(out, " v{}", o.0);
        }
        out.push_str(") ");
        write_node_kind(out, module, node, interner)?;
        out.push(')');
    }
    out.push_str(")\n");
    Ok(())
}

fn write_regions_section(out: &mut String, module: &ZirModule) {
    out.push_str("  (regions");
    for (rid, reg) in module.regions.iter_enumerated() {
        let kind_name = match reg.kind {
            RegionKind::Function => "function",
            RegionKind::Lambda => "lambda",
            RegionKind::GammaBranch => "gamma-branch",
            RegionKind::ThetaBody => "theta-body",
            RegionKind::ElseBody => "else-body",
            RegionKind::ElseHandler => "else-handler",
            RegionKind::ParBoolBranch => "par-bool-branch",
            RegionKind::ParForkBranch => "par-fork-branch",
            RegionKind::DagChunk => "dag-chunk",
        };
        let _ = write!(out, "\n    (r{} (kind {kind_name}) (params", rid.0);
        for &p in &reg.params {
            let _ = write!(out, " v{}", p.0);
        }
        out.push_str(") (nodes");
        for &n in &reg.nodes {
            let _ = write!(out, " n{}", n.0);
        }
        out.push_str(") (results");
        for &r in &reg.results {
            let _ = write!(out, " v{}", r.0);
        }
        out.push_str("))");
    }
    out.push_str(")\n");
}

fn write_funcs_section(out: &mut String, module: &ZirModule, interner: &Interner) {
    out.push_str("  (funcs");
    for (fid, func) in module.funcs.iter_enumerated() {
        let _ = write!(out, "\n    (f{} (name ", fid.0);
        write_escaped_str(out, interner.resolve_or_empty(func.name));
        let _ = write!(
            out,
            ") (body r{}) (exported {}) ",
            func.body.0, func.exported
        );
        write_span(out, func.span);
        out.push(')');
    }
    out.push_str(")\n");
}

pub(crate) fn write_span(out: &mut String, span: Span) {
    if span.is_synthetic() {
        out.push_str("(span synthetic)");
    } else {
        let _ = write!(
            out,
            "(span {} {} {})",
            span.file.0, span.start.0, span.end.0
        );
    }
}
