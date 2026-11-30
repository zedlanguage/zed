//! Deterministic lossless S-expression text serializer and streaming parser for ZIR keypaths.

use std::fmt::Write as _;

use zed_intern::Interner;

use crate::codec_text::write_span;
use crate::codec_text_lex::TextLexer;
use crate::codec_text_ops::{write_const_val, write_escaped_str};
use crate::codec_text_parse_nodes::{parse_const_val, parse_span};
use crate::error::CodecError;
use crate::ir::{ValueId, ZirModule};
use crate::keypath::{KeyPath, KeyStep, LineageTransform, OriginDescriptor, ValueKeyPath};

/// Appends the optional `(keypaths ...)` S-expression section when `module.keypaths` is non-empty.
pub(crate) fn write_keypaths_section(out: &mut String, module: &ZirModule, interner: &Interner) {
    if module.keypaths.is_empty() {
        return;
    }
    out.push_str("  (keypaths");
    for kp in &module.keypaths {
        let _ = write!(out, "\n    (kp v{} ", kp.value.0);
        match kp.source {
            Some(src) => {
                let _ = write!(out, "(source v{}) ", src.0);
            }
            None => out.push_str("(source none) "),
        }
        write_transform_text(out, &kp.transform);
        out.push_str(" (steps");
        for step in kp.keypath.as_slice() {
            out.push(' ');
            write_step_text(out, step, interner);
        }
        out.push_str(") (origin ");
        match kp.origin.label() {
            Some(sym) => {
                out.push_str("(label ");
                write_escaped_str(out, interner.resolve_or_empty(sym));
                out.push_str(") ");
            }
            None => out.push_str("(label none) "),
        }
        write_span(out, kp.origin.span());
        out.push_str("))");
    }
    out.push_str(")\n");
}

fn write_transform_text(out: &mut String, transform: &LineageTransform) {
    out.push_str("(transform ");
    match transform {
        LineageTransform::Root => out.push_str("root"),
        LineageTransform::Preserve => out.push_str("preserve"),
        LineageTransform::Widen => out.push_str("widen"),
        LineageTransform::Repack(perm) => {
            out.push_str("(repack");
            for &idx in perm {
                let _ = write!(out, " {idx}");
            }
            out.push(')');
        }
        LineageTransform::Truncate { kept_levels } => {
            let _ = write!(out, "(truncate {kept_levels})");
        }
        LineageTransform::GenStep => out.push_str("gen-step"),
    }
    out.push(')');
}

fn write_step_text(out: &mut String, step: &KeyStep, interner: &Interner) {
    match step {
        KeyStep::ConstKey(val) => {
            out.push_str("(const ");
            write_const_val(out, val, interner);
            out.push(')');
        }
        KeyStep::DynamicKey(vid) => {
            let _ = write!(out, "(dyn v{})", vid.0);
        }
        KeyStep::Rank(rank) => {
            let _ = write!(out, "(rank {rank})");
        }
        KeyStep::Gen(step_idx) => {
            let _ = write!(out, "(gen {step_idx})");
        }
        KeyStep::Wave { epoch, coords } => {
            let _ = write!(out, "(wave {epoch}");
            for &c in coords {
                let _ = write!(out, " {c}");
            }
            out.push(')');
        }
        KeyStep::Field(sym) => {
            out.push_str("(field ");
            write_escaped_str(out, interner.resolve_or_empty(*sym));
            out.push(')');
        }
        KeyStep::SiteRank(rank) => {
            let _ = write!(out, "(site {rank})");
        }
        KeyStep::SeqKey(idx) => {
            let _ = write!(out, "(seq {idx})");
        }
    }
}

/// Parses the optional `(keypaths ...)` section into `module.keypaths`.
pub(crate) fn parse_keypaths_section(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
    interner: &mut Interner,
) -> Result<(), CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("keypaths")?;
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        lex.expect_kw("kp")?;
        let value = ValueId(lex.parse_prefixed_id('v')?);

        lex.expect_lparen()?;
        lex.expect_kw("source")?;
        let src_tok = lex.next_atom()?;
        let source = if src_tok == "none" {
            None
        } else {
            let raw = src_tok
                .strip_prefix('v')
                .and_then(|s| s.parse::<u32>().ok())
                .ok_or_else(|| lex.err(format!("invalid keypath source `{src_tok}`")))?;
            Some(ValueId(raw))
        };
        lex.expect_rparen()?;

        let transform = parse_transform_text(lex)?;
        let steps = parse_steps_text(lex, interner)?;
        let origin = parse_origin_text(lex, interner)?;
        lex.expect_rparen()?;

        module.keypaths.push(ValueKeyPath {
            value,
            source,
            transform,
            keypath: KeyPath::from_steps(steps),
            origin,
        });
    }
    lex.expect_rparen()
}

fn parse_transform_text(lex: &mut TextLexer<'_>) -> Result<LineageTransform, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("transform")?;
    let transform = if lex.peek_lparen() {
        lex.expect_lparen()?;
        let tr = match lex.next_atom()? {
            "repack" => {
                let mut perm = Vec::new();
                while !lex.peek_rparen() {
                    perm.push(lex.parse_u32()?);
                }
                LineageTransform::Repack(perm)
            }
            "truncate" => LineageTransform::Truncate {
                kept_levels: lex.parse_u32()?,
            },
            other => return Err(lex.err(format!("unknown keypath transform `{other}`"))),
        };
        lex.expect_rparen()?;
        tr
    } else {
        match lex.next_atom()? {
            "root" => LineageTransform::Root,
            "preserve" => LineageTransform::Preserve,
            "widen" => LineageTransform::Widen,
            "gen-step" => LineageTransform::GenStep,
            other => return Err(lex.err(format!("unknown keypath transform `{other}`"))),
        }
    };
    lex.expect_rparen()?;
    Ok(transform)
}

fn parse_steps_text(
    lex: &mut TextLexer<'_>,
    interner: &mut Interner,
) -> Result<Vec<KeyStep>, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("steps")?;
    let mut steps = Vec::new();
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        let step = match lex.next_atom()? {
            "const" => KeyStep::ConstKey(parse_const_val(lex, interner)?),
            "dyn" => KeyStep::DynamicKey(ValueId(lex.parse_prefixed_id('v')?)),
            "rank" => KeyStep::Rank(lex.parse_u64()?),
            "gen" => KeyStep::Gen(lex.parse_i64()?),
            "wave" => {
                let epoch = lex.parse_u64()?;
                let mut coords = Vec::new();
                while !lex.peek_rparen() {
                    coords.push(lex.parse_u64()?);
                }
                KeyStep::Wave { epoch, coords }
            }
            "field" => KeyStep::Field(interner.intern(&lex.next_string()?)),
            "site" => KeyStep::SiteRank(lex.parse_u32()?),
            "seq" => KeyStep::SeqKey(lex.parse_u64()?),
            other => return Err(lex.err(format!("unknown keypath step `{other}`"))),
        };
        lex.expect_rparen()?;
        steps.push(step);
    }
    lex.expect_rparen()?;
    Ok(steps)
}

fn parse_origin_text(
    lex: &mut TextLexer<'_>,
    interner: &mut Interner,
) -> Result<OriginDescriptor, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("origin")?;
    lex.expect_lparen()?;
    lex.expect_kw("label")?;
    let label = if lex.peek_byte() == Some(b'"') {
        Some(interner.intern(&lex.next_string()?))
    } else {
        lex.expect_kw("none")?;
        None
    };
    lex.expect_rparen()?;
    let span = parse_span(lex)?;
    lex.expect_rparen()?;
    Ok(OriginDescriptor::new(label, span))
}
