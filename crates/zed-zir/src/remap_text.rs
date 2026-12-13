//! Deterministic lossless S-expression text serializer and iterative streaming
//! parser for [`ZirModule::remaps`].

use std::fmt::Write as _;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Rat;

use crate::codec_bin_dec_reader::MAX_TYPE_DEPTH;
use crate::codec_text_lex::{TextLexer, parse_int_str};
use crate::codec_text_ops::write_escaped_str;
use crate::codec_text_ops::write_int_text;
use crate::error::CodecError;
use crate::ir::{NodeId, ZirModule};
use crate::keypath_text::{parse_transform_text, write_transform_text};
use crate::remap::{
    EmptyLevelPolicy, NodeRemapInfo, RemapMoveKind, ZirCatalogEntry, ZirClassesMode,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirProofGrade, ZirRemapOp, ZirWitnessDetail,
};
use crate::remap_codec_tags::{parse_bit_swizzle_text, write_bit_swizzle_text};

/// Appends the optional `(remaps ...)` S-expression section when `module.remaps` is non-empty.
pub(crate) fn write_remaps_section(out: &mut String, module: &ZirModule, interner: &Interner) {
    if module.remaps.is_empty() {
        return;
    }
    out.push_str("  (remaps");
    for info in &module.remaps {
        let _ = write!(out, "\n    (remap n{} ", info.node.0);
        write_remap_op_text(out, info.op);
        out.push(' ');
        write_transform_text(out, &info.lineage);
        let pol = match info.empty_level_policy {
            EmptyLevelPolicy::PreserveEmpty => "preserve-empty",
            EmptyLevelPolicy::DropExplicit => "drop-explicit",
        };
        let _ = write!(out, " (empty {pol}) (collide {}) ", info.may_collide);
        match &info.cert {
            None => out.push_str("(cert none)"),
            Some(cert) => write_cert_text_iter(out, cert, interner),
        }
        out.push(')');
    }
    out.push_str(")\n");
}

fn write_remap_op_text(out: &mut String, op: ZirRemapOp) {
    match op {
        ZirRemapOp::Reindex {
            move_kind,
            has_val_fn,
        } => {
            out.push_str("(op reindex ");
            match move_kind {
                RemapMoveKind::Repack => out.push_str("repack"),
                RemapMoveKind::Widen => out.push_str("widen"),
                RemapMoveKind::Truncate { reduced } => {
                    let _ = write!(out, "(truncate {reduced})");
                }
            }
            let _ = write!(out, " {has_val_fn})");
        }
        ZirRemapOp::Group => out.push_str("(op group)"),
        ZirRemapOp::Discard { top_down } => {
            let _ = write!(out, "(op discard {top_down})");
        }
        ZirRemapOp::Inverse => out.push_str("(op inverse)"),
        ZirRemapOp::Image => out.push_str("(op image)"),
        ZirRemapOp::Classes(mode) => {
            let m = match mode {
                ZirClassesMode::PairSeq => "pair-seq",
                ZirClassesMode::PairSet => "pair-set",
                ZirClassesMode::LinkMap => "link-map",
                ZirClassesMode::AdjMap => "adj-map",
            };
            let _ = write!(out, "(op classes {m})");
        }
    }
}

enum CertWriteStep<'a> {
    Open(&'a ZirInjectivityCert),
    Close,
}

fn write_cert_text_iter(out: &mut String, root: &ZirInjectivityCert, interner: &Interner) {
    let mut stack = vec![CertWriteStep::Open(root)];
    while let Some(step) = stack.pop() {
        match step {
            CertWriteStep::Open(cert) => {
                let _ = write!(
                    out,
                    "(cert {} {} {} {} \"{}\" ",
                    cert.catalog_version,
                    cert.entry.number(),
                    inv_str(cert.invertibility),
                    cert.requires_collision_atom,
                    cert.digest.to_hex()
                );
                write_detail_text(out, &cert.detail, interner);
                out.push_str(" (subs");
                stack.push(CertWriteStep::Close);
                for sub in cert.sub_witnesses.iter().rev() {
                    stack.push(CertWriteStep::Open(sub));
                }
            }
            CertWriteStep::Close => {
                out.push_str("))");
            }
        }
        if matches!(stack.last(), Some(CertWriteStep::Open(_))) {
            out.push(' ');
        }
    }
}

fn write_detail_text(out: &mut String, detail: &ZirWitnessDetail, interner: &Interner) {
    out.push_str("(detail ");
    match detail {
        ZirWitnessDetail::Identity => out.push_str("identity"),
        ZirWitnessDetail::Tagged(s) => {
            out.push_str("tagged ");
            write_escaped_str(out, interner.resolve_or_empty(*s));
        }
        ZirWitnessDetail::Permutation(order) => {
            out.push_str("perm");
            for &c in order {
                let _ = write!(out, " {c}");
            }
        }
        ZirWitnessDetail::ComponentProduct { groups } => {
            let _ = write!(out, "product {groups}");
        }
        ZirWitnessDetail::Residue { output_arity } => {
            let _ = write!(out, "residue {output_arity}");
        }
        ZirWitnessDetail::MonotoneIntAffine { slope, offset } => {
            out.push_str("int-affine ");
            write_int_text(out, slope);
            out.push(' ');
            write_int_text(out, offset);
        }
        ZirWitnessDetail::MonotoneRatAffine { slope, offset } => {
            write_rat_affine_text(out, slope, offset);
        }
        ZirWitnessDetail::MonotonePower { exp } => {
            let _ = write!(out, "power {exp}");
        }
        ZirWitnessDetail::PiecewiseMonotone { branch_count } => {
            let _ = write!(out, "piecewise {branch_count}");
        }
        ZirWitnessDetail::ContiguousMod { modulus } => {
            out.push_str("mod ");
            write_int_text(out, modulus);
        }
        ZirWitnessDetail::EuclideanStride { stride } => {
            out.push_str("stride ");
            write_int_text(out, stride);
        }
        ZirWitnessDetail::EuclideanUnpack { divisor } => {
            out.push_str("unpack ");
            write_int_text(out, divisor);
        }
        ZirWitnessDetail::AffineRank { rank, rows } => {
            let _ = write!(out, "affine-rank {rank} {rows}");
        }
        ZirWitnessDetail::VerifiedCall { target_id, grade } => {
            let _ = write!(out, "verified-call {target_id} {}", grade_str(*grade));
        }
        ZirWitnessDetail::UniqueField {
            field,
            grade,
            transactional,
        } => {
            out.push_str("unique-field ");
            write_escaped_str(out, interner.resolve_or_empty(*field));
            let _ = write!(out, " {} {transactional}", grade_str(*grade));
        }
        ZirWitnessDetail::ExhaustiveLiteral { entry_count } => {
            let _ = write!(out, "exhaustive-literal {entry_count}");
        }
        ZirWitnessDetail::BitSwizzle {
            width_bits,
            basis_masks,
            inverse_masks,
            outer_affine,
        } => write_bit_swizzle_text(
            out,
            *width_bits,
            basis_masks,
            inverse_masks,
            outer_affine.as_ref(),
        ),
    }
    out.push(')');
}

fn write_rat_affine_text(out: &mut String, slope: &Rat, offset: &Rat) {
    out.push_str("rat-affine ");
    write_int_text(out, slope.num_ref());
    out.push(' ');
    write_int_text(out, slope.den_ref());
    out.push(' ');
    write_int_text(out, offset.num_ref());
    out.push(' ');
    write_int_text(out, offset.den_ref());
}

/// Parses the body of a `(remaps ...)` section (after `(remaps` has been consumed).
pub(crate) fn parse_remaps_body(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
    interner: &mut Interner,
) -> Result<(), CodecError> {
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        lex.expect_kw("remap")?;
        let node = NodeId(lex.parse_prefixed_id('n')?);
        let op = parse_remap_op_text(lex)?;
        let lineage = parse_transform_text(lex)?;

        lex.expect_lparen()?;
        lex.expect_kw("empty")?;
        let empty_level_policy = match lex.next_atom()? {
            "preserve-empty" => EmptyLevelPolicy::PreserveEmpty,
            "drop-explicit" => EmptyLevelPolicy::DropExplicit,
            other => return Err(lex.err(format!("unknown empty-level policy `{other}`"))),
        };
        lex.expect_rparen()?;

        lex.expect_lparen()?;
        lex.expect_kw("collide")?;
        let may_collide = lex.parse_bool()?;
        lex.expect_rparen()?;

        let cert = parse_opt_cert_text(lex, interner)?;
        lex.expect_rparen()?;
        module.remaps.push(NodeRemapInfo {
            node,
            op,
            cert,
            lineage,
            empty_level_policy,
            may_collide,
        });
    }
    lex.expect_rparen()
}

fn parse_remap_op_text(lex: &mut TextLexer<'_>) -> Result<ZirRemapOp, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("op")?;
    let op = match lex.next_atom()? {
        "reindex" => {
            let move_kind = if lex.peek_lparen() {
                lex.expect_lparen()?;
                lex.expect_kw("truncate")?;
                let reduced = lex.parse_bool()?;
                lex.expect_rparen()?;
                RemapMoveKind::Truncate { reduced }
            } else {
                match lex.next_atom()? {
                    "repack" => RemapMoveKind::Repack,
                    "widen" => RemapMoveKind::Widen,
                    other => return Err(lex.err(format!("unknown remap move `{other}`"))),
                }
            };
            let has_val_fn = lex.parse_bool()?;
            ZirRemapOp::Reindex {
                move_kind,
                has_val_fn,
            }
        }
        "group" => ZirRemapOp::Group,
        "discard" => ZirRemapOp::Discard {
            top_down: lex.parse_bool()?,
        },
        "inverse" => ZirRemapOp::Inverse,
        "image" => ZirRemapOp::Image,
        "classes" => {
            let mode = match lex.next_atom()? {
                "pair-seq" => ZirClassesMode::PairSeq,
                "pair-set" => ZirClassesMode::PairSet,
                "link-map" => ZirClassesMode::LinkMap,
                "adj-map" => ZirClassesMode::AdjMap,
                other => return Err(lex.err(format!("unknown classes mode `{other}`"))),
            };
            ZirRemapOp::Classes(mode)
        }
        other => return Err(lex.err(format!("unknown remap op `{other}`"))),
    };
    lex.expect_rparen()?;
    Ok(op)
}

fn parse_opt_cert_text(
    lex: &mut TextLexer<'_>,
    interner: &mut Interner,
) -> Result<Option<ZirInjectivityCert>, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("cert")?;
    let first = lex.next_atom()?;
    if first == "none" {
        lex.expect_rparen()?;
        return Ok(None);
    }
    let mut cur = parse_cert_header_after_ver(lex, first, interner)?;
    let mut parents: Vec<ZirInjectivityCert> = Vec::new();
    // Each nesting push physically consumes a full `(cert ... (detail ...) (subs` header
    // from `lex` without untrusted preallocation, naturally bounding memory by input size.
    loop {
        if lex.peek_rparen() {
            lex.expect_rparen()?;
            lex.expect_rparen()?;
            if let Some(mut parent) = parents.pop() {
                parent.sub_witnesses.push(cur);
                cur = parent;
            } else {
                return Ok(Some(cur));
            }
        } else {
            if parents.len() >= MAX_TYPE_DEPTH {
                return Err(CodecError::TypeTooDeep {
                    offset: lex.pos(),
                    max: MAX_TYPE_DEPTH,
                });
            }
            lex.expect_lparen()?;
            lex.expect_kw("cert")?;
            let ver_tok = lex.next_atom()?;
            let child = parse_cert_header_after_ver(lex, ver_tok, interner)?;
            parents.push(cur);
            cur = child;
        }
    }
}

fn parse_cert_header_after_ver(
    lex: &mut TextLexer<'_>,
    ver_tok: &str,
    interner: &mut Interner,
) -> Result<ZirInjectivityCert, CodecError> {
    let catalog_version = ver_tok
        .parse::<u32>()
        .map_err(|_| lex.err(format!("invalid catalog version `{ver_tok}`")))?;
    let entry_u32 = lex.parse_u32()?;
    let entry = u8::try_from(entry_u32)
        .ok()
        .and_then(ZirCatalogEntry::from_number)
        .ok_or_else(|| lex.err(format!("invalid catalog entry `{entry_u32}`")))?;
    let invertibility = parse_inv_str(lex)?;
    let requires_collision_atom = lex.parse_bool()?;
    let hex = lex.next_string()?;
    let digest = Digest::from_hex(&hex).map_err(|_| lex.err("invalid certificate digest"))?;
    let detail = parse_detail_text(lex, interner)?;
    lex.expect_lparen()?;
    lex.expect_kw("subs")?;
    Ok(ZirInjectivityCert {
        catalog_version,
        entry,
        invertibility,
        requires_collision_atom,
        digest,
        detail,
        sub_witnesses: Vec::new(),
    })
}

fn parse_detail_text(
    lex: &mut TextLexer<'_>,
    interner: &mut Interner,
) -> Result<ZirWitnessDetail, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("detail")?;
    let detail = match lex.next_atom()? {
        "identity" => ZirWitnessDetail::Identity,
        "tagged" => ZirWitnessDetail::Tagged(interner.intern(&lex.next_string()?)),
        "perm" => {
            let mut order = Vec::new();
            while !lex.peek_rparen() {
                order.push(lex.parse_u32()?);
            }
            ZirWitnessDetail::Permutation(order)
        }
        "product" => ZirWitnessDetail::ComponentProduct {
            groups: lex.parse_u32()?,
        },
        "residue" => ZirWitnessDetail::Residue {
            output_arity: lex.parse_u32()?,
        },
        "int-affine" => ZirWitnessDetail::MonotoneIntAffine {
            slope: parse_int_atom(lex)?,
            offset: parse_int_atom(lex)?,
        },
        "rat-affine" => parse_rat_affine_text(lex)?,
        "power" => ZirWitnessDetail::MonotonePower {
            exp: lex.parse_u32()?,
        },
        "piecewise" => ZirWitnessDetail::PiecewiseMonotone {
            branch_count: lex.parse_u32()?,
        },
        "mod" => ZirWitnessDetail::ContiguousMod {
            modulus: parse_int_atom(lex)?,
        },
        "stride" => ZirWitnessDetail::EuclideanStride {
            stride: parse_int_atom(lex)?,
        },
        "unpack" => ZirWitnessDetail::EuclideanUnpack {
            divisor: parse_int_atom(lex)?,
        },
        "affine-rank" => ZirWitnessDetail::AffineRank {
            rank: lex.parse_u32()?,
            rows: lex.parse_u32()?,
        },
        "verified-call" => ZirWitnessDetail::VerifiedCall {
            target_id: lex.parse_u32()?,
            grade: parse_grade_str(lex)?,
        },
        "unique-field" => ZirWitnessDetail::UniqueField {
            field: interner.intern(&lex.next_string()?),
            grade: parse_grade_str(lex)?,
            transactional: lex.parse_bool()?,
        },
        "exhaustive-literal" => ZirWitnessDetail::ExhaustiveLiteral {
            entry_count: lex.parse_u32()?,
        },
        "bit-swizzle" => parse_bit_swizzle_text(lex)?,
        other => return Err(lex.err(format!("unknown witness detail `{other}`"))),
    };
    lex.expect_rparen()?;
    Ok(detail)
}

fn parse_int_atom(lex: &mut TextLexer<'_>) -> Result<zed_num::Int, CodecError> {
    let tok = lex.next_atom()?;
    parse_int_str(tok).ok_or_else(|| lex.err(format!("invalid integer `{tok}`")))
}

fn parse_rat_affine_text(lex: &mut TextLexer<'_>) -> Result<ZirWitnessDetail, CodecError> {
    let sn = parse_int_atom(lex)?;
    let sd = parse_int_atom(lex)?;
    let slope = Rat::new(sn, sd).map_err(|_| lex.err("zero denominator in rational slope"))?;
    let on = parse_int_atom(lex)?;
    let od = parse_int_atom(lex)?;
    let offset = Rat::new(on, od).map_err(|_| lex.err("zero denominator in rational offset"))?;
    Ok(ZirWitnessDetail::MonotoneRatAffine { slope, offset })
}

const fn inv_str(inv: ZirEdgeInvertibility) -> &'static str {
    match inv {
        ZirEdgeInvertibility::Bijective => "bijective",
        ZirEdgeInvertibility::Injective => "injective",
        ZirEdgeInvertibility::FinitelyInvertible => "finitely-invertible",
        ZirEdgeInvertibility::Backlinked => "backlinked",
    }
}

fn parse_inv_str(lex: &mut TextLexer<'_>) -> Result<ZirEdgeInvertibility, CodecError> {
    match lex.next_atom()? {
        "bijective" => Ok(ZirEdgeInvertibility::Bijective),
        "injective" => Ok(ZirEdgeInvertibility::Injective),
        "finitely-invertible" => Ok(ZirEdgeInvertibility::FinitelyInvertible),
        "backlinked" => Ok(ZirEdgeInvertibility::Backlinked),
        other => Err(lex.err(format!("unknown invertibility `{other}`"))),
    }
}

const fn grade_str(g: ZirProofGrade) -> &'static str {
    match g {
        ZirProofGrade::Axiom => "axiom",
        ZirProofGrade::CheckedExhaustive => "checked-exhaustive",
        ZirProofGrade::Proved => "proved",
        ZirProofGrade::Bounded => "bounded",
        ZirProofGrade::Obligated => "obligated",
        ZirProofGrade::Assumed => "assumed",
        ZirProofGrade::Unknown => "unknown",
    }
}

fn parse_grade_str(lex: &mut TextLexer<'_>) -> Result<ZirProofGrade, CodecError> {
    match lex.next_atom()? {
        "axiom" => Ok(ZirProofGrade::Axiom),
        "checked-exhaustive" => Ok(ZirProofGrade::CheckedExhaustive),
        "proved" => Ok(ZirProofGrade::Proved),
        "bounded" => Ok(ZirProofGrade::Bounded),
        "obligated" => Ok(ZirProofGrade::Obligated),
        "assumed" => Ok(ZirProofGrade::Assumed),
        "unknown" => Ok(ZirProofGrade::Unknown),
        other => Err(lex.err(format!("unknown proof grade `{other}`"))),
    }
}
