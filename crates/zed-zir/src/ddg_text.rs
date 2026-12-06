//! Deterministic lossless S-expression text serializer and streaming parser for
//! [`ZirModule::ddg_ranks`] and attached specialized ZIR plans (`F-13`).

use std::fmt::Write as _;

use zed_intern::Interner;

use crate::codec_text_lex::TextLexer;
use crate::codec_text_ops::write_hex_bytes;
use crate::ddg_rank::{DdgEdgeRank, ValueDdgRank, VersionRank};
use crate::error::CodecError;
use crate::frames_codec::{decode_frame_window_plan, encode_frame_window_plan};
use crate::ir::{ValueId, ZirModule};
use crate::par_fork_codec::{
    decode_dag_schedule_plan, decode_par_fork_plan, encode_dag_schedule_plan, encode_par_fork_plan,
};
use crate::patch_codec::{
    decode_patch_plan, decode_splice_plan, encode_patch_plan, encode_splice_plan,
};
use crate::stream_ir_codec::{decode_stream_plan, encode_stream_plan};
use crate::theta_codec::{decode_theta_plan, encode_theta_plan};

/// Appends the optional `(ddg-ranks ...)` S-expression section when non-empty.
pub(crate) fn write_ddg_ranks_section(out: &mut String, module: &ZirModule) {
    if module.ddg_ranks.is_empty() {
        return;
    }
    out.push_str("  (ddg-ranks");
    for entry in &module.ddg_ranks {
        let _ = write!(out, "\n    (rank v{} ", entry.value.0);
        match entry.source {
            Some(src) => {
                let _ = write!(out, "(source v{}) ", src.0);
            }
            None => out.push_str("(source none) "),
        }
        write_edge_rank_text(out, entry.edge_rank);
        let _ = write!(
            out,
            " (ver {} {}))",
            entry.version_rank.epoch, entry.version_rank.step
        );
    }
    out.push_str(")\n");
}

fn write_edge_rank_text(out: &mut String, rank: DdgEdgeRank) {
    match rank {
        DdgEdgeRank::Tier1Static => out.push_str("(tier1-static)"),
        DdgEdgeRank::Tier2BranchInduced => out.push_str("(tier2-branch)"),
        DdgEdgeRank::Tier2VersionedRead { ver_epoch } => {
            let _ = write!(out, "(tier2-versioned-read {ver_epoch})");
        }
        DdgEdgeRank::Tier2DisjointWrite { witness_id } => {
            let _ = write!(out, "(tier2-disjoint-write {witness_id})");
        }
        DdgEdgeRank::Tier3GenLag {
            min_lag,
            max_window,
        } => {
            let _ = write!(out, "(tier3-gen-lag {min_lag} {max_window})");
        }
        DdgEdgeRank::Tier3Hyperplane { schedule_id } => {
            let _ = write!(out, "(tier3-hyperplane {schedule_id})");
        }
        DdgEdgeRank::Tier3RecCall { scc_id } => {
            let _ = write!(out, "(tier3-rec-call {scc_id})");
        }
        DdgEdgeRank::Tier3WaveDelay {
            delta_scope,
            min_delay,
        } => {
            let _ = write!(out, "(tier3-wave-delay {delta_scope} {min_delay})");
        }
    }
}

/// Parses the body of a `(ddg-ranks ...)` section (after `(ddg-ranks` has been consumed).
pub(crate) fn parse_ddg_ranks_body(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        lex.expect_kw("rank")?;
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
                .ok_or_else(|| lex.err(format!("invalid ddg rank source `{src_tok}`")))?;
            Some(ValueId(raw))
        };
        lex.expect_rparen()?;

        let edge_rank = parse_edge_rank_text(lex)?;

        lex.expect_lparen()?;
        lex.expect_kw("ver")?;
        let epoch = lex.parse_u64()?;
        let step = lex.parse_u64()?;
        lex.expect_rparen()?;
        lex.expect_rparen()?;

        module.ddg_ranks.push(ValueDdgRank {
            value,
            source,
            edge_rank,
            version_rank: VersionRank::new(epoch, step),
        });
    }
    lex.expect_rparen()
}

fn parse_edge_rank_text(lex: &mut TextLexer<'_>) -> Result<DdgEdgeRank, CodecError> {
    lex.expect_lparen()?;
    let rank = match lex.next_atom()? {
        "tier1-static" => DdgEdgeRank::Tier1Static,
        "tier2-branch" => DdgEdgeRank::Tier2BranchInduced,
        "tier2-versioned-read" => DdgEdgeRank::Tier2VersionedRead {
            ver_epoch: lex.parse_u64()?,
        },
        "tier2-disjoint-write" => DdgEdgeRank::Tier2DisjointWrite {
            witness_id: lex.parse_u32()?,
        },
        "tier3-gen-lag" => DdgEdgeRank::Tier3GenLag {
            min_lag: lex.parse_u32()?,
            max_window: lex.parse_u32()?,
        },
        "tier3-hyperplane" => DdgEdgeRank::Tier3Hyperplane {
            schedule_id: lex.parse_u32()?,
        },
        "tier3-rec-call" => DdgEdgeRank::Tier3RecCall {
            scc_id: lex.parse_u32()?,
        },
        "tier3-wave-delay" => {
            let scope_u32 = lex.parse_u32()?;
            let delta_scope = u16::try_from(scope_u32)
                .map_err(|_| lex.err(format!("wave delta_scope `{scope_u32}` exceeds u16")))?;
            let min_delay = lex.parse_u32()?;
            DdgEdgeRank::Tier3WaveDelay {
                delta_scope,
                min_delay,
            }
        }
        other => return Err(lex.err(format!("unknown ddg edge rank `{other}`"))),
    };
    lex.expect_rparen()?;
    Ok(rank)
}

/// Appends the optional `(attached-plans ...)` S-expression section when non-empty.
pub(crate) fn write_attached_plans_section(
    out: &mut String,
    module: &ZirModule,
    interner: &Interner,
) {
    if !module.has_attached_plans() && !module.has_par_fork_plans() {
        return;
    }
    out.push_str("  (attached-plans");
    for p in &module.theta_plans {
        write_plan_entry(out, "theta", &encode_theta_plan(p, interner));
    }
    for p in &module.frame_plans {
        write_plan_entry(out, "frame", &encode_frame_window_plan(p, interner));
    }
    for p in &module.patch_plans {
        write_plan_entry(out, "patch", &encode_patch_plan(p, interner));
    }
    for p in &module.splice_plans {
        write_plan_entry(out, "splice", &encode_splice_plan(p, interner));
    }
    for p in &module.stream_plans {
        write_plan_entry(out, "stream", &encode_stream_plan(p));
    }
    for p in &module.par_fork_plans {
        write_plan_entry(out, "par-fork", &encode_par_fork_plan(p));
    }
    for p in &module.dag_schedules {
        write_plan_entry(out, "dag-schedule", &encode_dag_schedule_plan(p));
    }
    out.push_str(")\n");
}

fn write_plan_entry(out: &mut String, kind: &str, bytes: &[u8]) {
    let _ = write!(out, "\n    ({kind} #x");
    write_hex_bytes(out, bytes);
    out.push(')');
}

/// Parses the body of an `(attached-plans ...)` section (after `(attached-plans` has been consumed).
pub(crate) fn parse_attached_plans_body(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
    interner: &mut Interner,
) -> Result<(), CodecError> {
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        let kind = lex.next_atom()?;
        let raw = lex.parse_hex_bytes()?;
        lex.expect_rparen()?;
        match kind {
            "theta" => {
                let p = decode_theta_plan(&raw, interner)
                    .map_err(|e| lex.err(format!("invalid attached theta plan: {e}")))?;
                module.theta_plans.push(p);
            }
            "frame" => {
                let p = decode_frame_window_plan(&raw, interner)
                    .map_err(|e| lex.err(format!("invalid attached frame plan: {e}")))?;
                module.frame_plans.push(p);
            }
            "patch" => {
                let p = decode_patch_plan(&raw, interner)
                    .map_err(|e| lex.err(format!("invalid attached patch plan: {e}")))?;
                module.patch_plans.push(p);
            }
            "splice" => {
                let p = decode_splice_plan(&raw, interner)
                    .map_err(|e| lex.err(format!("invalid attached splice plan: {e}")))?;
                module.splice_plans.push(p);
            }
            "stream" => {
                let p = decode_stream_plan(&raw)?;
                module.stream_plans.push(p);
            }
            "par-fork" => {
                let p = decode_par_fork_plan(&raw)?;
                module.par_fork_plans.push(p);
            }
            "dag-schedule" => {
                let p = decode_dag_schedule_plan(&raw)?;
                module.dag_schedules.push(p);
            }
            other => return Err(lex.err(format!("unknown attached plan kind `{other}`"))),
        }
    }
    lex.expect_rparen()
}
