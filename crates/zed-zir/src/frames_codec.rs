//! Versioned, bounds-checked, anti-OOM, strictly iterative binary codec for
//! [`FrameWindowPlan`].
//!
//! Omits debug variable names and source spans, verifies EOF and the embedded
//! α-invariant BLAKE3-256 digest on decode, and runs [`validate_frame_window_plan`]
//! fail-closed before returning.

use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::Span;

use crate::frames::{
    FrameAccessKind, FrameAccessSite, FrameBoundsProof, FrameVarWindowSpec, FrameWindowPlan,
};
use crate::frames_hash::compute_frame_window_digest;
use crate::frames_validate::{FramePlanError, validate_frame_window_plan};
use crate::theta::{ThetaRetentionSpec, ThetaStepCountSpec};
use crate::theta_codec_ty::{
    Reader, decode_zir_type, encode_zir_type, push_opt_u32, push_u16, push_u32, push_u64,
};

/// Magic bytes identifying a canonical [`FrameWindowPlan`] binary payload.
pub const FRAME_CODEC_MAGIC: [u8; 4] = *b"ZFWP";

/// Current binary schema version for [`FrameWindowPlan`].
pub const FRAME_CODEC_VERSION: u16 = 1;

/// Encodes `plan` into a canonical versioned binary payload (strictly iterative).
#[must_use]
pub fn encode_frame_window_plan(plan: &FrameWindowPlan, interner: &Interner) -> Vec<u8> {
    let mut buf = Vec::with_capacity(96);
    buf.extend_from_slice(&FRAME_CODEC_MAGIC);
    push_u16(&mut buf, FRAME_CODEC_VERSION);
    encode_step_count(&mut buf, plan.step_count);
    push_opt_u32(&mut buf, plan.demanded_bound);
    buf.push(u8::from(plan.has_break_checkpoints));

    push_u32(&mut buf, u32::try_from(plan.vars.len()).unwrap_or(u32::MAX));
    for var in &plan.vars {
        push_u32(&mut buf, var.slot);
        encode_zir_type(&mut buf, &var.ty, interner);
        buf.push(u8::from(var.local));
        push_u32(&mut buf, var.max_lookback);
        encode_retention(&mut buf, var.retention);
        push_u32(&mut buf, var.sentinel_depth);
        buf.push(u8::from(var.may_carry_skipped_sentinel));
    }

    push_u32(
        &mut buf,
        u32::try_from(plan.access_sites.len()).unwrap_or(u32::MAX),
    );
    for site in &plan.access_sites {
        push_u32(&mut buf, site.var_slot);
        buf.push(site.kind.tag());
        match site.kind {
            FrameAccessKind::RelativeLookback { dist } => push_u32(&mut buf, dist),
            FrameAccessKind::AbsoluteIndex { gen_index } => push_u64(&mut buf, gen_index),
            FrameAccessKind::SliceLastK { k } => push_u32(&mut buf, k),
            FrameAccessKind::DynamicLookback { max_window } => push_u64(&mut buf, max_window),
        }
        buf.push(site.bounds.tag());
        push_u64(&mut buf, site.min_step_at_site);
    }

    buf.extend_from_slice(plan.digest.as_bytes());
    buf
}

/// Decodes, digest-checks, and fail-closed validates a [`FrameWindowPlan`] from
/// canonical binary bytes with anti-OOM bounds checks.
pub fn decode_frame_window_plan(
    bytes: &[u8],
    interner: &mut Interner,
) -> Result<FrameWindowPlan, FramePlanError> {
    let mut r = Reader::new(bytes);
    if r.read_bytes(4)? != FRAME_CODEC_MAGIC {
        return Err(FramePlanError::Codec {
            reason: "bad magic header",
        });
    }
    if r.read_u16()? != FRAME_CODEC_VERSION {
        return Err(FramePlanError::Codec {
            reason: "unsupported version",
        });
    }
    let step_count = decode_step_count(&mut r)?;
    let demanded_bound = r.read_opt_u32()?;
    let has_break_checkpoints = r.read_bool()?;

    let var_count = r.read_count()?;
    let mut vars = Vec::with_capacity(var_count);
    for _ in 0..var_count {
        vars.push(decode_var_window(&mut r, interner)?);
    }

    let site_count = r.read_count()?;
    let mut access_sites = Vec::with_capacity(site_count);
    for _ in 0..site_count {
        access_sites.push(decode_access_site(&mut r)?);
    }

    let raw_digest = r.read_bytes(32)?;
    let mut d = [0u8; 32];
    d.copy_from_slice(raw_digest);
    if !r.is_eof() {
        return Err(FramePlanError::Codec {
            reason: "trailing bytes after frame window digest",
        });
    }

    let plan = FrameWindowPlan {
        vars,
        step_count,
        demanded_bound,
        has_break_checkpoints,
        access_sites,
        digest: Digest::from_bytes(d),
        span: Span::synthetic(),
    };
    if compute_frame_window_digest(&plan, interner) != plan.digest {
        return Err(FramePlanError::DigestMismatch);
    }
    validate_frame_window_plan(&plan, interner)?;
    Ok(plan)
}

fn decode_var_window(
    r: &mut Reader<'_>,
    interner: &mut Interner,
) -> Result<FrameVarWindowSpec, FramePlanError> {
    let slot = r.read_u32()?;
    let ty = decode_zir_type(r, interner)?;
    let local = r.read_bool()?;
    let max_lookback = r.read_u32()?;
    let retention = decode_retention(r)?;
    let sentinel_depth = r.read_u32()?;
    let may_carry_skipped_sentinel = r.read_bool()?;
    Ok(FrameVarWindowSpec {
        slot,
        ty,
        local,
        max_lookback,
        retention,
        sentinel_depth,
        may_carry_skipped_sentinel,
        debug_name: None,
    })
}

fn decode_access_site(r: &mut Reader<'_>) -> Result<FrameAccessSite, FramePlanError> {
    let var_slot = r.read_u32()?;
    let kind = decode_access_kind(r)?;
    let bounds = FrameBoundsProof::from_tag(r.read_u8()?).ok_or(FramePlanError::Codec {
        reason: "invalid bounds proof tag",
    })?;
    let min_step_at_site = r.read_u64()?;
    Ok(FrameAccessSite {
        var_slot,
        kind,
        bounds,
        min_step_at_site,
        span: Span::synthetic(),
    })
}

fn encode_retention(buf: &mut Vec<u8>, ret: ThetaRetentionSpec) {
    buf.push(ret.tag());
    match ret {
        ThetaRetentionSpec::InPlaceZero | ThetaRetentionSpec::FullHistory => {}
        ThetaRetentionSpec::FixedRing(k) | ThetaRetentionSpec::BoundedHistory(k) => {
            push_u32(buf, k);
        }
    }
}

fn decode_retention(r: &mut Reader<'_>) -> Result<ThetaRetentionSpec, FramePlanError> {
    match r.read_u8()? {
        1 => Ok(ThetaRetentionSpec::InPlaceZero),
        2 => Ok(ThetaRetentionSpec::FixedRing(r.read_u32()?)),
        3 => Ok(ThetaRetentionSpec::BoundedHistory(r.read_u32()?)),
        4 => Ok(ThetaRetentionSpec::FullHistory),
        _ => Err(FramePlanError::Codec {
            reason: "invalid retention tag",
        }),
    }
}

fn encode_step_count(buf: &mut Vec<u8>, sc: ThetaStepCountSpec) {
    buf.push(sc.tag());
    match sc {
        ThetaStepCountSpec::ExactConst(c) => push_u64(buf, c),
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps,
            has_upper_bound,
        } => {
            push_u64(buf, min_steps);
            buf.push(u8::from(has_upper_bound));
        }
        ThetaStepCountSpec::DomainLen { min_steps }
        | ThetaStepCountSpec::RuntimeTested { min_steps } => push_u64(buf, min_steps),
    }
}

fn decode_step_count(r: &mut Reader<'_>) -> Result<ThetaStepCountSpec, FramePlanError> {
    match r.read_u8()? {
        1 => Ok(ThetaStepCountSpec::ExactConst(r.read_u64()?)),
        2 => {
            let min_steps = r.read_u64()?;
            let has_upper_bound = r.read_bool()?;
            Ok(ThetaStepCountSpec::PresburgerSymbolic {
                min_steps,
                has_upper_bound,
            })
        }
        3 => Ok(ThetaStepCountSpec::DomainLen {
            min_steps: r.read_u64()?,
        }),
        4 => Ok(ThetaStepCountSpec::RuntimeTested {
            min_steps: r.read_u64()?,
        }),
        _ => Err(FramePlanError::Codec {
            reason: "invalid step-count tag",
        }),
    }
}

fn decode_access_kind(r: &mut Reader<'_>) -> Result<FrameAccessKind, FramePlanError> {
    match r.read_u8()? {
        1 => Ok(FrameAccessKind::RelativeLookback {
            dist: r.read_u32()?,
        }),
        2 => Ok(FrameAccessKind::AbsoluteIndex {
            gen_index: r.read_u64()?,
        }),
        3 => Ok(FrameAccessKind::SliceLastK { k: r.read_u32()? }),
        4 => Ok(FrameAccessKind::DynamicLookback {
            max_window: r.read_u64()?,
        }),
        _ => Err(FramePlanError::Codec {
            reason: "invalid access kind tag",
        }),
    }
}
