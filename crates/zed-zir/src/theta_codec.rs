//! Versioned, bounds-checked, strictly iterative binary codec for [`ThetaLoopPlan`].
//!
//! Encodes all canonical operational fields (omitting spans and debug names)
//! and verifies the embedded α-invariant BLAKE3 digest on decode.

use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::Span;

use crate::theta::{
    ThetaCheckpointSlot, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan,
    ThetaRetentionSpec, ThetaStepCountSpec, ThetaStepLocalSpec, ThetaStopKind, ThetaStopSpec,
    ThetaWavefrontSpec,
};
use crate::theta_codec_ty::{
    Reader, decode_zir_type, encode_zir_type, push_opt_u32, push_u16, push_u32, push_u32_vec,
    push_u64,
};
use crate::theta_hash::compute_theta_plan_digest;
use crate::theta_validate::{ThetaError, validate_theta_plan};

/// Magic bytes identifying a canonical [`ThetaLoopPlan`] binary payload.
pub const THETA_CODEC_MAGIC: [u8; 4] = *b"ZTHP";

/// Optional trailing magic tag for a certified [`ThetaWavefrontSpec`] extension.
const THETA_WAVEFRONT_MAGIC: [u8; 4] = *b"ZTWF";

/// Current binary schema version for [`ThetaLoopPlan`].
pub const THETA_CODEC_VERSION: u16 = 1;

/// Encodes `plan` into a canonical versioned binary byte vector (strictly iterative).
#[must_use]
pub fn encode_theta_plan(plan: &ThetaLoopPlan, interner: &Interner) -> Vec<u8> {
    let mut buf = Vec::with_capacity(128);
    buf.extend_from_slice(&THETA_CODEC_MAGIC);
    push_u16(&mut buf, THETA_CODEC_VERSION);
    buf.push(plan.kind.tag());
    buf.push(u8::from(plan.has_step_index));
    push_opt_u32(&mut buf, plan.demanded_bound);

    push_u32(
        &mut buf,
        u32::try_from(plan.gen_vars.len()).unwrap_or(u32::MAX),
    );
    for gv in &plan.gen_vars {
        push_u32(&mut buf, gv.slot);
        encode_zir_type(&mut buf, &gv.ty, interner);
        buf.push(u8::from(gv.local));
        buf.push(u8::from(gv.carry_forward));
        push_u32(&mut buf, gv.max_lookback);
        encode_retention(&mut buf, gv.retention);
        buf.push(u8::from(gv.may_carry_skipped_sentinel));
    }

    push_u32(
        &mut buf,
        u32::try_from(plan.step_locals.len()).unwrap_or(u32::MAX),
    );
    for sl in &plan.step_locals {
        push_u32(&mut buf, sl.slot);
        encode_zir_type(&mut buf, &sl.ty, interner);
        buf.push(u8::from(sl.local));
        push_opt_u32(&mut buf, sl.checkpoint_level);
        buf.push(u8::from(sl.skippable));
        buf.push(u8::from(sl.key_only));
    }

    push_u32(
        &mut buf,
        u32::try_from(plan.stops.len()).unwrap_or(u32::MAX),
    );
    for stop in &plan.stops {
        buf.push(stop.kind.tag());
        buf.push(u8::from(stop.is_presburger));
        buf.push(u8::from(stop.can_bubble_atom));
        buf.push(u8::from(stop.reads_primed));
    }

    push_u32(
        &mut buf,
        u32::try_from(plan.checkpoints.len()).unwrap_or(u32::MAX),
    );
    for cp in &plan.checkpoints {
        push_u32(&mut buf, cp.level);
        push_u32(&mut buf, cp.break_count);
        buf.push(u8::from(cp.reads_primed));
        push_u32_vec(&mut buf, &cp.new_step_locals);
        push_u32_vec(&mut buf, &cp.depends_on_levels);
    }

    encode_step_count(&mut buf, plan.step_count);
    buf.push(u8::from(plan.key_only_split.enabled));
    push_u32_vec(&mut buf, &plan.key_only_split.key_only_slots);
    match plan.key_only_split.cryptosafe_padded_bound {
        Some(b) => {
            buf.push(1);
            push_u64(&mut buf, b);
        }
        None => buf.push(0),
    }
    buf.extend_from_slice(plan.digest.as_bytes());
    if let Some(wf) = &plan.wavefront {
        encode_wavefront(&mut buf, wf);
    }
    buf
}

/// Decodes and validates a [`ThetaLoopPlan`] from canonical binary bytes (strictly iterative).
pub fn decode_theta_plan(
    bytes: &[u8],
    interner: &mut Interner,
) -> Result<ThetaLoopPlan, ThetaError> {
    let mut r = Reader::new(bytes);
    if r.read_bytes(4)? != THETA_CODEC_MAGIC {
        return Err(ThetaError::Codec {
            reason: "bad magic header",
        });
    }
    if r.read_u16()? != THETA_CODEC_VERSION {
        return Err(ThetaError::Codec {
            reason: "unsupported version",
        });
    }
    let kind = ThetaLoopKind::from_tag(r.read_u8()?).ok_or(ThetaError::Codec {
        reason: "invalid loop kind tag",
    })?;
    let has_step_index = r.read_bool()?;
    let demanded_bound = r.read_opt_u32()?;

    let gen_vars = decode_gen_vars(&mut r, interner)?;
    let step_locals = decode_step_locals(&mut r, interner)?;
    let stops = decode_stops(&mut r)?;
    let checkpoints = decode_checkpoints(&mut r)?;
    let step_count = decode_step_count(&mut r)?;
    let key_only_split = decode_key_only_split(&mut r)?;

    let digest_slice = r.read_bytes(32)?;
    let mut digest_bytes = [0u8; 32];
    digest_bytes.copy_from_slice(digest_slice);
    let wavefront = if r.is_eof() {
        None
    } else {
        let tag = r.read_bytes(4).map_err(|_| ThetaError::Codec {
            reason: "trailing bytes after payload",
        })?;
        if tag != THETA_WAVEFRONT_MAGIC {
            return Err(ThetaError::Codec {
                reason: "trailing bytes after payload",
            });
        }
        let wf = decode_wavefront(&mut r)?;
        if !r.is_eof() {
            return Err(ThetaError::Codec {
                reason: "trailing bytes after payload",
            });
        }
        Some(wf)
    };

    let plan = ThetaLoopPlan {
        kind,
        gen_vars,
        step_locals,
        stops,
        checkpoints,
        step_count,
        demanded_bound,
        key_only_split,
        has_step_index,
        wavefront,
        loop_debug_name: None,
        span: Span::synthetic(),
        digest: Digest::from_bytes(digest_bytes),
    };
    if compute_theta_plan_digest(&plan, interner) != plan.digest {
        return Err(ThetaError::DigestMismatch);
    }
    validate_theta_plan(&plan)?;
    Ok(plan)
}

fn decode_gen_vars(
    r: &mut Reader<'_>,
    interner: &mut Interner,
) -> Result<Vec<ThetaGenVarSpec>, ThetaError> {
    let count = r.read_count()?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(ThetaGenVarSpec {
            slot: r.read_u32()?,
            ty: decode_zir_type(r, interner)?,
            local: r.read_bool()?,
            carry_forward: r.read_bool()?,
            max_lookback: r.read_u32()?,
            retention: decode_retention(r)?,
            may_carry_skipped_sentinel: r.read_bool()?,
            debug_name: None,
        });
    }
    Ok(out)
}

fn decode_step_locals(
    r: &mut Reader<'_>,
    interner: &mut Interner,
) -> Result<Vec<ThetaStepLocalSpec>, ThetaError> {
    let count = r.read_count()?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let slot = r.read_u32()?;
        let ty = decode_zir_type(r, interner)?;
        let local = r.read_bool()?;
        let checkpoint_level = r.read_opt_u32()?;
        let skippable = r.read_bool()?;
        let key_only = r.read_bool()?;
        let skipped_sentinel_atom = skippable.then(|| interner.intern("skippedByBreak"));
        out.push(ThetaStepLocalSpec {
            slot,
            ty,
            local,
            checkpoint_level,
            skippable,
            skipped_sentinel_atom,
            key_only,
            debug_name: None,
        });
    }
    Ok(out)
}

fn decode_stops(r: &mut Reader<'_>) -> Result<Vec<ThetaStopSpec>, ThetaError> {
    let count = r.read_count()?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let kind = ThetaStopKind::from_tag(r.read_u8()?).ok_or(ThetaError::Codec {
            reason: "invalid stop kind tag",
        })?;
        out.push(ThetaStopSpec {
            kind,
            is_presburger: r.read_bool()?,
            can_bubble_atom: r.read_bool()?,
            reads_primed: r.read_bool()?,
        });
    }
    Ok(out)
}

fn decode_checkpoints(r: &mut Reader<'_>) -> Result<Vec<ThetaCheckpointSlot>, ThetaError> {
    let count = r.read_count()?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(ThetaCheckpointSlot {
            level: r.read_u32()?,
            break_count: r.read_u32()?,
            reads_primed: r.read_bool()?,
            new_step_locals: r.read_u32_vec()?,
            depends_on_levels: r.read_u32_vec()?,
        });
    }
    Ok(out)
}

fn decode_retention(r: &mut Reader<'_>) -> Result<ThetaRetentionSpec, ThetaError> {
    match r.read_u8()? {
        1 => Ok(ThetaRetentionSpec::InPlaceZero),
        2 => Ok(ThetaRetentionSpec::FixedRing(r.read_u32()?)),
        3 => Ok(ThetaRetentionSpec::BoundedHistory(r.read_u32()?)),
        4 => Ok(ThetaRetentionSpec::FullHistory),
        _ => Err(ThetaError::Codec {
            reason: "invalid retention tag",
        }),
    }
}

fn decode_step_count(r: &mut Reader<'_>) -> Result<ThetaStepCountSpec, ThetaError> {
    match r.read_u8()? {
        1 => Ok(ThetaStepCountSpec::ExactConst(r.read_u64()?)),
        2 => Ok(ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: r.read_u64()?,
            has_upper_bound: r.read_bool()?,
        }),
        3 => Ok(ThetaStepCountSpec::DomainLen {
            min_steps: r.read_u64()?,
        }),
        4 => Ok(ThetaStepCountSpec::RuntimeTested {
            min_steps: r.read_u64()?,
        }),
        _ => Err(ThetaError::Codec {
            reason: "invalid step-count tag",
        }),
    }
}

fn decode_key_only_split(r: &mut Reader<'_>) -> Result<ThetaKeyOnlySplit, ThetaError> {
    let enabled = r.read_bool()?;
    let key_only_slots = r.read_u32_vec()?;
    let cryptosafe_padded_bound = match r.read_u8()? {
        0 => None,
        1 => Some(r.read_u64()?),
        _ => {
            return Err(ThetaError::Codec {
                reason: "invalid option tag",
            });
        }
    };
    Ok(ThetaKeyOnlySplit {
        enabled,
        key_only_slots,
        cryptosafe_padded_bound,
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

fn encode_wavefront(buf: &mut Vec<u8>, wf: &ThetaWavefrontSpec) {
    buf.extend_from_slice(&THETA_WAVEFRONT_MAGIC);
    push_u32(buf, u32::try_from(wf.normal.len()).unwrap_or(u32::MAX));
    for &c in &wf.normal {
        push_u64(buf, c.cast_unsigned());
    }
    push_u32(
        buf,
        u32::try_from(wf.dependence_vectors.len()).unwrap_or(u32::MAX),
    );
    for dep in &wf.dependence_vectors {
        push_u32(buf, u32::try_from(dep.len()).unwrap_or(u32::MAX));
        for &c in dep {
            push_u64(buf, c.cast_unsigned());
        }
    }
}

fn decode_wavefront(r: &mut Reader<'_>) -> Result<ThetaWavefrontSpec, ThetaError> {
    let n_len = r.read_count()?;
    let mut normal = Vec::with_capacity(n_len);
    for _ in 0..n_len {
        normal.push(r.read_u64()?.cast_signed());
    }
    let d_len = r.read_count()?;
    let mut dependence_vectors = Vec::with_capacity(d_len);
    for _ in 0..d_len {
        let v_len = r.read_count()?;
        let mut dep = Vec::with_capacity(v_len);
        for _ in 0..v_len {
            dep.push(r.read_u64()?.cast_signed());
        }
        dependence_vectors.push(dep);
    }
    Ok(ThetaWavefrontSpec {
        normal,
        dependence_vectors,
    })
}
