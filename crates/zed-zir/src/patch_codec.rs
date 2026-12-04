//! Versioned, bounds-checked, strictly iterative anti-OOM binary codec for
//! [`PatchPlan`] and [`SplicePlan`].
//!
//! Encodes all canonical operational fields (omitting spans and debug names)
//! and verifies exact EOF, embedded α-invariant BLAKE3 digest, and structural
//! validation on decode.

use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::Span;

use crate::patch::{
    PatchDomainPrune, PatchEditKind, PatchEditSpec, PatchKeyPresence, PatchOpKind, PatchPlan,
    PatchTargetKind, PatchUpdateOp, SplicePlan,
};
use crate::patch_dynamic::{decode_dynamic_patch_spec, encode_dynamic_patch_spec};
use crate::patch_hash::compute_patch_plan_digest;
use crate::patch_validate::{PatchPlanError, validate_patch_plan, validate_splice_plan};
use crate::theta_codec_ty::{
    Reader, decode_zir_type, encode_zir_type, push_u16, push_u32, push_u64,
};
use crate::theta_validate::ThetaError;

/// Magic bytes identifying a canonical [`PatchPlan`] binary payload.
pub const PATCH_CODEC_MAGIC: [u8; 4] = *b"ZPTP";

/// Current binary schema version for [`PatchPlan`].
pub const PATCH_CODEC_VERSION: u16 = 1;

const MAX_PATCH_EDITS: usize = 1 << 20;
const MIN_EDIT_WIRE_BYTES: usize = 26;

/// Encodes `plan` into a canonical versioned binary byte vector (strictly iterative).
#[must_use]
pub fn encode_patch_plan(plan: &PatchPlan, interner: &Interner) -> Vec<u8> {
    let mut buf = Vec::with_capacity(96 + plan.edits.len().saturating_mul(44));
    buf.extend_from_slice(&PATCH_CODEC_MAGIC);
    push_u16(&mut buf, PATCH_CODEC_VERSION);
    buf.push(plan.op_kind.tag());
    buf.push(plan.target_kind.tag());
    encode_zir_type(&mut buf, &plan.key_ty, interner);
    encode_zir_type(&mut buf, &plan.val_ty, interner);
    push_opt_u64(&mut buf, plan.static_target_len);
    buf.push(u8::from(plan.domain_prune.may_emit_exists));
    buf.push(u8::from(plan.domain_prune.may_emit_missing));
    buf.push(u8::from(plan.domain_prune.may_emit_oob));
    push_u32(
        &mut buf,
        u32::try_from(plan.edits.len()).unwrap_or(u32::MAX),
    );
    for edit in &plan.edits {
        encode_edit_spec(&mut buf, edit);
    }
    match &plan.dynamic_delta {
        None => buf.push(0),
        Some(spec) => {
            buf.push(1);
            encode_dynamic_patch_spec(&mut buf, spec);
        }
    }
    buf.extend_from_slice(plan.digest.as_bytes());
    buf
}

/// Encodes a [`SplicePlan`] into canonical versioned binary bytes.
#[must_use]
pub fn encode_splice_plan(plan: &SplicePlan, interner: &Interner) -> Vec<u8> {
    encode_patch_plan(&plan.inner, interner)
}

/// Decodes, digest-verifies, and validates a [`PatchPlan`] from binary bytes.
pub fn decode_patch_plan(
    bytes: &[u8],
    interner: &mut Interner,
) -> Result<PatchPlan, PatchPlanError> {
    let mut r = Reader::new(bytes);
    if map_reader(r.read_bytes(4))? != PATCH_CODEC_MAGIC {
        return Err(PatchPlanError::Codec {
            reason: "bad magic header",
        });
    }
    if map_reader(r.read_u16())? != PATCH_CODEC_VERSION {
        return Err(PatchPlanError::Codec {
            reason: "unsupported version",
        });
    }
    let op_kind = PatchOpKind::from_tag(map_reader(r.read_u8())?).ok_or(PatchPlanError::Codec {
        reason: "invalid op kind tag",
    })?;
    let target_kind =
        PatchTargetKind::from_tag(map_reader(r.read_u8())?).ok_or(PatchPlanError::Codec {
            reason: "invalid target kind tag",
        })?;
    let key_ty = map_reader(decode_zir_type(&mut r, interner))?;
    let val_ty = map_reader(decode_zir_type(&mut r, interner))?;
    let static_target_len = decode_opt_u64(&mut r)?;
    let domain_prune = PatchDomainPrune {
        may_emit_exists: map_reader(r.read_bool())?,
        may_emit_missing: map_reader(r.read_bool())?,
        may_emit_oob: map_reader(r.read_bool())?,
    };
    let edits = decode_edits(&mut r, bytes.len())?;
    let dynamic_delta = match map_reader(r.read_u8())? {
        0 => None,
        1 => Some(decode_dynamic_patch_spec(&mut r)?),
        _ => {
            return Err(PatchPlanError::Codec {
                reason: "invalid dynamic_delta option tag",
            });
        }
    };
    let digest_slice = map_reader(r.read_bytes(32))?;
    let mut digest_bytes = [0u8; 32];
    digest_bytes.copy_from_slice(digest_slice);
    if !r.is_eof() {
        return Err(PatchPlanError::Codec {
            reason: "trailing bytes after payload",
        });
    }
    let plan = PatchPlan {
        op_kind,
        target_kind,
        key_ty,
        val_ty,
        static_target_len,
        domain_prune,
        edits,
        dynamic_delta,
        debug_name: None,
        span: Span::synthetic(),
        digest: Digest::from_bytes(digest_bytes),
    };
    if compute_patch_plan_digest(&plan, interner) != plan.digest {
        return Err(PatchPlanError::DigestMismatch);
    }
    validate_patch_plan(&plan)?;
    Ok(plan)
}

/// Decodes, digest-verifies, and validates a [`SplicePlan`] from binary bytes.
pub fn decode_splice_plan(
    bytes: &[u8],
    interner: &mut Interner,
) -> Result<SplicePlan, PatchPlanError> {
    let inner = decode_patch_plan(bytes, interner)?;
    let plan = SplicePlan { inner };
    validate_splice_plan(&plan)?;
    Ok(plan)
}

fn encode_edit_spec(buf: &mut Vec<u8>, edit: &PatchEditSpec) {
    push_u32(buf, edit.slot);
    push_u64(buf, edit.key.cast_unsigned());
    buf.push(u8::from(edit.is_seq_end));
    push_u64(buf, edit.rank.cast_unsigned());
    buf.push(edit.kind.tag());
    push_opt_i64(buf, edit.value);
    match edit.update_op {
        Some(op) => {
            buf.push(1);
            encode_update_op(buf, op);
        }
        None => buf.push(0),
    }
    push_opt_i64(buf, edit.insert_origin_key);
    buf.push(edit.presence.tag());
}

fn encode_update_op(buf: &mut Vec<u8>, op: PatchUpdateOp) {
    buf.push(op.tag());
    match op {
        PatchUpdateOp::Identity => {}
        PatchUpdateOp::AddConst(d) | PatchUpdateOp::MulConst(d) => {
            push_u64(buf, d.cast_unsigned());
        }
        PatchUpdateOp::EmitFailureAtom(id) => push_u32(buf, id),
    }
}

fn decode_edits(
    r: &mut Reader<'_>,
    total_len: usize,
) -> Result<Vec<PatchEditSpec>, PatchPlanError> {
    let count = map_reader(r.read_u32())? as usize;
    let max_by_len = total_len / MIN_EDIT_WIRE_BYTES;
    if count > MAX_PATCH_EDITS || count > max_by_len {
        return Err(PatchPlanError::Codec {
            reason: "edit count exceeds payload anti-OOM limit",
        });
    }
    let mut edits = Vec::with_capacity(count);
    for _ in 0..count {
        let slot = map_reader(r.read_u32())?;
        let key = map_reader(r.read_u64())?.cast_signed();
        let is_seq_end = map_reader(r.read_bool())?;
        let rank = map_reader(r.read_u64())?.cast_signed();
        let kind =
            PatchEditKind::from_tag(map_reader(r.read_u8())?).ok_or(PatchPlanError::Codec {
                reason: "invalid edit kind tag",
            })?;
        let value = decode_opt_i64(r)?;
        let update_op = match map_reader(r.read_u8())? {
            0 => None,
            1 => Some(decode_update_op(r)?),
            _ => {
                return Err(PatchPlanError::Codec {
                    reason: "invalid update_op option tag",
                });
            }
        };
        let insert_origin_key = decode_opt_i64(r)?;
        let presence =
            PatchKeyPresence::from_tag(map_reader(r.read_u8())?).ok_or(PatchPlanError::Codec {
                reason: "invalid key presence tag",
            })?;
        edits.push(PatchEditSpec {
            slot,
            key,
            is_seq_end,
            rank,
            kind,
            value,
            update_op,
            insert_origin_key,
            presence,
            debug_name: None,
        });
    }
    Ok(edits)
}

fn decode_update_op(r: &mut Reader<'_>) -> Result<PatchUpdateOp, PatchPlanError> {
    match map_reader(r.read_u8())? {
        1 => Ok(PatchUpdateOp::Identity),
        2 => Ok(PatchUpdateOp::AddConst(
            map_reader(r.read_u64())?.cast_signed(),
        )),
        3 => Ok(PatchUpdateOp::MulConst(
            map_reader(r.read_u64())?.cast_signed(),
        )),
        4 => Ok(PatchUpdateOp::EmitFailureAtom(map_reader(r.read_u32())?)),
        _ => Err(PatchPlanError::Codec {
            reason: "invalid PatchUpdateOp tag",
        }),
    }
}

fn push_opt_u64(buf: &mut Vec<u8>, v: Option<u64>) {
    match v {
        Some(x) => {
            buf.push(1);
            push_u64(buf, x);
        }
        None => buf.push(0),
    }
}

fn push_opt_i64(buf: &mut Vec<u8>, v: Option<i64>) {
    match v {
        Some(x) => {
            buf.push(1);
            push_u64(buf, x.cast_unsigned());
        }
        None => buf.push(0),
    }
}

fn decode_opt_u64(r: &mut Reader<'_>) -> Result<Option<u64>, PatchPlanError> {
    match map_reader(r.read_u8())? {
        0 => Ok(None),
        1 => Ok(Some(map_reader(r.read_u64())?)),
        _ => Err(PatchPlanError::Codec {
            reason: "invalid option tag",
        }),
    }
}

fn decode_opt_i64(r: &mut Reader<'_>) -> Result<Option<i64>, PatchPlanError> {
    decode_opt_u64(r).map(|opt| opt.map(u64::cast_signed))
}

fn map_reader<T>(res: Result<T, ThetaError>) -> Result<T, PatchPlanError> {
    res.map_err(|err| PatchPlanError::Codec {
        reason: match err {
            ThetaError::Codec { reason } => reason,
            _ => "unexpected reader failure",
        },
    })
}
