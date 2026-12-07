//! Strictly zero-allocation bidirectional [`TaggedWord`] <-> niched-register
//! codecs and Perceus RC sentinel bypass checks (`design/05-01 §3.1`).

#![forbid(unsafe_code)]

use zed_rt::{CANON_NAN_BITS, Word, tag};

use super::model::{AbiDualError, DualNicheKind, DualNichePlan};

/// Safe-Rust 16-byte `(tag, payload)` mirror of the sealed `zed_rt::Word` ABI
/// used for niche encoding/decoding verification without forging raw heap pointers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TaggedWord {
    /// Canonical `zed_rt::tag` discriminant.
    pub tag: u64,
    /// Raw 64-bit payload bits (integer, IEEE `f64` bits, atom ID, or aligned pointer bits).
    pub payload: u64,
}

impl TaggedWord {
    /// Projects a runtime [`Word`] into its `(tag, payload)` representation.
    #[inline]
    #[must_use]
    pub const fn from_word(w: Word) -> Self {
        Self {
            tag: w.tag(),
            payload: w.payload(),
        }
    }

    /// Constructs a signed integer [`TaggedWord`].
    #[inline]
    #[must_use]
    pub const fn int(v: i64) -> Self {
        Self {
            tag: tag::INT,
            payload: v as u64,
        }
    }

    /// Constructs a bare atom [`TaggedWord`].
    #[inline]
    #[must_use]
    pub const fn atom(id: u32) -> Self {
        Self {
            tag: tag::ATOM,
            payload: id as u64,
        }
    }

    /// Constructs a float [`TaggedWord`] preserving exact IEEE 754 bit patterns.
    #[inline]
    #[must_use]
    pub const fn f64_bits(bits: u64) -> Self {
        Self {
            tag: tag::F64,
            payload: bits,
        }
    }

    /// Constructs an abstract heap-pointer [`TaggedWord`] for ABI codec checking.
    #[inline]
    #[must_use]
    pub const fn heap_ptr(addr: u64) -> Self {
        Self {
            tag: tag::HEAP_PTR,
            payload: addr,
        }
    }
}

/// Returns `true` iff raw niched register value `raw` bypasses Perceus RC traffic.
#[inline]
#[must_use]
pub const fn niche_raw_skips_rc(plan: &DualNichePlan, raw: u64) -> bool {
    match plan.kind {
        DualNicheKind::NichedI64 { .. }
        | DualNicheKind::NichedF64
        | DualNicheKind::UnboxedScalar => true,
        DualNicheKind::NichedPtr { .. } => raw == 0 || (raw & 0b111) != 0,
        DualNicheKind::UnboxedSingleton => plan.skips_rc_on_sentinels,
        DualNicheKind::StandardWord => false,
    }
}

fn encode_niched_i64(atoms: &[u32], word: TaggedWord) -> Result<u64, AbiDualError> {
    if word.tag == tag::INT {
        if (word.payload as i64) < 0 {
            return Err(AbiDualError::InvalidNicheValue(
                "NichedI64 requires non-negative integer in 0..=i64::MAX",
            ));
        }
        return Ok(word.payload);
    }
    if word.tag == tag::ATOM {
        let id = u32::try_from(word.payload)
            .map_err(|_| AbiDualError::InvalidNicheValue("atom id overflows u32"))?;
        let pos = atoms
            .binary_search(&id)
            .map_err(|_| AbiDualError::InvalidNicheValue("bare atom not in NichedI64 set"))?;
        let sentinel = -((pos as i64) + 1);
        return Ok(sentinel as u64);
    }
    Err(AbiDualError::InvalidNicheValue(
        "NichedI64 accepts only INT or bare ATOM Word",
    ))
}

fn encode_niched_ptr(atoms: &[u32], word: TaggedWord) -> Result<u64, AbiDualError> {
    if word.tag == tag::HEAP_PTR {
        if word.payload == 0 || (word.payload & 0b111) != 0 {
            return Err(AbiDualError::InvalidNicheValue(
                "NichedPtr requires non-null 8-byte-aligned heap pointer",
            ));
        }
        return Ok(word.payload);
    }
    if word.tag == tag::ATOM {
        let id = u32::try_from(word.payload)
            .map_err(|_| AbiDualError::InvalidNicheValue("atom id overflows u32"))?;
        let pos = atoms
            .binary_search(&id)
            .map_err(|_| AbiDualError::InvalidNicheValue("bare atom not in NichedPtr set"))?;
        return Ok(pos as u64);
    }
    Err(AbiDualError::InvalidNicheValue(
        "NichedPtr accepts only HEAP_PTR or bare ATOM Word",
    ))
}

fn encode_niched_f64(atoms: &[u32], word: TaggedWord) -> Result<u64, AbiDualError> {
    if word.tag == tag::F64 {
        if f64::from_bits(word.payload).is_nan() {
            return Err(AbiDualError::InvalidNicheValue(
                "NichedF64 forbids NaN float payload (reserved for bare atom)",
            ));
        }
        return Ok(word.payload);
    }
    if word.tag == tag::ATOM {
        let id = u32::try_from(word.payload)
            .map_err(|_| AbiDualError::InvalidNicheValue("atom id overflows u32"))?;
        if atoms.first().copied() != Some(id) {
            return Err(AbiDualError::InvalidNicheValue(
                "bare atom does not match NichedF64 sentinel",
            ));
        }
        return Ok(CANON_NAN_BITS);
    }
    Err(AbiDualError::InvalidNicheValue(
        "NichedF64 accepts only non-NaN F64 or bare ATOM Word",
    ))
}

fn encode_unboxed_scalar_or_singleton(
    plan: &DualNichePlan,
    word: TaggedWord,
) -> Result<u64, AbiDualError> {
    if plan.register_bytes != 8 {
        return Err(AbiDualError::InvalidNicheValue(
            "16-byte UnboxedSingleton uses two-register Word ABI, not single 64-bit register",
        ));
    }
    if word.tag != plan.scalar_word_tag {
        return Err(AbiDualError::InvalidNicheValue(
            "Word tag does not match unboxed scalar or singleton payload tag",
        ));
    }
    if plan.scalar_is_f32 {
        let f64_val = f64::from_bits(word.payload);
        let f32_val = f64_val as f32;
        let promoted = f64::from(f32_val);
        if promoted.to_bits() != word.payload && !(f64_val.is_nan() && f32_val.is_nan()) {
            return Err(AbiDualError::InvalidNicheValue(
                "f64 payload is not losslessly representable as f32",
            ));
        }
        return Ok(u64::from(f32_val.to_bits()));
    }
    if plan.scalar_word_tag == tag::BOOL && word.payload > 1 {
        return Err(AbiDualError::InvalidNicheValue(
            "Bool payload must be 0 or 1",
        ));
    }
    if plan.scalar_word_tag == tag::UNIT && word.payload != 0 {
        return Err(AbiDualError::InvalidNicheValue("Unit payload must be 0"));
    }
    if plan.scalar_word_tag == tag::ATOM {
        let Ok(id) = u32::try_from(word.payload) else {
            return Err(AbiDualError::InvalidNicheValue("atom id overflows u32"));
        };
        if !plan.atoms().is_empty() && plan.atoms().binary_search(&id).is_err() {
            return Err(AbiDualError::InvalidNicheValue(
                "bare atom not in UnboxedScalar atom union",
            ));
        }
    }
    Ok(word.payload)
}

fn decode_unboxed_scalar_or_singleton(
    plan: &DualNichePlan,
    raw: u64,
) -> Result<TaggedWord, AbiDualError> {
    if plan.register_bytes != 8 {
        return Err(AbiDualError::InvalidNicheRaw(
            "16-byte UnboxedSingleton cannot decode from a single 64-bit register",
        ));
    }
    if plan.scalar_is_f32 {
        let Ok(bits32) = u32::try_from(raw) else {
            return Err(AbiDualError::InvalidNicheRaw(
                "f32 raw register has non-zero upper 32 bits",
            ));
        };
        let promoted = f64::from(f32::from_bits(bits32));
        return Ok(TaggedWord::f64_bits(promoted.to_bits()));
    }
    if plan.scalar_word_tag == tag::BOOL && raw > 1 {
        return Err(AbiDualError::InvalidNicheRaw(
            "Bool raw register must be 0 or 1",
        ));
    }
    if plan.scalar_word_tag == tag::UNIT && raw != 0 {
        return Err(AbiDualError::InvalidNicheRaw("Unit raw register must be 0"));
    }
    if plan.kind == DualNicheKind::UnboxedSingleton
        && plan.scalar_word_tag == tag::ATOM
        && plan.singleton_wrapper_tag != 0
    {
        if raw != 0 && raw != u64::from(plan.singleton_wrapper_tag) {
            return Err(AbiDualError::InvalidNicheRaw(
                "UnboxedSingleton raw register does not match singleton atom",
            ));
        }
        return Ok(TaggedWord::atom(plan.singleton_wrapper_tag));
    }
    if plan.scalar_word_tag == tag::ATOM {
        let Ok(id) = u32::try_from(raw) else {
            return Err(AbiDualError::InvalidNicheRaw("atom id overflows u32"));
        };
        if !plan.atoms().is_empty() && plan.atoms().binary_search(&id).is_err() {
            return Err(AbiDualError::InvalidNicheRaw(
                "bare atom not in UnboxedScalar atom union",
            ));
        }
        return Ok(TaggedWord::atom(id));
    }
    Ok(TaggedWord {
        tag: plan.scalar_word_tag,
        payload: raw,
    })
}

/// Encodes a 16-byte [`TaggedWord`] into a single 64-bit niched register value
/// according to `plan`, failing closed on out-of-domain payloads or unknown atoms.
pub fn encode_niche_word(plan: &DualNichePlan, word: TaggedWord) -> Result<u64, AbiDualError> {
    match plan.kind {
        DualNicheKind::NichedI64 { .. } => encode_niched_i64(plan.atoms(), word),
        DualNicheKind::NichedPtr { .. } => encode_niched_ptr(plan.atoms(), word),
        DualNicheKind::NichedF64 => encode_niched_f64(plan.atoms(), word),
        DualNicheKind::UnboxedSingleton | DualNicheKind::UnboxedScalar => {
            encode_unboxed_scalar_or_singleton(plan, word)
        }
        DualNicheKind::StandardWord => Err(AbiDualError::InvalidNicheValue(
            "StandardWord requires 16-byte (tag, payload) ABI, not single-register niche",
        )),
    }
}

/// Decodes a single 64-bit niched register value back to a canonical 16-byte
/// [`TaggedWord`] for ABI-boundary materialization (`abi_boundary_materializes_word == true`).
pub fn decode_niche_word(plan: &DualNichePlan, raw: u64) -> Result<TaggedWord, AbiDualError> {
    let atoms = plan.atoms();
    match plan.kind {
        DualNicheKind::NichedI64 { .. } => {
            let signed = raw as i64;
            if signed >= 0 {
                Ok(TaggedWord {
                    tag: tag::INT,
                    payload: raw,
                })
            } else {
                let idx = signed
                    .checked_neg()
                    .and_then(|v| v.checked_sub(1))
                    .and_then(|v| usize::try_from(v).ok())
                    .ok_or(AbiDualError::InvalidNicheRaw(
                        "NichedI64 sentinel out of range",
                    ))?;
                let &atom_id = atoms.get(idx).ok_or(AbiDualError::InvalidNicheRaw(
                    "NichedI64 sentinel atom unmapped",
                ))?;
                Ok(TaggedWord::atom(atom_id))
            }
        }
        DualNicheKind::NichedPtr { .. } => {
            if raw == 0 || (raw & 0b111) != 0 {
                if raw >= atoms.len() as u64 {
                    return Err(AbiDualError::InvalidNicheRaw(
                        "NichedPtr sentinel atom unmapped",
                    ));
                }
                let atom_id = atoms[raw as usize];
                Ok(TaggedWord::atom(atom_id))
            } else {
                Ok(TaggedWord::heap_ptr(raw))
            }
        }
        DualNicheKind::NichedF64 => {
            if f64::from_bits(raw).is_nan() {
                let &atom_id = atoms.first().ok_or(AbiDualError::InvalidNicheRaw(
                    "NichedF64 missing sentinel atom",
                ))?;
                Ok(TaggedWord::atom(atom_id))
            } else {
                Ok(TaggedWord::f64_bits(raw))
            }
        }
        DualNicheKind::UnboxedSingleton | DualNicheKind::UnboxedScalar => {
            decode_unboxed_scalar_or_singleton(plan, raw)
        }
        DualNicheKind::StandardWord => Err(AbiDualError::InvalidNicheRaw(
            "StandardWord cannot be decoded from a single 64-bit register",
        )),
    }
}
