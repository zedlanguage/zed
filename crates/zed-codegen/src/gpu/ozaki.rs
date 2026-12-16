//! `verify_bilinear_cert`-gated Ozaki II CRT certificate verification and hardware SKU manifest
//! (`design/04-type-system-and-verification/05-numerics-and-approx.md §7`).
#![forbid(unsafe_code)]

use super::tiled::TiledGpuError;
use num_bigint::BigUint;

/// GPU hardware SKU discriminant for Ozaki II accumulator exactness gating (`design/04-05 §7.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OzakiSku {
    /// NVIDIA Blackwell (`sm_100`/`sm_103`): exact INT8 (31-bit) and FP8/FP4 (24-bit).
    BlackwellSm100,
    /// NVIDIA Hopper (`sm_90`): exact INT8 (31-bit); FP8 `wgmma` reduced accumulator BLOCKED.
    HopperSm90,
    /// AMD CDNA4: exact INT8 (31-bit) and FP8/FP4 (24-bit).
    Cdna4,
    /// Apple Metal: exact INT8 (31-bit); FP8/FP4 BLOCKED.
    Metal,
    /// NVIDIA Ampere (`sm_86`, host RTX 3050): exact INT8 (31-bit); FP8/FP4 BLOCKED.
    AmpereSm86,
    /// Unverified GPU SKU: all Ozaki II emulation BLOCKED fail-closed.
    Unverified,
}

/// Ozaki II hardware matrix-unit alphabet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OzakiAlphabet {
    /// INT8 -> INT32 exact accumulator (`31` magnitude bits, `16` moduli).
    Int8,
    /// FP8 E4M3 -> FP32 (`24` bits, requires Blackwell/CDNA4).
    Fp8E4m3,
    /// FP6 E2M3 -> FP32 (`24` bits, blocked on uncertified SKUs).
    Fp6E2m3,
    /// FP4 E2M1 -> FP32 (`24` bits, requires Blackwell/CDNA4).
    Fp4E2m1,
}

/// Returns verified hardware accumulator bit precision, or blocks unsupported `(sku, alpha)` pairs.
pub fn sku_accum_bits(sku: OzakiSku, alpha: OzakiAlphabet) -> Result<u32, TiledGpuError> {
    match (sku, alpha) {
        (OzakiSku::Unverified, _) | (_, OzakiAlphabet::Fp6E2m3) => {
            Err(TiledGpuError::UnsupportedSkuAlphabet { sku, alpha })
        }
        (_, OzakiAlphabet::Int8) => Ok(31),
        (
            OzakiSku::BlackwellSm100 | OzakiSku::Cdna4,
            OzakiAlphabet::Fp8E4m3 | OzakiAlphabet::Fp4E2m1,
        ) => Ok(24),
        (
            OzakiSku::HopperSm90 | OzakiSku::Metal | OzakiSku::AmpereSm86,
            OzakiAlphabet::Fp8E4m3 | OzakiAlphabet::Fp4E2m1,
        ) => Err(TiledGpuError::UnsupportedSkuAlphabet { sku, alpha }),
    }
}

/// Candidate Ozaki II CRT table specification submitted for pre-emission verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OzakiCertSpec {
    /// Target GPU hardware SKU.
    pub sku: OzakiSku,
    /// Hardware matrix-unit alphabet.
    pub alphabet: OzakiAlphabet,
    /// Pairwise-coprime CRT moduli (`2..=251`).
    pub moduli: Vec<i32>,
    /// Garner mixed-radix inverse weights `(prod_{i<j} m_i)^{-1} mod m_j`.
    pub garner_invs: Vec<i32>,
    /// Exactness inner-dimension cap `K_max`.
    pub k_max: u32,
    /// Mantissa retention bits (`53` for IEEE `f64`).
    pub retention_bits: u32,
}

/// Sealed proof receipt certifying that an Ozaki II CRT table and its `BilinearCert` passed verification.
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOzakiCert {
    /// Verified GPU SKU.
    pub sku: OzakiSku,
    /// Verified hardware alphabet.
    pub alphabet: OzakiAlphabet,
    /// Verified hardware accumulator bit width.
    pub accum_bits: u32,
    /// Verified pairwise-coprime CRT moduli.
    pub moduli: Vec<i32>,
    /// Verified Garner inverse table.
    pub garner_invs: Vec<i32>,
    /// Verified encoded `BilinearCert` payload bytes.
    pub bilinear_cert_bytes: Vec<u8>,
}

/// Default 16-modulus pairwise-coprime INT8 Ozaki II CRT specification (`K_max = 65536`, `53` bits).
#[must_use]
pub fn default_ozaki_int8_spec(sku: OzakiSku) -> OzakiCertSpec {
    const MODULI: [i32; 16] = [
        251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167,
    ];
    let garner_invs = compute_garner_inverses(&MODULI);
    OzakiCertSpec {
        sku,
        alphabet: OzakiAlphabet::Int8,
        moduli: MODULI.to_vec(),
        garner_invs,
        k_max: 65_536,
        retention_bits: 53,
    }
}

/// Computes exact Garner mixed-radix inverse weights `(prod_{i<j} m_i)^{-1} mod m_j`.
#[must_use]
pub fn compute_garner_inverses(moduli: &[i32]) -> Vec<i32> {
    let mut invs = Vec::with_capacity(moduli.len());
    for (j, &mj) in moduli.iter().enumerate() {
        if j == 0 {
            invs.push(1);
            continue;
        }
        let mut pref = 1i64;
        for &mi in &moduli[..j] {
            pref = (pref * i64::from(mi)) % i64::from(mj);
        }
        invs.push(mod_inv(pref as i32, mj).unwrap_or(-1));
    }
    invs
}

/// Verifies an [`OzakiCertSpec`] together with a caller-supplied `verify_bilinear_cert` callback.
///
/// Fails closed if the SKU blocks the alphabet, the bilinear certificate rejects or does not match
/// `ozaki2.cert`, moduli are non-coprime, Garner inverses are invalid, or dynamic range is too small.
pub fn verify_ozaki_cert_with(
    spec: &OzakiCertSpec,
    verify_bilinear: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<VerifiedOzakiCert, TiledGpuError> {
    let accum_bits = sku_accum_bits(spec.sku, spec.alphabet)?;
    let cert_bytes = verify_bilinear().map_err(TiledGpuError::UnverifiedOzakiCert)?;
    if cert_bytes.as_slice() != include_bytes!("ozaki2.cert") {
        return Err(TiledGpuError::UnverifiedOzakiCert(
            "bilinear certificate does not match emitted limb product".into(),
        ));
    }
    if spec.moduli.is_empty()
        || spec.moduli.len() > 16
        || spec.moduli.len() != spec.garner_invs.len()
        || spec.k_max == 0
        || spec.retention_bits == 0
    {
        return Err(TiledGpuError::InvalidOzakiTable);
    }
    let max_m = if spec.alphabet == OzakiAlphabet::Fp4E2m1 {
        83
    } else {
        251
    };
    let prod = verify_moduli_and_garner(&spec.moduli, &spec.garner_invs, max_m)?;
    let max_half = spec
        .moduli
        .iter()
        .map(|&m| u64::try_from(m / 2).unwrap_or(0))
        .max()
        .unwrap_or(0);
    let max_acc = BigUint::from(spec.k_max) * BigUint::from(max_half * max_half);
    let accum_limit = BigUint::from(1u32) << accum_bits;
    if max_acc >= accum_limit {
        return Err(TiledGpuError::InsufficientDynamicRange);
    }
    let needed = (BigUint::from(spec.k_max) << (2 * spec.retention_bits + 1)) + 1u32;
    if prod < needed {
        return Err(TiledGpuError::InsufficientDynamicRange);
    }
    Ok(VerifiedOzakiCert {
        sku: spec.sku,
        alphabet: spec.alphabet,
        accum_bits,
        moduli: spec.moduli.clone(),
        garner_invs: spec.garner_invs.clone(),
        bilinear_cert_bytes: cert_bytes,
    })
}

fn verify_moduli_and_garner(
    moduli: &[i32],
    garner_invs: &[i32],
    max_m: i32,
) -> Result<BigUint, TiledGpuError> {
    let mut prod = BigUint::from(1u32);
    for (i, &mi) in moduli.iter().enumerate() {
        if mi < 2 || mi > max_m {
            return Err(TiledGpuError::InvalidOzakiTable);
        }
        for &prev in &moduli[..i] {
            if gcd(mi, prev) != 1 {
                return Err(TiledGpuError::NonCoprimeModuli);
            }
        }
        let inv = garner_invs[i];
        if i == 0 {
            if inv != 1 {
                return Err(TiledGpuError::InvalidGarnerInverse);
            }
        } else {
            let mut pref = 1i64;
            for &prev in &moduli[..i] {
                pref = (pref * i64::from(prev)) % i64::from(mi);
            }
            if inv <= 0 || inv >= mi || ((pref * i64::from(inv)) % i64::from(mi)) != 1 {
                return Err(TiledGpuError::InvalidGarnerInverse);
            }
        }
        prod *= mi as u32;
    }
    Ok(prod)
}

fn gcd(mut a: i32, mut b: i32) -> i32 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn mod_inv(a0: i32, m: i32) -> Option<i32> {
    let (mut r0, mut r1) = (i64::from(m), i64::from(a0).rem_euclid(i64::from(m)));
    let (mut t0, mut t1) = (0i64, 1i64);
    while r1 > 0 {
        let q = r0 / r1;
        let nr = r0 - q * r1;
        let nt = t0 - q * t1;
        r0 = r1;
        r1 = nr;
        t0 = t1;
        t1 = nt;
    }
    if r0 != 1 {
        None
    } else {
        Some(t0.rem_euclid(i64::from(m)) as i32)
    }
}
