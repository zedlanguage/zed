//! Checked-in exact-integer [`BilinearCert`] templates for all 5 normative
//! bilinear schemes (`R7-02b/approx-math`, `design/04-05 §8.4`, `design/05-03`).
//!
//! Zero compile-time tensor-rank search and zero border-rank degenerations:
//! every template is statically checked in canonical sorted `(i, j, k)` and
//! `(rank, index)` order and independently verified via `zed_verify::verify_bilinear_cert`.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_verify::{BilinearCert, FactorEntry, TensorEntry};

use super::types::{BilinearLowerError, BilinearSchemeKind};

/// Checked-in Gauss 3-multiply complex multiplication certificate (`2x2 -> 2`, `R = 3`, `D = 1`).
///
/// `(a0 + i*a1)(b0 + i*b1) = (a0*b0 - a1*b1) + i*(a0*b1 + a1*b0)`:
/// `m0 = a0*b0`, `m1 = a1*b1`, `m2 = (a0 + a1)(b0 + b1)`,
/// `c0 = m0 - m1`, `c1 = -m0 - m1 + m2`.
#[must_use]
pub fn gauss_complex_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 2,
        dim_b: 2,
        dim_c: 2,
        rank_count: 3,
        scale: Int::one(),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 0, -1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, 1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, 1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(0, 1, -1),
            FactorEntry::new(1, 0, -1),
            FactorEntry::new(1, 1, -1),
            FactorEntry::new(2, 1, 1),
        ],
    }
}

fn de_groote_uv_factors() -> (Vec<FactorEntry>, Vec<FactorEntry>) {
    let u = vec![
        FactorEntry::new(0, 0, 1),
        FactorEntry::new(0, 1, 1),
        FactorEntry::new(1, 2, -1),
        FactorEntry::new(1, 3, 1),
        FactorEntry::new(2, 0, 1),
        FactorEntry::new(2, 1, -1),
        FactorEntry::new(3, 2, 1),
        FactorEntry::new(3, 3, 1),
        FactorEntry::new(4, 1, 1),
        FactorEntry::new(4, 3, 1),
        FactorEntry::new(5, 1, 1),
        FactorEntry::new(5, 3, -1),
        FactorEntry::new(6, 0, 1),
        FactorEntry::new(6, 2, 1),
        FactorEntry::new(7, 0, 1),
        FactorEntry::new(7, 2, -1),
    ];
    let v = vec![
        FactorEntry::new(0, 0, 1),
        FactorEntry::new(0, 1, 1),
        FactorEntry::new(1, 2, 1),
        FactorEntry::new(1, 3, -1),
        FactorEntry::new(2, 2, 1),
        FactorEntry::new(2, 3, 1),
        FactorEntry::new(3, 0, 1),
        FactorEntry::new(3, 1, -1),
        FactorEntry::new(4, 1, 1),
        FactorEntry::new(4, 2, 1),
        FactorEntry::new(5, 1, 1),
        FactorEntry::new(5, 2, -1),
        FactorEntry::new(6, 0, 1),
        FactorEntry::new(6, 3, -1),
        FactorEntry::new(7, 0, 1),
        FactorEntry::new(7, 3, 1),
    ];
    (u, v)
}

/// Checked-in de Groote / Howell–Lafon 8-multiply quaternion multiplication
/// certificate (`4x4 -> 4`, `R = 8`, exact denominator `D = 2`).
///
/// Satisfies `2 * (a * b) = sum_{r=0}^7 (u_r · a)(v_r · b) * w_r` identically
/// over every commutative ring where `2` is invertible or exact division by `2`
/// holds (`ExactInt`, `ExactRat`, odd `ModRing`), with all 4 output numerators
/// identically even over `Z`.
#[must_use]
pub fn de_groote_quat_8mul_cert() -> BilinearCert {
    let (u, v) = de_groote_uv_factors();
    BilinearCert {
        dim_a: 4,
        dim_b: 4,
        dim_c: 4,
        rank_count: 8,
        scale: Int::from(2),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(0, 2, 2, 1),
            TensorEntry::new(0, 3, 3, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 0, -1),
            TensorEntry::new(1, 2, 3, 1),
            TensorEntry::new(1, 3, 2, -1),
            TensorEntry::new(2, 0, 2, 1),
            TensorEntry::new(2, 1, 3, -1),
            TensorEntry::new(2, 2, 0, -1),
            TensorEntry::new(2, 3, 1, 1),
            TensorEntry::new(3, 0, 3, 1),
            TensorEntry::new(3, 1, 2, 1),
            TensorEntry::new(3, 2, 1, -1),
            TensorEntry::new(3, 3, 0, -1),
        ],
        u,
        v,
        w: vec![
            FactorEntry::new(0, 1, 2),
            FactorEntry::new(1, 0, 2),
            FactorEntry::new(2, 2, 2),
            FactorEntry::new(3, 3, 2),
            FactorEntry::new(4, 0, -1),
            FactorEntry::new(4, 1, -1),
            FactorEntry::new(4, 2, 1),
            FactorEntry::new(4, 3, 1),
            FactorEntry::new(5, 0, -1),
            FactorEntry::new(5, 1, -1),
            FactorEntry::new(5, 2, -1),
            FactorEntry::new(5, 3, -1),
            FactorEntry::new(6, 0, 1),
            FactorEntry::new(6, 1, -1),
            FactorEntry::new(6, 2, 1),
            FactorEntry::new(6, 3, -1),
            FactorEntry::new(7, 0, 1),
            FactorEntry::new(7, 1, -1),
            FactorEntry::new(7, 2, -1),
            FactorEntry::new(7, 3, 1),
        ],
    }
}

/// Checked-in Karatsuba degree-1 polynomial multiplication certificate (`2x2 -> 3`, `R = 3`, `D = 1`).
#[must_use]
pub fn karatsuba_2limb_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 2,
        dim_b: 2,
        dim_c: 3,
        rank_count: 3,
        scale: Int::one(),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 2, 1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, 1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, 1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(0, 1, -1),
            FactorEntry::new(1, 1, -1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(2, 1, 1),
        ],
    }
}

/// Checked-in Toom–Cook 3-way degree-2 polynomial multiplication certificate
/// (`3x3 -> 5`, `R = 5`, exact denominator `D = 6`; points `0, 1, -1, -2, inf`).
#[must_use]
pub fn toom_cook_3way_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 3,
        dim_b: 3,
        dim_c: 5,
        rank_count: 5,
        scale: Int::from(6),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(0, 2, 2, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 2, 1),
            TensorEntry::new(1, 2, 3, 1),
            TensorEntry::new(2, 0, 2, 1),
            TensorEntry::new(2, 1, 3, 1),
            TensorEntry::new(2, 2, 4, 1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, -1),
            FactorEntry::new(2, 2, 1),
            FactorEntry::new(3, 0, 1),
            FactorEntry::new(3, 1, -2),
            FactorEntry::new(3, 2, 4),
            FactorEntry::new(4, 2, 1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, -1),
            FactorEntry::new(2, 2, 1),
            FactorEntry::new(3, 0, 1),
            FactorEntry::new(3, 1, -2),
            FactorEntry::new(3, 2, 4),
            FactorEntry::new(4, 2, 1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 6),
            FactorEntry::new(0, 1, 3),
            FactorEntry::new(0, 2, -6),
            FactorEntry::new(0, 3, -3),
            FactorEntry::new(1, 1, 2),
            FactorEntry::new(1, 2, 3),
            FactorEntry::new(1, 3, 1),
            FactorEntry::new(2, 1, -6),
            FactorEntry::new(2, 2, 3),
            FactorEntry::new(2, 3, 3),
            FactorEntry::new(3, 1, 1),
            FactorEntry::new(3, 3, -1),
            FactorEntry::new(4, 1, -12),
            FactorEntry::new(4, 2, -6),
            FactorEntry::new(4, 3, 12),
            FactorEntry::new(4, 4, 6),
        ],
    }
}

/// Checked-in Strassen–Winograd 2x2 matrix multiplication certificate
/// (`4x4 -> 4`, `R = 7`, `D = 1`, ring-universal, 15-addition Winograd schedule).
#[must_use]
pub fn strassen_winograd_2x2_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 4,
        dim_b: 4,
        dim_c: 4,
        rank_count: 7,
        scale: Int::one(),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(1, 2, 0, 1),
            TensorEntry::new(1, 3, 1, 1),
            TensorEntry::new(2, 0, 2, 1),
            TensorEntry::new(2, 1, 3, 1),
            TensorEntry::new(3, 2, 2, 1),
            TensorEntry::new(3, 3, 3, 1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 2, 1),
            FactorEntry::new(2, 3, 1),
            FactorEntry::new(3, 0, -1),
            FactorEntry::new(3, 2, 1),
            FactorEntry::new(3, 3, 1),
            FactorEntry::new(4, 0, 1),
            FactorEntry::new(4, 2, -1),
            FactorEntry::new(5, 0, 1),
            FactorEntry::new(5, 1, 1),
            FactorEntry::new(5, 2, -1),
            FactorEntry::new(5, 3, -1),
            FactorEntry::new(6, 3, 1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(2, 0, -1),
            FactorEntry::new(2, 1, 1),
            FactorEntry::new(3, 0, 1),
            FactorEntry::new(3, 1, -1),
            FactorEntry::new(3, 3, 1),
            FactorEntry::new(4, 1, -1),
            FactorEntry::new(4, 3, 1),
            FactorEntry::new(5, 3, 1),
            FactorEntry::new(6, 0, 1),
            FactorEntry::new(6, 1, -1),
            FactorEntry::new(6, 2, -1),
            FactorEntry::new(6, 3, 1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(0, 1, 1),
            FactorEntry::new(0, 2, 1),
            FactorEntry::new(0, 3, 1),
            FactorEntry::new(1, 0, 1),
            FactorEntry::new(2, 1, 1),
            FactorEntry::new(2, 3, 1),
            FactorEntry::new(3, 1, 1),
            FactorEntry::new(3, 2, 1),
            FactorEntry::new(3, 3, 1),
            FactorEntry::new(4, 2, 1),
            FactorEntry::new(4, 3, 1),
            FactorEntry::new(5, 1, 1),
            FactorEntry::new(6, 2, -1),
        ],
    }
}

/// Returns the checked-in exact-integer [`BilinearCert`] template for `scheme`.
#[must_use]
pub fn checked_in_template_cert(scheme: BilinearSchemeKind) -> BilinearCert {
    match scheme {
        BilinearSchemeKind::GaussComplex3Mul => gauss_complex_cert(),
        BilinearSchemeKind::DeGrooteQuat8Mul => de_groote_quat_8mul_cert(),
        BilinearSchemeKind::Karatsuba2Limb => karatsuba_2limb_cert(),
        BilinearSchemeKind::ToomCook3Way => toom_cook_3way_cert(),
        BilinearSchemeKind::StrassenWinograd2x2 => strassen_winograd_2x2_cert(),
    }
}

/// Evaluates a verified [`BilinearCert`] over arbitrary-precision integers `a`, `b`,
/// returning exact outputs `c[k] = (sum_r w[k, r] * (u_r · a) * (v_r · b)) / scale`.
pub fn eval_bilinear_cert_exact(
    cert: &BilinearCert,
    a: &[Int],
    b: &[Int],
) -> Result<Vec<Int>, BilinearLowerError> {
    let report = zed_verify::verify_bilinear_cert(cert)?;
    let _ = report;
    if a.len() != cert.dim_a as usize || b.len() != cert.dim_b as usize {
        return Err(BilinearLowerError::InvalidProblemSize {
            size: a.len().max(b.len()) as u64,
        });
    }
    let r_len = cert.rank_count as usize;
    let mut u_vals = vec![Int::zero(); r_len];
    let mut v_vals = vec![Int::zero(); r_len];
    for e in &cert.u {
        let term = e.value.mul(&a[e.index as usize]);
        let slot = &mut u_vals[e.rank as usize];
        *slot = slot.add(&term);
    }
    for e in &cert.v {
        let term = e.value.mul(&b[e.index as usize]);
        let slot = &mut v_vals[e.rank as usize];
        *slot = slot.add(&term);
    }
    let mut c_scaled = vec![Int::zero(); cert.dim_c as usize];
    for e in &cert.w {
        let prod = u_vals[e.rank as usize].mul(&v_vals[e.rank as usize]);
        let term = e.value.mul(&prod);
        let slot = &mut c_scaled[e.index as usize];
        *slot = slot.add(&term);
    }
    let mut out = Vec::with_capacity(cert.dim_c as usize);
    for num in c_scaled {
        let Ok(q) = num.div_floor(&cert.scale) else {
            return Err(BilinearLowerError::InvalidProblemSize { size: 0 });
        };
        out.push(q);
    }
    Ok(out)
}
