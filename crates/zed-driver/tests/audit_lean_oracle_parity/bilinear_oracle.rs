//! Executable 1-to-1 Rust translation of `verify/lean/ZedVerify.lean`'s
//! computable bilinear tensor-contraction certificate replayer
//! (`verifyBilinearCert`, lines 1725-1813) plus all 6 `#guard` conformance
//! vectors (`b1..b6`) and deterministic valid + adversarial mutation suites
//! cross-checked against `zed_verify::verify_bilinear_cert`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_num::Int;
use zed_verify::{
    BilinearCert, FactorEntry, TensorEntry, decode_bilinear_cert, encode_bilinear_cert,
    verify_bilinear_cert,
};

fn to_i128(v: &Int) -> Result<i128, String> {
    v.to_string()
        .parse::<i128>()
        .map_err(|e| format!("Int->i128 failed: {e}"))
}

fn tensor_lt(a: &TensorEntry, b: &TensorEntry) -> bool {
    (a.i, a.j, a.k) < (b.i, b.j, b.k)
}

fn valid_tensor_list(dim_a: u32, dim_b: u32, dim_c: u32, entries: &[TensorEntry]) -> bool {
    let mut prev: Option<&TensorEntry> = None;
    for e in entries {
        let Ok(v) = to_i128(&e.value) else {
            return false;
        };
        if e.i >= dim_a || e.j >= dim_b || e.k >= dim_c || v == 0 {
            return false;
        }
        if let Some(p) = prev
            && !tensor_lt(p, e)
        {
            return false;
        }
        prev = Some(e);
    }
    true
}

fn factor_lt(a: &FactorEntry, b: &FactorEntry) -> bool {
    (a.rank, a.index) < (b.rank, b.index)
}

fn valid_factor_list(rank_count: u32, dim: u32, entries: &[FactorEntry]) -> bool {
    let mut prev: Option<&FactorEntry> = None;
    for e in entries {
        let Ok(v) = to_i128(&e.value) else {
            return false;
        };
        if e.rank >= rank_count || e.index >= dim || v == 0 {
            return false;
        }
        if let Some(p) = prev
            && !factor_lt(p, e)
        {
            return false;
        }
        prev = Some(e);
    }
    true
}

fn lookup_target(entries: &[TensorEntry], i: u32, j: u32, k: u32) -> i128 {
    for e in entries {
        if e.i == i && e.j == j && e.k == k {
            return to_i128(&e.value).unwrap_or(0);
        }
    }
    0
}

fn lookup_factor(entries: &[FactorEntry], rank: u32, idx: u32) -> i128 {
    for e in entries {
        if e.rank == rank && e.index == idx {
            return to_i128(&e.value).unwrap_or(0);
        }
    }
    0
}

fn contract_at(cert: &BilinearCert, i: u32, j: u32, k: u32) -> i128 {
    let mut acc = 0i128;
    for r in 0..cert.rank_count {
        let u = lookup_factor(&cert.u, r, i);
        let v = lookup_factor(&cert.v, r, j);
        let w = lookup_factor(&cert.w, r, k);
        acc += u * v * w;
    }
    acc
}

/// Computable Lean 4 oracle matching `ZedVerify.lean:verifyBilinearCert`.
pub fn lean_verify_bilinear_cert(cert: &BilinearCert) -> bool {
    if cert.dim_a == 0 || cert.dim_b == 0 || cert.dim_c == 0 {
        return false;
    }
    let Ok(scale) = to_i128(&cert.scale) else {
        return false;
    };
    if scale <= 0 {
        return false;
    }
    if !valid_tensor_list(cert.dim_a, cert.dim_b, cert.dim_c, &cert.target)
        || !valid_factor_list(cert.rank_count, cert.dim_a, &cert.u)
        || !valid_factor_list(cert.rank_count, cert.dim_b, &cert.v)
        || !valid_factor_list(cert.rank_count, cert.dim_c, &cert.w)
    {
        return false;
    }
    for i in 0..cert.dim_a {
        for j in 0..cert.dim_b {
            for k in 0..cert.dim_c {
                if contract_at(cert, i, j, k) != scale * lookup_target(&cert.target, i, j, k) {
                    return false;
                }
            }
        }
    }
    true
}

fn check_pair(label: &str, cert: &BilinearCert, expected: Option<bool>) {
    let lean_ok = lean_verify_bilinear_cert(cert);
    let rust_res = verify_bilinear_cert(cert);
    let rust_ok = rust_res.is_ok();
    assert_eq!(
        lean_ok, rust_ok,
        "[{label}] Lean/Rust Bilinear oracle divergence: lean={lean_ok}, rust={rust_res:?}"
    );
    if let Some(exp) = expected {
        assert_eq!(
            lean_ok, exp,
            "[{label}] expected={exp}, got lean={lean_ok}, rust={rust_res:?}"
        );
    }
    if rust_ok {
        let bytes = encode_bilinear_cert(cert);
        let decoded = decode_bilinear_cert(&bytes);
        assert!(decoded.is_ok(), "decode_bilinear_cert failed: {decoded:?}");
        let Ok(decoded) = decoded else {
            return;
        };
        assert_eq!(
            lean_verify_bilinear_cert(&decoded),
            verify_bilinear_cert(&decoded).is_ok(),
            "[{label}] post-codec parity mismatch"
        );
    }
}

fn strassen_2x2_cert() -> BilinearCert {
    let target = vec![
        TensorEntry::new(0, 0, 0, 1),
        TensorEntry::new(0, 1, 1, 1),
        TensorEntry::new(1, 2, 0, 1),
        TensorEntry::new(1, 3, 1, 1),
        TensorEntry::new(2, 0, 2, 1),
        TensorEntry::new(2, 1, 3, 1),
        TensorEntry::new(3, 2, 2, 1),
        TensorEntry::new(3, 3, 3, 1),
    ];
    let u = vec![
        FactorEntry::new(0, 0, 1),
        FactorEntry::new(0, 3, 1),
        FactorEntry::new(1, 2, 1),
        FactorEntry::new(1, 3, 1),
        FactorEntry::new(2, 0, 1),
        FactorEntry::new(3, 3, 1),
        FactorEntry::new(4, 0, 1),
        FactorEntry::new(4, 1, 1),
        FactorEntry::new(5, 0, -1),
        FactorEntry::new(5, 2, 1),
        FactorEntry::new(6, 1, 1),
        FactorEntry::new(6, 3, -1),
    ];
    let v = vec![
        FactorEntry::new(0, 0, 1),
        FactorEntry::new(0, 3, 1),
        FactorEntry::new(1, 0, 1),
        FactorEntry::new(2, 1, 1),
        FactorEntry::new(2, 3, -1),
        FactorEntry::new(3, 0, -1),
        FactorEntry::new(3, 2, 1),
        FactorEntry::new(4, 3, 1),
        FactorEntry::new(5, 0, 1),
        FactorEntry::new(5, 1, 1),
        FactorEntry::new(6, 2, 1),
        FactorEntry::new(6, 3, 1),
    ];
    let w = vec![
        FactorEntry::new(0, 0, 1),
        FactorEntry::new(0, 3, 1),
        FactorEntry::new(1, 2, 1),
        FactorEntry::new(1, 3, -1),
        FactorEntry::new(2, 1, 1),
        FactorEntry::new(2, 3, 1),
        FactorEntry::new(3, 0, 1),
        FactorEntry::new(3, 2, 1),
        FactorEntry::new(4, 0, -1),
        FactorEntry::new(4, 1, 1),
        FactorEntry::new(5, 3, 1),
        FactorEntry::new(6, 0, 1),
    ];
    BilinearCert {
        dim_a: 4,
        dim_b: 4,
        dim_c: 4,
        rank_count: 7,
        scale: Int::one(),
        target,
        u,
        v,
        w,
    }
}

fn scaled_poly_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 2,
        dim_b: 2,
        dim_c: 3,
        rank_count: 3,
        scale: Int::from(2),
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
            FactorEntry::new(0, 0, 2),
            FactorEntry::new(0, 1, -2),
            FactorEntry::new(1, 1, -2),
            FactorEntry::new(1, 2, 2),
            FactorEntry::new(2, 1, 2),
        ],
    }
}

fn run_guard_vectors() -> usize {
    let b1 = strassen_2x2_cert();
    check_pair("b1_strassen", &b1, Some(true));

    let b2 = scaled_poly_cert();
    check_pair("b2_scaled_poly", &b2, Some(true));

    let mut b3 = b1.clone();
    b3.target[0].value = Int::from(2);
    check_pair("b3_corrupt_target", &b3, Some(false));

    let mut b4 = b2.clone();
    b4.scale = Int::zero();
    check_pair("b4_zero_scale", &b4, Some(false));

    let mut b5 = b2.clone();
    b5.u.swap(2, 3);
    check_pair("b5_unsorted_factors", &b5, Some(false));

    let mut b6 = b1;
    b6.target.pop();
    check_pair("b6_missing_target_term", &b6, Some(false));

    6
}

fn build_diagonal_cert(rank: u32, scale: i64) -> BilinearCert {
    let mut target = Vec::with_capacity(rank as usize);
    let mut u = Vec::with_capacity(rank as usize);
    let mut v = Vec::with_capacity(rank as usize);
    let mut w = Vec::with_capacity(rank as usize);
    for r in 0..rank {
        let sign = if r % 2 == 0 { 1 } else { -1 };
        let val = sign * i64::from((r % 5) + 1);
        target.push(TensorEntry::new(r, r, r, val));
        u.push(FactorEntry::new(r, r, sign));
        v.push(FactorEntry::new(r, r, i64::from((r % 5) + 1)));
        w.push(FactorEntry::new(r, r, scale));
    }
    BilinearCert {
        dim_a: rank,
        dim_b: rank,
        dim_c: rank,
        rank_count: rank,
        scale: Int::from(scale),
        target,
        u,
        v,
        w,
    }
}

/// Runs all 6 `#guard` vectors plus 80 deterministic valid and adversarially
/// mutated bilinear certificates, returning total cross-checked cases.
pub fn run_bilinear_differential_suite() -> Result<usize, Box<dyn Error>> {
    let mut total = run_guard_vectors();

    for seed in 1_u32..=20 {
        let rank = (seed % 5) + 1;
        let scale = i64::from((seed % 4) + 1);
        let valid = build_diagonal_cert(rank, scale);
        check_pair(&format!("bilin_valid_{seed}"), &valid, Some(true));
        total += 1;

        let mut m1 = valid.clone();
        m1.w[0].value = Int::from(scale + 1);
        check_pair(&format!("bilin_mut_coeff_{seed}"), &m1, Some(false));
        total += 1;

        let mut m2 = valid.clone();
        match seed % 3 {
            0 => m2.u[0].value = Int::zero(),
            1 => m2.scale = Int::from(-1),
            _ => m2.dim_a = 0,
        }
        check_pair(&format!("bilin_mut_invalid_{seed}"), &m2, Some(false));
        total += 1;

        let mut m3 = valid;
        if seed % 2 == 0 {
            let dup = m3.v[0].clone();
            m3.v.insert(0, dup);
        } else {
            m3.target[0].k = rank;
        }
        check_pair(&format!("bilin_mut_bounds_dup_{seed}"), &m3, Some(false));
        total += 1;
    }

    Ok(total)
}
