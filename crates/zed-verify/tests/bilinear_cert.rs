#![forbid(unsafe_code)]
//! Conformance vectors, adversarial mutation controls, and canonical codec
//! tests for [`zed_verify::bilinear`] (`BilinearCert`, `R6-03`).

use std::error::Error;

use zed_num::Int;
use zed_verify::{
    BilinearCert, BilinearError, CERT_FORMAT_VERSION, CERT_MAGIC, CertError, FactorEntry,
    FactorRole, Grade, KIND_BILINEAR_CERT, RingScope, TensorEntry, bilinear_cert_digest,
    decode_bilinear_cert, encode_bilinear_cert, verify_bilinear_cert,
    verify_bilinear_cert_with_limit,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_gauss_complex_mul() -> BilinearCert {
    // (a0 + i*a1)(b0 + i*b1) = (a0*b0 - a1*b1) + i*(a0*b1 + a1*b0)
    // m0 = a0*b0, m1 = a1*b1, m2 = (a0+a1)(b0+b1)
    // c0 = m0 - m1, c1 = -m0 - m1 + m2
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

fn build_karatsuba_2limb() -> BilinearCert {
    // (a0 + a1*x)(b0 + b1*x) = a0*b0 + (a0*b1 + a1*b0)*x + a1*b1*x^2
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

fn build_strassen_2x2() -> BilinearCert {
    // Row-major 2x2: A=[a0,a1;a2,a3], B=[b0,b1;b2,b3], C=A*B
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
        ],
        v: vec![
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
        ],
        w: vec![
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
        ],
    }
}

fn build_toom_cook_3way() -> BilinearCert {
    // (a0 + a1*x + a2*x^2)(b0 + b1*x + b2*x^2) = sum_{k=0..4} c_k x^k
    // Points: 0, 1, -1, -2, inf; exact scale D = 6.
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
            // rank 0: c0:6, c1:3, c2:-6, c3:-3
            FactorEntry::new(0, 0, 6),
            FactorEntry::new(0, 1, 3),
            FactorEntry::new(0, 2, -6),
            FactorEntry::new(0, 3, -3),
            // rank 1: c1:2, c2:3, c3:1
            FactorEntry::new(1, 1, 2),
            FactorEntry::new(1, 2, 3),
            FactorEntry::new(1, 3, 1),
            // rank 2: c1:-6, c2:3, c3:3
            FactorEntry::new(2, 1, -6),
            FactorEntry::new(2, 2, 3),
            FactorEntry::new(2, 3, 3),
            // rank 3: c1:1, c3:-1
            FactorEntry::new(3, 1, 1),
            FactorEntry::new(3, 3, -1),
            // rank 4: c1:-12, c2:-6, c3:12, c4:6
            FactorEntry::new(4, 1, -12),
            FactorEntry::new(4, 2, -6),
            FactorEntry::new(4, 3, 12),
            FactorEntry::new(4, 4, 6),
        ],
    }
}

#[test]
fn verifies_all_four_normative_conformance_vectors() -> TestRes {
    let gauss = build_gauss_complex_mul();
    let r_gauss = verify_bilinear_cert(&gauss)?;
    assert_eq!(r_gauss.grade, Grade::Proved);
    assert_eq!(r_gauss.ring_scope, RingScope::AllCommutativeRings);
    assert_eq!(r_gauss.rank_count, 3);
    assert_eq!(r_gauss.target_nnz, 4);
    assert_eq!(r_gauss.cert_digest, bilinear_cert_digest(&gauss));

    let karatsuba = build_karatsuba_2limb();
    let r_kara = verify_bilinear_cert(&karatsuba)?;
    assert_eq!(r_kara.grade, Grade::Proved);
    assert_eq!(r_kara.ring_scope, RingScope::AllCommutativeRings);
    assert_eq!(r_kara.rank_count, 3);
    assert_eq!(r_kara.target_nnz, 4);

    let strassen = build_strassen_2x2();
    let r_strassen = verify_bilinear_cert(&strassen)?;
    assert_eq!(r_strassen.grade, Grade::Proved);
    assert_eq!(r_strassen.ring_scope, RingScope::AllCommutativeRings);
    assert_eq!(r_strassen.rank_count, 7);
    assert_eq!(r_strassen.target_nnz, 8);

    let toom3 = build_toom_cook_3way();
    let r_toom3 = verify_bilinear_cert(&toom3)?;
    assert_eq!(r_toom3.grade, Grade::Proved);
    assert_eq!(
        r_toom3.ring_scope,
        RingScope::RequiresInvertibleScale(Int::from(6))
    );
    assert_eq!(r_toom3.rank_count, 5);
    assert_eq!(r_toom3.target_nnz, 9);
    Ok(())
}

#[test]
fn verifies_big_integer_exactness_and_sparse_ranks_without_rank_dos() -> TestRes {
    let huge = Int::from(i64::MAX).add(&Int::from(10));
    let huge_sq = huge.mul(&huge);
    let cert = BilinearCert {
        dim_a: 1,
        dim_b: 1,
        dim_c: 1,
        rank_count: u32::MAX,
        scale: huge.clone(),
        target: vec![TensorEntry {
            i: 0,
            j: 0,
            k: 0,
            value: huge_sq,
        }],
        u: vec![
            FactorEntry {
                rank: 0,
                index: 0,
                value: Int::one(),
            },
            FactorEntry {
                rank: 1_000_000,
                index: 0,
                value: huge.clone(),
            },
        ],
        v: vec![FactorEntry {
            rank: 1_000_000,
            index: 0,
            value: huge.clone(),
        }],
        w: vec![
            FactorEntry {
                rank: 5,
                index: 0,
                value: Int::one(),
            },
            FactorEntry {
                rank: 1_000_000,
                index: 0,
                value: huge.clone(),
            },
        ],
    };
    let rep = verify_bilinear_cert(&cert)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.ring_scope, RingScope::RequiresInvertibleScale(huge));
    assert_eq!(rep.evaluated_terms, 1);

    // Codec round-trip with wide BigInt coefficients.
    let bytes = encode_bilinear_cert(&cert);
    let decoded = decode_bilinear_cert(&bytes)?;
    assert_eq!(decoded, cert);
    Ok(())
}

#[test]
fn rejects_adversarial_arithmetic_mutations() {
    // 1. Flipped sign in W.
    let mut flipped = build_strassen_2x2();
    flipped.w[0].value = flipped.w[0].value.neg();
    assert!(matches!(
        verify_bilinear_cert(&flipped),
        Err(BilinearError::EntryMismatch { .. })
    ));

    // 2. Perturbed weight in U.
    let mut perturbed = build_toom_cook_3way();
    perturbed.u[4].value = Int::from(2);
    assert!(matches!(
        verify_bilinear_cert(&perturbed),
        Err(BilinearError::EntryMismatch { .. })
    ));

    // 3. Dropped term in V.
    let mut dropped = build_karatsuba_2limb();
    dropped.v.pop();
    assert!(matches!(
        verify_bilinear_cert(&dropped),
        Err(BilinearError::EntryMismatch { .. })
    ));

    // 4. Dropped target entry leaves deterministic spurious nonzero entry.
    let mut spurious = build_gauss_complex_mul();
    spurious.target.pop();
    assert_eq!(
        verify_bilinear_cert(&spurious),
        Err(BilinearError::EntryMismatch {
            i: 1,
            j: 1,
            k: 0,
            expected: Int::zero(),
            actual: Int::from(-1),
        })
    );

    // 5. Wrong scale D.
    let mut bad_scale = build_toom_cook_3way();
    bad_scale.scale = Int::from(5);
    assert!(matches!(
        verify_bilinear_cert(&bad_scale),
        Err(BilinearError::EntryMismatch { .. })
    ));
}

#[test]
fn rejects_all_structural_and_budget_defects() {
    let base = build_gauss_complex_mul();

    // Zero dimension.
    let mut zero_dim = base.clone();
    zero_dim.dim_b = 0;
    assert_eq!(
        verify_bilinear_cert(&zero_dim),
        Err(BilinearError::ZeroDimension {
            dim_a: 2,
            dim_b: 0,
            dim_c: 2,
        })
    );

    // Non-positive scale (0 and -1).
    for s in [0, -1] {
        let mut bad = base.clone();
        bad.scale = Int::from(s);
        assert_eq!(
            verify_bilinear_cert(&bad),
            Err(BilinearError::NonPositiveScale)
        );
    }

    // Target out-of-range, zero, duplicate/unsorted.
    let mut t_oob = base.clone();
    t_oob.target[0].k = 2;
    assert!(matches!(
        verify_bilinear_cert(&t_oob),
        Err(BilinearError::TargetIndexOutOfRange { position: 0, .. })
    ));

    let mut t_zero = base.clone();
    t_zero.target[1].value = Int::zero();
    assert_eq!(
        verify_bilinear_cert(&t_zero),
        Err(BilinearError::TargetZeroEntry { position: 1 })
    );

    let mut t_dup = base.clone();
    t_dup.target[1] = t_dup.target[0].clone();
    assert_eq!(
        verify_bilinear_cert(&t_dup),
        Err(BilinearError::TargetUnsortedOrDuplicate { position: 1 })
    );

    // Factor out-of-range, zero, duplicate/unsorted across U, V, W.
    let mut u_oob = base.clone();
    u_oob.u[0].rank = 3;
    assert!(matches!(
        verify_bilinear_cert(&u_oob),
        Err(BilinearError::FactorIndexOutOfRange {
            role: FactorRole::U,
            ..
        })
    ));

    let mut v_zero = base.clone();
    v_zero.v[0].value = Int::zero();
    assert_eq!(
        verify_bilinear_cert(&v_zero),
        Err(BilinearError::FactorZeroEntry {
            role: FactorRole::V,
            position: 0,
        })
    );

    let mut w_unsorted = base.clone();
    w_unsorted.w.swap(0, 1);
    assert_eq!(
        verify_bilinear_cert(&w_unsorted),
        Err(BilinearError::FactorUnsortedOrDuplicate {
            role: FactorRole::W,
            position: 1,
        })
    );

    // Product budget exceeded.
    let strassen = build_strassen_2x2();
    assert!(matches!(
        verify_bilinear_cert_with_limit(&strassen, 5),
        Err(BilinearError::ProductBudgetExceeded { limit: 5, .. })
    ));
}

#[test]
fn canonical_codec_roundtrip_and_corruption_rejection() -> TestRes {
    for cert in [
        build_gauss_complex_mul(),
        build_karatsuba_2limb(),
        build_strassen_2x2(),
        build_toom_cook_3way(),
    ] {
        let encoded = encode_bilinear_cert(&cert);
        let decoded = decode_bilinear_cert(&encoded)?;
        assert_eq!(decoded, cert);
        assert_eq!(encode_bilinear_cert(&decoded), encoded);
        assert_eq!(bilinear_cert_digest(&decoded), bilinear_cert_digest(&cert));
    }

    let bytes = encode_bilinear_cert(&build_gauss_complex_mul());
    // Every truncated prefix fails closed.
    for len in 0..bytes.len() {
        assert!(
            decode_bilinear_cert(&bytes[..len]).is_err(),
            "truncated prefix len={len} must fail"
        );
    }

    // Trailing byte rejected.
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(matches!(
        decode_bilinear_cert(&trailing),
        Err(CertError::TrailingBytes { .. })
    ));

    // Bad magic, bad version, wrong kind.
    let mut bad_magic = bytes.clone();
    bad_magic[0] ^= 0xff;
    assert_eq!(decode_bilinear_cert(&bad_magic), Err(CertError::BadMagic));

    let mut bad_ver = bytes.clone();
    let v = (CERT_FORMAT_VERSION + 1).to_le_bytes();
    bad_ver[8] = v[0];
    bad_ver[9] = v[1];
    assert_eq!(
        decode_bilinear_cert(&bad_ver),
        Err(CertError::UnsupportedVersion {
            found: CERT_FORMAT_VERSION + 1
        })
    );

    let mut wrong_kind = bytes.clone();
    wrong_kind[10] = KIND_BILINEAR_CERT + 1;
    assert_eq!(
        decode_bilinear_cert(&wrong_kind),
        Err(CertError::WrongKind {
            expected: KIND_BILINEAR_CERT,
            found: KIND_BILINEAR_CERT + 1,
        })
    );

    // Anti-OOM huge target count rejected without allocating.
    let mut oom = Vec::new();
    oom.extend_from_slice(&CERT_MAGIC);
    oom.extend_from_slice(&CERT_FORMAT_VERSION.to_le_bytes());
    oom.push(KIND_BILINEAR_CERT);
    oom.extend_from_slice(&[1, 1, 1, 1, 1, 1]); // dims, rank, scale=1
    oom.extend_from_slice(&[0xff, 0xff, 0xff, 0x0f]); // huge target len
    assert!(matches!(
        decode_bilinear_cert(&oom),
        Err(CertError::LengthExceedsInput { .. })
    ));
    Ok(())
}
