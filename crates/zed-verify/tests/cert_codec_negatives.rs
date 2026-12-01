//! Adversarial binary codec tests: exhaustive prefix truncation across all
//! schema variants, trailing bytes, header corruption, non-canonical varints
//! and integers, invalid tags, and anti-OOM declared-length checks.

use zed_hash::{ContentAddress, Domain, Hasher};
use zed_num::Int;
use zed_verify::{
    AlgebraLawId, BuilderKind, CERT_MAGIC, CertError, DomainFactKind, FarkasCert, FarkasStep,
    FusionCert, KIND_LINEAR_WITNESS, KIND_VERIFY_CERT, LinearIneq, LinearProblem, LinearWitness,
    RewriteStep, StepJustification, VarDomain, VerifyCert, decode_linear_witness,
    decode_verify_cert, encode_linear_witness, encode_verify_cert,
};

fn addr(label: &str) -> ContentAddress {
    Hasher::hash_str(Domain::Zir, label)
}

fn rich_witness() -> LinearWitness {
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Rat],
            premises: vec![
                LinearIneq::from_pairs(&[(0, 2)], 1),
                LinearIneq::from_pairs(&[(0, -2)], -1),
            ],
            goal: Some(LinearIneq::from_pairs(&[(0, 1)], 0)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::gomory_cut(0, Int::from(2)),
                FarkasStep::Premise(1),
                FarkasStep::gomory_cut(2, Int::from(2)),
                FarkasStep::add_scaled(Int::one(), 1, Int::one(), 3),
                FarkasStep::NegatedGoal,
            ],
        },
    }
}

#[test]
fn decoder_rejects_every_truncated_prefix_across_all_variants() {
    let witness = rich_witness();
    let cert = VerifyCert {
        initial: addr("s0"),
        final_addr: addr("s4"),
        steps: vec![
            RewriteStep {
                before: addr("s0"),
                after: addr("s1"),
                matched: vec![1, 2],
                justification: StepJustification::Law {
                    law: AlgebraLawId::IdentityReindex,
                    side: None,
                },
            },
            RewriteStep {
                before: addr("s1"),
                after: addr("s2"),
                matched: vec![3],
                justification: StepJustification::Law {
                    law: AlgebraLawId::MapReduceFusion,
                    side: Some(witness.clone()),
                },
            },
            RewriteStep {
                before: addr("s2"),
                after: addr("s3"),
                matched: vec![4],
                justification: StepJustification::DomainFact {
                    kind: DomainFactKind::BoundsCheck,
                    witness: witness.clone(),
                },
            },
            RewriteStep {
                before: addr("s3"),
                after: addr("s4"),
                matched: vec![5, 6],
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::VecMerger,
                    producers: vec![5, 7],
                    consumers: vec![6, 8],
                    fused: 9,
                }),
            },
        ],
    };

    let good_vc = encode_verify_cert(&cert);
    assert_eq!(decode_verify_cert(&good_vc), Ok(cert));
    for cut in 0..good_vc.len() {
        assert!(
            matches!(
                decode_verify_cert(&good_vc[..cut]),
                Err(CertError::Truncated { .. } | CertError::LengthExceedsInput { .. })
            ),
            "verify_cert prefix len {cut} must fail Truncated or LengthExceedsInput"
        );
    }

    let good_lw = encode_linear_witness(&witness);
    assert_eq!(decode_linear_witness(&good_lw), Ok(witness));
    for cut in 0..good_lw.len() {
        assert!(
            matches!(
                decode_linear_witness(&good_lw[..cut]),
                Err(CertError::Truncated { .. } | CertError::LengthExceedsInput { .. })
            ),
            "linear_witness prefix len {cut} must fail Truncated or LengthExceedsInput"
        );
    }

    let mut trailing_vc = good_vc.clone();
    trailing_vc.push(0);
    assert_eq!(
        decode_verify_cert(&trailing_vc),
        Err(CertError::TrailingBytes {
            offset: good_vc.len()
        })
    );

    let mut trailing_lw = good_lw.clone();
    trailing_lw.push(0);
    assert_eq!(
        decode_linear_witness(&trailing_lw),
        Err(CertError::TrailingBytes {
            offset: good_lw.len()
        })
    );
}

#[test]
fn decoder_rejects_corruption_noncanonical_tags_and_oom_counts() {
    let witness = rich_witness();
    let good_vc = encode_verify_cert(&VerifyCert {
        initial: addr("i"),
        final_addr: addr("f"),
        steps: vec![RewriteStep {
            before: addr("i"),
            after: addr("f"),
            matched: vec![0],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::BoundsCheck,
                witness,
            },
        }],
    });

    let mut bad_magic = good_vc.clone();
    bad_magic[0] ^= 0xff;
    assert_eq!(decode_verify_cert(&bad_magic), Err(CertError::BadMagic));

    let mut bad_ver = good_vc.clone();
    bad_ver[8] = 99;
    assert_eq!(
        decode_verify_cert(&bad_ver),
        Err(CertError::UnsupportedVersion { found: 99 })
    );

    assert_eq!(
        decode_linear_witness(&good_vc),
        Err(CertError::WrongKind {
            expected: KIND_LINEAR_WITNESS,
            found: KIND_VERIFY_CERT,
        })
    );

    // Crafted header + huge uvarint count triggers anti-OOM LengthExceedsInput.
    let mut oom = Vec::new();
    oom.extend_from_slice(&CERT_MAGIC);
    oom.extend_from_slice(&1u16.to_le_bytes());
    oom.push(KIND_VERIFY_CERT);
    oom.extend_from_slice(addr("i").as_bytes());
    oom.extend_from_slice(addr("f").as_bytes());
    oom.extend_from_slice(&[0xff, 0xff, 0xff, 0x7f]);
    assert!(matches!(
        decode_verify_cert(&oom),
        Err(CertError::LengthExceedsInput { .. })
    ));

    // Non-canonical varint (overlong 0 = [0x80, 0x00]) and overflow varint (> 64 bits).
    let mut hdr_lw = Vec::new();
    hdr_lw.extend_from_slice(&CERT_MAGIC);
    hdr_lw.extend_from_slice(&1u16.to_le_bytes());
    hdr_lw.push(KIND_LINEAR_WITNESS);

    let mut overlong = hdr_lw.clone();
    overlong.extend_from_slice(&[0x80, 0x00]);
    assert!(matches!(
        decode_linear_witness(&overlong),
        Err(CertError::NonCanonicalVarint { .. })
    ));

    let mut overflow10 = hdr_lw.clone();
    overflow10.extend_from_slice(&[0x80; 9]);
    overflow10.push(0x02);
    assert!(matches!(
        decode_linear_witness(&overflow10),
        Err(CertError::VarintOutOfRange { .. })
    ));

    let mut overflow11 = hdr_lw.clone();
    overflow11.extend_from_slice(&[0x80; 11]);
    assert!(matches!(
        decode_linear_witness(&overflow11),
        Err(CertError::VarintOutOfRange { .. })
    ));

    // u32 varint overflow (2^32 in step Premise id).
    let mut u32_ovf = hdr_lw.clone();
    u32_ovf.extend_from_slice(&[0, 0, 0, 1, 0, 0x80, 0x80, 0x80, 0x80, 0x10]);
    assert!(matches!(
        decode_linear_witness(&u32_ovf),
        Err(CertError::VarintOutOfRange { .. })
    ));

    // Non-canonical Int payloads: [0x00], [0x01, 0x00], [0xff, 0xff].
    for bad_int in [&[1u8, 0x00][..], &[2, 0x01, 0x00][..], &[2, 0xff, 0xff][..]] {
        let mut buf = hdr_lw.clone();
        buf.extend_from_slice(&[0, 1, 0]);
        buf.extend_from_slice(bad_int);
        assert!(matches!(
            decode_linear_witness(&buf),
            Err(CertError::NonCanonicalInt { .. })
        ));
    }

    // Invalid tags across domains, flags, step opcodes, justifications, laws, facts, builders.
    let bad_lw_cases: &[&[u8]] = &[
        &[1, 9],          // invalid VarDomain tag
        &[0, 0, 2],       // invalid goal flag tag
        &[0, 0, 0, 1, 9], // invalid FarkasStep opcode
    ];
    for payload in bad_lw_cases {
        let mut buf = hdr_lw.clone();
        buf.extend_from_slice(payload);
        assert!(matches!(
            decode_linear_witness(&buf),
            Err(CertError::InvalidTag { .. })
        ));
    }

    let mut vc_prefix = Vec::new();
    vc_prefix.extend_from_slice(&CERT_MAGIC);
    vc_prefix.extend_from_slice(&1u16.to_le_bytes());
    vc_prefix.push(KIND_VERIFY_CERT);
    vc_prefix.extend_from_slice(addr("i").as_bytes());
    vc_prefix.extend_from_slice(addr("f").as_bytes());
    vc_prefix.push(1);
    vc_prefix.extend_from_slice(addr("i").as_bytes());
    vc_prefix.extend_from_slice(addr("f").as_bytes());
    vc_prefix.push(0); // 0 matched ids
    for bad_just in [
        &[9u8][..],   // invalid justification tag
        &[0, 0][..],  // invalid AlgebraLawId 0
        &[0, 29][..], // invalid AlgebraLawId 29
        &[1, 9][..],  // invalid DomainFactKind
        &[2, 9][..],  // invalid BuilderKind
    ] {
        let mut buf = vc_prefix.clone();
        buf.extend_from_slice(bad_just);
        buf.extend_from_slice(&[0; 64]); // satisfy count_min(66)
        assert!(matches!(
            decode_verify_cert(&buf),
            Err(CertError::InvalidTag { .. })
        ));
    }
}
