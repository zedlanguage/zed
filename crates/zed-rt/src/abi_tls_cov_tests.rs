use super::*;
use crate::tls_chain::builder::{X509BuildParams, build_signed_x509_v3_der};
use crate::tls_chain::sig::{RsaPrivateKey, RsaPublicKey, X509SigAlg};
use crate::tls_chain::{BasicConstraints, KeyUsage};

const RSA_E: &[u8] = &[0x01, 0x00, 0x01];
const ROOT_N_HEX: &str = concat!(
    "96711d0e65ccdbc9d447942689efde19deeb8dc535bf713ef64a86a08be9b703",
    "de4f0f117bd76a287d5beba231b44abd9fb93a665a72135401ae0260f59971ff",
    "3547fc5c60835269a7bfd648337c0619e6748213c0671f033bc7d550497ffdef",
    "840cb979ce1f684651c8c30f03c22589b3ca93b33bcdc3bb95f1c0446dba5196",
    "88d73f6c65d837ee8e9f5540ab8f48a6234c80f492ac393577c7deb1e067d756",
    "ad1f9bef1abbff5c5616e3d096cc9c00c400eb4b833a11019979a847414a9e7e",
    "977824e0bda44869e8e97733d0f40e825a92d18e1085c079db58f7c6258d044d",
    "af12532892c2e80a1f8db341ee7ded6e38a69d2cb08b6804c1f29d0e6a7f0613",
);
const ROOT_D_HEX: &str = concat!(
    "11e5f134064e8213980ad00869bebce8cd09af3b3832c7915b11f0c46700ee42",
    "2a8fb3563c2a9bb9a778692749cc8e5bd305e179cde6e67fc71761b71161291b",
    "d8c5f0b338d446d8c51960b004580c0dc6ca33b38fdf74e41897a4bc419255ae",
    "ca420d4afd87e50b00ade6ef015e76c2d43e14a66d4604b46b99706b73b68800",
    "371966eab6e41930f31de38056bc1ef21f40771fbe0dc259fa92487b6e8f232d",
    "73a3d39a087c3e603c1b27f6c3c0e41f3e3d96a75692238c2b735c05130d5e65",
    "af0412f7ebdf363ae708feaf8133b54b6f9f9e296c7481a5bb3e83095c2fa5c9",
    "62abe70157b674f7af9f6442e5a270cc7e1694f0ee0301e7da7866bc18cf5201",
);

fn unhex(s: &str) -> Vec<u8> {
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).expect("utf8"), 16).expect("hex"))
        .collect()
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI zed_rt_tls_* concat, pvec, untrusted, and record-seal edge branches"
)]
fn abi_tls_concat_pvec_untrusted_and_seal_edge_coverage() {
    let n = unhex(ROOT_N_HEX);
    let d = unhex(ROOT_D_HEX);
    let pk = RsaPublicKey::from_be_bytes(&n, RSA_E).expect("pk");
    let sk = RsaPrivateKey::from_be_bytes(&n, RSA_E, &d).expect("sk");
    let params = X509BuildParams {
        serial: 1,
        issuer_cn: "v1.api.example.com",
        subject_cn: "v1.api.example.com",
        not_before_utc: 20_250_101_000_000,
        not_after_utc: 20_350_101_000_000,
        subject_public_key: &pk,
        basic_constraints: Some(BasicConstraints {
            is_ca: true,
            path_len_constraint: Some(1),
        }),
        key_usage: Some(KeyUsage::from_raw_bits(
            KeyUsage::DIGITAL_SIGNATURE | KeyUsage::KEY_CERT_SIGN,
        )),
        dns_sans: &["v1.api.example.com"],
        ip_sans: &[],
        sig_alg: X509SigAlg::RsaPkcs1Sha256,
        pss_salt: [0u8; 32],
    };
    let cert_der = build_signed_x509_v3_der(&params, &sk).expect("cert");

    let mut rt = RtContext::new(64);
    let r1 = rt.heap.alloc_rope_str("*.api.").expect("r1");
    let r2 = rt.heap.alloc_rope_str("example.com").expect("r2");
    let concat_pat = rt.heap.rope_concat_inner(r1, r2).expect("concat");
    let host_w = rt.heap.alloc_rope_str("v1.api.example.com").expect("h");
    let c_b = rt.heap.alloc_bytes(&cert_der).expect("cb");
    let pvec_chain = rt.heap.alloc_pvec_inner(&[c_b]).expect("pvec");
    let empty_roots = rt.heap.alloc_array_inner(&[]).expect("er");
    let trust_roots = rt.heap.alloc_array_inner(&[c_b]).expect("tr");
    let bad_elem_arr = rt.heap.alloc_array_inner(&[Word::int(7)]).expect("be");
    let k_w = rt.heap.alloc_bytes(&[1u8; 32]).expect("k");
    let iv_w = rt.heap.alloc_bytes(&[2u8; 12]).expect("iv");
    let short_iv = rt.heap.alloc_bytes(&[2u8; 8]).expect("siv");
    let huge_pt = rt.heap.alloc_bytes(&vec![0u8; 17_000]).expect("huge");

    // SAFETY: `rt` is exclusively owned and every Word belongs to `rt.heap`.
    unsafe {
        // Concat rope in hostname matcher + valid chain + untrusted root + non-bytes element.
        assert_eq!(
            zed_rt_tls_match_hostname(&raw const rt, concat_pat, host_w),
            Word::bool(true)
        );
        assert_eq!(
            zed_rt_tls_verify_chain(
                &raw const rt,
                pvec_chain,
                empty_roots,
                host_w,
                20_300_101_000_000
            ),
            Word::atom(builtin_atom::PERMISSION_DENIED)
        );
        assert_eq!(
            zed_rt_tls_verify_chain(
                &raw const rt,
                pvec_chain,
                trust_roots,
                host_w,
                20_300_101_000_000
            ),
            Word::bool(true)
        );
        assert_eq!(
            zed_rt_tls_verify_chain(
                &raw const rt,
                bad_elem_arr,
                trust_roots,
                host_w,
                20_300_101_000_000
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        // Oversized plaintext -> IO_TOO_LARGE, short iv -> CONTRACT_MISMATCH,
        // non-list chain -> TYPE_MISMATCH.
        assert_eq!(
            zed_rt_tls_verify_chain(&raw const rt, c_b, trust_roots, host_w, 20_300_101_000_000),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_tls_seal_record(&raw mut rt, k_w, iv_w, 0, huge_pt),
            Word::atom(builtin_atom::IO_TOO_LARGE)
        );
        assert_eq!(
            zed_rt_tls_seal_record(&raw mut rt, k_w, short_iv, 0, c_b),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
    }
    // Direct sequence-overflow probe on `seal_at_seq`.
    assert_eq!(
        seal_at_seq(&[1u8; 32], &[2u8; 12], u64::MAX, b"x"),
        Err(Word::atom(builtin_atom::INVALID_LIMIT))
    );

    for w in [
        r1,
        r2,
        concat_pat,
        host_w,
        c_b,
        pvec_chain,
        empty_roots,
        trust_roots,
        bad_elem_arr,
        k_w,
        iv_w,
        short_iv,
        huge_pt,
    ] {
        rt.heap.dec_rc_inner(w).expect("dec");
    }
    assert_eq!(rt.heap.live_objects(), 0);
}
