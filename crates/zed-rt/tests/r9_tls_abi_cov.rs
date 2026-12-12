//! Integration-level coverage for `zed_rt::abi_tls` (`#[no_mangle]` C-ABI entrypoints),
//! `tls_chain`, `tls_tcp`, and `par_fold_rt` under non-`cfg(test)` crate linkage.

use std::net::{IpAddr, Ipv4Addr};

use zed_rt::abi::{zed_rt_ctx_free_checked, zed_rt_ctx_new};
use zed_rt::abi_tls::{zed_rt_tls_match_hostname, zed_rt_tls_seal_record, zed_rt_tls_verify_chain};
use zed_rt::limits::MainLimits;
use zed_rt::tls_chain::{
    BasicConstraints, KeyUsage, RsaPrivateKey, RsaPublicKey, TrustStore, X509BuildParams,
    X509SigAlg, build_signed_x509_v3_der, is_valid_dns_hostname, match_dns_pattern,
    verify_certificate_chain,
};
use zed_rt::tls_tcp::record::{TLS_CT_APPLICATION_DATA, TlsRecordLayer};
use zed_rt::{
    PAR_FOLD_MIN_PARALLEL_ELEMS, RtContext, Word, builtin_atom, resolve_par_fold_workers,
};

const RSA_E: &[u8] = &[0x01, 0x00, 0x01];
const ROOT_N_HEX: &str = "96711d0e65ccdbc9d447942689efde19deeb8dc535bf713ef64a86a08be9b703de4f0f117bd76a287d5beba231b44abd9fb93a665a72135401ae0260f59971ff3547fc5c60835269a7bfd648337c0619e6748213c0671f033bc7d550497ffdef840cb979ce1f684651c8c30f03c22589b3ca93b33bcdc3bb95f1c0446dba519688d73f6c65d837ee8e9f5540ab8f48a6234c80f492ac393577c7deb1e067d756ad1f9bef1abbff5c5616e3d096cc9c00c400eb4b833a11019979a847414a9e7e977824e0bda44869e8e97733d0f40e825a92d18e1085c079db58f7c6258d044daf12532892c2e80a1f8db341ee7ded6e38a69d2cb08b6804c1f29d0e6a7f0613";
const ROOT_D_HEX: &str = "11e5f134064e8213980ad00869bebce8cd09af3b3832c7915b11f0c46700ee422a8fb3563c2a9bb9a778692749cc8e5bd305e179cde6e67fc71761b71161291bd8c5f0b338d446d8c51960b004580c0dc6ca33b38fdf74e41897a4bc419255aeca420d4afd87e50b00ade6ef015e76c2d43e14a66d4604b46b99706b73b68800371966eab6e41930f31de38056bc1ef21f40771fbe0dc259fa92487b6e8f232d73a3d39a087c3e603c1b27f6c3c0e41f3e3d96a75692238c2b735c05130d5e65af0412f7ebdf363ae708feaf8133b54b6f9f9e296c7481a5bb3e83095c2fa5c962abe70157b674f7af9f6442e5a270cc7e1694f0ee0301e7da7866bc18cf5201";

fn unhex(s: &str) -> Vec<u8> {
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .filter_map(|p| {
            std::str::from_utf8(p)
                .ok()
                .and_then(|h| u8::from_str_radix(h, 16).ok())
        })
        .collect()
}

#[test]
#[expect(
    unsafe_code,
    reason = "integration coverage for exported C-ABI zed_rt_tls_* functions under non-cfg(test) linkage"
)]
fn abi_tls_full_cabi_and_par_fold_workers_integration_coverage() {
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
        dns_sans: &["v1.api.example.com", "*.api.example.com"],
        ip_sans: &[IpAddr::V4(Ipv4Addr::LOCALHOST)],
        sig_alg: X509SigAlg::RsaPkcs1Sha256,
        pss_salt: [0u8; 32],
    };
    let cert_der = build_signed_x509_v3_der(&params, &sk).expect("cert");

    assert!(is_valid_dns_hostname("v1.api.example.com"));
    assert!(!is_valid_dns_hostname(""));
    assert!(match_dns_pattern("*.api.example.com", "v1.api.example.com"));
    assert!(!match_dns_pattern(
        "*.api.example.com",
        "a.b.api.example.com"
    ));
    let mut store = TrustStore::new();
    store.add_root_der(&cert_der).expect("root");
    assert!(
        verify_certificate_chain(
            &[&cert_der],
            &store,
            "v1.api.example.com",
            20_300_101_000_000
        )
        .is_ok()
    );

    // Null context checks.
    // SAFETY: Passing null context is explicitly allowed by the C-ABI and returns `#typeMismatch`.
    unsafe {
        assert_eq!(
            zed_rt_tls_match_hostname(std::ptr::null(), Word::unit(), Word::unit()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_tls_verify_chain(
                std::ptr::null(),
                Word::unit(),
                Word::unit(),
                Word::unit(),
                20_300_101_000_000,
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_tls_seal_record(
                std::ptr::null_mut(),
                Word::unit(),
                Word::unit(),
                0,
                Word::unit(),
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
    }

    let ctx_ptr = zed_rt_ctx_new(0);
    // SAFETY: `ctx_ptr` was allocated by `zed_rt_ctx_new(0)` and is exclusively owned until freed below.
    unsafe {
        let ctx = &mut *ctx_ptr;
        let r1 = ctx.heap.alloc_rope_str("*.api.").expect("r1");
        let r2 = ctx.heap.alloc_rope_str("example.com").expect("r2");
        let concat_pat = ctx.heap.rope_concat(r1, r2).expect("concat");
        let ok_h = ctx.heap.alloc_rope_str("v1.api.example.com").expect("ok");
        let bad_h = ctx.heap.alloc_rope_str("a.b.api.example.com").expect("bad");
        assert_eq!(
            zed_rt_tls_match_hostname(ctx_ptr, concat_pat, ok_h),
            Word::bool(true)
        );
        assert_eq!(
            zed_rt_tls_match_hostname(ctx_ptr, concat_pat, bad_h),
            Word::bool(false)
        );
        assert_eq!(
            zed_rt_tls_match_hostname(ctx_ptr, Word::int(1), ok_h),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        let c_b = ctx.heap.alloc_bytes(&cert_der).expect("cb");
        let junk_b = ctx.heap.alloc_bytes(&[0x30, 0x00]).expect("jb");
        let empty_arr = ctx.heap.alloc_array(&[]).expect("empty");
        let trust_arr = ctx.heap.alloc_array(&[c_b]).expect("trust");
        let junk_arr = ctx.heap.alloc_array(&[junk_b]).expect("junk");
        let bad_elem_arr = ctx.heap.alloc_array(&[Word::int(7)]).expect("bad_elem");
        let pvec_chain = ctx.heap.alloc_pvec(&[c_b]).expect("pvec");

        assert_eq!(
            zed_rt_tls_verify_chain(ctx_ptr, pvec_chain, trust_arr, ok_h, 20_300_101_000_000),
            Word::bool(true)
        );
        assert_eq!(
            zed_rt_tls_verify_chain(ctx_ptr, pvec_chain, empty_arr, ok_h, 20_300_101_000_000),
            Word::atom(builtin_atom::PERMISSION_DENIED)
        );
        assert_eq!(
            zed_rt_tls_verify_chain(ctx_ptr, empty_arr, empty_arr, ok_h, -1),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_tls_verify_chain(ctx_ptr, Word::int(0), empty_arr, ok_h, 20_300_101_000_000),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_tls_verify_chain(ctx_ptr, bad_elem_arr, trust_arr, ok_h, 20_300_101_000_000),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_tls_verify_chain(ctx_ptr, empty_arr, empty_arr, ok_h, 20_300_101_000_000),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        assert_eq!(
            zed_rt_tls_verify_chain(ctx_ptr, empty_arr, junk_arr, ok_h, 20_300_101_000_000),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );

        let key = [0x42u8; 32];
        let iv = [0x11u8; 12];
        let k_w = ctx.heap.alloc_bytes(&key).expect("k");
        let iv_w = ctx.heap.alloc_bytes(&iv).expect("iv");
        let short_k = ctx.heap.alloc_bytes(&[1u8; 16]).expect("sk");
        let short_iv = ctx.heap.alloc_bytes(&[2u8; 8]).expect("siv");
        let pt_w = ctx.heap.alloc_bytes(b"hello integration tls").expect("pt");
        let huge_pt = ctx.heap.alloc_bytes(&vec![0u8; 17_000]).expect("huge");
        let sealed_w = zed_rt_tls_seal_record(ctx_ptr, k_w, iv_w, 0, pt_w);
        let frame = ctx.heap.bytes_as_slice(sealed_w).expect("bytes").to_vec();
        let mut dec = TlsRecordLayer::new([0u8; 32], [0u8; 12], key, iv);
        let (ct, opened) = dec.open_record(&frame).expect("open");
        assert_eq!(ct, TLS_CT_APPLICATION_DATA);
        assert_eq!(opened, b"hello integration tls");
        assert_eq!(
            zed_rt_tls_seal_record(ctx_ptr, k_w, iv_w, -1, pt_w),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_tls_seal_record(ctx_ptr, short_k, iv_w, 0, pt_w),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        assert_eq!(
            zed_rt_tls_seal_record(ctx_ptr, k_w, short_iv, 0, pt_w),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        assert_eq!(
            zed_rt_tls_seal_record(ctx_ptr, Word::int(0), iv_w, 0, pt_w),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_tls_seal_record(ctx_ptr, k_w, iv_w, 0, huge_pt),
            Word::atom(builtin_atom::IO_TOO_LARGE)
        );

        for w in [
            r1,
            r2,
            concat_pat,
            ok_h,
            bad_h,
            c_b,
            junk_b,
            empty_arr,
            trust_arr,
            junk_arr,
            bad_elem_arr,
            pvec_chain,
            k_w,
            iv_w,
            short_k,
            short_iv,
            pt_w,
            huge_pt,
            sealed_w,
        ] {
            ctx.heap.dec_rc(w).expect("dec");
        }
        assert_eq!(zed_rt_ctx_free_checked(ctx_ptr), 0);
    }

    // OOM budget check.
    let mut oom_ctx = RtContext::with_main_limits(MainLimits::unbounded().with_heap_bytes(440));
    // SAFETY: `&raw mut oom_ctx` is a valid exclusively owned `RtContext` pointer for this block.
    unsafe {
        let k_w = oom_ctx.heap.alloc_bytes(&[7u8; 32]).expect("k");
        let iv_w = oom_ctx.heap.alloc_bytes(&[8u8; 12]).expect("iv");
        let pt_w = oom_ctx.heap.alloc_bytes(&[9u8; 96]).expect("pt");
        let res = zed_rt_tls_seal_record(&raw mut oom_ctx, k_w, iv_w, 0, pt_w);
        assert_eq!(res, Word::atom(builtin_atom::ALLOC_FAILED));
        for w in [k_w, iv_w, pt_w] {
            oom_ctx.heap.dec_rc(w).expect("dec");
        }
    }
    assert_eq!(oom_ctx.heap.live_objects(), 0);

    // Worker resolution branches: explicit `requested` beats `ctx_override`, else `ctx_override`, else small/auto.
    assert_eq!(resolve_par_fold_workers(Some(1), 4, 1024), 4);
    assert_eq!(resolve_par_fold_workers(Some(2), 0, 1024), 2);
    assert_eq!(resolve_par_fold_workers(None, 0, 10), 1);
    assert_eq!(
        resolve_par_fold_workers(None, 0, PAR_FOLD_MIN_PARALLEL_ELEMS - 1),
        1
    );
    assert!(resolve_par_fold_workers(None, 0, PAR_FOLD_MIN_PARALLEL_ELEMS) >= 2);
}
