//! Core-0 Hardware-PMU `1x -> 8x` scaling & fail-closed soundness suite for
//! `zed-rt` Slice R2A (Ports, Capability Isolation, Fault-Sim WAL, VFS, TLS).
//!
//! Enforces:
//! - Deterministic WAL encode + torn-tail recovery (`port_fault_wal`):
//!   `WorkExpectation::Linear`, `BytesExpectation::MustAllocate`, `<= 9.0x`,
//!   `open_resources() == 0 && live_objects() == 0`.
//! - `FaultSimPortHost` crash/WAL durability + `verify_invariants(Some(&heap))`
//!   under `ZED_RT_ASSERT_UNIQUE=1` (`live_objects() == 0`, `open_resources() == 0`).
//! - `PortCaps` capability check steady-state (`check_net_connect`):
//!   `WorkExpectation::Linear`, `BytesExpectation::ExpectZero` (0 -> 0 bytes), `<= 9.0x`.
//! - `VfsMount` zero-copy TAR entry lookup + `stream_entry` (`open_fds() == 0`):
//!   `WorkExpectation::Linear`, `BytesExpectation::MustAllocate`, `<= 10.5x`.
//! - `X509Certificate::from_der` + `verify_certificate_chain` TLS chain parse/verify:
//!   `WorkExpectation::Linear`, `BytesExpectation::MustAllocate`, `<= 9.0x`.
//! - Fail-closed negative controls: quadratic work (`WorkLimitExceeded`),
//!   unexpected heap allocation (`UnexpectedAllocation`), path traversal rejection,
//!   torn WAL truncation, and TLS expired / hostname-mismatch / untrusted rejection.

#![forbid(unsafe_code)]

use std::error::Error;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::CommitStrength;
use zed_rt::codec_archive::{ArchiveEntry, tar_encode};
use zed_rt::port_fault_sim::{FaultSimConfig, FaultSimPortHost};
use zed_rt::port_fault_wal::{FaultMask, WalRecord, WalVfs, encode_wal_record, recover_wal_bytes};
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::ports::RtPortHost;
use zed_rt::tls_chain::{
    BasicConstraints, KeyUsage, RsaPrivateKey, RsaPublicKey, TlsChainError, TrustStore,
    X509BuildParams, X509Certificate, X509SigAlg, build_signed_x509_v3_der,
    verify_certificate_chain,
};
use zed_rt::vfs::{InflationBudgetConfig, VfsCachePolicy, VfsMount, VfsMountContext, VfsSlice};
use zed_rt::{PortCaps, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const BENCH_RUNS: usize = 5;
const HARD_CAP_RATIO: f64 = 10.5;
const RSA_E: &[u8] = &[0x01, 0x00, 0x01];

const ROOT_N_HEX: &str = concat!(
    "96711d0e65ccdbc9d447942689efde19deeb8dc535bf713ef64a86a08be9b703",
    "de4f0f117bd76a287d5beba231b44abd9fb93a665a72135401ae0260f59971ff",
    "3547fc5c60835269a7bfd648337c0619e6748213c0671f033bc7d550497ffdef",
    "840cb979ce1f684651c8c30f03c22589b3ca93b33bcdc3bb95f1c0446dba5196",
    "88d73f6c65d837ee8e9f5540ab8f48a6234c80f492ac393577c7deb1e067d756",
    "ad1f9bef1abbff5c5616e3d096cc9c00c400eb4b833a11019979a847414a9e7e",
    "977824e0bda44869e8e97733d0f40e825a92d18e1085c079db58f7c6258d044d",
    "af12532892c2e80a1f8db341ee7ded6e38a69d2cb08b6804c1f29d0e6a7f0613"
);

const ROOT_D_HEX: &str = concat!(
    "11e5f134064e8213980ad00869bebce8cd09af3b3832c7915b11f0c46700ee42",
    "2a8fb3563c2a9bb9a778692749cc8e5bd305e179cde6e67fc71761b71161291b",
    "d8c5f0b338d446d8c51960b004580c0dc6ca33b38fdf74e41897a4bc419255ae",
    "ca420d4afd87e50b00ade6ef015e76c2d43e14a66d4604b46b99706b73b68800",
    "371966eab6e41930f31de38056bc1ef21f40771fbe0dc259fa92487b6e8f232d",
    "73a3d39a087c3e603c1b27f6c3c0e41f3e3d96a75692238c2b735c05130d5e65",
    "af0412f7ebdf363ae708feaf8133b54b6f9f9e296c7481a5bb3e83095c2fa5c9",
    "62abe70157b674f7af9f6442e5a270cc7e1694f0ee0301e7da7866bc18cf5201"
);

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

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[audit_rt_slice_r2a_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    min_work: f64,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    log_report(rep);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn make_wal_record(seq: u64, payload: Vec<u8>) -> WalRecord {
    WalRecord {
        seq,
        tx_id: seq + 1,
        strength: CommitStrength::Transactional,
        is_commit: true,
        idem_key: String::new(),
        payload,
    }
}

fn build_wal_records(n: usize) -> Vec<WalRecord> {
    (0..n)
        .map(|i| make_wal_record(i as u64, format!("row-{i:06}-payload").into_bytes()))
        .collect()
}

fn build_test_cert_der() -> Result<(Vec<u8>, TrustStore), Box<dyn Error>> {
    let n = unhex(ROOT_N_HEX);
    let d = unhex(ROOT_D_HEX);
    let pk = RsaPublicKey::from_be_bytes(&n, RSA_E)?;
    let sk = RsaPrivateKey::from_be_bytes(&n, RSA_E, &d)?;
    let params = X509BuildParams {
        serial: 1,
        issuer_cn: "api.zedpl.dev",
        subject_cn: "api.zedpl.dev",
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
        dns_sans: &["api.zedpl.dev"],
        ip_sans: &[],
        sig_alg: X509SigAlg::RsaPkcs1Sha256,
        pss_salt: [0u8; 32],
    };
    let der = build_signed_x509_v3_der(&params, &sk)?;
    // Exercise fail-closed RSA key validation, public_key(), and RSA-PSS-SHA256.
    assert!(RsaPublicKey::from_be_bytes(&n, &[2]).is_err());
    assert!(RsaPrivateKey::from_be_bytes(&n, RSA_E, &[]).is_err());
    assert_eq!(sk.public_key().modulus_len(), pk.modulus_len());
    let pss_params = X509BuildParams {
        sig_alg: X509SigAlg::RsaPssSha256,
        pss_salt: [0x5Au8; 32],
        ..params
    };
    let pss_der = build_signed_x509_v3_der(&pss_params, &sk)?;
    let mut pss_store = TrustStore::new();
    let _ = pss_store.add_root_der(&pss_der)?;
    assert!(
        verify_certificate_chain(
            &[pss_der.as_slice()],
            &pss_store,
            "api.zedpl.dev",
            20_260_601_000_000,
        )
        .is_ok()
    );
    let mut store = TrustStore::new();
    let _ = store.add_root_der(&der)?;
    Ok((der, store))
}

#[test]
fn pmu_wal_encode_recover_and_fault_sim_durability() -> TestRes {
    let heap = RtHeap::new();

    // 1x -> 8x scaling: WAL encode + recover (512 -> 4096 records).
    let rep = check_scaling_fresh(
        "r2a_wal_encode_recover_512_to_4096",
        512,
        BENCH_RUNS,
        build_wal_records,
        |recs| {
            let mut buf = Vec::with_capacity(recs.len() * 64);
            for r in &recs {
                buf.extend_from_slice(&encode_wal_record(r));
            }
            let rec = recover_wal_bytes(&buf);
            assert_eq!(rec.committed_tx.len(), recs.len());
            assert_eq!(rec.discarded_tail_bytes, 0);
            black_box(rec.committed_tx.len())
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        HARD_CAP_RATIO,
    )?;

    // Deterministic FaultSimPortHost crash + torn-tail WAL recovery + leak freedom.
    let caps = PortCaps::default()
        .allow_read("/wal")?
        .allow_write("/wal")?;
    let cfg = FaultSimConfig::new(0x5A45_4452_3241, FaultMask::ALL, 0);
    let mut sim = FaultSimPortHost::new(caps, cfg);
    let mut wal = Vec::new();
    for i in 0..8u64 {
        wal.extend_from_slice(&encode_wal_record(&make_wal_record(
            i,
            format!("tx-{i}").into_bytes(),
        )));
    }
    sim.file_write("/wal/log.wal", &wal)?;
    sim.fsync_path("/wal/log.wal")?;
    let mut torn = wal.clone();
    let torn_rec_bytes = encode_wal_record(&make_wal_record(8, b"uncommitted-torn".to_vec()));
    torn.extend_from_slice(&torn_rec_bytes[..11]);
    sim.file_write("/wal/log.wal", &torn)?;
    let _crash = sim.simulate_crash(99);
    sim.restart();
    let recovered = sim.recover_wal("/wal/log.wal")?;
    assert_eq!(recovered.committed_tx.len(), 8);
    assert_eq!(sim.open_resources(), 0);
    assert!(sim.verify_invariants(Some(&heap)).is_ok());

    // Direct WalVfs torn-prefix durability check.
    let mut wvfs = WalVfs::new();
    let h = wvfs.open_handle();
    assert_eq!(wvfs.open_resources(), 1);
    wvfs.write_torn_prefix("/wal/torn.wal", &torn, torn.len());
    let torn_rec = wvfs.recover_wal("/wal/torn.wal");
    assert_eq!(torn_rec.committed_tx.len(), 8);
    assert!(torn_rec.discarded_tail_bytes > 0);
    assert!(wvfs.close_handle(h));
    assert_eq!(wvfs.open_resources(), 0);
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.unique_poison_trips(), 0);
    Ok(())
}

#[test]
fn pmu_port_caps_steady_state_zero_alloc_and_traversal_neg_ctrl() -> TestRes {
    let loopback = IpAddr::V4(Ipv4Addr::LOCALHOST);
    let caps = PortCaps::default()
        .allow_read("/sandbox/data")?
        .allow_net_connect(NetGrant::loopback_v4(PortRange::new(443, 8443)?));

    // Steady-state PortCaps::check_net_connect: 0 heap bytes, linear work (4096 -> 32768).
    let rep = check_scaling_fresh(
        "r2a_port_caps_net_check_4k_to_32k",
        4_096,
        BENCH_RUNS,
        |n| n,
        |n| {
            let mut ok = 0usize;
            for i in 0..n {
                let port = 443 + (i % 1024) as u16;
                if caps
                    .check_net_connect(SocketAddr::new(loopback, port))
                    .is_ok()
                {
                    ok += 1;
                }
            }
            black_box(ok)
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::ExpectZero,
        4.0,
        PREFERRED_RATIO,
        HARD_CAP_RATIO,
    )?;

    // Fail-closed negative controls: path traversal & disallowed port.
    assert!(caps.check_read_path("/sandbox/data/../etc/passwd").is_err());
    assert!(caps.check_read_path("/etc/passwd").is_err());
    assert!(
        caps.check_net_connect(SocketAddr::new(loopback, 22))
            .is_err()
    );
    Ok(())
}

#[test]
fn pmu_vfs_tar_zero_copy_stream_and_tls_chain_verify_scaling() -> TestRes {
    let tar_bytes = tar_encode(&[ArchiveEntry::file("dir/item.bin", vec![0xAB; 512])])?;
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let tracker = ctx.tracker.clone();
    let mount = VfsMount::open_slice(VfsSlice::from_bytes(tar_bytes), ctx)?;

    // VFS TAR entry lookup + stream_entry steady-state (256 -> 2048 calls).
    let vfs_rep = check_scaling_fresh(
        "r2a_vfs_tar_stream_256_to_2048",
        256,
        BENCH_RUNS,
        |n| n,
        |n| {
            let mut total = 0u64;
            for _ in 0..n {
                let res = mount.stream_entry("dir/item.bin", &mut |chunk| {
                    total += chunk.len() as u64;
                    Ok(())
                });
                assert!(res.is_ok());
            }
            black_box(total)
        },
    )?;
    assert_linear(
        &vfs_rep,
        BytesExpectation::MustAllocate,
        4.0,
        HARD_CAP_RATIO,
        HARD_CAP_RATIO,
    )?;
    assert_eq!(tracker.snapshot().open_fds, 0);

    // TLS X.509 DER parse + chain verify scaling (4 -> 32 verifications).
    let (der, store) = build_test_cert_der()?;
    let now = 20_260_601_000_000u64;
    let tls_rep = check_scaling_fresh(
        "r2a_tls_chain_verify_4_to_32",
        4,
        BENCH_RUNS,
        |n| n,
        |n| {
            let mut ok = 0usize;
            for _ in 0..n {
                let parsed = X509Certificate::from_der(&der);
                assert!(parsed.is_ok());
                let v = verify_certificate_chain(&[der.as_slice()], &store, "api.zedpl.dev", now);
                assert!(v.is_ok());
                ok += 1;
            }
            black_box(ok)
        },
    )?;
    assert_linear(
        &tls_rep,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        HARD_CAP_RATIO,
    )?;

    // Fail-closed TLS negative controls: hostname mismatch, expired, untrusted root.
    assert!(matches!(
        verify_certificate_chain(&[der.as_slice()], &store, "evil.example", now),
        Err(TlsChainError::HostnameMismatch { .. })
    ));
    assert!(matches!(
        verify_certificate_chain(
            &[der.as_slice()],
            &store,
            "api.zedpl.dev",
            20_400_101_000_000
        ),
        Err(TlsChainError::Expired { .. })
    ));
    assert!(matches!(
        verify_certificate_chain(&[der.as_slice()], &TrustStore::new(), "api.zedpl.dev", now),
        Err(TlsChainError::UntrustedRoot)
    ));
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    // 1. Quadratic work must fail-closed with WorkLimitExceeded.
    let quad = check_scaling_fresh(
        "r2a_neg_ctrl_quadratic",
        64,
        BENCH_RUNS,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Unexpected heap allocation must fail ExpectZero.
    let alloc = check_scaling_fresh(
        "r2a_neg_ctrl_unexpected_alloc",
        32,
        BENCH_RUNS,
        |n| n,
        |n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
