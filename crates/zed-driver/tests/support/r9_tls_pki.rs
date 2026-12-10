//! Shared test-only 3-cert RSA-2048 X.509 PKI fixture (Root CA -> Intermediate CA -> Leaf)
//! used by `r9_tls_self_proofs_wire.rs` and `r9_tls_self_proofs_wire_scaling.rs`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::net::{IpAddr, Ipv4Addr};

use zed_rt::{
    BasicConstraints, KeyUsage, RsaPrivateKey, RsaPublicKey, TrustStore, X509BuildParams,
    X509SigAlg, build_signed_x509_v3_der,
};

pub const NOW_UTC: u64 = 20_300_101_000_000;
pub const NOT_BEFORE: u64 = 20_250_101_000_000;
pub const NOT_AFTER: u64 = 20_400_101_000_000;
pub const RSA_E: &[u8] = &[0x01, 0x00, 0x01];

const ROOT_N_HEX: &str = "96711d0e65ccdbc9d447942689efde19deeb8dc535bf713ef64a86a08be9b703de4f0f117bd76a287d5beba231b44abd9fb93a665a72135401ae0260f59971ff3547fc5c60835269a7bfd648337c0619e6748213c0671f033bc7d550497ffdef840cb979ce1f684651c8c30f03c22589b3ca93b33bcdc3bb95f1c0446dba519688d73f6c65d837ee8e9f5540ab8f48a6234c80f492ac393577c7deb1e067d756ad1f9bef1abbff5c5616e3d096cc9c00c400eb4b833a11019979a847414a9e7e977824e0bda44869e8e97733d0f40e825a92d18e1085c079db58f7c6258d044daf12532892c2e80a1f8db341ee7ded6e38a69d2cb08b6804c1f29d0e6a7f0613";
const ROOT_D_HEX: &str = "11e5f134064e8213980ad00869bebce8cd09af3b3832c7915b11f0c46700ee422a8fb3563c2a9bb9a778692749cc8e5bd305e179cde6e67fc71761b71161291bd8c5f0b338d446d8c51960b004580c0dc6ca33b38fdf74e41897a4bc419255aeca420d4afd87e50b00ade6ef015e76c2d43e14a66d4604b46b99706b73b68800371966eab6e41930f31de38056bc1ef21f40771fbe0dc259fa92487b6e8f232d73a3d39a087c3e603c1b27f6c3c0e41f3e3d96a75692238c2b735c05130d5e65af0412f7ebdf363ae708feaf8133b54b6f9f9e296c7481a5bb3e83095c2fa5c962abe70157b674f7af9f6442e5a270cc7e1694f0ee0301e7da7866bc18cf5201";
const INTER_N_HEX: &str = "a5b651777193e6734d7d7f14043c8f219d43722ebd8561e33a1ab092f277a7ca45978362c397f4ec2deb60db6771f1c61e58a5d8cc33055ac7eeca5b8ea2fa2505f665dae29c94887cf898a9c7a52d6f95ea238c4b025768c0afd18132e23ee5b61b3cbc1b43f49763dc75dc5c1ae3936f0732d4b4d4ce3d5864e5d90a708329c75278c2dcfdc2e98aa3bc83428f6a482e18eff9d515d42aaadba47506549d0b4ee876ea627f1e1a43710a8e9dd37ab98d4c9bfffcec465cda67818096eb35070eefa622a87757525d4ac7592c25f0821f8d6b8f642e69402302266f816359af405bb4ebed7d694f930011fd3d3d9e4021299722e0492bca6d764687f3a0d0e7";
const INTER_D_HEX: &str = "193b709e2a5a25ddeaafb038e10843970fb6245dbf97deb6d5b318add763a6d5e2d0d63da4a0afb782aa737e14fb41a03420b5681477b45a055573d48b1c7fd0415f2a5530ea3ca7a7b7c6af1b6a2847f460c976e439000c4042c538d201a7281d197a9efddbd413752e2d78174234e2cf261e744af09852b8f1ec19a740488845e5390a9e39ec762bac4115b61d8ba608987983ce5c351cb157db7c906d345ff8a5a8f26e3ba548a81bdacc61961ecadb502e44341364012226ea6507f9aec83ae23252719f803f45cfcb7059035606ae4184886d44127edad334338e68614fdc5839a240fcc4f80f45e619c44ccc94d71911e2af417bdd77cab2a01177fb39";
const LEAF_N_HEX: &str = "bc91dd41376c598165309d3a9af71e109cda6ef6ecbf2c49b48f1e6af1d49263ac0ca37308bb6969627b23c2f19ab148e5db93c34ac19d10e86a6c50890134957b1957bfb49e7fd27cb2e7b6b9d1fa554b3706572ebbf2d23d8f4a591447bad9db2e995251d493736f6108bf92680472f6b0549b8af630e56c334a4f2fc260725e0280df5c042e13fddb44cf75888100db8584c55fd740ce5ee24d9a3327d4291cf694b44643c16487eee2ab5bf0e05bbebbd12c3246133a2c2ad3c3e9e274e517bb1acd6e8d006cc5000937fdda73064af017660e4cd582b7259cf0e34101c599493480643c60231cfe3a048fd39e48b4bc3a42ca99f4ba4719e5eaca5557bf";
const LEAF_D_HEX: &str = "0233fb64c3feaa665e45f2204ed282471413629129f4eb27354a7d6d7c6e77ae086d8c09fa59238322ae68f2e1c5ba8fd7ccf7edf92a9d3e26fe4f4e503b73b4d20a5ac1c24773c62ec4c6fb95dcd92833f26c4adfcb3c56ae776fc3edfe648aca5fc1ff79e09a3f12ac61e0c86cc4addf29f2387052d8ac102be290b2f07a15f6d2d01a6d0993656fbc3765b453d0904f755e04d3fe399b7851068a3f3e19a665293805353716073a2c2aa28c7a0beb161d061b625216e3ba347d8e7e9381c56c1d97f79665675ee193e033466d36f7701ee70b7ffbf27cf58e488799f41cbe382972ed54abae3c83df6ac3442747fcf675ca44b6c32712f36bedcfb1e60659";

pub fn decode_hex(hex: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let clean: Vec<u8> = hex.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    if !clean.len().is_multiple_of(2) {
        return Err("odd hex length".into());
    }
    let mut out = Vec::with_capacity(clean.len() / 2);
    for pair in clean.as_chunks::<2>().0 {
        out.push(u8::from_str_radix(std::str::from_utf8(pair)?, 16)?);
    }
    Ok(out)
}

pub struct CertSpec<'a> {
    pub serial: u64,
    pub issuer: &'a str,
    pub subject: &'a str,
    pub window: (u64, u64),
    pub pub_key: &'a RsaPublicKey,
    pub bc: Option<BasicConstraints>,
    pub ku: Option<u8>,
    pub dns: &'a [&'a str],
    pub ips: &'a [IpAddr],
    pub alg: X509SigAlg,
}

pub fn make_cert(s: CertSpec<'_>, signer: &RsaPrivateKey) -> Result<Vec<u8>, Box<dyn Error>> {
    Ok(build_signed_x509_v3_der(
        &X509BuildParams {
            serial: s.serial,
            issuer_cn: s.issuer,
            subject_cn: s.subject,
            not_before_utc: s.window.0,
            not_after_utc: s.window.1,
            subject_public_key: s.pub_key,
            basic_constraints: s.bc,
            key_usage: s.ku.map(KeyUsage::from_raw_bits),
            dns_sans: s.dns,
            ip_sans: s.ips,
            sig_alg: s.alg,
            pss_salt: [(s.serial as u8).wrapping_mul(17); 32],
        },
        signer,
    )?)
}

pub fn ca_spec<'a>(
    serial: u64,
    issuer: &'a str,
    subject: &'a str,
    pub_key: &'a RsaPublicKey,
    bc: BasicConstraints,
    ku: u8,
    alg: X509SigAlg,
) -> CertSpec<'a> {
    CertSpec {
        serial,
        issuer,
        subject,
        window: (NOT_BEFORE, NOT_AFTER),
        pub_key,
        bc: Some(bc),
        ku: Some(ku),
        dns: &[],
        ips: &[],
        alg,
    }
}

pub fn leaf_spec<'a>(
    serial: u64,
    issuer: &'a str,
    subject: &'a str,
    pub_key: &'a RsaPublicKey,
    dns: &'a [&'a str],
    ips: &'a [IpAddr],
    alg: X509SigAlg,
) -> CertSpec<'a> {
    CertSpec {
        serial,
        issuer,
        subject,
        window: (NOT_BEFORE, NOT_AFTER),
        pub_key,
        bc: Some(BasicConstraints {
            is_ca: false,
            path_len_constraint: None,
        }),
        ku: Some(KeyUsage::DIGITAL_SIGNATURE),
        dns,
        ips,
        alg,
    }
}

pub struct TestPki {
    pub root_key: RsaPrivateKey,
    pub inter_key: RsaPrivateKey,
    pub leaf_key: RsaPrivateKey,
    pub root_der: Vec<u8>,
    pub inter_der: Vec<u8>,
    pub leaf_der: Vec<u8>,
    pub trust_store: TrustStore,
}

pub fn build_test_pki(alg: X509SigAlg) -> Result<TestPki, Box<dyn Error>> {
    let root_key =
        RsaPrivateKey::from_be_bytes(&decode_hex(ROOT_N_HEX)?, RSA_E, &decode_hex(ROOT_D_HEX)?)?;
    let inter_key =
        RsaPrivateKey::from_be_bytes(&decode_hex(INTER_N_HEX)?, RSA_E, &decode_hex(INTER_D_HEX)?)?;
    let leaf_key =
        RsaPrivateKey::from_be_bytes(&decode_hex(LEAF_N_HEX)?, RSA_E, &decode_hex(LEAF_D_HEX)?)?;
    let root_der = make_cert(
        ca_spec(
            1,
            "Zed Test Root CA",
            "Zed Test Root CA",
            root_key.public_key(),
            BasicConstraints {
                is_ca: true,
                path_len_constraint: Some(1),
            },
            KeyUsage::KEY_CERT_SIGN | KeyUsage::CRL_SIGN,
            alg,
        ),
        &root_key,
    )?;
    let inter_der = make_cert(
        ca_spec(
            2,
            "Zed Test Root CA",
            "Zed Test Intermediate CA",
            inter_key.public_key(),
            BasicConstraints {
                is_ca: true,
                path_len_constraint: Some(0),
            },
            KeyUsage::KEY_CERT_SIGN,
            alg,
        ),
        &root_key,
    )?;
    let ip_v4 = [IpAddr::V4(Ipv4Addr::LOCALHOST)];
    let leaf_der = make_cert(
        leaf_spec(
            3,
            "Zed Test Intermediate CA",
            "server.example.com",
            leaf_key.public_key(),
            &["server.example.com", "*.service.example.com"],
            &ip_v4,
            alg,
        ),
        &inter_key,
    )?;
    let mut trust_store = TrustStore::new();
    let _ = trust_store.add_root_der(&root_der)?;
    Ok(TestPki {
        root_key,
        inter_key,
        leaf_key,
        root_der,
        inter_der,
        leaf_der,
        trust_store,
    })
}
