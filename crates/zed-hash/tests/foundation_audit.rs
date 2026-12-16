//! Foundation soundness & edge-case audit tests for `zed-hash`.

use std::collections::BTreeSet;
use std::hash::Hasher as _;

use zed_hash::{DetHasher, Digest, DigestParseError, Domain, Hasher, fnv1a_64};

#[test]
fn fnv1a_64_matches_ietf_reference_vectors() {
    assert_eq!(fnv1a_64(b""), 0xcbf2_9ce4_8422_2325);
    assert_eq!(fnv1a_64(b"a"), 0xaf63_dc4c_8601_ec8c);
    assert_eq!(fnv1a_64(b"foobar"), 0x8594_4171_f739_67e8);
    assert_eq!(fnv1a_64(b"foo"), 0xdcb2_7518_fed9_d577);
    assert_ne!(fnv1a_64(b"a"), fnv1a_64(b"a\0"));
}

#[test]
fn framed_hasher_domain_separation_and_length_extension_hygiene() {
    let mut digests = BTreeSet::new();
    for domain in Domain::ALL {
        let mut h = Hasher::new(domain);
        h.write_str("same_payload");
        let d = h.finish();
        assert!(
            digests.insert(d),
            "domain {domain:?} collided with another domain"
        );
    }

    // Custom domain never collides with built-in domains or different custom labels.
    let mut custom_a = Hasher::with_domain("zed.audit.custom.a");
    custom_a.write_str("same_payload");
    let d_a = custom_a.finish();
    assert!(digests.insert(d_a));

    let mut custom_b = Hasher::with_domain("zed.audit.custom.b");
    custom_b.write_str("same_payload");
    assert_ne!(d_a, custom_b.finish());

    // Length-extension / concatenation boundary hygiene:
    // ("ab", "c") != ("a", "bc") != ("abc", "") and ("a") != ("a\0").
    let pair = |x: &[u8], y: &[u8]| {
        let mut h = Hasher::new(Domain::Module);
        h.write_bytes(x);
        h.write_bytes(y);
        h.finish()
    };
    assert_ne!(pair(b"ab", b"c"), pair(b"a", b"bc"));
    assert_ne!(pair(b"abc", b""), pair(b"ab", b"c"));
    assert_ne!(pair(b"a", b""), pair(b"a\0", b""));
}

#[test]
fn det_hasher_and_digest_hex_parsing_edge_cases() {
    // Split boundary and trailing NUL hygiene in DetHasher.
    let mut h1 = DetHasher::new();
    h1.write(b"prefix");
    h1.write(b"suffix");
    let mut h2 = DetHasher::new();
    h2.write(b"prefixsuffix");
    assert_ne!(h1.finish(), h2.finish());

    let mut z1 = DetHasher::new();
    z1.write(b"data");
    let mut z2 = DetHasher::new();
    z2.write(b"data\0");
    assert_ne!(z1.finish(), z2.finish());

    // Digest::from_hex rejects empty, 63-char, 65-char, and non-ASCII UTF-8 strings cleanly.
    assert_eq!(
        Digest::from_hex(""),
        Err(DigestParseError::InvalidLength { actual: 0 })
    );
    assert_eq!(
        Digest::from_hex(&"a".repeat(63)),
        Err(DigestParseError::InvalidLength { actual: 63 })
    );
    assert_eq!(
        Digest::from_hex(&"a".repeat(65)),
        Err(DigestParseError::InvalidLength { actual: 65 })
    );
    let mut non_ascii = "0".repeat(62);
    non_ascii.push('é'); // 2 UTF-8 bytes => total 64 bytes, invalid hex byte at index 62
    assert_eq!(
        Digest::from_hex(&non_ascii),
        Err(DigestParseError::InvalidHexByte {
            index: 62,
            byte: 0xC3,
        })
    );
}
