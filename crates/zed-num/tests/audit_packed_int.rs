//! Adversarial regression tests for `zed-num` `IntWidth::canonical_name` clamping consistency.

use zed_num::packed_int::IntWidth;

#[test]
fn canonical_name_matches_clamped_metadata_and_roundtrips() {
    let cases = [
        (IntWidth::Signed(0), "i1", IntWidth::Signed(1)),
        (IntWidth::Signed(200), "i128", IntWidth::Signed(128)),
        (IntWidth::Unsigned(0), "u1", IntWidth::Unsigned(1)),
        (IntWidth::Unsigned(255), "u128", IntWidth::Unsigned(128)),
        (IntWidth::TernaryT158, "t1_58", IntWidth::TernaryT158),
    ];
    for (raw, expected_name, canonical) in cases {
        assert_eq!(raw.canonical_name(), expected_name);
        assert_eq!(raw.to_string(), expected_name);
        assert_eq!(IntWidth::parse(&raw.canonical_name()), Some(canonical));
        assert_eq!(raw.bounds(), canonical.bounds());
        assert_eq!(raw.layout().bit_width, canonical.layout().bit_width);
        assert_eq!(raw.packed_bytes(8), canonical.packed_bytes(8));
    }
}
