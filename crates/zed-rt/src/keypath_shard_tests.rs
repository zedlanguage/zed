//! Unit tests verifying minimal two's-complement BigInt byte encoding in [`super`].

use crate::heap::RtHeap;
use crate::word::Word;

use super::{bigint_signed_bytes_le, collect_nested_pmap_paths, enter_hash_heap_word};

#[test]
fn bigint_signed_bytes_le_matches_minimal_twos_complement_across_boundaries() {
    assert_eq!(bigint_signed_bytes_le(0, &[]), vec![0]);
    assert_eq!(bigint_signed_bytes_le(1, &[0x7f]), vec![0x7f]);
    assert_eq!(bigint_signed_bytes_le(1, &[0x80]), vec![0x80, 0x00]);
    assert_eq!(bigint_signed_bytes_le(-1, &[1]), vec![0xff]);
    assert_eq!(bigint_signed_bytes_le(-1, &[0x7f]), vec![0x81]);
    assert_eq!(bigint_signed_bytes_le(-1, &[0x80]), vec![0x80]);
    assert_eq!(bigint_signed_bytes_le(-1, &[0x81]), vec![0x7f, 0xff]);
    assert_eq!(bigint_signed_bytes_le(-1, &[0x0100]), vec![0x00, 0xff]);
    assert_eq!(bigint_signed_bytes_le(-1, &[0x8000]), vec![0x00, 0x80]);
    assert_eq!(
        bigint_signed_bytes_le(-1, &[0x8001]),
        vec![0xff, 0x7f, 0xff]
    );
    assert_eq!(
        bigint_signed_bytes_le(-1, &[0, 1]),
        vec![0, 0, 0, 0, 0, 0, 0, 0, 0xff]
    );

    // Non-heap words fail closed in heap-only entry points.
    let heap = RtHeap::new();
    let mut work = Vec::new();
    let mut results = Vec::new();
    assert!(enter_hash_heap_word(&heap, Word::int(0), &mut work, &mut results).is_err());
    assert!(collect_nested_pmap_paths(&heap, Word::int(0)).is_err());
}
