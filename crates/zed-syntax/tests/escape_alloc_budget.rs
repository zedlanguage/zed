//! Dedicated single-test binary verifying linear `O(n)` heap allocation on
//! repeated unterminated `\u{` escape sequences.

#![forbid(unsafe_code)]

use zed_benchkit::{CountingAllocator, allocated_bytes, black_box};
use zed_syntax::decode_string_literal;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn unterminated_unicode_escape_allocation_is_linear() {
    let input = format!("\"{}\"", "\\u{".repeat(4096));
    let before = allocated_bytes();
    let decoded = decode_string_literal(black_box(&input));
    let delta = allocated_bytes().saturating_sub(before);
    assert_eq!(decoded.as_deref().map(str::len), Some(8192));
    assert!(
        delta < 8 * input.len() as u64,
        "expected O(n) allocation (< {} B), got {} B",
        8 * input.len(),
        delta
    );
}
