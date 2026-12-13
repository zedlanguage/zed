//! Inline Cranelift SSA byte extraction for zero-allocation `SmallString` (`tag::SMALL_STR = 6`)
//! and `SmallBytes` (`tag::SMALL_BYTES = 7`) words (`0..=14` inline bytes).
//!
//! Layout invariants (compile-time verified against [`zed_rt::Word`]):
//! - `Word::tag` byte 0 (`tag & 0xFF`): discriminant (`6` = `SMALL_STR`, `7` = `SMALL_BYTES`)
//! - `Word::tag` byte 1 (`(tag >> 8) & 0xFF`): active byte length (`0..=14`)
//! - `Word::tag` bytes 2..8: inline bytes `0..6`
//! - `Word::payload` bytes 0..8: inline bytes `6..14`

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_frontend::FunctionBuilder;
use zed_rt::{SMALL_INLINE_CAP, Word, tag};

const SMALL_TAG_MASK: i64 = 0xFF;
const SMALL_TAG_BYTES: i64 = 6;
const SMALL_TAG_DATA_OFF: i64 = 2;

const _: () = {
    assert!(SMALL_INLINE_CAP == 14);
    assert!(tag::SMALL_STR == 6);
    assert!(tag::SMALL_BYTES == 7);
    let Some(ws) = Word::small_str("0123456789abcd") else {
        panic!("14-byte small_str must pack inline");
    };
    assert!((ws.tag() & 0xFF) == tag::SMALL_STR);
    assert!(((ws.tag() >> 8) & 0xFF) == 14);
    assert!(((ws.tag() >> 16) & 0xFF) == b'0' as u64);
    assert!(((ws.tag() >> 56) & 0xFF) == b'5' as u64);
    assert!((ws.payload_bits() & 0xFF) == b'6' as u64);
    assert!(((ws.payload_bits() >> 56) & 0xFF) == b'd' as u64);
    let Some(wb) = Word::small_bytes(b"abc") else {
        panic!("3-byte small_bytes must pack inline");
    };
    assert!((wb.tag() & 0xFF) == tag::SMALL_BYTES);
    assert!(wb.small_len() == 3);
    assert!(matches!(wb.small_byte_at(2), Some(b'c')));
};

/// Branchlessly extracts byte `idx` (`0 <= idx < 14`) from an inline `SmallString`
/// or `SmallBytes` `(wt, wp)` pair in pure registers with zero memory loads.
pub(crate) fn extract_small_inline_byte(
    b: &mut FunctionBuilder<'_>,
    wt: Value,
    wp: Value,
    idx: Value,
) -> Value {
    let in_tag = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, idx, SMALL_TAG_BYTES);
    let src_word = b.ins().select(in_tag, wt, wp);
    let tag_shift_bytes = b.ins().iadd_imm_s(idx, SMALL_TAG_DATA_OFF);
    let pay_shift_bytes = b.ins().iadd_imm_s(idx, -SMALL_TAG_BYTES);
    let shift_bytes = b.ins().select(in_tag, tag_shift_bytes, pay_shift_bytes);
    let shift_bits = b.ins().ishl_imm_u(shift_bytes, 3);
    let shifted = b.ins().ushr(src_word, shift_bits);
    b.ins().band_imm_u(shifted, SMALL_TAG_MASK)
}
