//! Regression tests for bounded zero-alloc `\u{...}` escape decoding in `decode_string_literal`.

#![forbid(unsafe_code)]

use zed_syntax::decode_string_literal;

#[test]
fn unicode_escape_valid_plus_rejected_and_unterminated_linear() {
    assert_eq!(decode_string_literal("\"\\u{41}\""), Some("A".to_owned()));
    assert_eq!(
        decode_string_literal("\"\\u{1F600}\""),
        Some("\u{1F600}".to_owned())
    );
    // Leading `+` is NOT valid hex per `design/02-01 §6.3`; must NOT decode as `'A'`.
    assert_eq!(
        decode_string_literal("\"\\u{+41}\""),
        Some("u{+41}".to_owned())
    );
    assert_eq!(
        decode_string_literal("\"\\u{0000041}\""),
        Some("u{0000041}".to_owned())
    );
    assert_eq!(decode_string_literal("\"\\u{}\""), Some("u{}".to_owned()));

    let repeated = format!("\"{}\"", "\\u{".repeat(4096));
    assert_eq!(decode_string_literal(&repeated), Some("u{".repeat(4096)));
}
