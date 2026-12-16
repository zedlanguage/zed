//! Foundation UTF-8, EOF, and invalid-offset boundary audit tests for `zed-span`.

use zed_span::{
    BytePos, LineCol, LineIndex, SourceMap, Span, ceil_char_boundary, floor_char_boundary,
};

#[test]
fn empty_file_eof_and_invalid_byte_offsets_never_panic() {
    let mut map = SourceMap::new();
    let empty_id = map.add_file_raw("empty.zed", "").expect("add empty file");
    let empty_file = map.get(empty_id).expect("empty file exists");

    assert_eq!(empty_file.line_col(BytePos(0)), LineCol { line: 1, col: 1 });
    assert_eq!(
        empty_file.line_col(BytePos(u32::MAX)),
        LineCol { line: 1, col: 1 }
    );
    assert_eq!(empty_file.line_index().line_byte_range("", 0), None);
    assert_eq!(empty_file.line_index().line_byte_range("", 1), Some((0, 0)));
    assert_eq!(empty_file.line_index().line_byte_range("", 2), None);
    assert_eq!(empty_file.line_index().line_byte_range("", u32::MAX), None);

    let eof_span = Span::new(empty_id, BytePos(0), BytePos(0));
    assert_eq!(map.slice(eof_span), Some(""));
    assert_eq!(map.slice_clamped(eof_span), "");

    let oob_span = Span::new(empty_id, BytePos(10), BytePos(u32::MAX));
    assert_eq!(map.slice(oob_span), None);
    assert_eq!(map.slice_clamped(oob_span), "");
}

#[test]
fn multibyte_utf8_mid_codepoint_offsets_clamp_or_reject_cleanly() {
    let mut map = SourceMap::new();
    // 2-byte 'é' (0..2), 3-byte '界' (2..5), 4-byte '🦀' (5..9), newline (9..10), "ok" (10..12)
    let text = "é界🦀\nok";
    let fid = map.add_file_raw("utf8.zed", text).expect("add utf8 file");
    let file = map.get(fid).expect("utf8 file exists");

    // Exact char boundaries produce exact 1-based Unicode scalar columns.
    assert_eq!(file.line_col(BytePos(0)), LineCol { line: 1, col: 1 });
    assert_eq!(file.line_col(BytePos(2)), LineCol { line: 1, col: 2 });
    assert_eq!(file.line_col(BytePos(5)), LineCol { line: 1, col: 3 });
    assert_eq!(file.line_col(BytePos(9)), LineCol { line: 1, col: 4 });
    assert_eq!(file.line_col(BytePos(10)), LineCol { line: 2, col: 1 });
    assert_eq!(file.line_col(BytePos(12)), LineCol { line: 2, col: 3 });

    // Mid-codepoint offsets never panic and clamp down to the owning char boundary.
    assert_eq!(file.line_col(BytePos(1)), LineCol { line: 1, col: 1 });
    assert_eq!(file.line_col(BytePos(3)), LineCol { line: 1, col: 2 });
    assert_eq!(file.line_col(BytePos(4)), LineCol { line: 1, col: 2 });
    assert_eq!(file.line_col(BytePos(6)), LineCol { line: 1, col: 3 });
    assert_eq!(file.line_col(BytePos(8)), LineCol { line: 1, col: 3 });

    // Strict `slice` rejects mid-codepoint offsets; `slice_clamped` widens safely.
    let mid_span = Span::new(fid, BytePos(1), BytePos(7));
    assert_eq!(map.slice(mid_span), None);
    assert_eq!(map.slice_clamped(mid_span), "é界🦀");

    // Inverted span is rejected by `slice` and yields empty slice in `slice_clamped`.
    let inverted = Span {
        file: fid,
        start: BytePos(9),
        end: BytePos(2),
    };
    assert_eq!(map.slice(inverted), None);
    assert_eq!(map.slice_clamped(inverted), "");

    // Boundary helpers across every byte index including > len.
    for b in 0..=(text.len() + 3) {
        let fl = floor_char_boundary(text, b);
        let ce = ceil_char_boundary(text, b);
        assert!(text.is_char_boundary(fl));
        assert!(text.is_char_boundary(ce));
        assert!(fl <= ce);
    }
}

#[test]
fn line_index_utf8_across_multiple_128_byte_blocks() {
    // 4-byte emoji repeated 100 times (400 bytes, spanning 4 blocks of 128 bytes).
    let long_line = "🦀".repeat(100);
    let idx = LineIndex::new(&long_line);
    for scalar_idx in [0usize, 31, 32, 33, 63, 64, 99, 100] {
        let byte_off = (scalar_idx * 4) as u32;
        assert_eq!(
            idx.line_col(BytePos(byte_off)),
            LineCol {
                line: 1,
                col: (scalar_idx + 1) as u32,
            }
        );
    }
}
