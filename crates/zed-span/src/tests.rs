//! Comprehensive unit tests for `zed-span`.

use std::borrow::Cow;

use crate::{
    BytePos, FileId, LineCol, LineIndex, SourceMap, Span, SpanError, ceil_char_boundary,
    floor_char_boundary, normalize_newlines,
};

#[test]
fn span_basics_and_merge() {
    let a = Span::new(FileId(0), BytePos(2), BytePos(5));
    let b = Span::new(FileId(0), BytePos(4), BytePos(9));
    let merged = a.merge(b);
    assert_eq!(merged, Span::new(FileId(0), BytePos(2), BytePos(9)));
    assert_eq!(merged.len(), 7);
    assert!(!merged.is_empty());
    assert!(!merged.is_synthetic());

    let clamped = Span::new(FileId(0), BytePos(10), BytePos(4));
    assert!(clamped.is_empty());
    assert_eq!(clamped.len(), 0);
    assert_eq!(FileId(2).index(), 2);
    assert!(!FileId(2).is_synthetic());
    assert!(FileId::SYNTHETIC.is_synthetic());
    assert_eq!(BytePos(5).as_usize(), 5);
    assert_eq!(a.merge(Span::new(FileId(1), BytePos(0), BytePos(3))), a);
    assert_eq!(b.merge(a), merged);
    assert!(Span::synthetic().is_synthetic());
    assert_eq!(Span::synthetic().file, FileId::SYNTHETIC);
    assert_eq!(LineCol { line: 2, col: 4 }.to_string(), "2:4");
}

#[test]
fn line_index_handles_empty_ascii_and_crlf() {
    let empty = LineIndex::new("");
    assert_eq!(empty.line_count(), 1);
    assert_eq!(empty.text_len(), 0);
    assert_eq!(empty.line_start(1), Some(BytePos(0)));
    assert_eq!(empty.line_start(0), None);
    assert_eq!(empty.line_start(2), None);
    assert_eq!(empty.line_col(BytePos(0)), LineCol { line: 1, col: 1 });
    assert_eq!(empty.line_col(BytePos(99)), LineCol { line: 1, col: 1 });
    assert_eq!(empty.line_byte_range("", 1), Some((0, 0)));
    assert_eq!(empty.line_byte_range("", 2), None);

    let src = "alpha\nbeta\r\ngamma";
    let idx = LineIndex::new(src);
    assert_eq!(idx.line_count(), 3);
    assert_eq!(idx.line_col(BytePos(0)), LineCol { line: 1, col: 1 });
    assert_eq!(idx.line_col(BytePos(5)), LineCol { line: 1, col: 6 });
    assert_eq!(idx.line_col(BytePos(6)), LineCol { line: 2, col: 1 });
    assert_eq!(idx.line_col(BytePos(12)), LineCol { line: 3, col: 1 });
    assert_eq!(idx.line_col(BytePos(17)), LineCol { line: 3, col: 6 });
    assert_eq!(idx.line_col(BytePos(500)), LineCol { line: 3, col: 6 });
    assert_eq!(idx.line_col_byte(BytePos(14)), LineCol { line: 3, col: 3 });
    assert_eq!(idx.line_byte_range(src, 1), Some((0, 5)));
    assert_eq!(idx.line_byte_range(src, 2), Some((6, 10)));
    assert_eq!(idx.line_byte_range(src, 3), Some((12, 17)));
    assert_eq!(idx.line_byte_range(src, 4), None);
}

#[test]
fn line_index_counts_utf8_scalar_columns_accurately() {
    // 2-byte (`α`=0..2, `β`=2..4), 3-byte (`漢`=4..7), 4-byte (`😀`=7..11), `\n`=11,
    // ASCII `a`=12, `λ`=13..15.
    let src = "αβ漢😀\naλ";
    let idx = LineIndex::new(src);
    assert_eq!(idx.line_count(), 2);

    // Exact char boundaries on line 1.
    assert_eq!(idx.line_col(BytePos(0)), LineCol { line: 1, col: 1 });
    assert_eq!(idx.line_col(BytePos(2)), LineCol { line: 1, col: 2 });
    assert_eq!(idx.line_col(BytePos(4)), LineCol { line: 1, col: 3 });
    assert_eq!(idx.line_col(BytePos(7)), LineCol { line: 1, col: 4 });
    assert_eq!(idx.line_col(BytePos(11)), LineCol { line: 1, col: 5 });

    // Mid-character byte offsets snap backward to the containing scalar's column.
    assert_eq!(idx.line_col(BytePos(1)), LineCol { line: 1, col: 1 });
    assert_eq!(idx.line_col(BytePos(3)), LineCol { line: 1, col: 2 });
    assert_eq!(idx.line_col(BytePos(5)), LineCol { line: 1, col: 3 });
    assert_eq!(idx.line_col(BytePos(6)), LineCol { line: 1, col: 3 });
    assert_eq!(idx.line_col(BytePos(8)), LineCol { line: 1, col: 4 });
    assert_eq!(idx.line_col(BytePos(9)), LineCol { line: 1, col: 4 });
    assert_eq!(idx.line_col(BytePos(10)), LineCol { line: 1, col: 4 });

    // Line 2 scalar columns vs raw byte columns.
    assert_eq!(idx.line_col(BytePos(12)), LineCol { line: 2, col: 1 });
    assert_eq!(idx.line_col(BytePos(13)), LineCol { line: 2, col: 2 });
    assert_eq!(idx.line_col(BytePos(14)), LineCol { line: 2, col: 2 });
    assert_eq!(idx.line_col(BytePos(15)), LineCol { line: 2, col: 3 });
    assert_eq!(idx.line_col_byte(BytePos(15)), LineCol { line: 2, col: 4 });
}

#[test]
fn normalize_newlines_is_zero_copy_for_lf_and_handles_crlf_and_cr() {
    let lf = "line1\nline2\nline3";
    let res = normalize_newlines(lf);
    assert!(matches!(res, Cow::Borrowed(_)));
    assert_eq!(res.as_ref(), lf);

    let mixed = "a\r\nb\rc\r\n";
    let norm = normalize_newlines(mixed);
    assert!(matches!(norm, Cow::Owned(_)));
    assert_eq!(norm.as_ref(), "a\nb\nc\n");

    let mut map = SourceMap::new();
    let owned_lf = String::from("hello\nworld\n");
    let orig_ptr = owned_lf.as_ptr();
    let id = map.add_file("lf.zed", owned_lf).unwrap();
    let file = map.get(id).unwrap();
    // Owned String moves straight into `SourceFile` with zero copy.
    assert_eq!(file.text().as_ptr(), orig_ptr);

    // `add_file` preserves exact raw bytes so diagnostic spans stay exact byte offsets
    // (`b` in `"a\r\nb\r\n"` remains at byte offset 3 -> line 2, col 1).
    let owned_crlf = String::from("a\r\nb\r\n");
    let crlf_ptr = owned_crlf.as_ptr();
    let id_crlf = map.add_file("crlf.zed", owned_crlf).unwrap();
    let file_crlf = map.get(id_crlf).unwrap();
    assert_eq!(file_crlf.text(), "a\r\nb\r\n");
    assert_eq!(file_crlf.text().as_ptr(), crlf_ptr);
    assert_eq!(file_crlf.line_count(), 3);
    assert_eq!(file_crlf.line_text(1), Some("a"));
    assert_eq!(file_crlf.line_text(2), Some("b"));
    assert_eq!(file_crlf.line_text(3), Some(""));
    assert_eq!(file_crlf.line_col(BytePos(3)), LineCol { line: 2, col: 1 });
    assert_eq!(
        file_crlf.slice(Span::new(id_crlf, BytePos(3), BytePos(4))),
        Some("b")
    );

    // Bare `\r` breaks lines identically in both `add_file` and `add_file_raw`.
    let id_cr = map.add_file("cr.zed", "a\rb\r\rc").unwrap();
    let file_cr = map.get(id_cr).unwrap();
    assert_eq!(file_cr.text(), "a\rb\r\rc");
    assert_eq!(file_cr.line_count(), 4);
    assert_eq!(file_cr.line_text(1), Some("a"));
    assert_eq!(file_cr.line_text(2), Some("b"));
    assert_eq!(file_cr.line_text(3), Some(""));
    assert_eq!(file_cr.line_text(4), Some("c"));
    assert_eq!(file_cr.line_col(BytePos(2)), LineCol { line: 2, col: 1 });
    assert_eq!(file_cr.line_col(BytePos(4)), LineCol { line: 3, col: 1 });
    assert_eq!(file_cr.line_col(BytePos(5)), LineCol { line: 4, col: 1 });

    let id_raw = map.add_file_raw("raw.zed", "a\r\nb\rc").unwrap();
    assert_eq!(map.get(id_raw).unwrap().text(), "a\r\nb\rc");
    assert_eq!(map.line_text(id_raw, 1), Some("a"));
    assert_eq!(map.line_text(id_raw, 2), Some("b"));
    assert_eq!(map.line_text(id_raw, 3), Some("c"));
    assert_eq!(
        map.line_col(id_raw, BytePos(5)),
        Some(LineCol { line: 3, col: 1 })
    );
}

#[test]
fn source_map_slices_and_char_boundary_safety() {
    let mut map = SourceMap::new();
    assert!(map.is_empty());
    assert_eq!(map.len(), 0);
    assert!(map.get(FileId::SYNTHETIC).is_none());
    assert!(map.get(FileId(0)).is_none());

    let f0 = map.add_file("utf8.zed", "let α = 😀;\nnext").unwrap();
    let f1 = map.add_file("empty.zed", "").unwrap();
    assert!(!map.is_empty());
    assert_eq!(map.len(), 2);
    assert_eq!(map.files().len(), 2);
    assert_eq!(map.file_name(f0), Some("utf8.zed"));
    assert_eq!(map.file_name(FileId::SYNTHETIC), None);

    let file0 = map.get(f0).unwrap();
    assert_eq!(file0.id(), f0);
    assert_eq!(file0.name(), "utf8.zed");
    assert_eq!(file0.len(), "let α = 😀;\nnext".len() as u32);
    assert!(!file0.is_empty());
    assert_eq!(file0.line_count(), 2);
    assert_eq!(file0.line_index().line_count(), 2);
    assert!(map.get(f1).unwrap().is_empty());

    // Exact valid UTF-8 slice (`α` is bytes 4..6, `😀` is bytes 9..13).
    let alpha = Span::new(f0, BytePos(4), BytePos(6));
    assert_eq!(map.slice(alpha), Some("α"));
    assert_eq!(map.slice_clamped(alpha), "α");
    assert_eq!(
        file0.span_lines(alpha),
        Some((LineCol { line: 1, col: 5 }, LineCol { line: 1, col: 6 }))
    );

    // Mid-UTF-8 byte offsets return `None` from `slice` and snap safely in `slice_clamped`.
    let mid_emoji = Span::new(f0, BytePos(10), BytePos(12));
    assert_eq!(map.slice(mid_emoji), None);
    assert_eq!(map.slice_clamped(mid_emoji), "😀");

    // Past-EOF spans never panic.
    let past_eof = Span::new(f0, BytePos(15), BytePos(999));
    assert_eq!(map.slice(past_eof), None);
    assert_eq!(map.slice_clamped(past_eof), "next");

    // Mismatched and synthetic file ids never panic.
    assert_eq!(file0.slice(Span::new(f1, BytePos(0), BytePos(1))), None);
    assert_eq!(
        file0.slice_clamped(Span::new(f1, BytePos(0), BytePos(1))),
        ""
    );
    assert_eq!(
        file0.span_lines(Span::new(f1, BytePos(0), BytePos(1))),
        None
    );
    assert_eq!(map.slice(Span::synthetic()), None);
    assert_eq!(map.slice_clamped(Span::synthetic()), "");
    assert_eq!(
        map.line_col(f0, BytePos(15)),
        Some(LineCol { line: 2, col: 1 })
    );
    assert_eq!(map.line_col(FileId::SYNTHETIC, BytePos(0)), None);
    assert_eq!(map.line_text(f0, 1), Some("let α = 😀;"));
    assert_eq!(map.line_text(f0, 2), Some("next"));
    assert_eq!(map.line_text(f0, 3), None);

    // Boundary helper direct tests and manually constructed inverted span safety.
    let s = "a😀b";
    assert_eq!(floor_char_boundary(s, 2), 1);
    assert_eq!(floor_char_boundary(s, 99), s.len());
    assert_eq!(ceil_char_boundary(s, 2), 5);
    assert_eq!(ceil_char_boundary(s, 99), s.len());

    let inverted = Span {
        file: f0,
        start: BytePos(8),
        end: BytePos(2),
    };
    assert_eq!(map.slice(inverted), None);
    assert_eq!(map.slice_clamped(inverted), "");
}

/// Brute-force reference oracle for exact 1-based UTF-8 scalar `(line, col)`,
/// recognizing `\r\n`, bare `\r`, and `\n` each as a single line break.
fn naive_line_col(src: &str, byte_offset: usize) -> LineCol {
    let snapped = floor_char_boundary(src, byte_offset);
    let bytes = src.as_bytes();
    let mut line = 1u32;
    let mut col = 1u32;
    for (idx, ch) in src[..snapped].char_indices() {
        if ch == '\n' || (ch == '\r' && bytes.get(idx + 1) != Some(&b'\n')) {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    LineCol { line, col }
}

#[test]
fn line_index_matches_naive_oracle_across_128_byte_block_boundaries() {
    let cases = [
        String::new(),
        "a".repeat(127) + "\n",
        "a".repeat(128) + "\n" + "b",
        // CRLF and bare CR straddling the exact 127..128 block boundary.
        "a".repeat(127) + "\r\nb",
        "a".repeat(127) + "\rb",
        "a".repeat(128) + "\r\nb",
        "\n".repeat(300),
        "\r".repeat(300),
        "\r\n".repeat(150),
        // 4-byte emoji straddling byte 127..131 across a block boundary, plus mixed line breaks.
        "x".repeat(126) + "😀αβ\r\n" + &"λ漢".repeat(70) + "\r" + &"z".repeat(128) + "\r\n",
    ];
    for src in &cases {
        let idx = LineIndex::new(src);
        for off in 0..=src.len() {
            assert_eq!(
                idx.line_col(BytePos(off as u32)),
                naive_line_col(src, off),
                "mismatch at byte offset {off} in len={} source",
                src.len()
            );
        }
    }
}

#[test]
fn span_error_displays_clear_messages() {
    let big = SpanError::FileTooLarge {
        name: "huge.zed".to_owned(),
        len: 5_000_000_000,
    };
    assert!(big.to_string().contains("huge.zed"));
    assert!(big.to_string().contains("5000000000"));
    assert!(big.to_string().contains(&(u32::MAX - 1).to_string()));
    assert!(!big.to_string().contains(&u32::MAX.to_string()));
    assert!(SpanError::TooManyFiles.to_string().contains("files"));

    // A1-12 / C1-12: `u32::MAX` is rejected so 1-based EOF column/line never saturate.
    assert!(crate::line_index::is_valid_source_len(
        (u32::MAX - 1) as usize
    ));
    assert!(!crate::line_index::is_valid_source_len(u32::MAX as usize));
    assert_eq!(LineIndex::try_new("a\rb\r\nc").unwrap().line_count(), 3);
}

#[test]
fn clamp_source_len_preserves_utf8_and_crlf_boundaries() {
    use crate::line_index::clamp_source_len;

    assert_eq!(clamp_source_len("abc", 10), 3);
    assert_eq!(clamp_source_len("abc", 3), 3);
    assert_eq!(clamp_source_len("abc", 2), 2);
    assert_eq!(clamp_source_len("abc", 0), 0);

    // Mid-UTF-8 scalar (2-byte `α` at 1..3, 4-byte `😀` at 3..7) snaps downward.
    let utf8 = "aα😀b";
    assert_eq!(clamp_source_len(utf8, 2), 1);
    assert_eq!(clamp_source_len(utf8, 3), 3);
    assert_eq!(clamp_source_len(utf8, 5), 3);
    assert_eq!(clamp_source_len(utf8, 6), 3);
    assert_eq!(clamp_source_len(utf8, 7), 7);

    // Never splits a `\r\n` pair; bare `\r` at boundary is kept intact.
    assert_eq!(clamp_source_len("a\r\nb", 2), 1);
    assert_eq!(clamp_source_len("a\r\nb", 3), 3);
    assert_eq!(clamp_source_len("\r\n", 1), 0);
    assert_eq!(clamp_source_len("a\rb", 2), 2);
}
