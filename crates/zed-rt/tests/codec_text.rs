//! Exhaustive unit, chunk-invariance, WHATWG maximal-subpart, RFC-4180 CSV,
//! canonical escaping, and zero-leak `RtHeap` tests for `R5-01b/text-codecs`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::{
    CsvConfig, CsvHeaderSchema, CsvStreamDecoder, DelimitedTextDecoder, Endian,
    EscapedStreamDecoder, InvalidMode, LinesStreamDecoder, NewlineMode, OwnedLine,
    RawLinesStreamDecoder, RtHeap, TextCodecError, TextPosition, Utf8StreamDecoder,
    Utf16StreamDecoder, Utf32StreamDecoder, builtin_atom, decode_csv, decode_csv_heap,
    decode_csv_with_headers, decode_escaped, decode_lines_heap, decode_lines_slice,
    decode_raw_lines_slice, decode_text_delimited_slice, decode_utf8, decode_utf16,
    decode_utf16_units, decode_utf32, encode_csv, encode_csv_row, encode_csv_with_header,
    encode_escaped, encode_lines, encode_raw_lines, encode_text_delimited, encode_utf8,
    encode_utf16, encode_utf16_units, encode_utf32, needs_escape, utf8_resync_index,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn text_error_positions_rebasing_display_and_atom_words() {
    let p = TextPosition::start(10);
    assert_eq!(
        p,
        TextPosition {
            byte_offset: 10,
            line: 1,
            col: 1
        }
    );
    let e_bad = TextCodecError::BadEncoding {
        pos: p,
        layer: "utf8Text",
        why: "stray",
    };
    let e_csv = TextCodecError::MalformedCsv {
        pos: p,
        layer: "csv",
        why: "quote",
    };
    let e_esc = TextCodecError::InvalidEscape {
        pos: p,
        layer: "escaped",
        why: "bad",
    };
    let e_bud = TextCodecError::BudgetExceeded {
        pos: p,
        layer: "lines",
        requested: 99,
    };
    let e_cfg = TextCodecError::InvalidConfig {
        layer: "csv",
        why: "same",
    };
    assert_eq!(e_bad.clone().rebase(5).base_offset(), 15);
    assert_eq!(e_csv.clone().rebase(5).base_offset(), 15);
    assert_eq!(e_esc.clone().rebase(5).base_offset(), 15);
    assert_eq!(e_bud.clone().rebase(5).base_offset(), 15);
    assert_eq!(e_cfg.clone().rebase(5).base_offset(), 0);
    assert_eq!(e_bad.layer(), "utf8Text");
    assert_eq!(e_csv.layer(), "csv");
    assert_eq!(e_esc.layer(), "escaped");
    assert_eq!(e_bud.layer(), "lines");
    assert_eq!(e_cfg.layer(), "csv");
    assert!(e_bad.to_string().contains("bad encoding at byte 10"));
    assert!(e_csv.to_string().contains("malformed CSV at byte 10"));
    assert!(e_esc.to_string().contains("invalid escape at byte 10"));
    assert!(e_bud.to_string().contains("budget exceeded at byte 10"));
    assert!(e_cfg.to_string().contains("invalid config: same"));
    assert_eq!(
        e_bad
            .to_atom_word(builtin_atom::CONTRACT_MISMATCH)
            .as_atom(),
        Some(builtin_atom::CONTRACT_MISMATCH)
    );
    assert!(e_cfg.source().is_none());
}

#[test]
fn utf8_strict_replace_whatwg_maximal_subpart_and_chunk_invariance() -> TestRes {
    let sample = "hello\r\ncafé\n東京\r🦀😀";
    let mut wire = Vec::new();
    encode_utf8(sample, &mut wire);
    let mut whole = String::new();
    assert_eq!(
        decode_utf8(&wire, InvalidMode::Strict, 7, None, &mut whole)?,
        wire.len()
    );
    assert_eq!(whole, sample);

    // Chunk-boundary invariance across 1, 2, 3, 5, and full chunks (`pending_bytes <= 3`).
    for chunk_sz in [1usize, 2, 3, 5, wire.len()] {
        let mut dec = Utf8StreamDecoder::new(InvalidMode::Strict, 7);
        let mut got = String::new();
        for ch in wire.chunks(chunk_sz) {
            dec.push_chunk(ch, None, &mut got)?;
            assert!(dec.pending_bytes() <= 3);
        }
        dec.finish(None, &mut got)?;
        assert_eq!(dec.pending_bytes(), 0);
        assert_eq!(got, sample);
    }

    // Strict error categories with exact base-byte / line / col positions.
    let bad_cases: &[(&[u8], u64, u64, u64)] = &[
        (b"a\n\x80z", 12, 2, 1),          // stray continuation
        (b"ab\xC0\xAF", 12, 1, 3),        // 2-byte overlong
        (b"a\r\n\xE0\x80\xAF", 13, 2, 1), // 3-byte overlong
        (b"\xED\xA0\x80", 10, 1, 1),      // UTF-16 surrogate
        (b"\xF0\x80\x80\x80", 10, 1, 1),  // 4-byte overlong
        (b"\xF4\x90\x80\x80", 10, 1, 1),  // > U+10FFFF
        (b"\xF5\x80\x80\x80", 10, 1, 1),  // lead > 0xF4
        (b"\xF0\x90\x80A", 10, 1, 1),     // truncated before ASCII
        (b"ok\xE2\x82", 12, 1, 3),        // truncated at EOF
    ];
    for &(bytes, exp_off, exp_line, exp_col) in bad_cases {
        let mut out = String::new();
        let err = decode_utf8(bytes, InvalidMode::Strict, 10, None, &mut out).unwrap_err();
        assert!(out.is_empty());
        assert_eq!(
            err.pos(),
            Some(TextPosition {
                byte_offset: exp_off,
                line: exp_line,
                col: exp_col
            }),
            "wrong position for {bytes:?}: {err}"
        );
        // 1-byte streaming produces the exact same error position!
        let mut dec = Utf8StreamDecoder::new(InvalidMode::Strict, 10);
        let mut s = String::new();
        let mut got_err = None;
        for ch in bytes.chunks(1) {
            if let Err(e) = dec.push_chunk(ch, None, &mut s) {
                got_err = Some(e);
                break;
            }
        }
        if got_err.is_none() {
            got_err = dec.finish(None, &mut s).err();
        }
        assert_eq!(got_err, Some(err));
        assert!(dec.push_chunk(b"x", None, &mut s).is_err());
        assert!(dec.finish(None, &mut s).is_err());
    }

    // Resync skips continuation bytes to next non-continuation byte.
    assert_eq!(utf8_resync_index(b"\xE0\x80\xAFX", 0), 3);
    assert_eq!(utf8_resync_index(b"\x80\x81", 0), 2);
    assert_eq!(utf8_resync_index(b"abc", 9), 3);

    // WHATWG maximal-subpart U+FFFD replacement + chunk invariance!
    let whatwg_cases: &[(&[u8], &str)] = &[
        (b"\xE0\x80\xAF", "\u{FFFD}\u{FFFD}\u{FFFD}"),
        (b"\xED\xA0\x80", "\u{FFFD}\u{FFFD}\u{FFFD}"),
        (b"\xF0\x90\x80A", "\u{FFFD}A"),
        (b"\xF4\x90\x80\x80", "\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}"),
        (b"hi\xC2", "hi\u{FFFD}"),
        (b"a\xF0\x90\x80", "a\u{FFFD}"),
        (b"\x80a\xF5b", "\u{FFFD}a\u{FFFD}b"),
    ];
    for &(bytes, want) in whatwg_cases {
        let mut out = String::new();
        decode_utf8(bytes, InvalidMode::Replace, 0, None, &mut out)?;
        assert_eq!(out, want, "WHATWG mismatch for {bytes:?}");
        for chunk_sz in [1usize, 2, 3] {
            let mut dec = Utf8StreamDecoder::new(InvalidMode::Replace, 0);
            let mut stream_out = String::new();
            for ch in bytes.chunks(chunk_sz) {
                dec.push_chunk(ch, None, &mut stream_out)?;
            }
            dec.finish(None, &mut stream_out)?;
            assert_eq!(stream_out, want);
        }
    }

    // Tight RtHeap memory budget rejects before allocating.
    let tight = RtHeap::with_memory_limit(2);
    let mut s = String::new();
    assert!(matches!(
        decode_utf8(b"abcdef", InvalidMode::Strict, 0, Some(&tight), &mut s),
        Err(TextCodecError::BudgetExceeded {
            layer: "utf8Text",
            ..
        })
    ));
    Ok(())
}

#[test]
fn utf16_utf32_and_utf16_units_strict_replace_and_streaming() -> TestRes {
    let sample = "A\r\nβ€𝄞😀";
    for endian in [Endian::Big, Endian::Little] {
        let mut w16 = Vec::new();
        encode_utf16(sample, endian, &mut w16);
        let mut d16 = String::new();
        decode_utf16(&w16, endian, InvalidMode::Strict, 4, None, &mut d16)?;
        assert_eq!(d16, sample);
        for chunk_sz in [1usize, 2, 3, 5, w16.len()] {
            let mut dec = Utf16StreamDecoder::new(endian, InvalidMode::Strict, 4);
            let mut got = String::new();
            for ch in w16.chunks(chunk_sz) {
                dec.push_chunk(ch, None, &mut got)?;
                assert!(dec.pending_bytes() <= 3);
            }
            dec.finish(None, &mut got)?;
            assert_eq!(dec.pending_bytes(), 0);
            assert_eq!(got, sample);
        }

        let mut w32 = Vec::new();
        encode_utf32(sample, endian, &mut w32);
        let mut d32 = String::new();
        decode_utf32(&w32, endian, InvalidMode::Strict, 8, None, &mut d32)?;
        assert_eq!(d32, sample);
        for chunk_sz in [1usize, 2, 3, 5, w32.len()] {
            let mut dec = Utf32StreamDecoder::new(endian, InvalidMode::Strict, 8);
            let mut got = String::new();
            for ch in w32.chunks(chunk_sz) {
                dec.push_chunk(ch, None, &mut got)?;
                assert!(dec.pending_bytes() <= 3);
            }
            dec.finish(None, &mut got)?;
            assert_eq!(dec.pending_bytes(), 0);
            assert_eq!(got, sample);
        }
    }

    // UTF-16BE invalid cases: lone high + BMP, lone high at EOF, stray low, odd byte, high + odd.
    let u16_bad_hi_bmp = [0x00, 0x41, 0xD8, 0x00, 0x00, 0x42];
    let err = decode_utf16(
        &u16_bad_hi_bmp,
        Endian::Big,
        InvalidMode::Strict,
        10,
        None,
        &mut String::new(),
    )
    .unwrap_err();
    assert_eq!(
        err.pos(),
        Some(TextPosition {
            byte_offset: 12,
            line: 1,
            col: 2
        })
    );
    let mut rep = String::new();
    decode_utf16(
        &u16_bad_hi_bmp,
        Endian::Big,
        InvalidMode::Replace,
        0,
        None,
        &mut rep,
    )?;
    assert_eq!(rep, "A\u{FFFD}B");

    // Consecutive high surrogate + valid pair under Replace -> "\u{FFFD}😀".
    let hi_then_pair = [0xD8, 0x00, 0xD8, 0x3D, 0xDE, 0x00];
    let mut rep2 = String::new();
    decode_utf16(
        &hi_then_pair,
        Endian::Big,
        InvalidMode::Replace,
        0,
        None,
        &mut rep2,
    )?;
    assert_eq!(rep2, "\u{FFFD}😀");

    // Stray low surrogate, lone high at EOF, odd byte at EOF, high + odd byte at EOF.
    assert!(
        decode_utf16(
            &[0xDC, 0x00],
            Endian::Big,
            InvalidMode::Strict,
            0,
            None,
            &mut String::new()
        )
        .is_err()
    );
    let mut rep_low = String::new();
    decode_utf16(
        &[0xDC, 0x00, 0xD8, 0x00, 0x41],
        Endian::Big,
        InvalidMode::Replace,
        0,
        None,
        &mut rep_low,
    )?;
    assert_eq!(rep_low, "\u{FFFD}\u{FFFD}\u{FFFD}");
    assert!(
        decode_utf16(
            &[0xD8, 0x00],
            Endian::Big,
            InvalidMode::Strict,
            0,
            None,
            &mut String::new()
        )
        .is_err()
    );
    assert!(
        decode_utf16(
            &[0x00],
            Endian::Big,
            InvalidMode::Strict,
            0,
            None,
            &mut String::new()
        )
        .is_err()
    );
    let mut latch16 = Utf16StreamDecoder::new(Endian::Big, InvalidMode::Strict, 0);
    assert!(
        latch16
            .push_chunk(&[0xDC, 0x00], None, &mut String::new())
            .is_err()
    );
    assert!(
        latch16
            .push_chunk(&[0x00, 0x41], None, &mut String::new())
            .is_err()
    );
    assert!(latch16.finish(None, &mut String::new()).is_err());

    // UTF-32BE invalid cases: surrogate, > 0x10FFFF, truncated < 4 bytes.
    let u32_surr = [0x00, 0x00, 0xD8, 0x00];
    let u32_oor = [0x00, 0x11, 0x00, 0x00];
    let u32_trunc = [0x00, 0x00, 0x41];
    assert!(
        decode_utf32(
            &u32_surr,
            Endian::Big,
            InvalidMode::Strict,
            0,
            None,
            &mut String::new()
        )
        .is_err()
    );
    assert!(
        decode_utf32(
            &u32_oor,
            Endian::Big,
            InvalidMode::Strict,
            0,
            None,
            &mut String::new()
        )
        .is_err()
    );
    assert!(
        decode_utf32(
            &u32_trunc,
            Endian::Big,
            InvalidMode::Strict,
            0,
            None,
            &mut String::new()
        )
        .is_err()
    );
    let mut u32_rep = String::new();
    decode_utf32(
        &[0x00, 0x00, 0xD8, 0x00, 0x00, 0x11, 0x00, 0x00, 0x00, 0x41],
        Endian::Big,
        InvalidMode::Replace,
        0,
        None,
        &mut u32_rep,
    )?;
    assert_eq!(u32_rep, "\u{FFFD}\u{FFFD}\u{FFFD}");
    let mut latch32 = Utf32StreamDecoder::new(Endian::Big, InvalidMode::Strict, 0);
    assert!(
        latch32
            .push_chunk(&u32_surr, None, &mut String::new())
            .is_err()
    );
    assert!(
        latch32
            .push_chunk(&[0, 0, 0, 65], None, &mut String::new())
            .is_err()
    );
    assert!(latch32.finish(None, &mut String::new()).is_err());

    // utf16Units round-trip + strict/replace lone surrogates + budget.
    let mut units = Vec::new();
    encode_utf16_units(sample, &mut units);
    let mut back = String::new();
    decode_utf16_units(&units, InvalidMode::Strict, 3, None, &mut back)?;
    assert_eq!(back, sample);
    assert_eq!(
        decode_utf16_units(
            &[0x0041, 0xD800],
            InvalidMode::Strict,
            3,
            None,
            &mut String::new()
        )
        .unwrap_err()
        .base_offset(),
        4
    );
    assert_eq!(
        decode_utf16_units(&[0xDC00], InvalidMode::Strict, 5, None, &mut String::new())
            .unwrap_err()
            .base_offset(),
        5
    );
    let mut u_rep = String::new();
    decode_utf16_units(
        &[0xD800, 0x0041, 0xDC00],
        InvalidMode::Replace,
        0,
        None,
        &mut u_rep,
    )?;
    assert_eq!(u_rep, "\u{FFFD}A\u{FFFD}");
    Ok(())
}

#[test]
fn lines_raw_lines_and_text_delimited_non_blocking_cr_and_streaming() -> TestRes {
    // Empty input yields 0 lines/items.
    assert_eq!(decode_lines_slice("", 0).count(), 0);
    assert_eq!(decode_raw_lines_slice("", 0).count(), 0);
    assert_eq!(decode_text_delimited_slice("", '|', 0).count(), 0);

    // Non-blocking `\r`: emits immediately on `\r` before next chunk arrives;
    // `\r` + `\n` yields 1 break, while `\r` + `\r` yields 2 breaks!
    let mut ldec = LinesStreamDecoder::new(10, 64);
    let mut out = Vec::new();
    assert_eq!(ldec.push_chunk("alpha\r", None, &mut out)?, 1);
    assert_eq!(
        out,
        vec![OwnedLine {
            base_offset: 10,
            line: 1,
            text: "alpha".into()
        }]
    );
    assert_eq!(ldec.push_chunk("\nbeta\r", None, &mut out)?, 1);
    assert_eq!(
        out[1],
        OwnedLine {
            base_offset: 17,
            line: 2,
            text: "beta".into()
        }
    );
    assert_eq!(ldec.push_chunk("\rgamma", None, &mut out)?, 1);
    assert_eq!(
        out[2],
        OwnedLine {
            base_offset: 22,
            line: 3,
            text: String::new()
        }
    );
    assert_eq!(ldec.finish(&mut out)?, 1);
    assert_eq!(
        out[3],
        OwnedLine {
            base_offset: 23,
            line: 4,
            text: "gamma".into()
        }
    );
    // Exact parity with zero-copy `decode_lines_slice`:
    let full = "alpha\r\nbeta\r\rgamma";
    let slices: Vec<OwnedLine> = decode_lines_slice(full, 10)
        .map(|s| OwnedLine {
            base_offset: s.base_offset,
            line: s.line,
            text: s.text.to_owned(),
        })
        .collect();
    assert_eq!(out, slices);

    // Chunk-boundary invariance for lines across mixed terminators & UTF-8.
    let mixed = "\nline1\r\nline2\r\rline3\r\n日本語";
    let expected_lines: Vec<OwnedLine> = decode_lines_slice(mixed, 3)
        .map(|s| OwnedLine {
            base_offset: s.base_offset,
            line: s.line,
            text: s.text.to_owned(),
        })
        .collect();
    for step in [1usize, 2, 5, mixed.chars().count()] {
        let mut d = LinesStreamDecoder::new(3, 128);
        let mut got = Vec::new();
        let chars: Vec<char> = mixed.chars().collect();
        for chs in chars.chunks(step) {
            let chunk: String = chs.iter().collect();
            d.push_chunk(&chunk, None, &mut got)?;
        }
        d.finish(&mut got)?;
        assert_eq!(got, expected_lines);
    }

    // Strict `encode_lines` LF & CRLF round-trips + forbidden CR/LF rejection.
    for mode in [NewlineMode::Lf, NewlineMode::Crlf] {
        let mut enc = String::new();
        encode_lines(&["", "one", "two"], mode, &mut enc)?;
        let dec: Vec<&str> = decode_lines_slice(&enc, 0).map(|s| s.text).collect();
        assert_eq!(dec, vec!["", "one", "two"]);
    }
    assert!(encode_lines(&["ok", "bad\nline"], NewlineMode::Lf, &mut String::new()).is_err());
    assert!(encode_lines(&["bad\rline"], NewlineMode::Crlf, &mut String::new()).is_err());

    // `rawLines`: preserves `\r` verbatim, splits strictly on `\n`, rejects embedded `\n`.
    let mut raw_enc = String::new();
    encode_raw_lines(&["a\r", "b\rc", ""], &mut raw_enc)?;
    let raw_slices: Vec<OwnedLine> = decode_raw_lines_slice(&raw_enc, 5)
        .map(|s| OwnedLine {
            base_offset: s.base_offset,
            line: s.line,
            text: s.text.to_owned(),
        })
        .collect();
    assert_eq!(
        raw_slices
            .iter()
            .map(|l| l.text.as_str())
            .collect::<Vec<_>>(),
        vec!["a\r", "b\rc", ""]
    );
    let mut rdec = RawLinesStreamDecoder::new(5, 64);
    let mut rgot = Vec::new();
    for ch in raw_enc.chars() {
        let mut s = [0u8; 4];
        rdec.push_chunk(ch.encode_utf8(&mut s), None, &mut rgot)?;
    }
    rdec.finish(&mut rgot)?;
    assert_eq!(rgot, raw_slices);
    assert!(encode_raw_lines(&["ok\r", "bad\n"], &mut String::new()).is_err());

    // `textDelimited` with multi-byte Unicode scalar delimiter `'§'`.
    let mut d_enc = String::new();
    encode_text_delimited(&["first", "", "日本語"], '§', &mut d_enc)?;
    let d_slices: Vec<OwnedLine> = decode_text_delimited_slice(&d_enc, '§', 2)
        .map(|s| OwnedLine {
            base_offset: s.base_offset,
            line: s.line,
            text: s.text.to_owned(),
        })
        .collect();
    assert_eq!(
        d_slices.iter().map(|l| l.text.as_str()).collect::<Vec<_>>(),
        vec!["first", "", "日本語"]
    );
    let mut ddec = DelimitedTextDecoder::new('§', 2, 64);
    let mut dgot = Vec::new();
    for ch in d_enc.chars() {
        let mut s = [0u8; 4];
        ddec.push_chunk(ch.encode_utf8(&mut s), None, &mut dgot)?;
    }
    ddec.finish(&mut dgot)?;
    assert_eq!(dgot, d_slices);
    assert!(encode_text_delimited(&["bad§item"], '§', &mut String::new()).is_err());

    // Anti-OOM max_line_bytes + RtHeap budget + latching on LinesStreamDecoder & DelimitedTextDecoder.
    let mut oom_l = LinesStreamDecoder::new(0, 3);
    assert!(oom_l.push_chunk("abcd", None, &mut Vec::new()).is_err());
    assert!(oom_l.push_chunk("a", None, &mut Vec::new()).is_err());
    assert!(oom_l.finish(&mut Vec::new()).is_err());
    let tight = RtHeap::with_memory_limit(2);
    let mut bud_l = LinesStreamDecoder::new(0, 64);
    assert!(
        bud_l
            .push_chunk("abcd", Some(&tight), &mut Vec::new())
            .is_err()
    );
    let mut oom_d = DelimitedTextDecoder::new('|', 0, 3);
    assert!(oom_d.push_chunk("abcd", None, &mut Vec::new()).is_err());
    assert!(oom_d.push_chunk("a", None, &mut Vec::new()).is_err());
    assert!(oom_d.finish(&mut Vec::new()).is_err());
    let mut bud_d = DelimitedTextDecoder::new('|', 0, 64);
    assert!(
        bud_d
            .push_chunk("abcd", Some(&tight), &mut Vec::new())
            .is_err()
    );
    let mut tail_d = DelimitedTextDecoder::new('|', 0, 64);
    let mut tail_out = Vec::new();
    tail_d.push_chunk("no_delim", None, &mut tail_out)?;
    assert_eq!(tail_d.finish(&mut tail_out)?, 1);
    assert_eq!(tail_out[0].text, "no_delim");
    Ok(())
}

#[test]
fn csv_rfc4180_roundtrip_headers_streaming_and_errors() -> TestRes {
    let cfg = CsvConfig::default();
    let rows_in: &[&[&str]] = &[
        &[""],
        &["", ""],
        &["plain", "a,b", "c\"d", "e\nf", "g\r\nh", "日本語"],
        &["tail", ""],
    ];
    let mut wire = String::new();
    encode_csv(rows_in, &cfg, &mut wire)?;
    let mut decoded = Vec::new();
    decode_csv(&wire, &cfg, 0, None, &mut decoded)?;
    let got_fields: Vec<Vec<&str>> = decoded
        .iter()
        .map(|r| r.fields.iter().map(String::as_str).collect())
        .collect();
    let exp_fields: Vec<Vec<&str>> = rows_in.iter().map(|r| r.to_vec()).collect();
    assert_eq!(got_fields, exp_fields);

    // Chunk-boundary invariance across 1, 2, 5, and full char chunks.
    let chars: Vec<char> = wire.chars().collect();
    for step in [1usize, 2, 5, chars.len()] {
        let mut cdec = CsvStreamDecoder::new(cfg, 0)?;
        let mut rows = Vec::new();
        for chs in chars.chunks(step) {
            let chunk: String = chs.iter().collect();
            cdec.push_chunk(&chunk, None, &mut rows)?;
        }
        cdec.finish(&mut rows)?;
        assert_eq!(rows, decoded);
    }

    // Edge cases: empty input -> 0 rows, blank line `\r\n`, trailing comma without newline, `\r\r`.
    let mut empty_rows = Vec::new();
    decode_csv("", &cfg, 0, None, &mut empty_rows)?;
    assert!(empty_rows.is_empty());
    let mut edge_rows = Vec::new();
    decode_csv(",a,\r\r\"b\"", &cfg, 0, None, &mut edge_rows)?;
    assert_eq!(edge_rows.len(), 3);
    assert_eq!(edge_rows[0].fields, vec!["", "a", ""]);
    assert_eq!(edge_rows[1].fields, vec![""]);
    assert_eq!(edge_rows[2].fields, vec!["b"]);
    let mut trailing_sep = Vec::new();
    decode_csv("a,b,", &cfg, 0, None, &mut trailing_sep)?;
    assert_eq!(trailing_sep[0].fields, vec!["a", "b", ""]);

    // Header schema validation (`T::names`).
    let schema = CsvHeaderSchema {
        expected_names: &["id", "name"],
    };
    let mut hdr_wire = String::new();
    encode_csv_with_header(
        &schema,
        &[&["1", "alice"], &["2", "bob,jr"]],
        &cfg,
        &mut hdr_wire,
    )?;
    let mut data_rows = Vec::new();
    assert_eq!(
        decode_csv_with_headers(&hdr_wire, &schema, &cfg, 0, None, &mut data_rows)?,
        2
    );
    assert_eq!(data_rows[1].fields, vec!["2", "bob,jr"]);
    assert!(encode_csv_with_header(&schema, &[&["only_one"]], &cfg, &mut String::new()).is_err());
    assert!(
        decode_csv_with_headers(
            "",
            &CsvHeaderSchema {
                expected_names: &[]
            },
            &cfg,
            0,
            None,
            &mut Vec::new()
        )
        .is_err()
    );
    assert!(decode_csv_with_headers("", &schema, &cfg, 0, None, &mut Vec::new()).is_err());
    assert!(decode_csv_with_headers("id\n1\n", &schema, &cfg, 0, None, &mut Vec::new()).is_err());
    assert!(
        decode_csv_with_headers("id,wrong\n1,a\n", &schema, &cfg, 0, None, &mut Vec::new())
            .is_err()
    );
    assert!(
        decode_csv_with_headers(
            "id,name\n1,a,extra\n",
            &schema,
            &cfg,
            0,
            None,
            &mut Vec::new()
        )
        .is_err()
    );

    // Strict malformed CSV errors with exact `(byte_offset, line, col)` + latching.
    let e_unquoted = decode_csv("a,b\"c\n", &cfg, 10, None, &mut Vec::new()).unwrap_err();
    assert_eq!(
        e_unquoted.pos(),
        Some(TextPosition {
            byte_offset: 13,
            line: 1,
            col: 4
        })
    );
    let e_after_q = decode_csv("\"ok\"bad\n", &cfg, 0, None, &mut Vec::new()).unwrap_err();
    assert_eq!(
        e_after_q.pos(),
        Some(TextPosition {
            byte_offset: 4,
            line: 1,
            col: 5
        })
    );
    let e_unterm = decode_csv("a,b\n\"open\nstill", &cfg, 0, None, &mut Vec::new()).unwrap_err();
    assert_eq!(
        e_unterm.pos(),
        Some(TextPosition {
            byte_offset: 4,
            line: 2,
            col: 1
        })
    );

    // Invalid configs, empty row encode, anti-OOM limits, and latching.
    let bad_quote_cfg = CsvConfig { quote: '\r', ..cfg };
    let bad_fields_cfg = CsvConfig {
        max_fields: 0,
        ..cfg
    };
    assert!(encode_csv_row(&[], &cfg, &mut String::new()).is_err());
    assert!(encode_csv(&[&["a"]], &bad_quote_cfg, &mut String::new()).is_err());
    assert!(encode_csv(&[&[]], &cfg, &mut String::new()).is_err());
    assert!(
        encode_csv_with_header(&schema, &[&["1", "a"]], &bad_quote_cfg, &mut String::new())
            .is_err()
    );
    assert!(
        encode_csv_with_header(
            &CsvHeaderSchema {
                expected_names: &[]
            },
            &[],
            &cfg,
            &mut String::new()
        )
        .is_err()
    );
    assert!(decode_csv("a\n", &bad_quote_cfg, 0, None, &mut Vec::new()).is_err());
    assert!(decode_csv_with_headers("\"unterm", &schema, &cfg, 0, None, &mut Vec::new()).is_err());
    assert!(
        CsvConfig {
            separator: '"',
            ..cfg
        }
        .validate()
        .is_err()
    );
    assert!(
        CsvConfig {
            separator: '\n',
            ..cfg
        }
        .validate()
        .is_err()
    );
    assert!(
        CsvConfig {
            max_record_bytes: 0,
            ..cfg
        }
        .validate()
        .is_err()
    );
    assert!(bad_fields_cfg.validate().is_err());
    let small_rec = CsvConfig {
        max_record_bytes: 4,
        ..cfg
    };
    let mut c_oom = CsvStreamDecoder::new(small_rec, 0)?;
    assert!(c_oom.push_chunk("abcdef", None, &mut Vec::new()).is_err());
    assert!(c_oom.push_chunk("x", None, &mut Vec::new()).is_err());
    assert!(c_oom.finish(&mut Vec::new()).is_err());
    let tiny_rec = CsvConfig {
        max_record_bytes: 1,
        ..cfg
    };
    assert!(decode_csv("😀\n", &tiny_rec, 0, None, &mut Vec::new()).is_err());
    assert!(decode_csv("\"ab\"\n", &tiny_rec, 0, None, &mut Vec::new()).is_err());
    assert!(decode_csv("\"a\"\"\"\n", &tiny_rec, 0, None, &mut Vec::new()).is_err());
    let one_field = CsvConfig {
        max_fields: 1,
        ..cfg
    };
    assert!(decode_csv("a,b\n", &one_field, 0, None, &mut Vec::new()).is_err());
    assert!(decode_csv("a,b", &one_field, 0, None, &mut Vec::new()).is_err());
    assert!(decode_csv(",,\n", &one_field, 0, None, &mut Vec::new()).is_err());
    assert!(decode_csv(",\n", &one_field, 0, None, &mut Vec::new()).is_err());
    assert!(decode_csv("\"a\",\"b\"\n", &one_field, 0, None, &mut Vec::new()).is_err());
    let small_fields = CsvConfig {
        max_fields: 2,
        ..cfg
    };
    assert!(decode_csv("a,b,c\n", &small_fields, 0, None, &mut Vec::new()).is_err());
    let tight = RtHeap::with_memory_limit(2);
    assert!(decode_csv("abcdef\n", &cfg, 0, Some(&tight), &mut Vec::new()).is_err());
    Ok(())
}

#[test]
fn canonical_escaped_bijection_streaming_and_strict_rejections() -> TestRes {
    assert!(needs_escape('\\'));
    assert!(needs_escape('\n'));
    assert!(needs_escape('\0'));
    assert!(needs_escape('\x1b'));
    assert!(needs_escape('\x7f'));
    assert!(needs_escape('\u{0085}'));
    assert!(needs_escape('\u{202e}'));
    assert!(needs_escape('\u{2066}'));
    assert!(needs_escape('\u{fdd0}'));
    assert!(needs_escape('\u{1fffe}'));
    assert!(!needs_escape('A'));
    assert!(!needs_escape('🦀'));

    let raw =
        "ok \\ \n \r \t \0 \x1b \x7f \u{0085} \u{202e} \u{2066} \u{fdd0} \u{1fffe} \u{10ffff} 🦀";
    let mut enc = String::new();
    encode_escaped(raw, &mut enc);
    assert_eq!(
        enc,
        "ok \\\\ \\n \\r \\t \\0 \\u{001b} \\u{007f} \\u{0085} \\u{202e} \\u{2066} \\u{fdd0} \\u{1fffe} \\u{10ffff} 🦀"
    );
    let mut dec = String::new();
    decode_escaped(&enc, 5, None, &mut dec)?;
    assert_eq!(dec, raw);
    // Bijection round-trip: encode(decode(e)) == e!
    let mut re_enc = String::new();
    encode_escaped(&dec, &mut re_enc);
    assert_eq!(re_enc, enc);

    // Chunk-boundary invariance across 1, 2, 5, full char splits.
    let chars: Vec<char> = enc.chars().collect();
    for step in [1usize, 2, 5, chars.len()] {
        let mut edec = EscapedStreamDecoder::new(5);
        let mut got = String::new();
        for chs in chars.chunks(step) {
            let chunk: String = chs.iter().collect();
            edec.push_chunk(&chunk, None, &mut got)?;
        }
        edec.finish()?;
        assert_eq!(got, raw);
    }

    // Strict canonical rejections with exact positions.
    let bad_inputs: &[(&str, u64)] = &[
        ("ok\nbad", 2),        // raw unescaped control
        ("ok\\x", 2),          // unknown escape
        ("ok\\u001b", 2),      // missing '{'
        ("ok\\u{001B}", 2),    // uppercase non-canonical hex
        ("ok\\u{1b}", 2),      // < 4 digits
        ("ok\\u{0001b}", 2),   // leading zero with > 4 digits
        ("ok\\u{000001b}", 2), // > 6 digits
        ("ok\\u{d800}", 2),    // surrogate
        ("ok\\u{110000}", 2),  // > U+10FFFF
        ("ok\\u{000a}", 2),    // non-canonical shorthand
        ("ok\\u{0041}", 2),    // printable scalar escaped
        ("ok\\", 2),           // truncated trailing backslash
        ("ok\\u", 2),          // truncated after \u
        ("ok\\u{001", 2),      // truncated inside hex braces
    ];
    for &(bad, exp_off) in bad_inputs {
        let mut out = String::new();
        let err = decode_escaped(bad, 0, None, &mut out).unwrap_err();
        assert!(out.is_empty());
        assert_eq!(err.base_offset(), exp_off, "bad offset for {bad:?}: {err}");
    }
    let mut latch = EscapedStreamDecoder::new(0);
    assert!(latch.push_chunk("\\q", None, &mut String::new()).is_err());
    assert!(latch.push_chunk("ok", None, &mut String::new()).is_err());
    assert!(latch.finish().is_err());
    let tight = RtHeap::with_memory_limit(2);
    assert!(decode_escaped("abcdef", 0, Some(&tight), &mut String::new()).is_err());
    Ok(())
}

#[test]
fn heap_lines_and_csv_decoders_preserve_zero_leaks_on_success_and_budget_error() -> TestRes {
    let mut heap = RtHeap::new();
    let lines_arr = decode_lines_heap(&mut heap, "alpha\r\nbeta\ngamma", 0)?;
    let items = heap.inspect_array_items(lines_arr.as_ref(&heap)?)?;
    let mut got_lines = Vec::new();
    for item in items {
        got_lines.push(heap.inspect_rope_to_string(item)?);
    }
    assert_eq!(got_lines, vec!["alpha", "beta", "gamma"]);
    heap.release(lines_arr).map_err(|e| e.error)?;
    assert_eq!(heap.live_objects(), 0);

    let cfg = CsvConfig::rfc4180();
    let csv_arr = decode_csv_heap(&mut heap, "a,\"b,c\"\r\nd,e\r\n", &cfg, 0)?;
    let row_refs = heap.inspect_array_items(csv_arr.as_ref(&heap)?)?;
    let mut got_rows: Vec<Vec<String>> = Vec::new();
    for rref in row_refs {
        let frefs = heap.inspect_array_items(rref)?;
        let mut row = Vec::new();
        for fref in frefs {
            row.push(heap.inspect_rope_to_string(fref)?);
        }
        got_rows.push(row);
    }
    assert_eq!(got_rows, vec![vec!["a", "b,c"], vec!["d", "e"]]);
    heap.release(csv_arr).map_err(|e| e.error)?;
    assert_eq!(heap.live_objects(), 0);

    // Budget failures at every allocation point release all intermediates (`live_objects() == 0`).
    for limit in [0u64, 40, 80, 140, 220] {
        let mut th = RtHeap::with_memory_limit(limit);
        if let Ok(w) = decode_lines_heap(&mut th, "alpha\r\nbeta\ngamma", 0) {
            th.release(w).map_err(|e| e.error)?;
        }
        assert_eq!(th.live_objects(), 0, "lines leak at limit={limit}");

        if let Ok(w) = decode_csv_heap(&mut th, "a,\"b,c\"\r\nd,e\r\n", &cfg, 0) {
            th.release(w).map_err(|e| e.error)?;
        }
        assert_eq!(th.live_objects(), 0, "csv leak at limit={limit}");
    }
    Ok(())
}
