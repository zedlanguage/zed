//! Comprehensive unit, chunk-invariance, header-schema, heap-budget, and
//! error-position verification suite for `zed_rt::codec_text::tsv` (`R9-02c/data-formats`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::RtHeap;
use zed_rt::codec_text::{
    CsvHeaderSchema, NewlineMode, TextCodecError, TextPosition, TsvConfig, TsvMode, TsvRow,
    TsvStreamDecoder, decode_tsv, decode_tsv_heap, decode_tsv_strict_slice,
    decode_tsv_with_headers, encode_tsv, encode_tsv_row, encode_tsv_with_header, tsv_strict_fields,
};

type TestRes = Result<(), Box<dyn Error>>;

fn decode_chunked(
    input: &str,
    cfg: TsvConfig,
    base_offset: u64,
    chunk_size: usize,
) -> Result<Vec<TsvRow>, TextCodecError> {
    let mut dec = TsvStreamDecoder::new(cfg, base_offset)?;
    let mut out = Vec::new();
    let chars: Vec<char> = input.chars().collect();
    let mut idx = 0;
    while idx < chars.len() {
        let end = (idx + chunk_size).min(chars.len());
        let chunk: String = chars[idx..end].iter().collect();
        let _ = dec.push_chunk(&chunk, None, &mut out)?;
        idx = end;
    }
    let _ = dec.finish(&mut out)?;
    Ok(out)
}

#[test]
fn tsv_iana_strict_roundtrip_literal_quotes_and_forbidden_chars() -> TestRes {
    let cfg = TsvConfig::default();
    assert_eq!(cfg, TsvConfig::iana_strict());

    // Literal quotes `"` and backslashes `\` are ordinary data in IanaStrict mode!
    let rows: [&[&str]; 3] = [
        &["id", "quote\"inside", r"path\to\file"],
        &["1", "\"leading", "trailing\""],
        &["2", "", "café_🦀"],
    ];
    let mut encoded = String::new();
    encode_tsv(&rows, &cfg, &mut encoded)?;
    assert!(encoded.contains("quote\"inside\tpath\\to\\file\n"));

    let mut decoded = Vec::new();
    let n = decode_tsv(&encoded, &cfg, 100, None, &mut decoded)?;
    assert_eq!(n, 3);
    assert_eq!(decoded[0].base_offset, 100);
    assert_eq!(decoded[0].line, 1);
    assert_eq!(
        decoded[0].fields,
        vec!["id", "quote\"inside", r"path\to\file"]
    );
    assert_eq!(decoded[1].fields, vec!["1", "\"leading", "trailing\""]);
    assert_eq!(decoded[2].fields, vec!["2", "", "café_🦀"]);

    // Chunk-boundary invariance across chunk sizes 1..=7, CRLF, lone CR, and no final newline.
    let mixed = "a\t\"b\"\r\nc\td\re\tf";
    let mut whole = Vec::new();
    decode_tsv(mixed, &cfg, 10, None, &mut whole)?;
    assert_eq!(whole.len(), 3);
    assert_eq!(whole[0].fields, vec!["a", "\"b\""]);
    assert_eq!(whole[1].fields, vec!["c", "d"]);
    assert_eq!(whole[2].fields, vec!["e", "f"]);
    for cs in 1..=7 {
        let chunked = decode_chunked(mixed, cfg, 10, cs)?;
        assert_eq!(chunked, whole, "chunk_size={cs} diverged in IanaStrict");
    }

    // Strict mode MUST fail closed on embedded `\t`, `\n`, or `\r`.
    for (bad, want_col) in [("ok\tbad", 3), ("line1\nline2", 6), ("a\rb", 2)] {
        let mut buf = String::new();
        let err = encode_tsv_row(&["prefix", bad], &cfg, &mut buf);
        match err {
            Err(TextCodecError::BadEncoding { pos, layer, why }) => {
                assert_eq!(layer, "tsv");
                assert_eq!(pos.line, 2);
                assert_eq!(pos.col, want_col);
                assert!(
                    why.contains("#tsvForbiddenChar"),
                    "unexpected reason: {why}"
                );
            }
            other => return Err(format!("expected BadEncoding, got {other:?}").into()),
        }
    }
    Ok(())
}

#[test]
fn tsv_iana_escaped_bijective_roundtrip_chunk_splits_and_invalid_escapes() -> TestRes {
    let mut cfg = TsvConfig::iana_escaped();
    cfg.newline = NewlineMode::Crlf;

    let rows: [&[&str]; 3] = [
        &["k\t1", "line1\nline2", "cr\rhere", r"slash\end\"],
        &["\"quoted\"", "", "\\t\\n\\r\\\\", "emoji_🦀\t\n\r\\"],
        &["plain", "x", "y", "z"],
    ];
    let mut encoded = String::new();
    encode_tsv(&rows, &cfg, &mut encoded)?;

    let mut decoded = Vec::new();
    decode_tsv(&encoded, &cfg, 50, None, &mut decoded)?;
    assert_eq!(decoded.len(), 3);
    for (got, want) in decoded.iter().zip(rows.iter()) {
        assert_eq!(got.fields, *want);
    }

    // Chunk-boundary invariance including 1-char splits across `\t`, `\n`, `\r`, `\\`, and `\r\n`.
    for cs in [1, 2, 3, 5, 9] {
        let chunked = decode_chunked(&encoded, cfg, 50, cs)?;
        assert_eq!(chunked, decoded, "chunk_size={cs} diverged in IanaEscaped");
    }

    // Unknown escape `\x` reports exact backslash position.
    let mut out = Vec::new();
    let bad_esc = decode_tsv("ab\\xcd\n", &cfg, 10, None, &mut out);
    assert!(out.is_empty());
    match bad_esc {
        Err(TextCodecError::InvalidEscape { pos, layer, .. }) => {
            assert_eq!(layer, "tsv");
            assert_eq!(
                pos,
                TextPosition {
                    byte_offset: 12,
                    line: 1,
                    col: 3,
                }
            );
        }
        other => return Err(format!("expected InvalidEscape, got {other:?}").into()),
    }

    // Dangling trailing backslash at EOF reports exact backslash position.
    let eof_esc = decode_tsv("hello\\", &cfg, 20, None, &mut out);
    match eof_esc {
        Err(TextCodecError::InvalidEscape { pos, layer, .. }) => {
            assert_eq!(layer, "tsv");
            assert_eq!(pos.byte_offset, 25);
            assert_eq!(pos.line, 1);
            assert_eq!(pos.col, 6);
        }
        other => return Err(format!("expected EOF InvalidEscape, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn tsv_quoted_rfc4180_roundtrip_chunk_splits_and_malformed_errors() -> TestRes {
    let cfg = TsvConfig::quoted_rfc4180();
    let rows: [&[&str]; 3] = [
        &["a\tb", "say \"hi\"", "multi\nline"],
        &["plain", "", "cr\r\nlf"],
        &["single", "x", "y"],
    ];
    let mut encoded = String::new();
    encode_tsv(&rows, &cfg, &mut encoded)?;
    assert!(encoded.ends_with('\n'));
    assert!(!encoded.ends_with("\r\n"));

    let mut decoded = Vec::new();
    decode_tsv(&encoded, &cfg, 0, None, &mut decoded)?;
    assert_eq!(decoded.len(), 3);
    for (got, want) in decoded.iter().zip(rows.iter()) {
        assert_eq!(got.fields, *want);
    }
    for cs in [1, 2, 4, 7] {
        assert_eq!(decode_chunked(&encoded, cfg, 0, cs)?, decoded);
    }

    // Unterminated quote & trailing garbage after closing quote report layer = "tsv".
    let mut out = Vec::new();
    let unterm = decode_tsv("\"open\tfield", &cfg, 5, None, &mut out);
    assert!(matches!(
        unterm,
        Err(TextCodecError::MalformedCsv {
            pos: TextPosition {
                byte_offset: 5,
                line: 1,
                col: 1,
            },
            layer: "tsv",
            ..
        })
    ));

    let bad_after = decode_tsv("\"ok\"junk\n", &cfg, 0, None, &mut out);
    assert!(matches!(
        bad_after,
        Err(TextCodecError::MalformedCsv { layer: "tsv", .. })
    ));

    // Decoder latches errors cleanly on subsequent push_chunk / finish calls in both modes.
    for mode in [TsvMode::QuotedRfc4180, TsvMode::IanaEscaped] {
        let mut dec = TsvStreamDecoder::new(TsvConfig::with_mode(mode), 0)?;
        let bad_in = if mode == TsvMode::QuotedRfc4180 {
            "\"ok\"x"
        } else {
            "a\\z"
        };
        assert!(dec.push_chunk(bad_in, None, &mut out).is_err());
        assert!(matches!(
            dec.push_chunk("more", None, &mut out),
            Err(TextCodecError::MalformedCsv { layer: "tsv", .. })
        ));
        assert!(matches!(
            dec.finish(&mut out),
            Err(TextCodecError::MalformedCsv { layer: "tsv", .. })
        ));
    }
    Ok(())
}

#[test]
fn tsv_headers_zero_copy_slice_limits_and_heap_cleanup() -> TestRes {
    let schema = CsvHeaderSchema {
        expected_names: &["id", "name", "score"],
    };
    let cfg = TsvConfig::iana_strict();
    let rows: [&[&str]; 2] = [&["1", "alice", "99"], &["2", "bob", "100"]];
    let mut buf = String::new();
    encode_tsv_with_header(&schema, &rows, &cfg, &mut buf)?;

    let mut data = Vec::new();
    let cnt = decode_tsv_with_headers(&buf, &schema, &cfg, 0, None, &mut data)?;
    assert_eq!(cnt, 2);
    assert_eq!(data[0].fields, vec!["1", "alice", "99"]);
    assert_eq!(data[1].fields, vec!["2", "bob", "100"]);

    // Zero-copy strict slice iterator matches exact rows and fields.
    let slices: Vec<Vec<&str>> = decode_tsv_strict_slice(&buf, 0)
        .map(|row| tsv_strict_fields(row).collect())
        .collect();
    assert_eq!(
        slices,
        vec![
            vec!["id", "name", "score"],
            vec!["1", "alice", "99"],
            vec!["2", "bob", "100"],
        ]
    );

    // Header validation errors: empty schema, missing header, wrong count, wrong name, wrong row arity.
    let empty_schema = CsvHeaderSchema {
        expected_names: &[],
    };
    assert!(matches!(
        decode_tsv_with_headers(&buf, &empty_schema, &cfg, 0, None, &mut data),
        Err(TextCodecError::InvalidConfig { layer: "tsv", .. })
    ));
    assert!(matches!(
        decode_tsv_with_headers("", &schema, &cfg, 0, None, &mut data),
        Err(TextCodecError::MalformedCsv { layer: "tsv", .. })
    ));
    assert!(matches!(
        decode_tsv_with_headers("id\tname\n1\ta\n", &schema, &cfg, 0, None, &mut data),
        Err(TextCodecError::MalformedCsv { layer: "tsv", .. })
    ));
    assert!(matches!(
        decode_tsv_with_headers(
            "id\twrong\tscore\n1\ta\t2\n",
            &schema,
            &cfg,
            0,
            None,
            &mut data
        ),
        Err(TextCodecError::MalformedCsv { layer: "tsv", .. })
    ));
    assert!(matches!(
        decode_tsv_with_headers("id\tname\tscore\n1\ta\n", &schema, &cfg, 0, None, &mut data),
        Err(TextCodecError::MalformedCsv { layer: "tsv", .. })
    ));

    // Encode validation errors: empty row, arity mismatch, invalid config.
    let mut bad_out = String::new();
    assert!(matches!(
        encode_tsv_row(&[], &cfg, &mut bad_out),
        Err(TextCodecError::InvalidConfig { layer: "tsv", .. })
    ));
    assert!(matches!(
        encode_tsv_with_header(&schema, &[&["only_one"]], &cfg, &mut bad_out),
        Err(TextCodecError::InvalidConfig { layer: "tsv", .. })
    ));
    let mut bad_cfg = cfg;
    bad_cfg.max_record_bytes = 0;
    assert!(matches!(
        bad_cfg.validate(),
        Err(TextCodecError::InvalidConfig { layer: "tsv", .. })
    ));
    bad_cfg = cfg;
    bad_cfg.max_fields = 0;
    assert!(matches!(
        bad_cfg.validate(),
        Err(TextCodecError::InvalidConfig { layer: "tsv", .. })
    ));

    // Bounded max_record_bytes and max_fields limits in both linear and quoted modes.
    let mut tiny_bytes = cfg;
    tiny_bytes.max_record_bytes = 4;
    let mut out = Vec::new();
    assert!(matches!(
        decode_tsv("abcdef\n", &tiny_bytes, 0, None, &mut out),
        Err(TextCodecError::BudgetExceeded { layer: "tsv", .. })
    ));
    let mut tiny_fields = cfg;
    tiny_fields.max_fields = 2;
    assert!(matches!(
        decode_tsv("a\tb\tc\n", &tiny_fields, 0, None, &mut out),
        Err(TextCodecError::BudgetExceeded { layer: "tsv", .. })
    ));
    let mut tiny_quoted = TsvConfig::quoted_rfc4180();
    tiny_quoted.max_record_bytes = 4;
    assert!(matches!(
        decode_tsv("\"abcdef\"\n", &tiny_quoted, 0, None, &mut out),
        Err(TextCodecError::BudgetExceeded { layer: "tsv", .. })
    ));

    // Empty input finishes cleanly with 0 rows.
    let mut dec = TsvStreamDecoder::new(cfg, 0)?;
    assert_eq!(dec.finish(&mut out)?, 0);

    // Postel robustness: accept leading UTF-8 BOM + mixed CRLF/CR/missing trailing LF,
    // and emit strictly canonical `\n` TSV across all 3 modes!
    for mode in [
        TsvMode::IanaStrict,
        TsvMode::IanaEscaped,
        TsvMode::QuotedRfc4180,
    ] {
        let mcfg = TsvConfig::with_mode(mode);
        let mut bom_rows = Vec::new();
        assert_eq!(
            decode_tsv(
                "\u{FEFF}id\tname\r\n1\tada\r2\tbob",
                &mcfg,
                100,
                None,
                &mut bom_rows
            )?,
            3
        );
        assert_eq!(bom_rows[0].base_offset, 103);
        assert_eq!(bom_rows[0].fields, vec!["id", "name"]);
        assert_eq!(bom_rows[2].fields, vec!["2", "bob"]);
        let mut canon = String::new();
        let row_refs: Vec<Vec<&str>> = bom_rows
            .iter()
            .map(|r| r.fields.iter().map(String::as_str).collect())
            .collect();
        let slice_refs: Vec<&[&str]> = row_refs.iter().map(Vec::as_slice).collect();
        encode_tsv(&slice_refs, &mcfg, &mut canon)?;
        assert_eq!(canon, "id\tname\n1\tada\n2\tbob\n");
    }
    // BOM-rebased positional error offsets in escaped & quoted modes + finish() error latching.
    let mut err_rows = Vec::new();
    let esc_err = decode_tsv(
        "\u{FEFF}a\\q\n",
        &TsvConfig::iana_escaped(),
        10,
        None,
        &mut err_rows,
    )
    .err()
    .ok_or("expected bad escape after BOM")?;
    assert_eq!(esc_err.base_offset(), 14);
    let q_err = decode_tsv(
        "\u{FEFF}\"a\"x\n",
        &TsvConfig::quoted_rfc4180(),
        10,
        None,
        &mut err_rows,
    )
    .err()
    .ok_or("expected bad quote after BOM")?;
    assert_eq!(q_err.base_offset(), 16);
    let mut fin_dec = TsvStreamDecoder::new(tiny_fields, 0)?;
    assert_eq!(fin_dec.push_chunk("a\tb\tc", None, &mut err_rows)?, 0);
    assert!(matches!(
        fin_dec.finish(&mut err_rows),
        Err(TextCodecError::BudgetExceeded { layer: "tsv", .. })
    ));
    assert!(matches!(
        fin_dec.finish(&mut err_rows),
        Err(TextCodecError::MalformedCsv { layer: "tsv", .. })
    ));

    // `decode_tsv_heap` happy path + budget exhaustion with zero leaked heap objects.
    let mut heap = RtHeap::new();
    let arr = decode_tsv_heap(&mut heap, &buf, &cfg, 0)?;
    assert!(heap.live_objects() > 0);
    heap.release(arr)?;
    assert_eq!(heap.live_objects(), 0);

    // Exhaust heap budget at multiple tight ceilings so rope/row/outer error paths clean up cleanly.
    for max_mem in [16u64, 64, 160, 260, 380] {
        let mut tight = RtHeap::with_memory_limit(max_mem);
        let res = decode_tsv_heap(&mut tight, &buf, &cfg, 0);
        if let Ok(w) = res {
            tight.release(w)?;
        }
        assert_eq!(
            tight.live_objects(),
            0,
            "leaked objects under max_mem={max_mem}"
        );
    }
    Ok(())
}
