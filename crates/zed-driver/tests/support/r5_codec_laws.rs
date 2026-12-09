//! Seeded codec round trips, streaming boundaries, and frame ownership.
#![forbid(unsafe_code)]
use super::*;

#[test]
fn property_roundtrip_and_canonical_laws_all_binary_codecs() -> TestRes {
    let mut rng = SplitMix64(0x5A45_445F_4249_4E31);
    let edge_f32 = [
        0.0f32,
        -0.0,
        1.0,
        -42.5,
        f32::MIN_POSITIVE / 4.0,
        f32::INFINITY,
        f32::NEG_INFINITY,
        f32::from_bits(CANON_F32_NAN_BITS),
    ];
    let edge_f64 = [
        0.0f64,
        -0.0,
        1.0,
        -99.125,
        f64::MIN_POSITIVE / 4.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(CANON_NAN_BITS),
    ];
    let widths = [
        LengthWidth::W1,
        LengthWidth::W2,
        LengthWidth::W4,
        LengthWidth::W8,
    ];

    for iter in 0..256usize {
        let endian = [Endian::Big, Endian::Little][iter & 1];
        scalar_laws(&mut rng, iter, endian, &edge_f32, &edge_f64)?;
        let payload = frame_laws(&mut rng, widths[iter & 3], endian)?;
        armor_laws(&mut rng, payload)?;
    }
    Ok(())
}

fn scalar_laws(
    rng: &mut SplitMix64,
    iter: usize,
    endian: Endian,
    edge_f32: &[f32],
    edge_f64: &[f64],
) -> TestRes {
    let (u8_v, i8_v) = ((rng.next_u64() & 0xFF) as u8, (rng.next_u64() & 0xFF) as i8);
    let (u16_v, i16_v) = (
        (rng.next_u64() & 0xFFFF) as u16,
        (rng.next_u64() & 0xFFFF) as i16,
    );
    let (u32_v, i32_v) = (rng.next_u64() as u32, rng.next_u64() as i32);
    let (u64_v, i64_v) = (rng.next_u64(), rng.next_u64() as i64);
    let f32_v = edge_f32
        .get(iter)
        .copied()
        .unwrap_or_else(|| canonicalize_f32(f32::from_bits(u32_v)));
    let f64_v = edge_f64
        .get(iter)
        .copied()
        .unwrap_or_else(|| canonicalize_f64(f64::from_bits(u64_v)));

    // Scalars + canonical minimal-length varints (`decode(encode(v))==v` & `encode(decode(w))==w`).
    let mut wire = Vec::new();
    encode_u8(u8_v, &mut wire);
    encode_i8(i8_v, &mut wire);
    encode_u16(u16_v, endian, &mut wire);
    encode_i16(i16_v, endian, &mut wire);
    encode_u32(u32_v, endian, &mut wire);
    encode_i32(i32_v, endian, &mut wire);
    encode_u64(u64_v, endian, &mut wire);
    encode_i64(i64_v, endian, &mut wire);
    encode_f32(f32_v, endian, &mut wire);
    encode_f64(f64_v, endian, &mut wire);
    let var_start = wire.len();
    encode_uleb128(u64_v, &mut wire);
    encode_sleb128(i64_v, &mut wire);
    assert_eq!(zigzag_decode(zigzag_encode(i64_v)), i64_v);

    let mut cur = BinCursor::new(&wire);
    let got_ints = (
        decode_u8(&mut cur)?,
        decode_i8(&mut cur)?,
        decode_u16(&mut cur, endian)?,
        decode_i16(&mut cur, endian)?,
        decode_u32(&mut cur, endian)?,
        decode_i32(&mut cur, endian)?,
        decode_u64(&mut cur, endian)?,
        decode_i64(&mut cur, endian)?,
    );
    let df32 = decode_f32_canonical(&mut cur, endian)?;
    let df64 = decode_f64_canonical(&mut cur, endian)?;
    let duleb = decode_uleb128(&mut cur)?;
    let dsleb = decode_sleb128(&mut cur)?;
    assert!(cur.is_empty());
    assert_eq!(
        got_ints,
        (u8_v, i8_v, u16_v, i16_v, u32_v, i32_v, u64_v, i64_v)
    );
    assert_eq!((duleb, dsleb), (u64_v, i64_v));
    assert_eq!(df32.to_bits(), f32_v.to_bits());
    assert_eq!(df64.to_bits(), f64_v.to_bits());

    let mut re_var = Vec::new();
    encode_uleb128(duleb, &mut re_var);
    encode_sleb128(dsleb, &mut re_var);
    assert_eq!(re_var, &wire[var_start..]);
    let mut vdec = VarintDecoder::new();
    let mut vvals = Vec::new();
    for ch in rng.random_byte_splits(&wire[var_start..]) {
        vdec.push_chunk(ch, &mut vvals)?;
    }
    vdec.finish()?;
    let got_v: Vec<u64> = vvals.iter().map(|&(_, v)| v).collect();
    assert_eq!(got_v, vec![u64_v, zigzag_encode(i64_v)]);
    Ok(())
}

fn frame_laws(
    rng: &mut SplitMix64,
    width: LengthWidth,
    endian: Endian,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let payload = rng.gen_bytes(48);
    let fixed_payload = if payload.is_empty() {
        vec![0x5Au8]
    } else {
        payload.clone()
    };
    let fsize = fixed_payload.len();
    let mut fs_wire = Vec::new();
    encode_fixed_size(&fixed_payload, fsize, &mut fs_wire)?;
    encode_fixed_size(&fixed_payload, fsize, &mut fs_wire)?;
    let mut fscur = BinCursor::new(&fs_wire);
    let (fs0, fs1) = (
        decode_fixed_size_slice(&mut fscur, fsize)?,
        decode_fixed_size_slice(&mut fscur, fsize)?,
    );
    let (mut fs_st, mut fs_got) = (FixedSizeDecoder::new(fsize, 0)?, Vec::new());
    for ch in rng.random_byte_splits(&fs_wire) {
        fs_st.push_chunk(ch, None, &mut fs_got)?;
    }
    fs_st.finish()?;
    assert_eq!(fs_got.len(), 2);
    assert_eq!(
        (fs_got[0].base_offset, fs_got[0].payload.as_slice()),
        (fs0.base_offset, fs0.bytes)
    );
    assert_eq!(
        (fs_got[1].base_offset, fs_got[1].payload.as_slice()),
        (fs1.base_offset, fs1.bytes)
    );

    let mut lp_wire = Vec::new();
    encode_length_prefixed(&payload, width, endian, 256, &mut lp_wire)?;
    let mut lpcur = BinCursor::new(&lp_wire);
    let lp0 = decode_length_prefixed_slice(&mut lpcur, width, endian, 256)?;
    assert_eq!(lp0.bytes, payload.as_slice());
    let mut lp_re = Vec::new();
    encode_length_prefixed(lp0.bytes, width, endian, 256, &mut lp_re)?;
    assert_eq!(lp_re, lp_wire);
    let mut lp_st = LengthPrefixedDecoder::new(width, endian, 256, 0);
    let mut lp_got = Vec::new();
    for ch in rng.random_byte_splits(&lp_wire) {
        lp_st.push_chunk(ch, None, &mut lp_got)?;
    }
    lp_st.finish()?;
    assert_eq!(lp_got[0].payload, payload);

    let mut heap = RtHeap::new();
    let h_fs_buf = heap.alloc_bytes_owned(&fs_wire)?;
    let h_lp_buf = heap.alloc_bytes_owned(&lp_wire)?;
    let h_fs = decode_fixed_size_heap(&mut heap, &h_fs_buf, &mut 0, 0, fsize)?;
    let h_lp = decode_length_prefixed_heap(&mut heap, &h_lp_buf, &mut 0, 0, width, endian, 256)?;
    assert_eq!(
        heap.inspect_bytes(h_fs.bytes.as_ref(&heap)?)?,
        fixed_payload.as_slice()
    );
    assert_eq!(
        heap.inspect_bytes(h_lp.bytes.as_ref(&heap)?)?,
        payload.as_slice()
    );
    for w in [h_fs.bytes, h_lp.bytes, h_fs_buf, h_lp_buf] {
        heap.release(w).map_err(|e| e.error)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(payload)
}

fn armor_laws(rng: &mut SplitMix64, payload: Vec<u8>) -> TestRes {
    let delim_payload: Vec<u8> = payload.iter().copied().filter(|&b| b != 0).collect();
    let mut del_wire = Vec::new();
    encode_delimited(&delim_payload, 0, 256, &mut del_wire)?;
    let mut dcur = BinCursor::new(&del_wire);
    assert_eq!(
        decode_delimited_slice(&mut dcur, 0, 256)?.bytes,
        delim_payload.as_slice()
    );
    let mut d_st = DelimitedDecoder::new(0, 256, 0);
    let mut d_got = Vec::new();
    for ch in rng.random_byte_splits(&del_wire) {
        d_st.push_chunk(ch, None, &mut d_got)?;
    }
    d_st.finish()?;
    assert_eq!(d_got[0].payload, delim_payload);

    let (mut hex_wire, mut hex_dec, mut hex_re, mut h_st_out) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    encode_hex(&payload, &mut hex_wire);
    decode_hex(&hex_wire, 0, None, &mut hex_dec)?;
    encode_hex(&hex_dec, &mut hex_re);
    assert_eq!((&hex_dec, &hex_re), (&payload, &hex_wire));
    let mut hdec = HexDecoder::new(0);
    for ch in rng.random_byte_splits(&hex_wire) {
        hdec.push_chunk(ch, None, &mut h_st_out)?;
    }
    hdec.finish()?;
    assert_eq!(h_st_out, payload);

    let (mut b64_wire, mut b64_dec, mut b64_re, mut b_st_out) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    encode_base64(&payload, &mut b64_wire);
    decode_base64(&b64_wire, 0, None, &mut b64_dec)?;
    encode_base64(&b64_dec, &mut b64_re);
    assert_eq!((&b64_dec, &b64_re), (&payload, &b64_wire));
    let mut bdec = Base64Decoder::new(0);
    for ch in rng.random_byte_splits(&b64_wire) {
        bdec.push_chunk(ch, None, &mut b_st_out)?;
    }
    bdec.finish()?;
    assert_eq!(b_st_out, payload);
    Ok(())
}

#[test]
fn property_roundtrip_canonical_and_streaming_all_text_codecs() -> TestRes {
    let mut rng = SplitMix64(0x5A45_445F_5445_5854);
    for iter in 0..256usize {
        let endian = if (iter & 1) == 0 {
            Endian::Big
        } else {
            Endian::Little
        };
        let text = unicode_laws(&mut rng, endian)?;
        let nl = line_laws(&mut rng, iter)?;
        csv_and_escape_laws(&mut rng, text, nl)?;
    }
    Ok(())
}

fn unicode_laws(rng: &mut SplitMix64, endian: Endian) -> Result<String, Box<dyn Error>> {
    let text = rng.gen_unicode(32, true);

    // UTF-8 strict + WHATWG `#replace` streaming invariance (`pending_bytes <= 3`).
    let mut u8_wire = Vec::new();
    encode_utf8(&text, &mut u8_wire);
    let (mut u8_out, mut u8_st_out) = (String::new(), String::new());
    decode_utf8(&u8_wire, InvalidMode::Strict, 0, None, &mut u8_out)?;
    let mut u8_dec = Utf8StreamDecoder::new(InvalidMode::Strict, 0);
    for ch in rng.random_byte_splits(&u8_wire) {
        u8_dec.push_chunk(ch, None, &mut u8_st_out)?;
        assert!(u8_dec.pending_bytes() <= 3);
    }
    u8_dec.finish(None, &mut u8_st_out)?;
    assert_eq!((&u8_out, &u8_st_out), (&text, &text));

    let mut bad_u8 = u8_wire.clone();
    bad_u8.extend_from_slice(&[0xE0, 0x80, 0xAF, 0xF0, 0x90, 0x80, b'X']);
    let (mut rep_whole, mut rep_st) = (String::new(), String::new());
    decode_utf8(&bad_u8, InvalidMode::Replace, 0, None, &mut rep_whole)?;
    let mut rep_dec = Utf8StreamDecoder::new(InvalidMode::Replace, 0);
    for ch in rng.random_byte_splits(&bad_u8) {
        rep_dec.push_chunk(ch, None, &mut rep_st)?;
        assert!(rep_dec.pending_bytes() <= 3);
    }
    rep_dec.finish(None, &mut rep_st)?;
    assert_eq!(rep_st, rep_whole);

    // UTF-16, UTF-32, utf16Units: round-trip + canonical + random-split streaming.
    let (mut u16_wire, mut u16_re) = (Vec::new(), Vec::new());
    encode_utf16(&text, endian, &mut u16_wire);
    let (mut u16_out, mut u16_st_out) = (String::new(), String::new());
    decode_utf16(
        &u16_wire,
        endian,
        InvalidMode::Strict,
        0,
        None,
        &mut u16_out,
    )?;
    encode_utf16(&u16_out, endian, &mut u16_re);
    let mut u16_dec = Utf16StreamDecoder::new(endian, InvalidMode::Strict, 0);
    for ch in rng.random_byte_splits(&u16_wire) {
        u16_dec.push_chunk(ch, None, &mut u16_st_out)?;
        assert!(u16_dec.pending_bytes() <= 3);
    }
    u16_dec.finish(None, &mut u16_st_out)?;
    assert_eq!((&u16_out, &u16_st_out, &u16_re), (&text, &text, &u16_wire));

    let (mut u32_wire, mut u32_re) = (Vec::new(), Vec::new());
    encode_utf32(&text, endian, &mut u32_wire);
    let (mut u32_out, mut u32_st_out) = (String::new(), String::new());
    decode_utf32(
        &u32_wire,
        endian,
        InvalidMode::Strict,
        0,
        None,
        &mut u32_out,
    )?;
    encode_utf32(&u32_out, endian, &mut u32_re);
    let mut u32_dec = Utf32StreamDecoder::new(endian, InvalidMode::Strict, 0);
    for ch in rng.random_byte_splits(&u32_wire) {
        u32_dec.push_chunk(ch, None, &mut u32_st_out)?;
        assert!(u32_dec.pending_bytes() <= 3);
    }
    u32_dec.finish(None, &mut u32_st_out)?;
    assert_eq!((&u32_out, &u32_st_out, &u32_re), (&text, &text, &u32_wire));

    let mut units = Vec::new();
    encode_utf16_units(&text, &mut units);
    let mut units_out = String::new();
    decode_utf16_units(&units, InvalidMode::Strict, 0, None, &mut units_out)?;
    assert_eq!(units_out, text);
    Ok(text)
}

fn line_laws(rng: &mut SplitMix64, iter: usize) -> Result<NewlineMode, Box<dyn Error>> {
    // `lines`, `rawLines`, `textDelimited`: zero-copy slice == streaming.
    let n_lines = rng.next_usize(6);
    let nl = if (iter & 1) == 0 {
        NewlineMode::Lf
    } else {
        NewlineMode::Crlf
    };
    let strict_lines: Vec<String> = (0..n_lines).map(|_| rng.gen_line(16, false)).collect();
    let line_refs: Vec<&str> = strict_lines.iter().map(String::as_str).collect();
    let mut l_wire = String::new();
    encode_lines(&line_refs, nl, &mut l_wire)?;
    let l_slices = slices_to_owned(decode_lines_slice(&l_wire, 0));
    assert_eq!(
        l_slices.iter().map(|l| l.text.as_str()).collect::<Vec<_>>(),
        line_refs
    );
    let (mut l_dec, mut l_st) = (LinesStreamDecoder::new(0, 4096), Vec::new());
    for ch in rng.random_str_splits(&l_wire) {
        l_dec.push_chunk(&ch, None, &mut l_st)?;
    }
    l_dec.finish(&mut l_st)?;
    assert_eq!(l_st, l_slices);

    let raw_lines: Vec<String> = (0..n_lines).map(|_| rng.gen_line(16, true)).collect();
    let raw_refs: Vec<&str> = raw_lines.iter().map(String::as_str).collect();
    let mut rl_wire = String::new();
    encode_raw_lines(&raw_refs, &mut rl_wire)?;
    let rl_slices = slices_to_owned(decode_raw_lines_slice(&rl_wire, 0));
    let (mut rl_dec, mut rl_st) = (RawLinesStreamDecoder::new(0, 4096), Vec::new());
    for ch in rng.random_str_splits(&rl_wire) {
        rl_dec.push_chunk(&ch, None, &mut rl_st)?;
    }
    rl_dec.finish(&mut rl_st)?;
    assert_eq!(rl_st, rl_slices);

    let delim = if (iter & 1) == 0 { '§' } else { '|' };
    let d_items: Vec<String> = (0..n_lines)
        .map(|_| {
            rng.gen_unicode(12, false)
                .chars()
                .filter(|&c| c != delim)
                .collect()
        })
        .collect();
    let d_refs: Vec<&str> = d_items.iter().map(String::as_str).collect();
    let mut d_wire = String::new();
    encode_text_delimited(&d_refs, delim, &mut d_wire)?;
    let d_slices = slices_to_owned(decode_text_delimited_slice(&d_wire, delim, 0));
    let (mut d_dec, mut d_st) = (DelimitedTextDecoder::new(delim, 0, 4096), Vec::new());
    for ch in rng.random_str_splits(&d_wire) {
        d_dec.push_chunk(&ch, None, &mut d_st)?;
    }
    d_dec.finish(&mut d_st)?;
    assert_eq!(d_st, d_slices);
    Ok(nl)
}

fn csv_and_escape_laws(rng: &mut SplitMix64, text: String, nl: NewlineMode) -> TestRes {
    // RFC-4180 CSV + Header Schema + streaming invariance.
    let (cols, n_rows) = (1 + rng.next_usize(4), rng.next_usize(5));
    let csv_rows: Vec<Vec<String>> = (0..n_rows)
        .map(|_| (0..cols).map(|_| rng.gen_unicode(10, true)).collect())
        .collect();
    let inner: Vec<Vec<&str>> = csv_rows
        .iter()
        .map(|r| r.iter().map(String::as_str).collect())
        .collect();
    let outer: Vec<&[&str]> = inner.iter().map(Vec::as_slice).collect();
    let csv_cfg = CsvConfig {
        newline: nl,
        ..CsvConfig::rfc4180()
    };
    let (mut csv_wire, mut csv_dec) = (String::new(), Vec::new());
    encode_csv(&outer, &csv_cfg, &mut csv_wire)?;
    decode_csv(&csv_wire, &csv_cfg, 0, None, &mut csv_dec)?;
    assert_eq!(
        csv_dec.iter().map(|r| r.fields.clone()).collect::<Vec<_>>(),
        csv_rows
    );
    let (mut csv_st, mut csv_rows_st): (_, Vec<CsvRow>) =
        (CsvStreamDecoder::new(csv_cfg, 0)?, Vec::new());
    for ch in rng.random_str_splits(&csv_wire) {
        csv_st.push_chunk(&ch, None, &mut csv_rows_st)?;
    }
    csv_st.finish(&mut csv_rows_st)?;
    assert_eq!(csv_rows_st, csv_dec);

    let hdr_names: Vec<String> = (0..cols).map(|c| format!("col_{c}")).collect();
    let hdr_refs: Vec<&str> = hdr_names.iter().map(String::as_str).collect();
    let schema = CsvHeaderSchema {
        expected_names: &hdr_refs,
    };
    let (mut hdr_wire, mut hdr_dec) = (String::new(), Vec::new());
    encode_csv_with_header(&schema, &outer, &csv_cfg, &mut hdr_wire)?;
    decode_csv_with_headers(&hdr_wire, &schema, &csv_cfg, 0, None, &mut hdr_dec)?;
    assert_eq!(
        hdr_dec.iter().map(|r| r.fields.clone()).collect::<Vec<_>>(),
        csv_rows
    );

    // Canonical `escaped()` bijection (`decode(encode(s)) == s` AND `encode(decode(e)) == e`).
    let (mut esc_wire, mut esc_dec, mut esc_re, mut esc_st) =
        (String::new(), String::new(), String::new(), String::new());
    encode_escaped(&text, &mut esc_wire);
    decode_escaped(&esc_wire, 0, None, &mut esc_dec)?;
    encode_escaped(&esc_dec, &mut esc_re);
    let mut edec = EscapedStreamDecoder::new(0);
    for ch in rng.random_str_splits(&esc_wire) {
        edec.push_chunk(&ch, None, &mut esc_st)?;
    }
    edec.finish()?;
    assert_eq!((&esc_dec, &esc_st, &esc_re), (&text, &text, &esc_wire));
    Ok(())
}
