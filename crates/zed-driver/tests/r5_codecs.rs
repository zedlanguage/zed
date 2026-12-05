//! End-to-end `R5-01b/codec-verify` verification harness: seeded `SplitMix64` property-tested
//! round-trip & canonical laws across all binary/text codecs (`14` streaming decoders), composed
//! `then` stacks with rebased error offsets, malformed-input fuzz harness (`live_objects() == 0`),
//! static `via`/`then` & `Store` lattice checks, and 4-way differential parity (`< 1 MB` AOT ELF).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::codec::*;
use zed_check::ports::{
    Commutes, PortCommitStrength, PortDirection, PortFailureAction, PortKind, PortSpec,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_rt::*;
use zed_span::Span;
use zed_types::TypeArena;

type TestRes = Result<(), Box<dyn Error>>;

/// Pure deterministic `SplitMix64` generator (zero external crates).
#[derive(Clone, Copy)]
struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, upper: usize) -> usize {
        if upper == 0 {
            0
        } else {
            (self.next_u64() as usize) % upper
        }
    }

    fn gen_bytes(&mut self, max_len: usize) -> Vec<u8> {
        let len = self.next_usize(max_len + 1);
        (0..len).map(|_| (self.next_u64() & 0xFF) as u8).collect()
    }

    fn gen_unicode(&mut self, max_chars: usize, include_controls: bool) -> String {
        const POOL: &[char] = &[
            'a', 'Z', '0', ',', '"', '\\', '|', ' ', 'é', 'ß', '中', '日', '§', '€', '𝄞', '🦀',
            '😀',
        ];
        const CTRL: &str = "\n\r\t\0\x1b\x7f\u{0085}\u{202e}\u{2066}\u{fdd0}\u{1fffe}\u{10ffff}";
        let ctrl_chars: Vec<char> = CTRL.chars().collect();
        let len = self.next_usize(max_chars + 1);
        let mut s = String::with_capacity(len * 2);
        for _ in 0..len {
            if include_controls && (self.next_u64() & 3) == 0 {
                s.push(ctrl_chars[self.next_usize(ctrl_chars.len())]);
            } else {
                s.push(POOL[self.next_usize(POOL.len())]);
            }
        }
        s
    }

    fn gen_line(&mut self, max_chars: usize, allow_cr: bool) -> String {
        self.gen_unicode(max_chars, allow_cr)
            .chars()
            .filter(|&c| c != '\n' && (allow_cr || c != '\r'))
            .collect()
    }

    fn random_byte_splits<'a>(&mut self, data: &'a [u8]) -> Vec<&'a [u8]> {
        let mut out = Vec::new();
        let mut pos = 0usize;
        while pos < data.len() {
            let end = (pos + 1 + self.next_usize(7)).min(data.len());
            out.push(&data[pos..end]);
            pos = end;
        }
        if out.is_empty() {
            out.push(&[]);
        }
        out
    }

    fn random_str_splits(&mut self, data: &str) -> Vec<String> {
        let chars: Vec<char> = data.chars().collect();
        let mut out = Vec::new();
        let mut pos = 0usize;
        while pos < chars.len() {
            let end = (pos + 1 + self.next_usize(5)).min(chars.len());
            out.push(chars[pos..end].iter().collect());
            pos = end;
        }
        if out.is_empty() {
            out.push(String::new());
        }
        out
    }
}

fn slices_to_owned<'a>(iter: impl Iterator<Item = TextSlice<'a>>) -> Vec<OwnedLine> {
    iter.map(|s| OwnedLine {
        base_offset: s.base_offset,
        line: s.line,
        text: s.text.to_owned(),
    })
    .collect()
}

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

        // Framing (`fixedSize`, `lengthPrefixed`, `delimited`) + hex + base64 + streaming + RtHeap.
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

        let width = widths[iter & 3];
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

        let mut heap = RtHeap::new();
        let h_fs_buf = heap.alloc_bytes_owned(&fs_wire)?;
        let h_lp_buf = heap.alloc_bytes_owned(&lp_wire)?;
        let h_fs = decode_fixed_size_heap(&mut heap, &h_fs_buf, &mut 0, 0, fsize)?;
        let h_lp =
            decode_length_prefixed_heap(&mut heap, &h_lp_buf, &mut 0, 0, width, endian, 256)?;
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
    }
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
    }
    Ok(())
}

#[test]
fn composed_multi_layer_then_stacks_roundtrip_and_rebased_error_offsets() -> TestRes {
    let mut rng = SplitMix64(0x5A45_445F_5448_454E);
    let csv_cfg = CsvConfig::rfc4180();

    // Stack A: `lengthPrefixed(#w4, #big) -> utf8Text -> lines -> escaped` + rebased error offset.
    for _ in 0..64 {
        let records: Vec<String> = (0..1 + rng.next_usize(4))
            .map(|_| rng.gen_unicode(20, true))
            .collect();
        let esc_lines: Vec<String> = records
            .iter()
            .map(|r| {
                let mut e = String::new();
                encode_escaped(r, &mut e);
                e
            })
            .collect();
        let refs: Vec<&str> = esc_lines.iter().map(String::as_str).collect();
        let (mut l_txt, mut u8_b, mut wire) = (String::new(), Vec::new(), Vec::new());
        encode_lines(&refs, NewlineMode::Lf, &mut l_txt)?;
        encode_utf8(&l_txt, &mut u8_b);
        encode_length_prefixed(&u8_b, LengthWidth::W4, Endian::Big, 4096, &mut wire)?;

        let mut cur = BinCursor::new(&wire);
        let frame = decode_length_prefixed_slice(&mut cur, LengthWidth::W4, Endian::Big, 4096)?;
        let mut txt = String::new();
        decode_utf8(
            frame.bytes,
            InvalidMode::Strict,
            frame.base_offset,
            None,
            &mut txt,
        )?;
        let mut decoded = Vec::new();
        for sl in decode_lines_slice(&txt, frame.base_offset) {
            let mut rec = String::new();
            decode_escaped(sl.text, sl.base_offset, None, &mut rec)?;
            decoded.push(rec);
        }
        assert_eq!(decoded, records);
    }
    let mut bad_a = Vec::new();
    encode_length_prefixed(b"ok\n", LengthWidth::W4, Endian::Big, 1024, &mut bad_a)?;
    encode_length_prefixed(
        b"ab\ncd\\q\n",
        LengthWidth::W4,
        Endian::Big,
        1024,
        &mut bad_a,
    )?;
    let mut cur_a = BinCursor::new(&bad_a);
    let _ = decode_length_prefixed_slice(&mut cur_a, LengthWidth::W4, Endian::Big, 1024)?;
    let f1 = decode_length_prefixed_slice(&mut cur_a, LengthWidth::W4, Endian::Big, 1024)?;
    let mut f1_txt = String::new();
    decode_utf8(
        f1.bytes,
        InvalidMode::Strict,
        f1.base_offset,
        None,
        &mut f1_txt,
    )?;
    let mut lit = decode_lines_slice(&f1_txt, f1.base_offset);
    let _ = lit.next().expect("line 0");
    let l1 = lit.next().expect("line 1");
    let err_a = decode_escaped(l1.text, l1.base_offset, None, &mut String::new()).unwrap_err();
    assert_eq!(err_a.base_offset(), 16);
    assert_eq!(bad_a[16], b'\\');

    // Stack B: `fixedSize -> base64 -> utf8Text -> csv` + rebased malformed CSV offset.
    for _ in 0..64 {
        let rows: Vec<Vec<String>> = (0..3)
            .map(|_| (0..2).map(|_| rng.gen_unicode(10, true)).collect())
            .collect();
        let inner: Vec<Vec<&str>> = rows
            .iter()
            .map(|r| r.iter().map(String::as_str).collect())
            .collect();
        let outer: Vec<&[&str]> = inner.iter().map(Vec::as_slice).collect();
        let (mut csv_txt, mut b64_b, mut wire) = (String::new(), Vec::new(), Vec::new());
        encode_csv(&outer, &csv_cfg, &mut csv_txt)?;
        encode_base64(csv_txt.as_bytes(), &mut b64_b);
        encode_fixed_size(&b64_b, b64_b.len(), &mut wire)?;
        let mut cur = BinCursor::new(&wire);
        let frame = decode_fixed_size_slice(&mut cur, b64_b.len())?;
        let (mut raw, mut u8_s, mut got) = (Vec::new(), String::new(), Vec::new());
        decode_base64(frame.bytes, frame.base_offset, None, &mut raw)?;
        decode_utf8(
            &raw,
            InvalidMode::Strict,
            frame.base_offset,
            None,
            &mut u8_s,
        )?;
        decode_csv(&u8_s, &csv_cfg, frame.base_offset, None, &mut got)?;
        assert_eq!(
            got.iter().map(|r| r.fields.clone()).collect::<Vec<_>>(),
            rows
        );
    }
    let (mut bad_b64, mut bad_b) = (Vec::new(), Vec::new());
    encode_base64(b"a,b\n\"unclosed", &mut bad_b64);
    encode_fixed_size(b"AAAA", 4, &mut bad_b)?;
    encode_fixed_size(&bad_b64, bad_b64.len(), &mut bad_b)?;
    let mut cur_b = BinCursor::new(&bad_b);
    let _ = decode_fixed_size_slice(&mut cur_b, 4)?;
    let bf1 = decode_fixed_size_slice(&mut cur_b, bad_b64.len())?;
    let (mut raw_b, mut txt_b) = (Vec::new(), String::new());
    decode_base64(bf1.bytes, bf1.base_offset, None, &mut raw_b)?;
    decode_utf8(&raw_b, InvalidMode::Strict, 0, None, &mut txt_b)?;
    let err_b = decode_csv(&txt_b, &csv_cfg, 0, None, &mut Vec::new())
        .unwrap_err()
        .rebase(bf1.base_offset);
    assert_eq!(err_b.base_offset(), 8);
    assert_eq!(err_b.pos().expect("pos").line, 2);

    // Stack C: `delimited(0x00) -> hex -> uleb128` + rebased overlong varint error.
    for _ in 0..64 {
        let vals = [rng.next_u64(), rng.next_u64(), rng.next_u64()];
        let (mut vb, mut hb, mut wire) = (Vec::new(), Vec::new(), Vec::new());
        for v in vals {
            encode_uleb128(v, &mut vb);
        }
        encode_hex(&vb, &mut hb);
        encode_delimited(&hb, 0, 512, &mut wire)?;
        let mut cur = BinCursor::new(&wire);
        let frame = decode_delimited_slice(&mut cur, 0, 512)?;
        let mut raw = Vec::new();
        decode_hex(frame.bytes, frame.base_offset, None, &mut raw)?;
        let mut vc = BinCursor::with_base_offset(&raw, frame.base_offset);
        assert_eq!(
            [
                decode_uleb128(&mut vc)?,
                decode_uleb128(&mut vc)?,
                decode_uleb128(&mut vc)?
            ],
            vals
        );
    }
    let (mut bad_hex, mut bad_c) = (Vec::new(), Vec::new());
    encode_hex(&[0x01, 0x80, 0x00], &mut bad_hex);
    encode_delimited(b"00", 0, 64, &mut bad_c)?;
    encode_delimited(&bad_hex, 0, 64, &mut bad_c)?;
    let mut cur_c = BinCursor::new(&bad_c);
    let _ = decode_delimited_slice(&mut cur_c, 0, 64)?;
    let cf1 = decode_delimited_slice(&mut cur_c, 0, 64)?;
    let mut raw_c = Vec::new();
    decode_hex(cf1.bytes, cf1.base_offset, None, &mut raw_c)?;
    let mut vc = BinCursor::with_base_offset(&raw_c, cf1.base_offset);
    assert_eq!(decode_uleb128(&mut vc)?, 1);
    assert_eq!(decode_uleb128(&mut vc).unwrap_err().base_offset(), 5);
    Ok(())
}

#[test]
fn fuzz_malformed_inputs_zero_panics_anti_oom_and_zero_leaks() -> TestRes {
    let mut rng = SplitMix64(0xDEAD_BEEF_C0DE_C501);
    let csv_cfg = CsvConfig {
        max_record_bytes: 512,
        max_fields: 32,
        ..CsvConfig::rfc4180()
    };

    for iter in 0..512usize {
        let mut raw = rng.gen_bytes(48);
        let prefix: &[u8] = match iter % 8 {
            0 => &[0xFF; 8],
            1 => &[0xE0, 0x80, 0xAF, 0xED, 0xA0, 0x80],
            2 => &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02],
            3 => b"====",
            4 => b"AB\"C,\"unclosed",
            5 => b"\\u{001B}\\u{000a}\\x",
            6 => &[0xD8, 0x00, 0xDC],
            _ => &[],
        };
        if !prefix.is_empty() {
            raw.splice(0..0, prefix.iter().copied());
        }
        let max_off = raw.len() as u64;

        for r in [
            decode_uleb128(&mut BinCursor::new(&raw)).map(|_| ()),
            decode_length_prefixed_slice(
                &mut BinCursor::new(&raw),
                LengthWidth::W8,
                Endian::Big,
                64,
            )
            .map(|_| ()),
            decode_delimited_slice(&mut BinCursor::new(&raw), 0, 64).map(|_| ()),
            decode_hex(&raw, 0, None, &mut Vec::new()).map(|_| ()),
            decode_base64(&raw, 0, None, &mut Vec::new()).map(|_| ()),
        ] {
            if let Err(e) = r {
                assert!(e.base_offset() <= max_off);
            }
        }
        let (mut lp_st, mut lp_out) = (
            LengthPrefixedDecoder::new(LengthWidth::W8, Endian::Big, 64, 0),
            Vec::new(),
        );
        for ch in rng.random_byte_splits(&raw) {
            if let Err(e) = lp_st.push_chunk(ch, None, &mut lp_out) {
                assert!(e.base_offset() <= max_off);
                break;
            }
        }
        let _ = lp_st.finish();

        for mode in [InvalidMode::Strict, InvalidMode::Replace] {
            for r in [
                decode_utf8(&raw, mode, 0, None, &mut String::new()),
                decode_utf16(&raw, Endian::Big, mode, 0, None, &mut String::new()),
                decode_utf32(&raw, Endian::Little, mode, 0, None, &mut String::new()),
            ] {
                if let Err(e) = r {
                    assert!(e.base_offset() <= max_off);
                }
            }
        }
        let (mut u8_st, mut u8_buf) = (
            Utf8StreamDecoder::new(InvalidMode::Strict, 0),
            String::new(),
        );
        for ch in rng.random_byte_splits(&raw) {
            if u8_st.push_chunk(ch, None, &mut u8_buf).is_err() {
                break;
            }
            assert!(u8_st.pending_bytes() <= 3);
        }
        let _ = u8_st.finish(None, &mut u8_buf);

        let mut txt = String::new();
        decode_utf8(&raw, InvalidMode::Replace, 0, None, &mut txt)?;
        let txt_max = txt.len() as u64;
        for r in [
            decode_csv(&txt, &csv_cfg, 0, None, &mut Vec::new()),
            decode_escaped(&txt, 0, None, &mut String::new()),
        ] {
            if let Err(e) = r {
                assert!(e.base_offset() <= txt_max);
            }
        }
        let (mut l_st, mut l_out) = (LinesStreamDecoder::new(0, 64), Vec::new());
        for ch in rng.random_str_splits(&txt) {
            if let Err(e) = l_st.push_chunk(&ch, None, &mut l_out) {
                assert!(e.base_offset() <= txt_max);
                break;
            }
        }
        let _ = l_st.finish(&mut l_out);

        let mut heap = if (iter & 3) == 0 {
            RtHeap::with_memory_limit(128)
        } else {
            RtHeap::new()
        };
        if let Ok(owned) = heap.alloc_bytes_owned(&raw) {
            if let Ok(fs) = decode_fixed_size_heap(&mut heap, &owned, &mut 0, 0, 8) {
                heap.release(fs.bytes).map_err(|e| e.error)?;
            }
            if let Ok(lp) = decode_length_prefixed_heap(
                &mut heap,
                &owned,
                &mut 0,
                0,
                LengthWidth::W2,
                Endian::Big,
                64,
            ) {
                heap.release(lp.bytes).map_err(|e| e.error)?;
            }
            heap.release(owned).map_err(|e| e.error)?;
        }
        if let Ok(arr) = decode_lines_heap(&mut heap, &txt, 0) {
            heap.release(arr).map_err(|e| e.error)?;
        }
        assert_eq!(heap.live_objects(), 0);
        if let Ok(arr) = decode_csv_heap(&mut heap, &txt, &csv_cfg, 0) {
            heap.release(arr).map_err(|e| e.error)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn surface_four_way_parity_and_static_via_then_lattice_checks() -> TestRes {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let fail = build_codec_failure_types(&mut arena, &mut interner);
    let sp = Span::synthetic();
    let bad_sym = interner.intern("badEncoding");
    let parse_sym = interner.intern("parseError");

    let (b_ty, s_ty) = (arena.bytes_ty, arena.str_ty);
    let specs: Vec<CodecSpec> = [
        (
            "lengthPrefixed",
            CodecClass::CanonicalCodec,
            CodecProofRoute::PreludeLibraryProof,
            b_ty,
            b_ty,
            fail.bad_encoding,
            CodecErrorMask::BAD_ENCODING,
        ),
        (
            "utf8Text",
            CodecClass::CanonicalCodec,
            CodecProofRoute::PreludeLibraryProof,
            b_ty,
            s_ty,
            fail.bad_encoding,
            CodecErrorMask::BAD_ENCODING,
        ),
        (
            "csv",
            CodecClass::Codec,
            CodecProofRoute::PreludeLibraryProof,
            s_ty,
            s_ty,
            fail.parse_error,
            CodecErrorMask::PARSE_ERROR,
        ),
        (
            "utf8TextReplace",
            CodecClass::LossyCodec,
            CodecProofRoute::UnprovedLossy,
            b_ty,
            s_ty,
            arena.never,
            CodecErrorMask::EMPTY,
        ),
    ]
    .into_iter()
    .map(|(n, cls, rt, w, v, et, m)| {
        let s = CodecSpec::new(interner.intern(n), cls, rt, w, v, &arena, sp);
        if m == CodecErrorMask::EMPTY {
            s
        } else {
            s.with_errors(et, m)
        }
    })
    .collect();
    let (c_lp, c_utf8, c_csv, c_replace) = (&specs[0], &specs[1], &specs[2], &specs[3]);

    let lossless = compose_codec_chain(
        &[c_lp.clone(), c_utf8.clone(), c_csv.clone()],
        &mut arena,
        &interner,
        sp,
    )
    .map_err(|d| format!("expected lossless chain OK: {d:?}"))?;
    assert_eq!(
        (lossless.class, lossless.invertibility, lossless.layer_count),
        (CodecClass::Codec, InvertibilityTier::Injective, 3)
    );
    let lossy = compose_codec_chain(
        &[c_lp.clone(), c_replace.clone(), c_csv.clone()],
        &mut arena,
        &interner,
        sp,
    )
    .map_err(|d| format!("expected lossy chain OK: {d:?}"))?;
    assert_eq!(
        (lossy.class, lossy.invertibility),
        (CodecClass::LossyCodec, InvertibilityTier::Backlinked)
    );
    assert!(check_codec_class_requirement(&lossy, CodecClass::Codec, sp, &interner).is_err());

    let mk_port = |name, direction, kind| PortSpec {
        name,
        direction,
        kind,
        commit_strength: PortCommitStrength::Transactional,
        commutes: Commutes::None,
        overflow: None,
        bound: None,
        has_coalesce: false,
        has_timeout: false,
        nonblocking: false,
        failure_action: PortFailureAction::Bubble,
        is_log: false,
        span: sp,
    };
    let in_p = mk_port(
        interner.intern("stdin"),
        PortDirection::InStream,
        PortKind::PausableInput,
    );
    let st_p = mk_port(
        interner.intern("records"),
        PortDirection::Store,
        PortKind::Call,
    );
    let via_check = |port: PortSpec, codec, req, handled| ViaViewCheck {
        port_stream: port.with_wire_type(b_ty),
        codec,
        required_class: req,
        enclosing_pure_regions: &[],
        in_nonblocking_fn: false,
        handled_decode_atoms: handled,
        must_handle_decode_errors: true,
        via_span: sp,
    };
    let all_err = [bad_sym, parse_sym];
    let cases = [
        (in_p, &lossy, None, &all_err[..], true),
        (st_p, &lossy, Some(CodecClass::Codec), &all_err[..], false),
        (st_p, &lossless, Some(CodecClass::Codec), &[][..], false),
        (st_p, &lossless, Some(CodecClass::Codec), &all_err[..], true),
    ];
    for (p, codec, req, handled, want_ok) in cases {
        let res = check_port_via_codec(
            &via_check(p, codec, req, handled),
            &mut arena,
            &mut interner,
        );
        assert_eq!(res.is_ok(), want_ok);
    }

    // End-to-end 4-way differential parity spanning `prelude.codec`, `codec_bin`, & `codec_text`!
    let e2e_src = r#"
main() -> (bool, int, int, int, CodecLayer, CodecLayer) = {
    local stack_a = bin_length_prefixed(#w4, #big).codec_then_layer(utf8Text()).codec_then_layer(lines()).codec_then_layer(escaped());
    local stack_b = bin_delimited(0).codec_then_layer(bin_base64()).codec_then_layer(utf8TextReplace()).codec_then_layer(csv(#rfc4180));
    local canon_stack = bin_fixed_size(8).codec_then_layer(bin_hex()).codec_then_layer(bin_uleb128()).codec_then_layer(escaped());
    local ranks = codec_class_rank(stack_a.class) + codec_class_rank(stack_b.class) + codec_class_rank(canon_stack.class);
    local rebased = codec_rebase_bad_encoding(codec_bad_encoding(12, "escaped", "bad"), stack_a.base_offset);
    local rebased_pos = codec_error_pos(rebased);
    local helpers_ok = bin_zigzag_decode(bin_zigzag_encode(-77)) == -77 && bin_uleb128_size(16384) == 3
        && text_newline_bytes(#crlf) == 2 && text_escape_needed(27) && text_csv_needs_quote(44, 44, 34)
        && codec_is_canonical(canon_stack.class) && codec_is_lossless(stack_a.class);
    (helpers_ok, ranks, rebased_pos, stack_a.base_offset, stack_a, stack_b)
};
"#;
    let rep = verify_differential(
        "r5_codec_verify_e2e_4way",
        e2e_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    for needle in [
        "bool:true,int:4,int:16,int:4",
        "lengthPrefixed_be.utf8Text.lines.escaped",
        "delimited.base64.utf8TextReplace.csv_rfc4180",
    ] {
        assert!(
            rep.aot_canonical.contains(needle),
            "missing `{needle}` in {}",
            rep.aot_canonical
        );
    }
    Ok(())
}
