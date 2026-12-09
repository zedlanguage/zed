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

#[path = "support/r5_codec_laws.rs"]
mod codec_laws;

#[test]
fn composed_multi_layer_then_stacks_roundtrip_and_rebased_error_offsets() -> TestRes {
    let mut rng = SplitMix64(0x5A45_445F_5448_454E);
    framed_escape_laws(&mut rng)?;
    framed_csv_laws(&mut rng)?;
    delimited_varint_laws(&mut rng)
}

fn framed_escape_laws(rng: &mut SplitMix64) -> TestRes {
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
    let _ = lit.next().ok_or("missing line 0")?;
    let l1 = lit.next().ok_or("missing line 1")?;
    let err_a = decode_escaped(l1.text, l1.base_offset, None, &mut String::new())
        .err()
        .ok_or("expected malformed codec input to fail")?;
    assert_eq!(err_a.base_offset(), 16);
    assert_eq!(bad_a[16], b'\\');
    Ok(())
}

fn framed_csv_laws(rng: &mut SplitMix64) -> TestRes {
    let csv_cfg = CsvConfig::rfc4180();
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
        .err()
        .ok_or("expected malformed codec input to fail")?
        .rebase(bf1.base_offset);
    assert_eq!(err_b.base_offset(), 8);
    assert_eq!(err_b.pos().ok_or("missing position")?.line, 2);
    Ok(())
}

fn delimited_varint_laws(rng: &mut SplitMix64) -> TestRes {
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
    assert_eq!(
        decode_uleb128(&mut vc)
            .err()
            .ok_or("expected malformed codec input to fail")?
            .base_offset(),
        5
    );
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

        malformed_binary(&mut rng, &raw, max_off);
        let txt = malformed_text(&mut rng, &raw, max_off, &csv_cfg)?;
        malformed_heap(&raw, &txt, iter, &csv_cfg)?;
    }
    Ok(())
}

fn malformed_binary(rng: &mut SplitMix64, raw: &[u8], max_off: u64) {
    for r in [
        decode_uleb128(&mut BinCursor::new(raw)).map(|_| ()),
        decode_length_prefixed_slice(&mut BinCursor::new(raw), LengthWidth::W8, Endian::Big, 64)
            .map(|_| ()),
        decode_delimited_slice(&mut BinCursor::new(raw), 0, 64).map(|_| ()),
        decode_hex(raw, 0, None, &mut Vec::new()).map(|_| ()),
        decode_base64(raw, 0, None, &mut Vec::new()).map(|_| ()),
    ] {
        if let Err(e) = r {
            assert!(e.base_offset() <= max_off);
        }
    }
    let (mut lp_st, mut lp_out) = (
        LengthPrefixedDecoder::new(LengthWidth::W8, Endian::Big, 64, 0),
        Vec::new(),
    );
    for ch in rng.random_byte_splits(raw) {
        if let Err(e) = lp_st.push_chunk(ch, None, &mut lp_out) {
            assert!(e.base_offset() <= max_off);
            break;
        }
    }
    let _ = lp_st.finish();
}

fn malformed_text(
    rng: &mut SplitMix64,
    raw: &[u8],
    max_off: u64,
    csv_cfg: &CsvConfig,
) -> Result<String, Box<dyn Error>> {
    for mode in [InvalidMode::Strict, InvalidMode::Replace] {
        for r in [
            decode_utf8(raw, mode, 0, None, &mut String::new()),
            decode_utf16(raw, Endian::Big, mode, 0, None, &mut String::new()),
            decode_utf32(raw, Endian::Little, mode, 0, None, &mut String::new()),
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
    for ch in rng.random_byte_splits(raw) {
        if u8_st.push_chunk(ch, None, &mut u8_buf).is_err() {
            break;
        }
        assert!(u8_st.pending_bytes() <= 3);
    }
    let _ = u8_st.finish(None, &mut u8_buf);

    let mut txt = String::new();
    decode_utf8(raw, InvalidMode::Replace, 0, None, &mut txt)?;
    let txt_max = txt.len() as u64;
    for r in [
        decode_csv(&txt, csv_cfg, 0, None, &mut Vec::new()),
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
    Ok(txt)
}

fn malformed_heap(raw: &[u8], txt: &str, iter: usize, csv_cfg: &CsvConfig) -> TestRes {
    let mut heap = if (iter & 3) == 0 {
        RtHeap::with_memory_limit(128)
    } else {
        RtHeap::new()
    };
    if let Ok(owned) = heap.alloc_bytes_owned(raw) {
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
    if let Ok(arr) = decode_lines_heap(&mut heap, txt, 0) {
        heap.release(arr).map_err(|e| e.error)?;
    }
    assert_eq!(heap.live_objects(), 0);
    if let Ok(arr) = decode_csv_heap(&mut heap, txt, csv_cfg, 0) {
        heap.release(arr).map_err(|e| e.error)?;
    }
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

fn lattice_specs(arena: &mut TypeArena, interner: &mut Interner, sp: Span) -> Vec<CodecSpec> {
    let fail = build_codec_failure_types(arena, interner);
    let (b_ty, s_ty) = (arena.bytes_ty, arena.str_ty);
    [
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
        let s = CodecSpec::new(interner.intern(n), cls, rt, w, v, arena, sp);
        if m == CodecErrorMask::EMPTY {
            s
        } else {
            s.with_errors(et, m)
        }
    })
    .collect()
}

#[test]
fn static_via_then_lattice_checks() -> TestRes {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let bad_sym = interner.intern("badEncoding");
    let parse_sym = interner.intern("parseError");
    let b_ty = arena.bytes_ty;
    let specs = lattice_specs(&mut arena, &mut interner, sp);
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
    port_classes(
        &mut arena,
        &mut interner,
        &lossy,
        &lossless,
        [bad_sym, parse_sym],
        b_ty,
        sp,
    );
    Ok(())
}

fn port_classes(
    arena: &mut TypeArena,
    interner: &mut Interner,
    lossy: &CodecSpec,
    lossless: &CodecSpec,
    all_err: [zed_intern::SymId; 2],
    b_ty: zed_types::TypeId,
    sp: Span,
) {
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
    let cases = [
        (in_p, lossy, None, &all_err[..], true),
        (st_p, lossy, Some(CodecClass::Codec), &all_err[..], false),
        (st_p, lossless, Some(CodecClass::Codec), &[][..], false),
        (st_p, lossless, Some(CodecClass::Codec), &all_err[..], true),
    ];
    for (p, codec, req, handled, want_ok) in cases {
        let res = check_port_via_codec(&via_check(p, codec, req, handled), arena, interner);
        assert_eq!(res.is_ok(), want_ok);
    }
}

#[test]
fn compiled_codec_programs_agree_across_all_four_tiers() -> TestRes {
    macro_rules! fixture {
        ($name:literal) => {
            (
                $name,
                include_str!(concat!("fixtures/r5_codecs/", $name, ".zed")),
                include_str!(concat!("fixtures/r5_codecs/", $name, ".expected")),
            )
        };
    }
    for (name, source, expected) in [
        fixture!("binary"),
        fixture!("text"),
        fixture!("archive"),
        fixture!("invalid"),
        fixture!("scalars"),
        fixture!("unicode"),
        fixture!("positions"),
    ] {
        let rep = verify_differential(name, source, &OracleConfig::default())?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);
        assert_eq!(rep.aot_canonical, expected.trim_end());
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        eprintln!("{name} ELF={} {}", rep.aot_size_bytes, rep.aot_canonical);
    }
    Ok(())
}

#[path = "support/r5_codec_surface.rs"]
mod codec_surface;
