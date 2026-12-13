//! Comprehensive `#1077` regressions for `R5-01b/bin-codecs` in `zed-rt`:
//! - Exhaustive endian-pinned integer (`u8`..`u64`, `i8`..`i64`) and IEEE-754 float
//!   (`f32`, `f64` with canonical quiet NaN, `-0.0` vs `+0.0`, `±Inf`, subnormals)
//!   round-trips, endian mismatch, and truncation errors at exact base byte offsets,
//! - Canonical minimal-length `uleb128` / zigzag `sleb128` round-trips, overlong/overflow/
//!   truncation rejection, and 1-byte/3-byte/7-byte/whole chunk-boundary invariance,
//! - Zero-copy slice & `RtHeap` `BytesSlice` (`live_objects() == 0`) + streaming
//!   `fixedSize`, `lengthPrefixed`, and `delimited` framing with anti-OOM budget enforcement,
//! - Strict canonical lowercase `hex` and RFC-4648 `base64` (trailing non-zero bits,
//!   padding errors, uppercase/whitespace rejection, chunk-boundary invariance).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::{
    Base64Decoder, BinCodecError, BinCursor, CANON_F32_NAN_BITS, CANON_NAN_BITS, DelimitedDecoder,
    Endian, FixedSizeDecoder, HexDecoder, LengthPrefixedDecoder, LengthWidth, OwnedFrame,
    OwnedWord, RtHeap, VarintDecoder, Word, builtin_atom, canonicalize_f32, canonicalize_f64,
    decode_base64, decode_base64_into, decode_delimited_slice, decode_f32, decode_f32_canonical,
    decode_f64, decode_f64_canonical, decode_f64_word, decode_fixed_size_heap,
    decode_fixed_size_slice, decode_hex, decode_hex_into, decode_i8, decode_i16, decode_i32,
    decode_i64, decode_length_prefixed_heap, decode_length_prefixed_slice, decode_sleb128,
    decode_u8, decode_u16, decode_u32, decode_u64, decode_uleb128, encode_base64, encode_delimited,
    encode_f32, encode_f64, encode_fixed_size, encode_hex, encode_i8, encode_i16, encode_i32,
    encode_i64, encode_length_prefixed, encode_sleb128, encode_u8, encode_u16, encode_u32,
    encode_u64, encode_uleb128, zigzag_decode, zigzag_encode,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn scalar_int_and_ieee_float_roundtrip_endianness_and_canonical_nan() -> TestRes {
    for endian in [Endian::Big, Endian::Little] {
        let mut buf = Vec::new();
        encode_u8(0xa5, &mut buf);
        encode_i8(-128, &mut buf);
        encode_u16(0x1234, endian, &mut buf);
        encode_i16(-12345, endian, &mut buf);
        encode_u32(0xdead_beef, endian, &mut buf);
        encode_i32(i32::MIN, endian, &mut buf);
        encode_u64(0x0123_4567_89ab_cdef, endian, &mut buf);
        encode_i64(i64::MIN, endian, &mut buf);
        encode_f32(-0.0_f32, endian, &mut buf);
        encode_f32(f32::from_bits(0x7fc1_2345), endian, &mut buf); // non-canonical NaN
        encode_f64(-0.0_f64, endian, &mut buf);
        encode_f64(0.0_f64, endian, &mut buf);
        encode_f64(f64::INFINITY, endian, &mut buf);
        encode_f64(f64::NEG_INFINITY, endian, &mut buf);
        encode_f64(f64::from_bits(0x7ff9_abcd_0000_0001), endian, &mut buf); // non-canonical NaN
        encode_f64(f64::from_bits(1), endian, &mut buf); // smallest subnormal

        // Start cursor at outer base offset 100 to verify offset preservation!
        let mut cur = BinCursor::with_base_offset(&buf, 100);
        assert_eq!(decode_u8(&mut cur)?, 0xa5);
        assert_eq!(decode_i8(&mut cur)?, -128);
        assert_eq!(decode_u16(&mut cur, endian)?, 0x1234);
        assert_eq!(decode_i16(&mut cur, endian)?, -12345);
        assert_eq!(decode_u32(&mut cur, endian)?, 0xdead_beef);
        assert_eq!(decode_i32(&mut cur, endian)?, i32::MIN);
        assert_eq!(decode_u64(&mut cur, endian)?, 0x0123_4567_89ab_cdef);
        assert_eq!(decode_i64(&mut cur, endian)?, i64::MIN);

        let f32_neg0 = decode_f32(&mut cur, endian)?;
        assert_eq!(f32_neg0.to_bits(), (-0.0_f32).to_bits());
        let f32_nan = decode_f32(&mut cur, endian)?;
        assert_eq!(f32_nan.to_bits(), CANON_F32_NAN_BITS);

        let f64_neg0 = decode_f64(&mut cur, endian)?;
        assert_eq!(f64_neg0.to_bits(), (-0.0_f64).to_bits());
        let f64_pos0 = decode_f64(&mut cur, endian)?;
        assert_eq!(f64_pos0.to_bits(), 0.0_f64.to_bits());
        assert_eq!(decode_f64(&mut cur, endian)?, f64::INFINITY);
        assert_eq!(decode_f64(&mut cur, endian)?, f64::NEG_INFINITY);
        let f64_nan_word = decode_f64_word(&mut cur, endian)?;
        assert_eq!(f64_nan_word, Word::f64(f64::NAN));
        assert_eq!(f64_nan_word.payload_bits(), CANON_NAN_BITS);
        assert_eq!(decode_f64(&mut cur, endian)?.to_bits(), 1);
        assert!(cur.is_empty());

        // Truncation at end reports exact base offset `100 + buf.len()`.
        let trunc = decode_u16(&mut cur, endian).expect_err("empty cursor must truncate");
        assert_eq!(trunc.base_offset(), 100 + buf.len() as u64);
        assert_eq!(trunc.layer(), "u16");
        const BAD_ENC_ATOM: u32 = 0x1_0001;
        assert_ne!(BAD_ENC_ATOM, builtin_atom::CONTRACT_MISMATCH);
        assert_eq!(trunc.to_atom_word(BAD_ENC_ATOM), Word::atom(BAD_ENC_ATOM));
        assert_ne!(
            trunc.to_atom_word(BAD_ENC_ATOM),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
    }

    // Endianness pin check: BE bytes != LE decoded value.
    let mut be = Vec::new();
    encode_u32(0x0102_0304, Endian::Big, &mut be);
    assert_eq!(be, [0x01, 0x02, 0x03, 0x04]);
    let mut c = BinCursor::new(&be);
    assert_eq!(decode_u32(&mut c, Endian::Little)?, 0x0403_0201);

    // Non-canonical NaN rejected by strict canonical float decoders and canonicalized by standard ones.
    let bad_f32 = 0x7fc1_0001_u32.to_be_bytes();
    let mut c32 = BinCursor::with_base_offset(&bad_f32, 40);
    assert_eq!(
        decode_f32_canonical(&mut c32, Endian::Big),
        Err(BinCodecError::BadEncoding {
            at: 40,
            layer: "f32",
            why: "non-canonical NaN bit pattern",
        })
    );
    let canon32 = CANON_F32_NAN_BITS.to_le_bytes();
    let mut c32_ok = BinCursor::new(&canon32);
    assert_eq!(
        decode_f32_canonical(&mut c32_ok, Endian::Little)?.to_bits(),
        CANON_F32_NAN_BITS
    );
    assert_eq!(canonicalize_f32(1.5).to_bits(), 1.5_f32.to_bits());

    let bad_f64 = 0x7ff8_0000_0000_0001_u64.to_le_bytes();
    let mut c64 = BinCursor::with_base_offset(&bad_f64, 52);
    assert_eq!(
        decode_f64_canonical(&mut c64, Endian::Little),
        Err(BinCodecError::BadEncoding {
            at: 52,
            layer: "f64",
            why: "non-canonical NaN bit pattern",
        })
    );
    let canon64 = CANON_NAN_BITS.to_be_bytes();
    let mut c64_ok = BinCursor::new(&canon64);
    assert_eq!(
        decode_f64_canonical(&mut c64_ok, Endian::Big)?.to_bits(),
        CANON_NAN_BITS
    );
    assert_eq!(canonicalize_f64(-2.25).to_bits(), (-2.25_f64).to_bits());

    // Error rebasing, Display, and sub_cursor base-offset composition.
    let nested = BinCursor::with_base_offset(&[1, 2, 3, 4], 20);
    let mut outer = nested;
    let _ = outer.read_exact(2, "hdr")?;
    let mut child = outer.sub_cursor(2, "body")?;
    assert_eq!(child.base_pos(), 22);
    let _ = child.read_exact(2, "body")?;
    let err = child.read_u8("leaf").expect_err("child EOF");
    assert_eq!(err.base_offset(), 24);
    assert_eq!(err.rebase(10).base_offset(), 34);
    assert!(err.to_string().contains("truncated input at byte 24"));

    // Cover all BinCodecError variants for Display / rebase / layer / to_atom_word.
    let variants = [
        BinCodecError::BadEncoding {
            at: 3,
            layer: "a",
            why: "bad",
        },
        BinCodecError::Truncated {
            at: 4,
            layer: "b",
            need: 2,
            have: 1,
        },
        BinCodecError::FrameTooLarge {
            at: 5,
            layer: "c",
            len: 9,
            max: 4,
        },
        BinCodecError::BudgetExceeded {
            at: 6,
            layer: "d",
            requested: 100,
        },
        BinCodecError::InvalidConfig {
            layer: "e",
            why: "zero",
        },
    ];
    const BAD_ENC_ATOM: u32 = 0x1_0001;
    for e in variants {
        assert!(!e.to_string().is_empty());
        assert!(!e.layer().is_empty());
        let rb = e.rebase(10);
        if matches!(e, BinCodecError::InvalidConfig { .. }) {
            assert_eq!(rb.base_offset(), 0);
            assert_eq!(
                e.to_atom_word(BAD_ENC_ATOM),
                Word::atom(builtin_atom::INVALID_LIMIT)
            );
        } else {
            assert_eq!(rb.base_offset(), e.base_offset() + 10);
        }
    }
    assert_eq!(
        variants[0].to_atom_word(BAD_ENC_ATOM),
        Word::atom(BAD_ENC_ATOM)
    );
    assert_eq!(
        variants[1].to_atom_word(BAD_ENC_ATOM),
        Word::atom(BAD_ENC_ATOM)
    );
    assert_eq!(
        variants[2].to_atom_word(BAD_ENC_ATOM),
        Word::atom(builtin_atom::IO_TOO_LARGE)
    );
    assert_eq!(
        variants[3].to_atom_word(BAD_ENC_ATOM),
        Word::atom(builtin_atom::ALLOC_FAILED)
    );
    Ok(())
}

#[test]
fn canonical_varint_roundtrip_rejections_and_chunk_boundary_invariance() -> TestRes {
    let u_vals: [u64; 10] = [
        0,
        1,
        127,
        128,
        16_383,
        16_384,
        (1 << 28) - 1,
        1 << 28,
        u64::MAX - 1,
        u64::MAX,
    ];
    let mut u_wire = Vec::new();
    let mut expected_pairs = Vec::new();
    for &v in &u_vals {
        let off = 10 + u_wire.len() as u64;
        let n = encode_uleb128(v, &mut u_wire);
        assert!((1..=10).contains(&n));
        expected_pairs.push((off, v));
    }
    let mut cur = BinCursor::with_base_offset(&u_wire, 10);
    for &(_, want) in &expected_pairs {
        assert_eq!(decode_uleb128(&mut cur)?, want);
    }
    assert!(cur.is_empty());

    // Chunk-boundary invariance across 1-byte, 2-byte, 3-byte, 7-byte, and full chunks!
    for chunk_sz in [1usize, 2, 3, 7, u_wire.len()] {
        let mut dec = VarintDecoder::with_base_offset(10);
        let mut got = Vec::new();
        for ch in u_wire.chunks(chunk_sz) {
            dec.push_chunk(ch, &mut got)?;
        }
        dec.finish()?;
        assert_eq!(got, expected_pairs, "chunk_sz={chunk_sz}");
    }
    let _ = VarintDecoder::default();

    // Zigzag signed sleb128 round-trip including i64::MIN / i64::MAX.
    let s_vals: [i64; 9] = [0, -1, 1, -2, 2, -64, 64, i64::MIN, i64::MAX];
    let mut s_wire = Vec::new();
    for &v in &s_vals {
        assert_eq!(zigzag_decode(zigzag_encode(v)), v);
        encode_sleb128(v, &mut s_wire);
    }
    let mut scur = BinCursor::new(&s_wire);
    for &v in &s_vals {
        assert_eq!(decode_sleb128(&mut scur)?, v);
    }
    assert!(scur.is_empty());

    // Canonical rejections: overlong, overflow (10th byte > 1), 11 bytes, truncated.
    let mut c_overlong = BinCursor::with_base_offset(&[0x80, 0x00], 5);
    assert_eq!(
        decode_uleb128(&mut c_overlong),
        Err(BinCodecError::BadEncoding {
            at: 6,
            layer: "uleb128",
            why: "non-canonical overlong varint",
        })
    );
    let overflow_10 = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02];
    let mut c_ovf = BinCursor::with_base_offset(&overflow_10, 7);
    assert_eq!(
        decode_uleb128(&mut c_ovf),
        Err(BinCodecError::BadEncoding {
            at: 16,
            layer: "uleb128",
            why: "varint exceeds 64-bit range",
        })
    );
    let mut c_trunc = BinCursor::with_base_offset(&[0x81, 0x82], 3);
    assert_eq!(
        decode_uleb128(&mut c_trunc),
        Err(BinCodecError::Truncated {
            at: 5,
            layer: "uleb128",
            need: 1,
            have: 0,
        })
    );

    // Streaming decoder error latching on overlong, overflow, and truncation.
    let mut sd1 = VarintDecoder::new();
    let mut out = Vec::new();
    assert!(sd1.push_chunk(&[0x80, 0x00], &mut out).is_err());
    assert!(sd1.push_chunk(&[0x01], &mut out).is_err());
    assert!(sd1.finish().is_err());

    let mut sd2 = VarintDecoder::new();
    assert!(sd2.push_chunk(&overflow_10, &mut out).is_err());
    let mut sd3 = VarintDecoder::new();
    sd3.push_chunk(&[0x81], &mut out)?;
    assert_eq!(
        sd3.finish(),
        Err(BinCodecError::Truncated {
            at: 1,
            layer: "uleb128",
            need: 1,
            have: 0,
        })
    );
    Ok(())
}

#[test]
fn framing_zero_copy_heap_streaming_invariance_and_anti_oom_budget() -> TestRes {
    // 1. fixedSize(4): slice, streaming chunk invariance, RtHeap zero-copy BytesSlice, errors.
    let mut fs_wire = Vec::new();
    encode_fixed_size(b"ABCD", 4, &mut fs_wire)?;
    encode_fixed_size(b"1234", 4, &mut fs_wire)?;
    assert!(encode_fixed_size(b"A", 0, &mut fs_wire).is_err());
    assert!(encode_fixed_size(b"AB", 4, &mut fs_wire).is_err());
    assert!(decode_fixed_size_slice(&mut BinCursor::new(&fs_wire), 0).is_err());

    let mut cur = BinCursor::with_base_offset(&fs_wire, 12);
    let s0 = decode_fixed_size_slice(&mut cur, 4)?;
    let s1 = decode_fixed_size_slice(&mut cur, 4)?;
    assert_eq!((s0.base_offset, s0.bytes), (12, &b"ABCD"[..]));
    assert_eq!((s1.base_offset, s1.bytes), (16, &b"1234"[..]));

    let expected_fs = vec![
        OwnedFrame {
            base_offset: 12,
            payload: b"ABCD".to_vec(),
        },
        OwnedFrame {
            base_offset: 16,
            payload: b"1234".to_vec(),
        },
    ];
    for chunk_sz in [1usize, 2, 3, 5, fs_wire.len()] {
        let mut dec = FixedSizeDecoder::new(4, 12)?;
        let mut frames = Vec::new();
        for ch in fs_wire.chunks(chunk_sz) {
            dec.push_chunk(ch, None, &mut frames)?;
        }
        dec.finish()?;
        assert_eq!(frames, expected_fs);
    }
    assert!(FixedSizeDecoder::new(0, 0).is_err());
    let mut bad_fs = FixedSizeDecoder::new(4, 0)?;
    let mut tmp = Vec::new();
    bad_fs.push_chunk(b"AB", None, &mut tmp)?;
    assert!(bad_fs.finish().is_err());
    assert!(bad_fs.push_chunk(b"CD", None, &mut tmp).is_err());
    assert!(bad_fs.finish().is_err());

    // Zero-copy RtHeap BytesSlice decoding + `live_objects() == 0`!
    let mut heap = RtHeap::new();
    let owned_buf = heap.alloc_bytes_owned(&fs_wire)?;
    let mut hcur = 0usize;
    let hf0 = decode_fixed_size_heap(&mut heap, &owned_buf, &mut hcur, 12, 4)?;
    let hf1 = decode_fixed_size_heap(&mut heap, &owned_buf, &mut hcur, 12, 4)?;
    assert_eq!(hf0.base_offset, 12);
    assert_eq!(heap.inspect_bytes(hf0.bytes.as_ref(&heap)?)?, b"ABCD");
    assert_eq!(hf1.base_offset, 16);
    assert_eq!(heap.inspect_bytes(hf1.bytes.as_ref(&heap)?)?, b"1234");
    assert!(decode_fixed_size_heap(&mut heap, &owned_buf, &mut hcur, 12, 4).is_err());
    assert!(decode_fixed_size_heap(&mut heap, &owned_buf, &mut hcur, 12, 0).is_err());
    let mut h_other = RtHeap::new();
    let foreign = h_other.alloc_bytes_owned(b"0123456789012345678901234")?;
    assert!(decode_fixed_size_heap(&mut heap, &foreign, &mut 0, 0, 4).is_err());
    assert!(decode_fixed_size_heap(&mut heap, &OwnedWord::unit(), &mut 0, 0, 4).is_err());
    let fs_oom_wire = b"01234567890123456789012345678901";
    let fs_exact_limit = {
        let mut probe = RtHeap::new();
        let pb = probe.alloc_bytes_owned(fs_oom_wire)?;
        let bytes = probe.stats().live_bytes;
        probe.release(pb).map_err(|e| e.error)?;
        bytes
    };
    let mut tight_fs_heap = RtHeap::with_memory_limit(fs_exact_limit);
    let tight_fs_buf = tight_fs_heap.alloc_bytes_owned(fs_oom_wire)?;
    assert_eq!(
        decode_fixed_size_heap(&mut tight_fs_heap, &tight_fs_buf, &mut 0, 12, 24).unwrap_err(),
        BinCodecError::BudgetExceeded {
            at: 12,
            layer: "fixedSize",
            requested: 32,
        }
    );
    tight_fs_heap.release(tight_fs_buf).map_err(|e| e.error)?;
    assert_eq!(tight_fs_heap.live_objects(), 0);
    h_other.release(foreign).map_err(|e| e.error)?;
    heap.release(hf0.bytes).map_err(|e| e.error)?;
    heap.release(hf1.bytes).map_err(|e| e.error)?;
    heap.release(owned_buf).map_err(|e| e.error)?;
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(h_other.live_objects(), 0);

    // 2. lengthPrefixed across all 4 widths (W1/W2/W4/W8) & both endians + anti-OOM!
    for width in [
        LengthWidth::W1,
        LengthWidth::W2,
        LengthWidth::W4,
        LengthWidth::W8,
    ] {
        for endian in [Endian::Big, Endian::Little] {
            let mut lp_wire = Vec::new();
            encode_length_prefixed(b"", width, endian, 64, &mut lp_wire)?;
            encode_length_prefixed(b"hello", width, endian, 64, &mut lp_wire)?;
            encode_length_prefixed(b"zed-bin", width, endian, 64, &mut lp_wire)?;
            assert!(encode_length_prefixed(b"toolong", width, endian, 4, &mut lp_wire).is_err());

            let mut lcur = BinCursor::with_base_offset(&lp_wire, 5);
            let a = decode_length_prefixed_slice(&mut lcur, width, endian, 64)?;
            let b = decode_length_prefixed_slice(&mut lcur, width, endian, 64)?;
            let c = decode_length_prefixed_slice(&mut lcur, width, endian, 64)?;
            assert_eq!(a.bytes, b"");
            assert_eq!(b.bytes, b"hello");
            assert_eq!(c.bytes, b"zed-bin");
            assert!(lcur.is_empty());

            let want = vec![
                OwnedFrame {
                    base_offset: a.base_offset,
                    payload: a.bytes.to_vec(),
                },
                OwnedFrame {
                    base_offset: b.base_offset,
                    payload: b.bytes.to_vec(),
                },
                OwnedFrame {
                    base_offset: c.base_offset,
                    payload: c.bytes.to_vec(),
                },
            ];
            for chunk_sz in [1usize, 3, 7, lp_wire.len()] {
                let mut ldec = LengthPrefixedDecoder::new(width, endian, 64, 5);
                let mut got = Vec::new();
                for ch in lp_wire.chunks(chunk_sz) {
                    ldec.push_chunk(ch, None, &mut got)?;
                }
                ldec.finish()?;
                assert_eq!(got, want);
            }
        }
    }

    // Zero-copy RtHeap lengthPrefixed decoding + oversized / budget / truncation failures.
    let mut lp_wire = Vec::new();
    encode_length_prefixed(b"frame0", LengthWidth::W4, Endian::Big, 64, &mut lp_wire)?;
    let owned_lp = heap.alloc_bytes_owned(&lp_wire)?;
    let mut lp_pos = 0usize;
    let hlp = decode_length_prefixed_heap(
        &mut heap,
        &owned_lp,
        &mut lp_pos,
        20,
        LengthWidth::W4,
        Endian::Big,
        64,
    )?;
    assert_eq!(hlp.base_offset, 24);
    assert_eq!(heap.inspect_bytes(hlp.bytes.as_ref(&heap)?)?, b"frame0");
    assert!(
        decode_length_prefixed_heap(
            &mut heap,
            &owned_lp,
            &mut lp_pos,
            20,
            LengthWidth::W4,
            Endian::Big,
            64
        )
        .is_err()
    );
    assert!(
        decode_length_prefixed_heap(
            &mut heap,
            &owned_lp,
            &mut 0,
            20,
            LengthWidth::W4,
            Endian::Big,
            3
        )
        .is_err()
    );
    assert!(
        decode_length_prefixed_heap(
            &mut heap,
            &OwnedWord::unit(),
            &mut 0,
            0,
            LengthWidth::W4,
            Endian::Big,
            64
        )
        .is_err()
    );
    let lp_heap_wire: Vec<u8> =
        [24u32.to_be_bytes().as_slice(), b"012345678901234567890123"].concat();
    let foreign_lp = h_other.alloc_bytes_owned(&lp_heap_wire)?;
    assert!(matches!(
        decode_length_prefixed_heap(
            &mut heap,
            &foreign_lp,
            &mut 0,
            0,
            LengthWidth::W4,
            Endian::Big,
            64
        ),
        Err(BinCodecError::InvalidConfig {
            layer: "lengthPrefixed",
            ..
        })
    ));
    h_other.release(foreign_lp).map_err(|e| e.error)?;
    let trunc_lp_buf = heap.alloc_bytes_owned(&[0, 0, 0, 10, b'a', b'b'])?;
    assert_eq!(
        decode_length_prefixed_heap(
            &mut heap,
            &trunc_lp_buf,
            &mut 0,
            20,
            LengthWidth::W4,
            Endian::Big,
            64
        )
        .unwrap_err(),
        BinCodecError::Truncated {
            at: 24,
            layer: "lengthPrefixed",
            need: 10,
            have: 2,
        }
    );
    heap.release(trunc_lp_buf).map_err(|e| e.error)?;
    let lp_exact_limit = {
        let mut probe = RtHeap::new();
        let pb = probe.alloc_bytes_owned(&lp_heap_wire)?;
        let bytes = probe.stats().live_bytes;
        probe.release(pb).map_err(|e| e.error)?;
        bytes
    };
    let mut tight_lp_heap = RtHeap::with_memory_limit(lp_exact_limit);
    let tight_lp_buf = tight_lp_heap.alloc_bytes_owned(&lp_heap_wire)?;
    assert_eq!(
        decode_length_prefixed_heap(
            &mut tight_lp_heap,
            &tight_lp_buf,
            &mut 0,
            20,
            LengthWidth::W4,
            Endian::Big,
            64
        )
        .unwrap_err(),
        BinCodecError::BudgetExceeded {
            at: 24,
            layer: "lengthPrefixed",
            requested: 32,
        }
    );
    tight_lp_heap.release(tight_lp_buf).map_err(|e| e.error)?;
    assert_eq!(tight_lp_heap.live_objects(), 0);
    heap.release(hlp.bytes).map_err(|e| e.error)?;
    heap.release(owned_lp).map_err(|e| e.error)?;
    assert_eq!(heap.live_objects(), 0);

    // Anti-OOM: huge declared length `u64::MAX` fails immediately with `FrameTooLarge` (0 B alloc)
    // and tight `RtHeap` budget rejects before payload allocation with `BudgetExceeded`!
    let huge_hdr = u64::MAX.to_be_bytes();
    assert_eq!(
        decode_length_prefixed_slice(
            &mut BinCursor::with_base_offset(&huge_hdr, 8),
            LengthWidth::W8,
            Endian::Big,
            1024,
        ),
        Err(BinCodecError::FrameTooLarge {
            at: 8,
            layer: "lengthPrefixed",
            len: u64::MAX,
            max: 1024,
        })
    );
    let mut oom_dec = LengthPrefixedDecoder::new(LengthWidth::W8, Endian::Big, 1024, 8);
    assert!(oom_dec.push_chunk(&huge_hdr, None, &mut tmp).is_err());
    assert!(oom_dec.push_chunk(&[0], None, &mut tmp).is_err());
    assert!(oom_dec.finish().is_err());

    let tight_heap = RtHeap::with_memory_limit(16);
    let mut bud_dec = LengthPrefixedDecoder::new(LengthWidth::W4, Endian::Big, 1024, 0);
    let hdr_64 = 64u32.to_be_bytes();
    assert_eq!(
        bud_dec.push_chunk(&hdr_64, Some(&tight_heap), &mut tmp),
        Err(BinCodecError::BudgetExceeded {
            at: 4,
            layer: "lengthPrefixed",
            requested: 64,
        })
    );
    let mut trunc_hdr = LengthPrefixedDecoder::new(LengthWidth::W4, Endian::Big, 64, 0);
    trunc_hdr.push_chunk(&[0, 0], None, &mut tmp)?;
    assert!(trunc_hdr.finish().is_err());
    let mut trunc_pay = LengthPrefixedDecoder::new(LengthWidth::W4, Endian::Big, 64, 0);
    trunc_pay.push_chunk(&[0, 0, 0, 5, b'a', b'b'], None, &mut tmp)?;
    assert!(trunc_pay.finish().is_err());

    // 3. delimited(0x00): lossless encode/decode, chunk-boundary invariance, max cap, truncation.
    let mut d_wire = Vec::new();
    encode_delimited(b"", 0, 16, &mut d_wire)?;
    encode_delimited(b"alpha", 0, 16, &mut d_wire)?;
    encode_delimited(b"beta", 0, 16, &mut d_wire)?;
    assert!(encode_delimited(b"a\0b", 0, 16, &mut d_wire).is_err());
    assert!(encode_delimited(b"0123456789abcdefX", 0, 16, &mut d_wire).is_err());

    let mut dcur = BinCursor::with_base_offset(&d_wire, 3);
    let d0 = decode_delimited_slice(&mut dcur, 0, 16)?;
    let d1 = decode_delimited_slice(&mut dcur, 0, 16)?;
    let d2 = decode_delimited_slice(&mut dcur, 0, 16)?;
    assert_eq!((d0.base_offset, d0.bytes), (3, &b""[..]));
    assert_eq!((d1.base_offset, d1.bytes), (4, &b"alpha"[..]));
    assert_eq!((d2.base_offset, d2.bytes), (10, &b"beta"[..]));
    assert_eq!(
        decode_delimited_slice(&mut BinCursor::new(b"abcdef"), 0, 4),
        Err(BinCodecError::FrameTooLarge {
            at: 0,
            layer: "delimited",
            len: 5,
            max: 4
        })
    );
    assert_eq!(
        decode_delimited_slice(&mut BinCursor::new(b"abc"), 0, 8),
        Err(BinCodecError::Truncated {
            at: 3,
            layer: "delimited",
            need: 1,
            have: 0
        })
    );

    let want_d = vec![
        OwnedFrame {
            base_offset: 3,
            payload: b"".to_vec(),
        },
        OwnedFrame {
            base_offset: 4,
            payload: b"alpha".to_vec(),
        },
        OwnedFrame {
            base_offset: 10,
            payload: b"beta".to_vec(),
        },
    ];
    for chunk_sz in [1usize, 2, 3, 7, d_wire.len()] {
        let mut ddec = DelimitedDecoder::new(0, 16, 3);
        let mut got = Vec::new();
        for ch in d_wire.chunks(chunk_sz) {
            ddec.push_chunk(ch, None, &mut got)?;
        }
        ddec.finish()?;
        assert_eq!(got, want_d);
    }
    let mut d_big = DelimitedDecoder::new(0, 4, 0);
    assert!(d_big.push_chunk(b"12345", None, &mut tmp).is_err());
    assert!(d_big.push_chunk(b"\0", None, &mut tmp).is_err());
    assert!(d_big.finish().is_err());
    let mut d_tr = DelimitedDecoder::new(0, 8, 0);
    d_tr.push_chunk(b"abc", None, &mut tmp)?;
    assert!(d_tr.finish().is_err());
    Ok(())
}

#[test]
fn canonical_hex_and_base64_roundtrip_rejections_and_streaming_invariance() -> TestRes {
    let payload: Vec<u8> = (0..=255u8).collect();
    // 1. Hex round-trip (empty + 0..=255), zero-alloc decode_hex_into, chunk invariance.
    let mut hex_enc = Vec::new();
    assert_eq!(encode_hex(&payload, &mut hex_enc), 512);
    let mut hex_dec = Vec::new();
    assert_eq!(decode_hex(&hex_enc, 10, None, &mut hex_dec)?, 256);
    assert_eq!(hex_dec, payload);
    let mut hex_fixed = [0u8; 256];
    assert_eq!(decode_hex_into(&hex_enc, 0, &mut hex_fixed)?, 256);
    assert_eq!(&hex_fixed[..], &payload[..]);
    assert!(decode_hex_into(&hex_enc, 0, &mut [0u8; 4]).is_err());
    assert_eq!(decode_hex(b"", 0, None, &mut Vec::new())?, 0);

    for chunk_sz in [1usize, 2, 3, 7, hex_enc.len()] {
        let mut hdec = HexDecoder::new(10);
        let mut out = Vec::new();
        for ch in hex_enc.chunks(chunk_sz) {
            hdec.push_chunk(ch, None, &mut out)?;
        }
        hdec.finish()?;
        assert_eq!(out, payload);
    }

    // Strict canonical hex rejections: uppercase, non-hex, odd length, budget exceeded.
    assert_eq!(
        decode_hex(b"abCD", 10, None, &mut Vec::new()),
        Err(BinCodecError::BadEncoding {
            at: 12,
            layer: "hex",
            why: "non-canonical uppercase hex digit",
        })
    );
    assert_eq!(
        decode_hex(b"0g", 5, None, &mut Vec::new()),
        Err(BinCodecError::BadEncoding {
            at: 6,
            layer: "hex",
            why: "invalid hexadecimal byte",
        })
    );
    assert_eq!(
        decode_hex(b"abc", 2, None, &mut Vec::new()),
        Err(BinCodecError::Truncated {
            at: 4,
            layer: "hex",
            need: 2,
            have: 1
        })
    );
    assert_eq!(
        decode_hex_into(b"abc", 2, &mut [0u8; 2]),
        Err(BinCodecError::Truncated {
            at: 4,
            layer: "hex",
            need: 2,
            have: 1
        })
    );
    let tight = RtHeap::with_memory_limit(4);
    assert!(matches!(
        decode_hex(&hex_enc, 0, Some(&tight), &mut Vec::new()),
        Err(BinCodecError::BudgetExceeded { .. })
    ));
    let mut h_bad = HexDecoder::new(0);
    assert!(h_bad.push_chunk(b"ZZ", None, &mut Vec::new()).is_err());
    assert!(h_bad.push_chunk(b"00", None, &mut Vec::new()).is_err());
    assert!(h_bad.finish().is_err());
    let mut h_odd = HexDecoder::new(3);
    h_odd.push_chunk(b"a", None, &mut Vec::new())?;
    assert_eq!(
        h_odd.finish(),
        Err(BinCodecError::Truncated {
            at: 3,
            layer: "hex",
            need: 2,
            have: 1
        })
    );

    // 2. Base64 RFC-4648 canonical round-trips across all length mod-3 classes (0, 1, 2).
    let vectors: &[(&[u8], &[u8])] = &[
        (b"", b""),
        (b"f", b"Zg=="),
        (b"fo", b"Zm8="),
        (b"foo", b"Zm9v"),
        (b"foob", b"Zm9vYg=="),
        (b"fooba", b"Zm9vYmE="),
        (b"foobar", b"Zm9vYmFy"),
        (&payload, b""),
    ];
    for &(raw, known_b64) in vectors {
        let mut enc = Vec::new();
        encode_base64(raw, &mut enc);
        if !known_b64.is_empty() || raw.is_empty() {
            assert_eq!(&enc[..], known_b64);
        }
        let mut dec = Vec::new();
        decode_base64(&enc, 20, None, &mut dec)?;
        assert_eq!(&dec[..], raw);
        let mut dst = vec![0u8; raw.len()];
        assert_eq!(decode_base64_into(&enc, 20, &mut dst)?, raw.len());
        assert_eq!(&dst[..], raw);

        for chunk_sz in [1usize, 2, 3, 5, enc.len().max(1)] {
            let mut bdec = Base64Decoder::new(20);
            let mut out = Vec::new();
            for ch in enc.chunks(chunk_sz) {
                bdec.push_chunk(ch, None, &mut out)?;
            }
            bdec.finish()?;
            assert_eq!(&out[..], raw);
        }
    }
    assert!(decode_base64_into(b"Zm9v", 0, &mut [0u8; 1]).is_err());

    // Strict canonical base64 rejections: non-zero unused trailing bits, bad padding, trailing data, odd length!
    // "Zh==" has 'h' = 33 (low 4 bits = 1 != 0) -> non-canonical trailing bits!
    assert_eq!(
        decode_base64(b"Zh==", 10, None, &mut Vec::new()),
        Err(BinCodecError::BadEncoding {
            at: 11,
            layer: "base64",
            why: "non-canonical base64 trailing bits",
        })
    );
    // "Zm9=" has '9' = 61 (low 2 bits = 1 != 0) -> non-canonical trailing bits!
    assert_eq!(
        decode_base64(b"Zm9=", 10, None, &mut Vec::new()),
        Err(BinCodecError::BadEncoding {
            at: 12,
            layer: "base64",
            why: "non-canonical base64 trailing bits",
        })
    );
    assert_eq!(
        decode_base64(b"Zg=A", 10, None, &mut Vec::new()),
        Err(BinCodecError::BadEncoding {
            at: 13,
            layer: "base64",
            why: "invalid base64 padding sequence",
        })
    );
    assert_eq!(
        decode_base64(b"Zg==Zm9v", 10, None, &mut Vec::new()),
        Err(BinCodecError::BadEncoding {
            at: 14,
            layer: "base64",
            why: "trailing data after base64 padding",
        })
    );
    assert_eq!(
        decode_base64(b"Zm9!", 10, None, &mut Vec::new()),
        Err(BinCodecError::BadEncoding {
            at: 13,
            layer: "base64",
            why: "invalid base64 alphabet byte",
        })
    );
    assert_eq!(
        decode_base64(b"Zm9", 10, None, &mut Vec::new()),
        Err(BinCodecError::Truncated {
            at: 10,
            layer: "base64",
            need: 4,
            have: 3
        })
    );
    assert_eq!(
        decode_base64_into(b"Zm9", 10, &mut [0u8; 3]),
        Err(BinCodecError::Truncated {
            at: 10,
            layer: "base64",
            need: 4,
            have: 3
        })
    );
    let mut b_stream_bad = Base64Decoder::new(10);
    b_stream_bad.push_chunk(b"Zg==", None, &mut Vec::new())?;
    assert_eq!(
        b_stream_bad.push_chunk(b"Zm9v", None, &mut Vec::new()),
        Err(BinCodecError::BadEncoding {
            at: 14,
            layer: "base64",
            why: "trailing data after base64 padding",
        })
    );
    assert!(
        b_stream_bad
            .push_chunk(b"AAAA", None, &mut Vec::new())
            .is_err()
    );
    assert!(b_stream_bad.finish().is_err());
    let mut b_trunc = Base64Decoder::new(4);
    b_trunc.push_chunk(b"Zm", None, &mut Vec::new())?;
    assert_eq!(
        b_trunc.finish(),
        Err(BinCodecError::Truncated {
            at: 4,
            layer: "base64",
            need: 4,
            have: 2
        })
    );
    Ok(())
}
