//! Hardware-PMU & heap-allocation `1x -> 8x` scaling benchmarks and fail-closed
//! negative controls for `zed-rt` zero-copy `Bytes`, varint, LE scalar/frame
//! `codec_bin`, and SWAR ASCII/UTF-8 `Rope` fast paths.
//!
//! Fixtures are constructed outside measured closures and returned by value so
//! `OwnedWord` release / `Drop` executes strictly after PMU and allocator
//! counters stop, verifying `live_objects() == 0` and `unique_poison_trips() == 0`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_rt::codec_bin::{
    BinCursor, Endian, LengthWidth, VarintDecoder, decode_f32, decode_f64, decode_fixed_size_heap,
    decode_fixed_size_slice, decode_i16, decode_i32, decode_i64, decode_length_prefixed_heap,
    decode_length_prefixed_slice, decode_sleb128, decode_u16, decode_u32, decode_u64,
    decode_uleb128, encode_f32, encode_f64, encode_i16, encode_i32, encode_i64,
    encode_length_prefixed, encode_sleb128, encode_u16, encode_u32, encode_u64, encode_uleb128,
    encode_uleb128_buf,
};
use zed_rt::{OwnedWord, RtError, RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct OwnedFixture {
    heap: RtHeap,
    roots: Vec<OwnedWord>,
}

impl Drop for OwnedFixture {
    fn drop(&mut self) {
        for root in self.roots.drain(..) {
            assert!(self.heap.release(root).is_ok());
        }
        assert_eq!(self.heap.live_objects(), 0);
        assert_eq!(self.heap.unique_poison_trips(), 0);
    }
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[audit_rt_bytes_rope_codec_fastpath_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

#[test]
fn bytes_slice_zero_copy_o1() -> TestRes {
    // 1. Borrowed fixed-size zero-copy slice over n vs 8n bytes: O(1) work, 0 B heap.
    let slice_rep = check_scaling_fresh(
        "bytes_slice_borrowed_o1",
        8_192,
        5,
        |n| (vec![0x5Au8; n], n),
        |(buf, n)| -> Result<usize, String> {
            let mut sum = 0usize;
            for _ in 0..256 {
                let mut cur = BinCursor::new(&buf);
                let frame = decode_fixed_size_slice(&mut cur, n).map_err(|e| e.to_string())?;
                sum = sum.wrapping_add(frame.bytes.len());
            }
            Ok(black_box(sum))
        },
    )?;
    log_report(&slice_rep);
    slice_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    slice_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 2. RtHeap full-range BytesSlice view over n vs 8n bytes: O(1) work, 0 payload copy.
    let full_rep = check_scaling_fresh(
        "bytes_slice_heap_full_o1",
        8_192,
        5,
        |n| {
            let mut heap = RtHeap::new();
            let raw = vec![0xA5u8; n];
            let word = heap.alloc_bytes_owned(&raw).expect("alloc_bytes");
            let views = Vec::with_capacity(64);
            (heap, word, views, n)
        },
        |(mut heap, word, mut views, n)| -> Result<(OwnedFixture, usize), String> {
            let mut sum = 0usize;
            for _ in 0..64 {
                let mut pos = 0usize;
                let frame = decode_fixed_size_heap(&mut heap, &word, &mut pos, 0, n)
                    .map_err(|e| e.to_string())?;
                sum = sum.wrapping_add(
                    heap.inspect_bytes(frame.bytes.as_ref(&heap).map_err(|e| e.to_string())?)
                        .map_err(|e| e.to_string())?
                        .len(),
                );
                views.push(frame.bytes);
            }
            views.push(word);
            Ok(black_box((OwnedFixture { heap, roots: views }, sum)))
        },
    )?;
    log_report(&full_rep);
    full_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 3. RtHeap proper sub-slice view over n vs 8n bytes: O(1) work, fixed header only.
    let sub_rep = check_scaling_fresh(
        "bytes_slice_heap_sub_o1",
        8_192,
        5,
        |n| {
            let mut heap = RtHeap::new();
            let raw = vec![0x3Cu8; n];
            let word = heap.alloc_bytes_owned(&raw).expect("alloc_bytes");
            let views = Vec::with_capacity(64);
            (heap, word, views, n)
        },
        |(mut heap, word, mut views, n)| -> Result<(OwnedFixture, usize), String> {
            let mut sum = 0usize;
            for _ in 0..64 {
                let mut pos = 16usize;
                let frame = decode_fixed_size_heap(&mut heap, &word, &mut pos, 0, n - 32)
                    .map_err(|e| e.to_string())?;
                sum = sum.wrapping_add(
                    heap.inspect_bytes(frame.bytes.as_ref(&heap).map_err(|e| e.to_string())?)
                        .map_err(|e| e.to_string())?
                        .len(),
                );
                views.push(frame.bytes);
            }
            views.push(word);
            Ok(black_box((OwnedFixture { heap, roots: views }, sum)))
        },
    )?;
    log_report(&sub_rep);
    sub_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    sub_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn varint_decode_encode_linear() -> TestRes {
    // 1. Pre-sized buffer encode + decode of 1-byte hot tags & multi-byte varints: 0 B alloc.
    let rep = check_scaling_fresh(
        "varint_decode_encode_linear",
        4_096,
        3,
        |n| {
            let mut vals = Vec::with_capacity(n);
            for i in 0..n as u64 {
                // ~75% 1-byte hot Protobuf tags/small counts, ~25% multi-byte varints.
                let v = if i & 3 != 0 {
                    i & 0x7F
                } else {
                    (i << 11) ^ 0x1_2345
                };
                vals.push(v);
            }
            let buf = Vec::with_capacity(n * 12);
            (vals, buf)
        },
        |(vals, mut buf)| -> Result<(u64, i64), String> {
            for &v in &vals {
                encode_uleb128(v, &mut buf);
                encode_sleb128((v as i64) - 64, &mut buf);
            }
            let mut cur = BinCursor::new(&buf);
            let mut u_sum = 0u64;
            let mut s_sum = 0i64;
            for &expected in &vals {
                let u = decode_uleb128(&mut cur).map_err(|e| e.to_string())?;
                let s = decode_sleb128(&mut cur).map_err(|e| e.to_string())?;
                assert_eq!(u, expected);
                assert_eq!(s, (expected as i64) - 64);
                u_sum = u_sum.wrapping_add(u);
                s_sum = s_sum.wrapping_add(s);
            }
            assert!(cur.remaining().is_empty());
            Ok(black_box((u_sum, s_sum)))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "varint ratio {:.2}x",
        rep.work_ratio
    );

    // 2. Streaming VarintDecoder across chunked 1-byte + multi-byte stream: 0 B extra alloc.
    let stream_rep = check_scaling_fresh(
        "varint_stream_decode_linear",
        4_096,
        3,
        |n| {
            let mut wire = Vec::with_capacity(n * 6);
            for i in 0..n as u64 {
                let v = if i & 3 != 0 {
                    i & 0x7F
                } else {
                    (i & 0xFFF) * 313
                };
                encode_uleb128(v, &mut wire);
            }
            let out = Vec::with_capacity(n);
            (wire, out, n)
        },
        |(wire, mut out, n)| -> Result<u64, String> {
            let mut dec = VarintDecoder::new();
            for chunk in wire.chunks(64) {
                dec.push_chunk(chunk, &mut out).map_err(|e| e.to_string())?;
            }
            dec.finish().map_err(|e| e.to_string())?;
            assert_eq!(out.len(), n);
            let mut sum = 0u64;
            for &(_off, v) in &out {
                sum = sum.wrapping_add(v);
            }
            Ok(black_box(sum))
        },
    )?;
    log_report(&stream_rep);
    stream_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    stream_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        stream_rep.work_ratio <= PREFERRED_RATIO,
        "varint stream ratio {:.2}x",
        stream_rep.work_ratio
    );
    Ok(())
}

#[test]
fn codec_bin_roundtrip_linear() -> TestRes {
    // 1. Pre-sized LE/BE scalar + length-prefixed slice roundtrip: 0 B alloc, linear work.
    let scalar_rep = check_scaling_fresh(
        "codec_bin_scalar_roundtrip_linear",
        2_048,
        3,
        |n| {
            let wire = Vec::with_capacity(n * 64);
            (wire, n)
        },
        |(mut wire, n)| -> Result<(u64, f64), String> {
            let payload = b"telemetry-payload";
            for i in 0..n as u64 {
                encode_u16((i & 0xFFFF) as u16, Endian::Little, &mut wire);
                encode_i16(-((i & 0x7FFF) as i16), Endian::Big, &mut wire);
                encode_u32(i as u32, Endian::Little, &mut wire);
                encode_i32(-(i as i32), Endian::Little, &mut wire);
                encode_u64(i.wrapping_mul(1_000_003), Endian::Little, &mut wire);
                encode_i64(-(i as i64) * 7, Endian::Big, &mut wire);
                encode_f32((i as f32) * 0.25, Endian::Little, &mut wire);
                encode_f64((i as f64) * 0.125, Endian::Little, &mut wire);
                encode_length_prefixed(payload, LengthWidth::W2, Endian::Little, 1024, &mut wire)
                    .map_err(|e| e.to_string())?;
            }
            let mut cur = BinCursor::new(&wire);
            let mut acc_u = 0u64;
            let mut acc_f = 0.0f64;
            for i in 0..n as u64 {
                let a = decode_u16(&mut cur, Endian::Little).map_err(|e| e.to_string())?;
                let b = decode_i16(&mut cur, Endian::Big).map_err(|e| e.to_string())?;
                let c = decode_u32(&mut cur, Endian::Little).map_err(|e| e.to_string())?;
                let d = decode_i32(&mut cur, Endian::Little).map_err(|e| e.to_string())?;
                let e = decode_u64(&mut cur, Endian::Little).map_err(|e| e.to_string())?;
                let f = decode_i64(&mut cur, Endian::Big).map_err(|e| e.to_string())?;
                let g = decode_f32(&mut cur, Endian::Little).map_err(|e| e.to_string())?;
                let h = decode_f64(&mut cur, Endian::Little).map_err(|e| e.to_string())?;
                let fr =
                    decode_length_prefixed_slice(&mut cur, LengthWidth::W2, Endian::Little, 1024)
                        .map_err(|e| e.to_string())?;
                assert_eq!(a, (i & 0xFFFF) as u16);
                assert_eq!(b, -((i & 0x7FFF) as i16));
                assert_eq!(c, i as u32);
                assert_eq!(d, -(i as i32));
                assert_eq!(e, i.wrapping_mul(1_000_003));
                assert_eq!(f, -(i as i64) * 7);
                assert_eq!(fr.bytes, payload);
                acc_u = acc_u.wrapping_add(e ^ u64::from(c));
                acc_f += f64::from(g) + h;
            }
            assert!(cur.remaining().is_empty());
            Ok(black_box((acc_u, acc_f)))
        },
    )?;
    log_report(&scalar_rep);
    scalar_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    scalar_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        scalar_rep.work_ratio <= PREFERRED_RATIO,
        "codec_bin scalar ratio {:.2}x",
        scalar_rep.work_ratio
    );

    // 2. Heap zero-copy length-prefixed decode roundtrip verifying live_objects() == 0.
    let heap_rep = check_scaling_fresh(
        "codec_bin_heap_lp_roundtrip_linear",
        512,
        3,
        |n| {
            let mut wire = Vec::with_capacity(n * 36);
            let payload = b"0123456789abcdef0123456789abcdef";
            for _ in 0..n {
                encode_length_prefixed(payload, LengthWidth::W2, Endian::Little, 1024, &mut wire)
                    .expect("encode_lp");
            }
            let mut heap = RtHeap::new();
            let word = heap.alloc_bytes_owned(&wire).expect("alloc_bytes");
            let roots = Vec::with_capacity(n + 1);
            (heap, word, roots, n)
        },
        |(mut heap, word, mut roots, n)| -> Result<(OwnedFixture, usize), String> {
            let mut pos = 0usize;
            let mut total = 0usize;
            for _ in 0..n {
                let fr = decode_length_prefixed_heap(
                    &mut heap,
                    &word,
                    &mut pos,
                    0,
                    LengthWidth::W2,
                    Endian::Little,
                    1024,
                )
                .map_err(|e| e.to_string())?;
                total = total.wrapping_add(
                    heap.inspect_bytes(fr.bytes.as_ref(&heap).map_err(|e| e.to_string())?)
                        .map_err(|e| e.to_string())?
                        .len(),
                );
                roots.push(fr.bytes);
            }
            roots.push(word);
            Ok(black_box((OwnedFixture { heap, roots }, total)))
        },
    )?;
    log_report(&heap_rep);
    heap_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    heap_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        heap_rep.work_ratio <= PREFERRED_RATIO,
        "codec_bin heap lp ratio {:.2}x",
        heap_rep.work_ratio
    );
    Ok(())
}

#[test]
fn rope_utf8_ascii_fastpath_linear() -> TestRes {
    // Pure ASCII rope construction (exercises count_utf8_chars SWAR) + materialization
    // (exercises stack-allocated rope_for_each_chunk_dyn), verifying live_objects() == 0.
    let ascii_rep = check_scaling_fresh(
        "rope_utf8_ascii_fastpath_linear",
        4_096,
        3,
        |n| {
            (
                RtHeap::new(),
                "proto_field_ascii_0123456789abcdef".repeat(n / 32),
            )
        },
        |(mut heap, text)| -> Result<(OwnedFixture, usize), RtError> {
            let rope = heap.alloc_rope_str_owned(&text)?;
            let out = heap.inspect_rope_to_string(rope.as_ref(&heap)?)?;
            assert_eq!(out.len(), text.len());
            Ok(black_box((
                OwnedFixture {
                    heap,
                    roots: vec![rope],
                },
                out.len(),
            )))
        },
    )?;
    log_report(&ascii_rep);
    ascii_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    ascii_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        ascii_rep.work_ratio <= PREFERRED_RATIO,
        "rope ascii ratio {:.2}x",
        ascii_rep.work_ratio
    );

    // Mixed UTF-8 rope construction + materialization verifying SWAR multi-byte correctness.
    let utf8_rep = check_scaling_fresh(
        "rope_utf8_mixed_fastpath_linear",
        2_048,
        3,
        |n| (RtHeap::new(), "zed-utf8-日本語-🚀-ascii!".repeat(n / 32)),
        |(mut heap, text)| -> Result<(OwnedFixture, usize), RtError> {
            let rope = heap.alloc_rope_str_owned(&text)?;
            let out = heap.inspect_rope_to_string(rope.as_ref(&heap)?)?;
            assert_eq!(out.len(), text.len());
            Ok(black_box((
                OwnedFixture {
                    heap,
                    roots: vec![rope],
                },
                out.len(),
            )))
        },
    )?;
    log_report(&utf8_rep);
    utf8_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    utf8_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        utf8_rep.work_ratio <= PREFERRED_RATIO,
        "rope utf8 ratio {:.2}x",
        utf8_rep.work_ratio
    );
    Ok(())
}

#[test]
fn negative_controls_fail_closed() -> TestRes {
    // 1. Quadratic O(n^2) work must fail closed with WorkLimitExceeded.
    let quad_res = check_scaling_fresh(
        "neg_quadratic_work",
        256,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic loop must fail closed with WorkLimitExceeded, got {quad_res:?}"
    );

    // 2. Allocating closure must fail BytesExpectation::ExpectZero with UnexpectedAllocation.
    let alloc_rep = check_scaling_fresh(
        "neg_unexpected_alloc",
        512,
        3,
        |n| n,
        |n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Zero-allocation closure must fail BytesExpectation::MustAllocate with ExpectedAllocationMissing.
    let zero_rep = check_scaling_fresh(
        "neg_expected_alloc_missing",
        512,
        3,
        |n| (0..n as i64).map(Word::int).collect::<Vec<_>>(),
        |words| {
            let mut count = 0usize;
            for w in &words {
                count += usize::from(w.is_scalar());
            }
            black_box(count)
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}

#[test]
fn varint_buf_and_scalar_truncated_edges() {
    let mut buf = [0u8; 10];
    assert_eq!(encode_uleb128_buf(0x7F, &mut buf), 1);
    assert_eq!(buf[0], 0x7F);
    assert_eq!(encode_uleb128_buf(0x80, &mut buf), 2);
    assert_eq!(&buf[..2], &[0x80, 0x01]);
    let mut empty = BinCursor::new(&[]);
    assert!(decode_u16(&mut empty, Endian::Little).is_err());
    assert!(decode_i16(&mut empty, Endian::Big).is_err());
    assert!(decode_u32(&mut empty, Endian::Little).is_err());
    assert!(decode_i32(&mut empty, Endian::Big).is_err());
    assert!(decode_u64(&mut empty, Endian::Little).is_err());
    assert!(decode_i64(&mut empty, Endian::Big).is_err());
    assert!(decode_f32(&mut empty, Endian::Little).is_err());
    assert!(decode_f64(&mut empty, Endian::Big).is_err());
}
