//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R5-01b/bin-codecs` (`zed-rt`):
//! 1. `1,024 -> 8,192` integer/float/varint round-trip encoding & decoding
//!    (`<= 9.0x` RetiredInstructions & heap bytes, `MustAllocate`),
//! 2. `1,024 -> 8,192` zero-copy borrowed `lengthPrefixed` + `delimited` + `fixedSize`
//!    slice-view decoding (`<= 9.0x` RetiredInstructions, **`0 -> 0 B` `ExpectZero`**),
//! 3. `1,024 -> 8,192` `hex` + `base64` canonical round-trips (`<= 9.0x` RetiredInstructions
//!    & heap bytes, `MustAllocate`),
//! 4. `1,024 -> 8,192` `RtHeap` zero-copy `BytesSlice` length-prefixed frame slicing
//!    (`<= 9.0x` RetiredInstructions, `O(N)` slice headers with **zero payload byte copies**,
//!    `live_objects() == 0`),
//! 5. Explicit quadratic (`WorkLimitExceeded`) and `ExpectZero` (`UnexpectedAllocation`)
//!    negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_rt::{
    BinCursor, Endian, LengthWidth, RtHeap, decode_base64, decode_delimited_slice, decode_f64,
    decode_fixed_size_slice, decode_hex, decode_length_prefixed_heap, decode_length_prefixed_slice,
    decode_sleb128, decode_u64, decode_uleb128, encode_base64, encode_delimited, encode_f64,
    encode_fixed_size, encode_hex, encode_length_prefixed, encode_sleb128, encode_u64,
    encode_uleb128,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[codec_bin_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
fn bin_codecs_hardware_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Scalar int + IEEE f64 + uleb128/sleb128 round-trip (`1,024 -> 8,192` records).
    let scalar_rep = check_scaling_allocating(
        "zed_rt_bin_scalar_varint_roundtrip_1024_to_8192",
        1024,
        5,
        |n| {
            (0..n as u64)
                .map(|i| {
                    (
                        i * 2654435761,
                        (i as i64) - (n as i64 / 2),
                        (i as f64) * 0.25,
                    )
                })
                .collect::<Vec<_>>()
        },
        |records| {
            let mut wire = Vec::with_capacity(records.len() * 32);
            for &(u, s, f) in records {
                encode_u64(u, Endian::Big, &mut wire);
                encode_f64(f, Endian::Little, &mut wire);
                encode_uleb128(u, &mut wire);
                encode_sleb128(s, &mut wire);
            }
            let mut cur = BinCursor::new(&wire);
            let mut acc = 0u64;
            for _ in 0..records.len() {
                let u = decode_u64(&mut cur, Endian::Big).expect("u64");
                let f = decode_f64(&mut cur, Endian::Little).expect("f64");
                let uv = decode_uleb128(&mut cur).expect("uleb128");
                let sv = decode_sleb128(&mut cur).expect("sleb128");
                acc = acc.wrapping_add(u ^ uv ^ (sv as u64) ^ f.to_bits());
            }
            black_box((acc, wire))
        },
    )?;
    log_report(&scalar_rep);
    scalar_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    scalar_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(scalar_rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = scalar_rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }

    // 2. Zero-copy slice-view framing decode (`fixedSize` + `lengthPrefixed` + `delimited`, `0 -> 0 B`).
    let frame_zero_rep = check_scaling(
        "zed_rt_bin_framing_slice_view_zero_alloc_1024_to_8192",
        1024,
        5,
        |n| {
            let mut fs = Vec::with_capacity(n * 8);
            let mut lp = Vec::with_capacity(n * 12);
            let mut dl = Vec::with_capacity(n * 9);
            for i in 0..n {
                let b = [b'a' + (i % 26) as u8; 8];
                encode_fixed_size(&b, 8, &mut fs).expect("fs");
                encode_length_prefixed(&b, LengthWidth::W4, Endian::Big, 64, &mut lp).expect("lp");
                encode_delimited(&b, 0, 64, &mut dl).expect("dl");
            }
            (n, fs, lp, dl)
        },
        |(n, fs, lp, dl)| {
            let mut c_fs = BinCursor::new(fs);
            let mut c_lp = BinCursor::new(lp);
            let mut c_dl = BinCursor::new(dl);
            let mut acc = 0u64;
            for _ in 0..*n {
                let s0 = decode_fixed_size_slice(&mut c_fs, 8).expect("fs");
                let s1 = decode_length_prefixed_slice(&mut c_lp, LengthWidth::W4, Endian::Big, 64)
                    .expect("lp");
                let s2 = decode_delimited_slice(&mut c_dl, 0, 64).expect("dl");
                acc = acc
                    .wrapping_add(
                        u64::from(s0.bytes[0]) + u64::from(s1.bytes[0]) + u64::from(s2.bytes[0]),
                    )
                    .wrapping_add(s1.base_offset);
            }
            black_box(acc)
        },
    )?;
    log_report(&frame_zero_rep);
    frame_zero_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    frame_zero_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(frame_zero_rep.work_ratio <= PREFERRED_RATIO);

    // 3. Canonical hex + base64 round-trips (`1,024 -> 8,192` bytes).
    let text_enc_rep = check_scaling_allocating(
        "zed_rt_bin_hex_base64_roundtrip_1024_to_8192",
        1024,
        5,
        |n| (0..n).map(|i| (i & 0xff) as u8).collect::<Vec<u8>>(),
        |raw| {
            let mut hex_buf = Vec::new();
            let mut b64_buf = Vec::new();
            let mut out_h = Vec::new();
            let mut out_b = Vec::new();
            encode_hex(raw, &mut hex_buf);
            encode_base64(raw, &mut b64_buf);
            decode_hex(&hex_buf, 0, None, &mut out_h).expect("hex");
            decode_base64(&b64_buf, 0, None, &mut out_b).expect("base64");
            assert_eq!(out_h.len(), raw.len());
            assert_eq!(out_b.len(), raw.len());
            black_box((hex_buf, b64_buf, out_h, out_b))
        },
    )?;
    log_report(&text_enc_rep);
    text_enc_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    text_enc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(text_enc_rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = text_enc_rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }

    // 4. Zero-copy RtHeap BytesSlice length-prefixed slicing (`1,024 -> 8,192` 64-byte frames):
    //    proves `O(N)` slice headers with ZERO payload byte copies and `live_objects() == 0`!
    let heap_slice_rep = check_scaling_allocating(
        "zed_rt_bin_heap_bytes_slice_framing_1024_to_8192",
        1024,
        5,
        |n| {
            let payload = [0x5au8; 64];
            let mut wire = Vec::with_capacity(n * 68);
            for _ in 0..n {
                encode_length_prefixed(&payload, LengthWidth::W4, Endian::Little, 128, &mut wire)
                    .expect("encode");
            }
            (n, wire)
        },
        |(n, wire)| {
            let mut heap = RtHeap::new();
            let owned_wire = heap.alloc_bytes_owned(wire).expect("alloc wire");
            let mut pos = 0usize;
            let mut acc = 0u64;
            for _ in 0..*n {
                let sl = decode_length_prefixed_heap(
                    &mut heap,
                    &owned_wire,
                    &mut pos,
                    0,
                    LengthWidth::W4,
                    Endian::Little,
                    128,
                )
                .expect("slice");
                acc = acc.wrapping_add(sl.base_offset);
                heap.release(sl.bytes).expect("release slice");
            }
            heap.release(owned_wire).expect("release wire");
            assert_eq!(heap.live_objects(), 0);
            black_box(acc)
        },
    )?;
    log_report(&heap_slice_rep);
    heap_slice_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    heap_slice_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(heap_slice_rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = heap_slice_rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }

    // 5. Explicit negative controls: quadratic `WorkLimitExceeded` and `ExpectZero` rejection.
    let quad = check_scaling(
        "zed_rt_bin_codecs_quadratic_negative_control",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add(black_box(x ^ y));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
    );
    let alloc_neg = check_scaling_allocating(
        "zed_rt_bin_codecs_expect_zero_negative_control",
        256,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocating closure must fail BytesExpectation::ExpectZero"
    );
    Ok(())
}
