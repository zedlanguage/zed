//! Hardware-PMU `1x -> 8x` scaling benchmarks and active negative controls for
//! `PB10 NEW-P1-1` (linear `#x` big-integer text round-trip) and `P0-1` (`O(1)`
//! binary depth-cap refusal independent of wire tail length).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    CodecError, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, ZirModule, ZirType, decode_binary,
    decode_text, encode_binary, encode_text,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(rep, bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

struct HexFixture {
    module: ZirModule,
    interner: Interner,
}

fn build_pow2_plus_tail(bits: usize) -> Int {
    let mut acc = Int::one();
    let mut rem = bits;
    while rem > 0 {
        let step = rem.min(16_384) as u16;
        acc = acc.mul(&Int::pow2(step));
        rem -= usize::from(step);
    }
    acc.add(&Int::from(0x3c))
}

fn build_hex_fixture(bits: usize) -> HexFixture {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let val = build_pow2_plus_tail(bits);
    let mut b = ModuleBuilder::new();
    if let Ok((_, r0, _)) = b.begin_function(interner.intern("hex_fn"), &[], true, syn)
        && let Ok((_, v0)) =
            b.emit_const(r0, ConstVal::Int(val), EdgeFact::typed(ZirType::Int), syn)
    {
        let _ = b.set_region_results(r0, &[v0]);
    }
    HexFixture {
        module: b.finish(),
        interner,
    }
}

fn build_over_depth_wire(extra_depth: usize) -> Vec<u8> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let arr3 = ZirType::Array(Box::new(ZirType::Array(Box::new(ZirType::Array(
        Box::new(ZirType::Int),
    )))));
    let mut b = ModuleBuilder::new();
    if let Ok((_, r0, p0)) = b.begin_function(
        interner.intern("deep_wire"),
        &[ParamSpec::new(EdgeFact::typed(arr3))],
        true,
        syn,
    ) {
        let _ = b.set_region_results(r0, &[p0[0]]);
    }
    let Ok(base) = encode_binary(&b.finish(), &interner) else {
        return Vec::new();
    };
    let Some(marker_pos) = base.windows(4).position(|w| w == [12, 12, 12, 3]) else {
        return Vec::new();
    };
    let total_depth = 2050 + extra_depth;
    let mut wire = Vec::with_capacity(base.len() + total_depth);
    wire.extend_from_slice(&base[..marker_pos]);
    wire.resize(wire.len() + total_depth, 12u8);
    wire.extend_from_slice(&base[marker_pos + 3..]);
    wire
}

#[test]
fn b10_text_hex_bigint_roundtrip_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "b10_text_hex_bigint_16384_to_131072_bits",
        16_384,
        3,
        build_hex_fixture,
        |fx| {
            let ok = encode_text(&fx.module, &fx.interner).is_ok_and(|txt| {
                let mut dec = Interner::new();
                decode_text(&txt, &mut dec).is_ok()
            });
            black_box(ok);
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn b10_binary_depth_cap_refusal_scales_constantly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "b10_bin_depth_refusal_512_to_4096_extra",
        512,
        3,
        build_over_depth_wire,
        |wire| {
            let mut dec = Interner::new();
            let err = decode_binary(wire, &mut dec);
            black_box(matches!(
                err,
                Err(CodecError::TypeTooDeep { max: 2048, .. })
            ));
        },
    )?;
    assert_work_expectation(&rep, WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_bytes_ratio(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn b10_codec_scaling_negative_controls_must_fail() -> TestRes {
    let rep_quad = check_scaling(
        "b10_codec_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(rep_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail WorkLimitExceeded check: {rep_quad:?}"
    );

    let rep_alloc = check_scaling(
        "b10_codec_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let s = "a".repeat(n);
            black_box(s.len());
        },
    )?;
    assert!(
        matches!(
            assert_bytes_ratio(&rep_alloc, BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating negative control must fail ExpectZero check: {rep_alloc:?}"
    );
    Ok(())
}
