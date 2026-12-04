//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R5-01b/codec-trait` (`zed-check`):
//! 1. `N -> 8N` (`128 -> 1,024`) deep `then` codec chain composition + directional
//!    `via` port attachment (`<= 9.0x` RetiredInstructions & heap bytes, `MustAllocate`),
//! 2. `1,024 -> 8,192` steady-state `CodecClass::meet` + `InvertibilityTier::meet` +
//!    4-layer stacked `OffsetStack` base-byte remapping (`<= 9.0x` RetiredInstructions,
//!    `0 -> 0 B` `BytesExpectation::ExpectZero`),
//! 3. Explicit quadratic (`WorkLimitExceeded`) and `ExpectZero` (`UnexpectedAllocation`)
//!    negative controls proving every scaling check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_check::{
    CodecClass, CodecErrorMask, CodecProofRoute, CodecSpec, Commutes, InvertibilityTier,
    LayerOffsetMap, OffsetSegment, OffsetStack, OpenRuleFrame, PortCommitStrength, PortDirection,
    PortFailureAction, PortKind, PortOverflowPolicy, PortSpec, ViaViewCheck,
    build_codec_failure_types, check_port_via_codec, compose_codec_chain,
};
use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_types::TypeArena;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[codec_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

struct ChainSetup {
    layers: Vec<CodecSpec>,
    in_port: PortSpec,
    out_port: PortSpec,
    arena: TypeArena,
    interner: Interner,
}

fn prepare_chain(depth: usize) -> ChainSetup {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();
    let u8_ty = arena.int_interval(Interval::closed(
        Bound::Finite(Int::zero()),
        Bound::Finite(Int::from(255)),
    ));
    let ftypes = build_codec_failure_types(&mut arena, &mut interner);
    let _ = interner.intern("badEncoding");
    let _ = interner.intern("syntaxError");
    let _ = interner.intern("parseError");

    let mut layers = Vec::with_capacity(depth);
    for idx in 0..depth {
        let name = interner.intern(&format!("layer_{idx}"));
        let wire_ty = if idx == 0 {
            u8_ty
        } else if idx % 2 == 1 {
            arena.bytes_ty
        } else {
            arena.str_ty
        };
        let value_ty = if idx + 1 == depth {
            arena.str_ty
        } else if idx % 2 == 0 {
            arena.bytes_ty
        } else {
            arena.str_ty
        };
        let (class, route) = if idx % 3 == 0 {
            (
                CodecClass::CanonicalCodec,
                CodecProofRoute::PreludeLibraryProof,
            )
        } else {
            (CodecClass::Codec, CodecProofRoute::StructGrammarDisjoint)
        };
        let (err_ty, err_mask) = if idx % 2 == 0 {
            (ftypes.bad_encoding, CodecErrorMask::BAD_ENCODING)
        } else {
            (ftypes.parse_error, CodecErrorMask::PARSE_ERROR)
        };
        layers.push(
            CodecSpec::new(name, class, route, wire_ty, value_ty, &arena, sp)
                .with_errors(err_ty, err_mask),
        );
    }

    let in_port = PortSpec {
        name: interner.intern("in_wire"),
        direction: PortDirection::InStream,
        kind: PortKind::PausableInput,
        commit_strength: PortCommitStrength::Transactional,
        commutes: Commutes::All,
        overflow: Some(PortOverflowPolicy::DropNewest),
        bound: Some(64),
        has_coalesce: false,
        has_timeout: false,
        nonblocking: true,
        failure_action: PortFailureAction::Bubble,
        is_log: false,
        span: sp,
    };
    let out_port = PortSpec {
        name: interner.intern("out_wire"),
        direction: PortDirection::OutStream,
        kind: PortKind::Output,
        commit_strength: PortCommitStrength::Transactional,
        commutes: Commutes::All,
        overflow: Some(PortOverflowPolicy::Full),
        bound: Some(64),
        has_coalesce: false,
        has_timeout: false,
        nonblocking: true,
        failure_action: PortFailureAction::Bubble,
        is_log: false,
        span: sp,
    };
    ChainSetup {
        layers,
        in_port,
        out_port,
        arena,
        interner,
    }
}

#[test]
fn codec_then_via_and_offset_scale_linearly_with_negative_controls() -> TestRes {
    // 1. Deep `N -> 8N` (`128 -> 1,024`) `then` codec chain + directional `via` attachment.
    let chain_rep = check_scaling_fresh(
        "zed_check_codec_then_chain_and_via_128_to_1024",
        128,
        5,
        prepare_chain,
        |mut setup| {
            let sp = Span::synthetic();
            let mut composed = Vec::with_capacity(setup.layers.len());
            for prefix_end in (1..=setup.layers.len()).step_by(8) {
                let slice = &setup.layers[..prefix_end.min(setup.layers.len())];
                let stack = compose_codec_chain(
                    &slice[slice.len().saturating_sub(8)..],
                    &mut setup.arena,
                    &setup.interner,
                    sp,
                )
                .expect("segment compose must succeed");
                composed.push(stack);
            }
            let full = compose_codec_chain(&setup.layers, &mut setup.arena, &setup.interner, sp)
                .expect("full chain compose must succeed");
            let wire_ty = setup.layers[0].wire_ty;
            let in_view = check_port_via_codec(
                &ViaViewCheck {
                    port_stream: setup.in_port.with_wire_type(wire_ty),
                    codec: &full,
                    required_class: Some(CodecClass::Codec),
                    enclosing_pure_regions: &[],
                    in_nonblocking_fn: true,
                    handled_decode_atoms: &[],
                    must_handle_decode_errors: false,
                    via_span: sp,
                },
                &mut setup.arena,
                &mut setup.interner,
            )
            .expect("InStream via must succeed");
            let out_view = check_port_via_codec(
                &ViaViewCheck {
                    port_stream: setup.out_port.with_wire_type(wire_ty),
                    codec: &full,
                    required_class: Some(CodecClass::Codec),
                    enclosing_pure_regions: &[],
                    in_nonblocking_fn: true,
                    handled_decode_atoms: &[],
                    must_handle_decode_errors: false,
                    via_span: sp,
                },
                &mut setup.arena,
                &mut setup.interner,
            )
            .expect("OutStream via must succeed");
            black_box((composed, full, in_view, out_view, setup))
        },
    )?;
    log_report(&chain_rep);
    chain_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    chain_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        chain_rep.work_ratio <= PREFERRED_RATIO,
        "codec chain work {:.2}x > {PREFERRED_RATIO:.1}x",
        chain_rep.work_ratio
    );
    if let Some(br) = chain_rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "codec chain bytes {br:.2}x > {PREFERRED_RATIO:.1}x"
        );
    }

    // 2. Steady-state `CodecClass::meet` + `InvertibilityTier::meet` + 4-layer `OffsetStack`
    //    base-byte remapping (`1,024 -> 8,192` ops, `0 -> 0 B` `ExpectZero`).
    let mut interner = Interner::new();
    let rule_sym = interner.intern("row");
    let mut base_stack = OffsetStack::single(LayerOffsetMap::affine(4, 1));
    let utf8_segs: Vec<OffsetSegment> = (0..64u64)
        .map(|i| OffsetSegment {
            local_start: i * 16,
            base_start: (i / 2) * 48 + (i % 2) * 16,
            byte_stride: if i % 2 == 0 { 1 } else { 2 },
        })
        .collect();
    base_stack.push_layer(LayerOffsetMap::piecewise(utf8_segs)?);
    let line_segs: Vec<OffsetSegment> = (0..64u64)
        .map(|i| OffsetSegment {
            local_start: i * 14,
            base_start: i * 16,
            byte_stride: 1,
        })
        .collect();
    base_stack.push_layer(LayerOffsetMap::piecewise(line_segs)?);
    base_stack.push_layer(LayerOffsetMap::affine(2, 1));

    let steady_rep = check_scaling(
        "zed_check_codec_meet_and_offset_zero_alloc_1024_to_8192",
        1024,
        5,
        |n| {
            let queries: Vec<u64> = (0..n as u64).map(|i| i % 800).collect();
            let frames = [
                OpenRuleFrame {
                    rule: rule_sym,
                    pos: 3,
                },
                OpenRuleFrame {
                    rule: rule_sym,
                    pos: 19,
                },
            ];
            (queries, frames)
        },
        |(queries, orig_frames)| {
            let mut acc = 0u64;
            let mut cls = CodecClass::CanonicalCodec;
            let mut tier = InvertibilityTier::Bijective;
            let mut frames = *orig_frames;
            for &q in queries {
                cls = cls.meet(if (q & 1) == 0 {
                    CodecClass::CanonicalCodec
                } else {
                    CodecClass::Codec
                });
                tier = tier.meet(InvertibilityTier::Injective);
                frames[0].pos = q;
                frames[1].pos = q + 1;
                if base_stack.remap_open_frames_in_place(&mut frames).is_ok() {
                    acc = acc.wrapping_add(frames[0].pos ^ frames[1].pos ^ u64::from(cls.rank()));
                }
            }
            black_box((acc, cls, tier))
        },
    )?;
    log_report(&steady_rep);
    steady_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    steady_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        steady_rep.work_ratio <= PREFERRED_RATIO,
        "steady meet/offset work {:.2}x > {PREFERRED_RATIO:.1}x",
        steady_rep.work_ratio
    );

    // 3. Explicit quadratic negative control proving `> 10.5x` fails with `WorkLimitExceeded`.
    let quad = check_scaling(
        "zed_check_codec_quadratic_negative_control",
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

    // 4. Explicit `ExpectZero` negative control proving unexpected allocation is rejected.
    let alloc_neg = check_scaling_allocating(
        "zed_check_codec_expect_zero_negative_control",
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
