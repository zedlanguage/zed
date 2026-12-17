//! Hardware-PMU & heap-allocation `1x -> 8x` scaling benchmarks and fail-closed
//! negative controls for `zed-rt` Slice R1 (Core Collections, Flat Carriers,
//! SmallBytes/SmallString, Rope, `codec_bin`, and `user_grammar_rt`).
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
use zed_rt::codec_bin::{BinCursor, DelimitedDecoder, OwnedFrame, decode_uleb128, encode_uleb128};
use zed_rt::user_grammar_rt::{
    RtCharClass, RtEndian, RtGExpr, RtGrammarMode, RtGrammarOutcome, RtGrammarProgram,
    RtGrammarRule, RtGrammarVal, RtRepeatKind, RtRuleKind, parse_text, serialize_text,
};
use zed_rt::{OwnedWord, RtError, RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct OwnedFixture {
    heap: RtHeap,
    root: Option<OwnedWord>,
}

impl Drop for OwnedFixture {
    fn drop(&mut self) {
        if let Some(root) = self.root.take() {
            assert!(self.heap.release(root).is_ok());
        }
        assert_eq!(self.heap.live_objects(), 0);
        assert_eq!(self.heap.unique_poison_trips(), 0);
    }
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[audit_rt_slice_r1_coll_codec_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn plain_item(
    capture_sym: Option<u32>,
    primary: u32,
    repeat: RtRepeatKind,
    sep: Option<u32>,
) -> RtGExpr {
    RtGExpr::Item {
        capture_sym,
        primary,
        repeat,
        sep,
        endian: RtEndian::None,
        length_field_sym: None,
        tagged_field_sym: None,
        tags_start: 0,
        tags_len: 0,
    }
}

fn text_program(
    rules: Vec<RtGrammarRule>,
    exprs: Vec<RtGExpr>,
    children: Vec<u32>,
) -> RtGrammarProgram {
    RtGrammarProgram {
        mode: RtGrammarMode::Text,
        syntax_error_sym: 100,
        pos_sym: 101,
        expected_sym: 102,
        none_sym: 103,
        rules,
        exprs,
        children,
        tags: Vec::new(),
    }
}

fn build_word_list_grammar() -> RtGrammarProgram {
    text_program(
        vec![
            RtGrammarRule {
                name: "ident".to_string(),
                kind: RtRuleKind::Token,
                is_lr: false,
                root_expr: 1,
                field_syms: Vec::new(),
            },
            RtGrammarRule {
                name: "list".to_string(),
                kind: RtRuleKind::StructPhrase,
                is_lr: false,
                root_expr: 4,
                field_syms: vec![1],
            },
        ],
        vec![
            RtGExpr::CharClass(RtCharClass::Alpha),
            plain_item(None, 0, RtRepeatKind::OneOrMore, None),
            RtGExpr::RuleRef(0),
            RtGExpr::Literal(",".to_string()),
            plain_item(Some(1), 2, RtRepeatKind::OneOrMore, Some(3)),
        ],
        Vec::new(),
    )
}

#[test]
fn pmu_flat_vec_build_and_slice_inspect_linear_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "r1_flat_vec_build_and_sum",
        4_096,
        3,
        |n| {
            let items: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            (RtHeap::new(), items)
        },
        |(mut heap, items)| -> Result<(OwnedFixture, i64), RtError> {
            let refs: Vec<&OwnedWord> = items.iter().collect();
            let vec_w = heap.alloc_pvec_owned(&refs)?;
            let sum: i64 = heap
                .inspect_flat_i64_slice(vec_w.as_ref(&heap)?)?
                .iter()
                .copied()
                .sum();
            Ok(black_box((
                OwnedFixture {
                    heap,
                    root: Some(vec_w),
                },
                sum,
            )))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO, "flat_vec bytes ratio {br:.2}x");
    }
    Ok(())
}

#[test]
fn pmu_flat_map_build_must_allocate_and_inplace_update_expect_zero() -> TestRes {
    let build_rep = check_scaling_fresh(
        "r1_flat_map_build",
        1_024,
        3,
        |n| {
            let keys: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            (RtHeap::new(), keys)
        },
        |(mut heap, keys)| -> Result<OwnedFixture, RtError> {
            let mut map = heap.alloc_flat_map_owned(&[])?;
            for k in &keys {
                map = heap
                    .pmap_inc_or_insert_owned(map, k, 1)
                    .map_err(|e| e.into_parts().1)?;
            }
            Ok(black_box(OwnedFixture {
                heap,
                root: Some(map),
            }))
        },
    )?;
    log_report(&build_rep);
    build_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    build_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;

    let update_rep = check_scaling_fresh(
        "r1_flat_map_unique_inplace_inc",
        1_024,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let keys: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            let one = OwnedWord::int(1);
            let pairs: Vec<(&OwnedWord, &OwnedWord)> = keys.iter().map(|k| (k, &one)).collect();
            let map = heap.alloc_flat_map_owned(&pairs).expect("flat_map");
            (heap, map, keys)
        },
        |(mut heap, mut map, keys)| -> Result<OwnedFixture, RtError> {
            for k in &keys {
                map = heap
                    .pmap_inc_or_insert_owned(map, k, 1)
                    .map_err(|e| e.into_parts().1)?;
            }
            Ok(black_box(OwnedFixture {
                heap,
                root: Some(map),
            }))
        },
    )?;
    log_report(&update_rep);
    update_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    update_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    Ok(())
}

#[test]
fn pmu_small_bytes_inline_expect_zero_vs_heap_bytes_must_allocate() -> TestRes {
    let inline_rep = check_scaling_fresh(
        "r1_small_bytes_14b_inline",
        8_192,
        3,
        |n| (RtHeap::new(), n),
        |(mut heap, n)| -> Result<(OwnedFixture, usize), RtError> {
            let mut acc = 0usize;
            let sample = b"0123456789abcd";
            for i in 0..n {
                let len = i % 15;
                let w = heap.alloc_bytes_owned(&sample[..len])?;
                acc = acc.wrapping_add(heap.inspect_bytes(w.as_ref(&heap)?)?.len());
                heap.release(w).map_err(|e| e.into_parts().1)?;
            }
            Ok(black_box((OwnedFixture { heap, root: None }, acc)))
        },
    )?;
    log_report(&inline_rep);
    inline_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    inline_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;

    let heap_rep = check_scaling_fresh(
        "r1_heap_bytes_64b_alloc",
        1_024,
        3,
        |n| (RtHeap::new(), vec![0xABu8; 64], n),
        |(mut heap, payload, n)| -> Result<OwnedFixture, RtError> {
            let mut items = Vec::with_capacity(n);
            for _ in 0..n {
                items.push(heap.alloc_bytes_owned(&payload)?);
            }
            let refs: Vec<&OwnedWord> = items.iter().collect();
            let arr = heap.alloc_array_owned(&refs)?;
            for item in items {
                heap.release(item).map_err(|e| e.into_parts().1)?;
            }
            Ok(black_box(OwnedFixture {
                heap,
                root: Some(arr),
            }))
        },
    )?;
    log_report(&heap_rep);
    heap_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    heap_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    Ok(())
}

#[test]
fn pmu_rope_alloc_and_materialize_linear_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "r1_rope_alloc_and_materialize",
        1_024,
        3,
        |n| (RtHeap::new(), "zed-rope-日本語🚀!".repeat(n)),
        |(mut heap, text)| -> Result<(OwnedFixture, usize), RtError> {
            let rope = heap.alloc_rope_str_owned(&text)?;
            let out = heap.inspect_rope_to_string(rope.as_ref(&heap)?)?;
            Ok(black_box((
                OwnedFixture {
                    heap,
                    root: Some(rope),
                },
                out.len(),
            )))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    Ok(())
}

#[test]
fn pmu_codec_bin_uleb128_and_delimited_stream_linear_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "r1_codec_bin_varint_and_delimited",
        2_048,
        3,
        |n| {
            let mut wire = Vec::with_capacity(n * 8);
            for i in 0..n as u64 {
                encode_uleb128(i.wrapping_mul(37).wrapping_add(1), &mut wire);
            }
            let mut framed = Vec::with_capacity(n * 12);
            for i in 0..n {
                framed.extend_from_slice(b"frame_");
                framed.push(b'0' + (i % 10) as u8);
                framed.push(b'\n');
            }
            (RtHeap::new(), wire, framed, n)
        },
        |(heap, wire, framed, n)| -> Result<(u64, usize), String> {
            let mut cur = BinCursor::new(&wire);
            let mut sum = 0u64;
            for _ in 0..n {
                let v = decode_uleb128(&mut cur).map_err(|e| e.to_string())?;
                sum = sum.wrapping_add(v);
            }
            let mut dec = DelimitedDecoder::new(b'\n', 64, 0);
            let mut frames: Vec<OwnedFrame> = Vec::with_capacity(n);
            for chunk in framed.chunks(19) {
                dec.push_chunk(chunk, Some(&heap), &mut frames)
                    .map_err(|e| e.to_string())?;
            }
            dec.finish().map_err(|e| e.to_string())?;
            assert_eq!(heap.live_objects(), 0);
            assert_eq!(heap.unique_poison_trips(), 0);
            Ok(black_box((sum, frames.len())))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    Ok(())
}

#[test]
fn pmu_user_grammar_rt_parse_and_serialize_linear_scaling() -> TestRes {
    let rep = check_scaling_fresh(
        "r1_user_grammar_parse_serialize",
        512,
        3,
        |n| {
            let prog = build_word_list_grammar();
            let mut input = String::with_capacity(n * 6);
            for i in 0..n {
                if i > 0 {
                    input.push(',');
                }
                input.push_str(if i % 2 == 0 { "alpha" } else { "beta" });
            }
            (prog, input)
        },
        |(prog, input)| -> Result<usize, String> {
            let parsed = parse_text(&prog, 1, &input);
            let RtGrammarOutcome::Ok(ref val) = parsed else {
                return Err("parse_text failed".to_string());
            };
            let printed = serialize_text(&prog, 1, val);
            let RtGrammarOutcome::Ok(RtGrammarVal::Str(ref out)) = printed else {
                return Err("serialize_text failed".to_string());
            };
            Ok(black_box(out.len()))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    Ok(())
}

#[test]
fn regression_cyclic_zug1_serialize_text_fails_closed() {
    let cyclic_item = text_program(
        vec![RtGrammarRule {
            name: "loop".to_string(),
            kind: RtRuleKind::StructPhrase,
            is_lr: false,
            root_expr: 0,
            field_syms: Vec::new(),
        }],
        vec![plain_item(None, 0, RtRepeatKind::Once, None)],
        Vec::new(),
    );
    assert_eq!(
        serialize_text(&cyclic_item, 0, &RtGrammarVal::Record(Vec::new())),
        RtGrammarOutcome::Invalid
    );

    let cyclic_choice = text_program(
        vec![RtGrammarRule {
            name: "u".to_string(),
            kind: RtRuleKind::Union,
            is_lr: false,
            root_expr: 0,
            field_syms: Vec::new(),
        }],
        vec![
            RtGExpr::Choice { start: 0, len: 2 },
            RtGExpr::Seq { start: 1, len: 1 },
        ],
        vec![0, 1],
    );
    assert_eq!(
        serialize_text(&cyclic_choice, 0, &RtGrammarVal::Record(Vec::new())),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_text(&cyclic_choice, 0, &RtGrammarVal::Str("x".to_string())),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("x".to_string()))
    );

    let cyclic_phrase = text_program(
        vec![RtGrammarRule {
            name: "p".to_string(),
            kind: RtRuleKind::StructPhrase,
            is_lr: false,
            root_expr: 0,
            field_syms: Vec::new(),
        }],
        vec![
            RtGExpr::Choice { start: 0, len: 2 },
            RtGExpr::Seq { start: 1, len: 1 },
        ],
        vec![0, 1],
    );
    assert_eq!(
        serialize_text(&cyclic_phrase, 0, &RtGrammarVal::Str("x".to_string())),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_text(&cyclic_phrase, 0, &RtGrammarVal::Record(Vec::new())),
        RtGrammarOutcome::Invalid
    );
}

#[test]
fn negative_controls_fail_closed_on_quadratic_and_wrong_byte_expectations() -> TestRes {
    // 1. Quadratic O(n^2) work must be rejected fail-closed.
    let quad_res = check_scaling_fresh(
        "r1_neg_quadratic_work",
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

    // 2. Allocating closure must fail BytesExpectation::ExpectZero.
    let alloc_rep = check_scaling_fresh(
        "r1_neg_unexpected_alloc",
        512,
        3,
        |n| n,
        |n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Zero-allocation closure must fail BytesExpectation::MustAllocate.
    let zero_rep = check_scaling_fresh(
        "r1_neg_missing_alloc",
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
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "zero-allocation loop must fail MustAllocate"
    );
    Ok(())
}
