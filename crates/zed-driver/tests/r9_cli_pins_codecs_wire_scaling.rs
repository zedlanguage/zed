//! Pinned hardware-PMU `1x -> 8x` scaling verification and negative controls for
//! Batch 3 `R9` subsystems:
//! 1. `O(V + E + F log F)` α-invariant ZIR duplicate-hash query (`find_zir_duplicate_groups`).
//! 2. `O(N)` hash-scoped diamond `zed.pins` parsing & validation (`parse_and_validate_diamond_pins`).
//! 3. `O(1)` zero-allocation (`0 -> 0 B`, `<= 1.5x`) pin-hash lookup fast path (`DiamondPinIndex`).
//! 4. `O(N)` watch-probe extraction (`extract_watch_probes`) & batched pure evaluation (`evaluate_watch_probes`).
//! 5. `O(N log N)` `bzip2` & `xz` codec round-trip throughput via `apply_codec`.
//! 6. Negative controls (quadratic blowup, unexpected allocation under `ExpectZero`,
//!    and linear loop under `Sublinear` cap).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r9_cli_pins_codecs_wire_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_driver::{
    CompileConfig, DepPurity, DiamondDepSpec, DiamondPinIndex, HashScopedPinKey, MiddleEndLevel,
    SyntaxMode, WatchProbeCache, compile_source, emit_canonical_diamond_pins,
    evaluate_watch_probes, extract_watch_probes, find_zir_duplicate_groups,
    parse_and_validate_diamond_pins,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_rt::codec_value::{CodecValue as V, apply_codec};
use zed_span::FileId;
use zed_zir::ZirModule;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_cli_pins_codecs_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

struct PreparedZir {
    module: ZirModule,
    interner: Interner,
}

fn prepare_dup_zir(pair_count: usize) -> Result<PreparedZir, Box<dyn Error>> {
    let mut src = String::with_capacity(pair_count * 96);
    for i in 0..pair_count {
        let _ = writeln!(src, "fn_a_{i}(x: int) -> int = x * 3 + {i};");
        let _ = writeln!(src, "fn_b_{i}(y: int) -> int = y * 3 + {i};");
    }
    src.push_str("main() -> int = fn_a_0(1);\n");
    let unit = compile_source(
        "dup_scale.zed",
        &src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(!unit.has_errors());
    let module = unit.elaborated().ok_or("missing elab")?.module.clone();
    Ok(PreparedZir {
        module,
        interner: unit.interner,
    })
}

type DiamondPinsFixture = (String, Vec<(String, Digest)>);

fn prepare_diamond_pins_text(n: usize) -> Result<DiamondPinsFixture, Box<dyn Error>> {
    let mut specs = Vec::with_capacity(n);
    let mut keys = Vec::with_capacity(n);
    for i in 0..n {
        let pkg = format!("pkg_{}", i / 2);
        let d = Hasher::hash_str(Domain::Source, &format!("payload-v{i}"));
        let scoped = HashScopedPinKey::from_package_and_digest(&pkg, d)?;
        keys.push((scoped.canonical_key(), d));
        specs.push(DiamondDepSpec {
            package: pkg,
            digest: d,
            purity: DepPurity::Pure,
        });
    }
    let text = emit_canonical_diamond_pins(&specs, None)?;
    Ok((text, keys))
}

fn make_watch_probe_source(n: usize) -> String {
    let mut s = String::with_capacity(n * 32 + 64);
    s.push_str("calc(x: int) -> int = x * 2 + 1;\n");
    for i in 0..n {
        let _ = writeln!(s, "//> calc({i})");
    }
    s
}

fn make_structured_payload(len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    let mut state = 0x5A45_445F_91A3_7C21_u64;
    for i in 0..len {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407 ^ (i as u64));
        // Semi-compressible ASCII-like bytes with bounded ratio (< 10x) so
        // real compression runs cleanly without triggering anti-bomb ratio caps.
        let b = ((state >> 32) as u8) & 0x3f;
        out.push(b' ' + b);
    }
    out
}

#[test]
fn r9_duplicate_hash_query_16_to_128_pairs_pmu_scaling() -> BenchRes {
    let small = prepare_dup_zir(16)?;
    let large = prepare_dup_zir(128)?;
    assert_eq!(
        find_zir_duplicate_groups(&small.module, &small.interner)?.len(),
        16
    );
    assert_eq!(
        find_zir_duplicate_groups(&large.module, &large.interner)?.len(),
        128
    );
    let rep = check_scaling(
        "r9_dup_hash_query_16_to_128_pairs",
        16,
        3,
        |n| n == 128,
        |&is_large| {
            let p = if is_large { &large } else { &small };
            let groups = find_zir_duplicate_groups(black_box(&p.module), &p.interner);
            assert!(groups.is_ok());
            black_box(groups)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn r9_diamond_pins_parse_64_to_512_entries_pmu_scaling() -> BenchRes {
    let (small_txt, _) = prepare_diamond_pins_text(64)?;
    let (large_txt, _) = prepare_diamond_pins_text(512)?;
    let rep = check_scaling(
        "r9_diamond_pins_parse_64_to_512",
        64,
        3,
        |n| n == 512,
        |&is_large| {
            let txt = if is_large { &large_txt } else { &small_txt };
            let parsed = parse_and_validate_diamond_pins(FileId(0), black_box(txt));
            assert!(parsed.is_ok());
            black_box(parsed)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r9_diamond_pin_hash_lookup_o1_expect_zero_pmu_scaling() -> BenchRes {
    let (small_txt, small_keys) = prepare_diamond_pins_text(128)?;
    let (large_txt, large_keys) = prepare_diamond_pins_text(1024)?;
    let small_idx =
        DiamondPinIndex::from_pin_file(&parse_and_validate_diamond_pins(FileId(0), &small_txt)?);
    let large_idx =
        DiamondPinIndex::from_pin_file(&parse_and_validate_diamond_pins(FileId(0), &large_txt)?);
    let rep = check_scaling(
        "r9_diamond_pin_lookup_o1_128_to_1024",
        128,
        7,
        |n| n == 1024,
        |&is_large| {
            let (idx, keys) = if is_large {
                (&large_idx, &large_keys)
            } else {
                (&small_idx, &small_keys)
            };
            let mut hits = 0usize;
            for r in 0..512usize {
                let (k, d) = &keys[(r * 37) % keys.len()];
                if idx.verify_digest_fast(black_box(k.as_str()), black_box(*d)) {
                    hits += 1;
                }
            }
            assert_eq!(hits, 512);
            black_box(hits)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

#[test]
fn r9_watch_probe_extract_and_batch_eval_pmu_scaling() -> BenchRes {
    let small_ext = make_watch_probe_source(128);
    let large_ext = make_watch_probe_source(1024);
    let rep_ext = check_scaling(
        "r9_watch_probe_extract_128_to_1024",
        128,
        3,
        |n| n == 1024,
        |&is_large| {
            let src = if is_large { &large_ext } else { &small_ext };
            let sites = extract_watch_probes(black_box(src));
            assert!(!sites.is_empty());
            black_box(sites.len())
        },
    )?;
    assert_report(
        &rep_ext,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    let small_ev = make_watch_probe_source(8);
    let large_ev = make_watch_probe_source(64);
    let rep_ev = check_scaling(
        "r9_watch_probe_batch_eval_8_to_64",
        8,
        3,
        |n| n == 64,
        |&is_large| {
            let src = if is_large { &large_ev } else { &small_ev };
            let mut cache = WatchProbeCache::default();
            let out = evaluate_watch_probes(black_box(src), SyntaxMode::Legacy, &mut cache);
            assert!(out.rejected.is_empty());
            black_box(out.outcomes.len())
        },
    )?;
    assert_report(
        &rep_ev,
        WorkExpectation::Linear { min_ratio: 3.5 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn r9_bzip2_and_xz_codec_throughput_pmu_scaling() -> BenchRes {
    let small_buf = make_structured_payload(2048);
    let large_buf = make_structured_payload(16_384);

    for (name, op) in [
        ("r9_bzip2_codec_2k_to_16k", 32_i64),
        ("r9_xz_codec_2k_to_16k", 33_i64),
    ] {
        let rep = check_scaling(
            name,
            2048,
            3,
            |n| n == 16_384,
            |&is_large| {
                let data = if is_large { &large_buf } else { &small_buf };
                let wire = apply_codec(op, 0, V::Bytes(black_box(data.as_slice()).into()));
                assert!(wire.is_ok());
                let decoded = wire.and_then(|w| apply_codec(-op, 0, w));
                assert!(decoded.is_ok());
                black_box(decoded)
            },
        )?;
        assert_report(
            &rep,
            WorkExpectation::Linear { min_ratio: 4.0 },
            BytesExpectation::MustAllocate,
            HARD_LIMIT_RATIO,
            HARD_LIMIT_RATIO,
        )?;
    }
    Ok(())
}

#[test]
fn r9_cli_pins_codecs_negative_controls_3_of_3() -> BenchRes {
    let quad = check_scaling(
        "r9_b3_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "r9_b3_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r9_b3_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
