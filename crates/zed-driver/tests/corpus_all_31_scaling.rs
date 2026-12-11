//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for
//! `R7-03b/corpus-31` (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`
//! and `dev` profile).
//!
//! Enforces:
//! 1. `corpus_all_31_batch_parse_format_and_check_linear_scaling`: full 31-program
//!    (39-file) batch parse + canonical format + resolve + effect analysis scales
//!    linearly (`1 -> 8` batches, `<= 9.0x` preferred work & heap bytes, `MustAllocate`).
//! 2. `corpus_all_31_ring7_native_pipeline_linear_scaling`: combined Ring-`R7` native
//!    pipeline (`user_grammar` JSON round-trip + transactional `PersistStore` +
//!    algebraic `#chain` derivation + framed `rpc_split` wire encode/decode) scales
//!    linearly (`16 -> 128` items, `<= 9.0x` preferred work & heap bytes, `MustAllocate`).
//! 3. `corpus_all_31_manifest_digest_lookup_o1_zero_alloc_scaling`: `O(1)` corpus
//!    manifest digest probe stays constant (`<= 1.5x` work, **`0 -> 0 B` `ExpectZero`**)
//!    as the indexed manifest scales `256 -> 2,048` entries.
//! 4. `corpus_all_31_scaling_negative_controls`: proves quadratic work
//!    (`WorkLimitExceeded`), unexpected allocation (`UnexpectedAllocation`), and
//!    linear-as-`O(1)` (`SublinearLimitExceeded`) all fail deterministically.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_check::effects::analyze_unit_effects;
use zed_check::standard_prelude_with_collections;
use zed_check::taint::{TaintConfig, TaintLabelId, TaintLattice};
use zed_check::theories::{
    ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, TheoryExpr, TheoryPath,
    TheoryRegistry, TheoryRewriteDir, comm_ring_theory, non_comm_ring_theory,
    verify_chain_derivation,
};
use zed_driver::rpc_split::{
    CORPUS_30_ROUTE_ID, RpcFrameKind, RpcWireFrame, build_corpus_30_split_plan,
    decode_wire_frame_bounded, encode_wire_frame, open_corpus_30_price_store,
    validate_corpus_30_store_schema,
};
use zed_driver::{
    CompileConfig, SyntaxMode, compile_source_with_mode_and_taint, format_source_with_mode,
};
use zed_hash::{Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_rt::persist_store::PersistTxn;
use zed_rt::{StoreRow, StoreValue};
use zed_span::{FileId, Span};
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, load_corpus};
use zed_syntax::parse_module_with_mode;
use zed_syntax::user_grammar::{compile_corpus_json_grammar, run_corpus_json_lines};
use zed_types::TypeArena;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus")
}

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    let bytes_ratio = report
        .bytes_ratio
        .ok_or_else(|| format!("{}: missing bytes_ratio", report.name))?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {} B) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{}: work ratio {:.2}x > preferred {:.2}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        bytes_ratio <= PREFERRED_RATIO,
        "{}: bytes ratio {:.2}x > preferred {:.2}x",
        report.name,
        bytes_ratio,
        PREFERRED_RATIO
    );
    Ok(())
}

#[test]
fn corpus_all_31_batch_parse_format_and_check_linear_scaling() -> TestRes {
    let manifest = load_corpus(&corpus_dir())?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);

    // Pre-load all 39 `.zed` source strings strictly outside the timed closure!
    let mut sources: Vec<(u32, String, String)> = Vec::with_capacity(39);
    for entry in &manifest.entries {
        for (idx, path) in entry.layout.all_source_files().into_iter().enumerate() {
            let src = fs::read_to_string(path)?;
            let label = format!("{:02}-{}-{idx}", entry.number, entry.slug);
            sources.push((u32::from(entry.number) * 10 + (idx as u32), label, src));
        }
    }
    assert_eq!(sources.len(), 39);

    let report = check_scaling(
        "corpus31_batch_parse_fmt_check",
        1,
        RUNS,
        |n| n,
        |&batches| {
            let mut total_decls = 0usize;
            for _ in 0..batches {
                for (fid, label, src) in &sources {
                    let mut interner = Interner::new();
                    let parsed = parse_module_with_mode(
                        FileId(*fid),
                        black_box(src.as_str()),
                        &mut interner,
                        SyntaxMode::DotAssign,
                    );
                    let prel = standard_prelude_with_collections(&mut interner);
                    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
                    let eff = analyze_unit_effects(
                        &parsed.arena,
                        &parsed.top_decls,
                        &resolved,
                        &mut interner,
                    );
                    if let Ok(fmt) = format_source_with_mode(label, src, SyntaxMode::DotAssign) {
                        total_decls = total_decls
                            .wrapping_add(parsed.top_decls.len())
                            .wrapping_add(eff.def_effects.len())
                            .wrapping_add(fmt.formatted.len());
                    }
                }
            }
            assert!(total_decls > 0);
            black_box(total_decls)
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn corpus_all_31_dot_assign_compile_multi_program_linear_scaling() -> TestRes {
    // Pre-load cleanly compiling single-file disk corpus programs strictly outside the closure.
    let dir = corpus_dir();
    let files = [
        "01-word-count.zed",
        "02-histogram.zed",
        "04-running-variance.zed",
        "05-max-prefix-sum.zed",
        "06-matrix-multiply.zed",
        "09-canonical-equal.zed",
        "20-taint.zed",
        "22-top-k.zed",
        "25-autocorrelation.zed",
    ];
    let mut progs: Vec<(String, String, bool)> = Vec::with_capacity(files.len());
    for rel in files {
        progs.push((
            rel.to_owned(),
            fs::read_to_string(dir.join(rel))?,
            rel == "20-taint.zed",
        ));
    }
    let mut lat = TaintLattice::standard();
    let user_id = lat.register_label("user")?;
    lat.add_order(TaintLabelId::UNTRUSTED, user_id)?;
    let taint_cfg = TaintConfig::standard().with_lattice(lat);

    let report = check_scaling(
        "corpus31_dot_assign_real_compile_1x_to_8x",
        1,
        RUNS,
        |n| n,
        |&batches| {
            let mut compiled_funcs = 0usize;
            for _ in 0..batches {
                for (name, src, needs_taint) in &progs {
                    let tcfg = needs_taint.then_some(&taint_cfg);
                    if let Ok(unit) = compile_source_with_mode_and_taint(
                        name,
                        black_box(src.as_str()),
                        CompileConfig::default(),
                        SyntaxMode::DotAssign,
                        tcfg,
                    ) {
                        assert!(!unit.has_errors(), "compile failed on {name}");
                        if let Some(elab) = unit.elaborated() {
                            compiled_funcs = compiled_funcs.wrapping_add(elab.module.funcs.len());
                        }
                    }
                }
            }
            assert!(compiled_funcs > 0);
            black_box(compiled_funcs)
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn corpus_all_31_ring7_native_pipeline_linear_scaling() -> TestRes {
    // Pre-build reusable compiled grammars, RPC split plan, and theory registry outside the closure!
    let json_grammar = compile_corpus_json_grammar()?;
    let json_in = fs::read_to_string(corpus_dir().join("07-json-parser.in"))?;
    let setup30 = validate_corpus_30_store_schema()?;
    let plan30 = build_corpus_30_split_plan(&setup30.validated_schema, &setup30.interner)?;

    let mut th_interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let mut th_reg = TheoryRegistry::new();
    let ncr = th_reg
        .register_theory(
            non_comm_ring_theory(arena.int_ty, &mut th_interner, sp),
            &arena,
            &th_interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let cr = th_reg
        .register_theory(
            comm_ring_theory(ncr, &mut th_interner, sp),
            &arena,
            &th_interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let (add_sym, a_sym, b_sym, comm_sym) = (
        th_interner.intern("add"),
        th_interner.intern("a"),
        th_interner.intern("b"),
        th_interner.intern("add_comm"),
    );
    let (va, vb) = (TheoryExpr::var(a_sym), TheoryExpr::var(b_sym));
    let ab = TheoryExpr::call(add_sym, vec![va.clone(), vb.clone()]);
    let ba = TheoryExpr::call(add_sym, vec![vb.clone(), va.clone()]);

    let report = check_scaling_fresh(
        "corpus31_ring7_native_pipeline",
        16,
        RUNS,
        |n| {
            let mut claims = Vec::with_capacity(n + 1);
            let mut steps = Vec::with_capacity(n);
            claims.push(ab.clone());
            for k in 0..n {
                let even = (k & 1) == 0;
                claims.push(if even { ba.clone() } else { ab.clone() });
                steps.push(ChainStep {
                    relation: ChainRelation::Eq,
                    justification: ChainLinkKind::LawRewrite {
                        law_name: comm_sym,
                        direction: TheoryRewriteDir::LeftToRight,
                        at: TheoryPath::default(),
                        rewrite_rhs: false,
                        bindings: if even {
                            vec![(a_sym, va.clone()), (b_sym, vb.clone())]
                        } else {
                            vec![(a_sym, vb.clone()), (b_sym, va.clone())]
                        },
                    },
                    span: sp,
                });
            }
            let deriv = ChainDerivation {
                theory: Some(cr),
                hypotheses: Vec::new(),
                claims,
                steps,
                span: sp,
            };
            let store_pair = open_corpus_30_price_store(&[]).ok();
            let rows: Vec<(String, StoreRow)> = (0..n)
                .map(|i| {
                    let k = format!("acct_{i:05}");
                    let row = StoreRow::new()
                        .with_col("item", StoreValue::Utf8(k.clone()))
                        .with_col("price", StoreValue::Int((i as i64) + 1))
                        .with_col("stock", StoreValue::Int(10));
                    (k, row)
                })
                .collect();
            let frames: Vec<RpcWireFrame> = (0..n)
                .map(|i| RpcWireFrame {
                    kind: RpcFrameKind::Request,
                    nonce: (i as u64) + 1,
                    schema_digest: plan30.wire_schema_digest,
                    route_id: CORPUS_30_ROUTE_ID.to_owned(),
                    payload: b"get apple".to_vec(),
                })
                .collect();
            (n, deriv, store_pair, rows, frames)
        },
        |(n, deriv, store_pair, rows, frames)| {
            let mut acc = 0usize;
            // 1. User-grammar Corpus #7 JSON batch.
            for _ in 0..n {
                if let Ok(out) = run_corpus_json_lines(&json_grammar, black_box(json_in.as_str())) {
                    acc = acc.wrapping_add(out.len());
                }
            }
            // 2. Algebraic `#chain` equational verification (`n` steps).
            if let Ok(rep) = verify_chain_derivation(
                &th_reg,
                &FastHashMap::default(),
                black_box(&deriv),
                false,
                &th_interner,
            ) {
                acc = acc.wrapping_add(rep.cited_laws.len());
            }
            // 3. Transactional `PersistStore` (`n` puts + commits) + framed RPC wire round-trip
            //    using strictly pre-built rows and wire frames (zero setup allocations).
            let (mut store, mut reg) = store_pair?;
            for ((k, row), frame) in rows.into_iter().zip(frames.iter()) {
                if let Ok(mut txn) = PersistTxn::begin(&mut store, &mut reg) {
                    txn.put(black_box(k), black_box(row));
                    if txn.commit(&mut store, &mut reg).is_ok() {
                        acc = acc.wrapping_add(1);
                    }
                }
                if let Ok(wire) = encode_wire_frame(black_box(frame))
                    && let Ok(dec) = decode_wire_frame_bounded(black_box(&wire), 4096)
                {
                    acc = acc.wrapping_add(dec.payload.len());
                }
            }
            assert!(acc >= n * 10);
            Some((store, reg, black_box(acc)))
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn corpus_all_31_manifest_digest_lookup_o1_zero_alloc_scaling() -> TestRes {
    let manifest = load_corpus(&corpus_dir())?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);

    // Pre-compute canonical per-program digests once outside the timed closure.
    let mut base_digests: Vec<[u8; 32]> = Vec::with_capacity(EXPECTED_CORPUS_COUNT);
    for entry in &manifest.entries {
        let mut h = Hasher::new(Domain::Module);
        h.write_u64(u64::from(entry.number));
        h.write_str(&entry.slug);
        base_digests.push(*h.finish().as_bytes());
    }

    let report = check_scaling(
        "corpus31_manifest_digest_lookup_o1",
        256,
        RUNS,
        |n| {
            let mut map: FastHashMap<u64, [u8; 32]> = FastHashMap::default();
            map.reserve(n);
            for i in 0..n {
                let mut d = base_digests[i % base_digests.len()];
                d[0] ^= (i & 0xFF) as u8;
                map.insert(i as u64, d);
            }
            let probes: Vec<u64> = (0..2_048usize).map(|k| ((k * 17) % n) as u64).collect();
            (map, probes)
        },
        |(map, probes)| {
            let mut acc = 0u64;
            for &key in probes {
                if let Some(digest) = map.get(black_box(&key)) {
                    acc = acc.wrapping_add(u64::from(digest[0]) + u64::from(digest[31]) + 1);
                }
            }
            assert!(acc > 0);
            black_box(acc)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={} -> {} B metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn corpus_all_31_scaling_negative_controls() -> TestRes {
    // 1. Quadratic O(n^2) must fail `check_scaling` with `WorkLimitExceeded`.
    let quad = check_scaling(
        "corpus31_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i.wrapping_mul(j)) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Allocating closure must fail `BytesExpectation::ExpectZero` with `UnexpectedAllocation`.
    let alloc = check_scaling(
        "corpus31_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| (0..n).map(black_box).collect::<Vec<usize>>(),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear O(n) workload must fail `WorkExpectation::Sublinear { max_ratio: 1.5 }` with `SublinearLimitExceeded`.
    let lin = check_scaling(
        "corpus31_neg_linear_as_o1",
        1_024,
        RUNS,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut sum = 0u64;
            for &x in xs {
                sum = sum.wrapping_add(black_box(x ^ 0x5A5A));
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
