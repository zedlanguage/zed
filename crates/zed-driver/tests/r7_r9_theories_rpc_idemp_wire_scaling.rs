//! Hardware-PMU `1x -> 8x` scaling verification (`WorkMetric::RetiredInstructions`,
//! `FACTOR = 8`) and negative controls for wired `R7-03b/theories`,
//! `R7-03b/rpc-split`, and `R9-02c/perceus-resources-idemp`.
//!
//! All setup and teardown stay strictly OUTSIDE measured closures.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r7_r9_theories_rpc_idemp_wire_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::theories::{
    ChainDerivation, ChainLinkKind, ChainRelation, ChainStep, TheoryEvidenceGrade, TheoryExpr,
    TheoryLaw, TheoryLawKind, TheoryPath, TheoryRegistry, TheoryRewriteDir,
    verify_chain_derivation,
};
use zed_check::theories_wire::check_unit_theories;
use zed_check::{TypedUnit, check_unit};
use zed_codegen::OptLevel;
use zed_codegen::ssa_resource::ResourceNativeJit;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{PreludeConfig, ResolvedUnit, resolve_unit};
use zed_rt::{
    DEFAULT_STACK_LIMIT, RT_RPC_KIND_REQUEST, RT_RPC_MAX_PAYLOAD_BYTES, RtContext,
    rt_decode_rpc_frame, rt_encode_rpc_frame,
};
use zed_span::{FileId, Span};
use zed_syntax::{ParseOutput, SyntaxMode, parse_module_with_mode};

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
        "[r7_r9_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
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

struct ChainFixture {
    interner: Interner,
    registry: TheoryRegistry,
    derivation: ChainDerivation,
    ambient_laws: FastHashMap<SymId, (TheoryLaw, TheoryEvidenceGrade)>,
}

fn prepare_chain_fixture(steps_n: usize) -> ChainFixture {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let a = interner.intern("a");
    let step_fn = interner.intern("step");
    let law_name = interner.intern("step_id");
    let sp = Span::synthetic();

    let law = TheoryLaw {
        name: law_name,
        kind: TheoryLawKind::Custom,
        binders: vec![x],
        premises: Vec::new(),
        conclusion: TheoryExpr::eq(
            TheoryExpr::call(step_fn, vec![TheoryExpr::var(x)]),
            TheoryExpr::var(x),
        ),
        span: sp,
    };
    let step_a = TheoryExpr::call(step_fn, vec![TheoryExpr::var(a)]);
    let var_a = TheoryExpr::var(a);
    let mut claims = Vec::with_capacity(steps_n + 1);
    let mut steps = Vec::with_capacity(steps_n);
    for i in 0..=steps_n {
        claims.push(if i % 2 == 0 {
            step_a.clone()
        } else {
            var_a.clone()
        });
    }
    for i in 0..steps_n {
        let direction = if i % 2 == 0 {
            TheoryRewriteDir::LeftToRight
        } else {
            TheoryRewriteDir::RightToLeft
        };
        steps.push(ChainStep {
            relation: ChainRelation::Eq,
            justification: ChainLinkKind::LawRewrite {
                law_name,
                direction,
                at: TheoryPath::default(),
                rewrite_rhs: false,
                bindings: vec![(x, var_a.clone())],
            },
            span: sp,
        });
    }
    let mut ambient_laws = FastHashMap::default();
    ambient_laws.insert(law_name, (law, TheoryEvidenceGrade::Proved));
    ChainFixture {
        interner,
        registry: TheoryRegistry::new(),
        derivation: ChainDerivation {
            theory: None,
            hypotheses: Vec::new(),
            claims,
            steps,
            span: sp,
        },
        ambient_laws,
    }
}

#[test]
fn linear_chain_verification_64_to_512_pmu_scaling() -> BenchRes {
    let small = prepare_chain_fixture(64);
    let large = prepare_chain_fixture(512);
    let rep = check_scaling(
        "r7_theories_chain_verify_64_to_512",
        64,
        3,
        |n| n == 512,
        |&is_large| {
            let f = if is_large { &large } else { &small };
            let out = verify_chain_derivation(
                &f.registry,
                &f.ambient_laws,
                &f.derivation,
                false,
                &f.interner,
            );
            assert!(out.is_ok(), "chain verification failed: {out:?}");
            black_box(out)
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
fn linear_rpc_cut_frame_serialize_and_decode_64_to_512_pmu_scaling() -> BenchRes {
    let digest = [0x5Au8; 32];
    let payloads_small: Vec<Vec<u8>> = (0..64)
        .map(|i| format!("buy pear {}", (i % 9) + 1).into_bytes())
        .collect();
    let payloads_large: Vec<Vec<u8>> = (0..512)
        .map(|i| format!("buy pear {}", (i % 9) + 1).into_bytes())
        .collect();

    let rep = check_scaling(
        "r7_rpc_zrpc_frame_roundtrip_64_to_512",
        64,
        3,
        |n| n == 512,
        |&is_large| {
            let batch = if is_large {
                &payloads_large
            } else {
                &payloads_small
            };
            let mut total_bytes = 0usize;
            for (idx, payload) in batch.iter().enumerate() {
                let wire = rt_encode_rpc_frame(
                    RT_RPC_KIND_REQUEST,
                    (idx + 1) as u64,
                    &digest,
                    "api.answer",
                    payload,
                );
                assert!(wire.is_ok());
                if let Ok(buf) = wire {
                    let dec = rt_decode_rpc_frame(&buf, RT_RPC_MAX_PAYLOAD_BYTES);
                    assert!(dec.is_ok());
                    if let Ok(f) = dec {
                        total_bytes += f.payload.len();
                    }
                }
            }
            black_box(total_bytes)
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
fn linear_perceus_resource_alloc_error_intrusive_drop_64_to_512_pmu_scaling() -> BenchRes {
    let jit = ResourceNativeJit::compile(OptLevel::Speed)?;
    let rep = check_scaling_fresh(
        "r9_perceus_resource_batch_64_to_512",
        64,
        3,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut ctx, count)| {
            let closed = jit.run_resource_batch(&mut ctx, count);
            assert_eq!(closed, count);
            assert_eq!(ctx.heap.live_objects(), 0);
            assert!(ctx.resource_stats().is_conserved());
            (ctx, black_box(closed))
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

struct CleanUnitFixture {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
    typed: TypedUnit,
}

fn prepare_clean_unit(n: usize) -> CleanUnitFixture {
    let mut src = String::new();
    for i in 0..n {
        let _ = writeln!(src, "f{i}(x: int) -> int = x + {i};");
    }
    src.push_str("main() -> int = f0(1);\n");
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::Legacy);
    assert!(parsed.errors.is_empty());
    let prel = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
    assert!(resolved.errors.is_empty());
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(&src),
    );
    assert!(!typed.has_errors());
    assert!(typed.theories.is_none());
    CleanUnitFixture {
        parsed,
        resolved,
        interner,
        typed,
    }
}

#[test]
fn o1_expect_zero_clean_no_theory_no_resource_fast_path_64_to_512() -> BenchRes {
    let mut small = prepare_clean_unit(64);
    let mut large = prepare_clean_unit(512);
    let rep = check_scaling(
        "r7_r9_clean_fast_path_64_to_512_funcs",
        64,
        7,
        |n| n == 512,
        |&is_large| {
            let f = if is_large { &mut large } else { &mut small };
            check_unit_theories(
                &mut f.typed,
                &f.parsed.arena,
                &f.parsed.top_decls,
                &f.resolved,
                &f.interner,
            );
            assert!(f.typed.theories.is_none());
            black_box(f.typed.theories.is_none())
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
fn negative_controls_quadratic_work_and_unexpected_allocation_fail_closed() -> BenchRes {
    let quad = check_scaling(
        "r7_r9_neg_quadratic_blowup",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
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
        "r7_r9_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..black_box(n) as u64).collect();
            black_box(buf).len()
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
