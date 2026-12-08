//! Hardware-PMU `1x -> 8x` scaling and negative-control suite directly
//! benchmarking the `R9-04c` `A9` implementations (`has_doc_hidden`,
//! `audit_zir_ports`, `collect_public_doc_items`, `build_export_spec`,
//! and `merge_three_way_sources`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::c_abi::CTypeArena;
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_intern::Interner;
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    println!(
        "[r9_zedc_a9_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear(rep: &ScalingReport, min_work: f64, max_work: f64, max_bytes: f64) -> TestRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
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

fn gen_documented_decls(n: usize) -> String {
    let mut src = String::with_capacity(n * 72);
    for i in 0..n {
        let _ = writeln!(src, "/// Computes step {i}.");
        let _ = writeln!(src, "f_{i}(x: int) -> int = x + {i};");
    }
    src
}

fn gen_pure_call_chain(n: usize) -> String {
    let mut src = String::with_capacity(n * 56 + 64);
    for i in 0..n {
        if i + 1 < n {
            let _ = writeln!(src, "f_{i}(x: int) -> int = f_{}(x + 1);", i + 1);
        } else {
            let _ = writeln!(src, "f_{i}(x: int) -> int = x;");
        }
    }
    src.push_str("main() -> int = f_0(1);\n");
    src
}

fn gen_abi_structs_and_fns(n: usize) -> String {
    let mut src = String::with_capacity(n * 80);
    for i in 0..n {
        let _ = writeln!(src, "struct S_{i} {{ a: i64, b: f64 }}");
    }
    for i in 0..n {
        let _ = writeln!(src, "api_{i}(p: S_{i}) -> i64 = 1;");
    }
    src
}

fn gen_merge_three_way_fixture(n: usize) -> (String, String, String) {
    let mut base = String::with_capacity(n * 54);
    let mut ours = String::with_capacity(n * 54);
    let mut theirs = String::with_capacity(n * 54);
    for i in 0..n {
        let _ = writeln!(base, "fn_{i}(x: int) -> int = {{ y = x + {i}; y }};");
        if i % 2 == 0 {
            let _ = writeln!(ours, "fn_{i}(x: int) -> int = {{ y = x + {}; y }};", i + 10);
            let _ = writeln!(theirs, "fn_{i}(x: int) -> int = {{ y = x + {i}; y }};");
        } else {
            let _ = writeln!(ours, "fn_{i}(x: int) -> int = {{ y = x + {i}; y }};");
            let _ = writeln!(
                theirs,
                "fn_{i}(x: int) -> int = {{ y = x + {}; y }};",
                i + 20
            );
        }
    }
    (base, ours, theirs)
}

#[test]
fn a9_cli_backend_workloads_scale_o1_and_linear_1x_to_8x() -> TestRes {
    // 1. O(1) ExpectZero: `zedc doc` `@docHidden` probe over a size-N AstArena (N = 64 -> 512).
    let o1_rep = check_scaling(
        "r9_a9_has_doc_hidden_o1_64_to_512",
        64,
        5,
        |n| {
            let src = gen_documented_decls(n);
            let mut interner = Interner::new();
            let parsed = zed_syntax::parse_module_with_mode(
                FileId(0),
                &src,
                &mut interner,
                SyntaxMode::Legacy,
            );
            let last_decl = *parsed.top_decls.last().expect("non-empty top_decls");
            (parsed, interner, last_decl)
        },
        |(parsed, interner, last_decl)| {
            let mut hidden = 0usize;
            for _ in 0..256 {
                hidden += usize::from(zedc::bench_a9_has_doc_hidden(
                    black_box(&parsed.arena),
                    black_box(*last_decl),
                    black_box(interner),
                ));
            }
            black_box(hidden);
        },
    )?;
    log_report(&o1_rep);
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 2. O(|V|+|E|) MustAllocate: `zedc ports` `audit_zir_ports` on pure N-deep call chain (P0-1).
    let ports_rep = check_scaling(
        "r9_a9_audit_zir_ports_chain_32_to_256",
        32,
        5,
        |n| {
            let src = gen_pure_call_chain(n);
            let unit = compile_source_with_mode(
                "chain.zed",
                &src,
                CompileConfig::default(),
                SyntaxMode::Legacy,
            )
            .expect("chain compiles");
            let elab = unit.elaborated().expect("elaborated ZIR");
            assert!(elab.module.funcs.len() >= n);
            unit
        },
        |unit| {
            if let Some(elab) = unit.elaborated() {
                let count = zedc::bench_a9_audit_zir_ports(black_box(&elab.module), &unit.interner);
                black_box(count);
            }
        },
    )?;
    assert_linear(&ports_rep, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;

    // 3. O(S + N log S) MustAllocate: `zedc doc` `collect_public_doc_items` on N decls (P0-2a).
    let doc_rep = check_scaling(
        "r9_a9_doc_collect_64_to_512",
        64,
        5,
        |n| {
            let src = gen_documented_decls(n);
            let mut interner = Interner::new();
            let parsed = zed_syntax::parse_module_with_mode(
                FileId(0),
                &src,
                &mut interner,
                SyntaxMode::Legacy,
            );
            (src, parsed, interner)
        },
        |(src, parsed, interner)| {
            let count = zedc::bench_a9_collect_public_doc_items(
                black_box(src),
                &parsed.arena,
                &parsed.top_decls,
                interner,
            );
            black_box(count);
        },
    )?;
    assert_linear(&doc_rep, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;

    // 4. O(N log N) MustAllocate: `zedc abi dump` `build_export_spec` on N structs + fns (P0-2b).
    let abi_rep = check_scaling(
        "r9_a9_abi_build_spec_32_to_256",
        32,
        5,
        |n| {
            let src = gen_abi_structs_and_fns(n);
            let mut interner = Interner::new();
            let parsed = zed_syntax::parse_module_with_mode(
                FileId(0),
                &src,
                &mut interner,
                SyntaxMode::Legacy,
            );
            (parsed, interner, n)
        },
        |(parsed, interner, _n)| {
            let mut arena = CTypeArena::new();
            let count = zedc::bench_a9_build_export_spec(
                &mut arena,
                &parsed.arena,
                &parsed.top_decls,
                interner,
                "pkg",
            );
            black_box(count);
        },
    )?;
    assert_linear(&abi_rep, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;

    // 5. O(N log N) MustAllocate: `zedc merge-driver` `merge_three_way_sources` in DotAssign mode.
    let merge_rep = check_scaling(
        "r9_a9_merge_three_way_32_to_256",
        32,
        5,
        gen_merge_three_way_fixture,
        |(base, ours, theirs)| {
            let merged = zedc::bench_a9_merge_three_way(
                black_box(base),
                black_box(ours),
                black_box(theirs),
                SyntaxMode::DotAssign,
            );
            black_box(merged);
        },
    )?;
    assert_linear(&merge_rep, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;
    Ok(())
}

#[test]
fn a9_cli_scaling_negative_controls_detect_regressions() -> Result<(), BenchError> {
    // Control 1: O(N^2) workload MUST fail `WorkLimitExceeded`.
    let quad = check_scaling(
        "r9_a9_neg_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // Control 2: Hidden allocation under `ExpectZero` MUST fail `UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "r9_a9_neg_unexpected_alloc",
        32,
        5,
        |n| n,
        |&n| {
            let v = vec![3u8; n];
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // Control 3: Linear O(N) loop MUST fail `Sublinear { max_ratio: 1.5 }`.
    let lin_rep = check_scaling(
        "r9_a9_neg_sublinear",
        2048,
        5,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64));
            }
            black_box(acc);
        },
    )?;
    assert!(
        matches!(
            lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded"
    );
    Ok(())
}
