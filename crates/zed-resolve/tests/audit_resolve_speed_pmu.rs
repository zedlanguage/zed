//! Core-0 Hardware-PMU `1x -> 8x` scaling audit (`ZED_BENCH_REQUIRE_PMU=1`) and
//! edge-coverage tests for `crates/zed-resolve` scope graph, `ScopeStack`, and
//! incremental export-hash / symbol-query paths.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, black_box, check_scaling,
    check_scaling_allocating, keep,
};
use zed_hash::{Domain, FastHashMap, Hasher};
use zed_intern::StringInterner;
use zed_resolve::{
    DefFingerprint, Namespace, PreludeConfig, ScopeStack, UnitExportFingerprints, UnitId,
    compute_closed_export_summaries, compute_export_summaries, extract_unit_symbol_queries,
    resolve_unit,
};
use zed_span::FileId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[audit_resolve_speed_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

fn gen_scope_graph_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 84);
    for i in 0..n {
        let _ = writeln!(
            src,
            "f{i}(a: int, b: int) -> int = {{ x = a + {i}; y = b + x; x + y }};"
        );
    }
    src
}

fn gen_foreign_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 72);
    for i in 0..n {
        let lib = if i % 2 == 0 { "libalpha" } else { "libbeta" };
        let _ = writeln!(src, "@foreign(\"{lib}\", \"sym_{i:05}\")");
        let _ = writeln!(src, "ext_{i}: (x: int) -> int;");
    }
    src
}

fn gen_export_hash_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 110);
    src.push_str("import dep as d;\n");
    src.push_str("import dep.{Helper};\n");
    src.push_str("type Alias = d.Thing;\n");
    for i in 0..n {
        let prev = i.saturating_sub(1);
        if i == 0 {
            let _ = writeln!(src, "f0(x: int) -> int = x + 1;");
        } else {
            let _ = writeln!(src, "f{i}(x: int) -> int = f{prev}(x) + {i};");
        }
    }
    src
}

fn gen_query_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 96);
    src.push_str("import dep as d;\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "use_{i}(x: int) -> int = d.fn_{i}(x) + d.fn_{i}(x + 1);"
        );
    }
    src
}

fn bench_resolve_scope_graph_build() -> TestRes {
    let rep = check_scaling_allocating(
        "resolve_scope_graph_build_1x_8x",
        64,
        512,
        |n| {
            let mut interner = StringInterner::new();
            let prelude = PreludeConfig::standard(&mut interner);
            let src = gen_scope_graph_source(n);
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            (interner, prelude, parsed)
        },
        |(interner, prelude, parsed)| {
            let res = resolve_unit(&parsed.arena, &parsed.top_decls, interner, prelude);
            assert!(res.errors.is_empty());
            let count = res.scope_graph().scope_count();
            keep(&res);
            black_box(count)
        },
    )?;
    assert_scaling(&rep, BytesExpectation::MustAllocate, 9.0, 9.0);
    Ok(())
}

fn bench_scope_stack_lookup_o1() -> TestRes {
    let rep = check_scaling(
        "scope_stack_lookup_o1_1x_8x",
        64,
        512,
        |depth| {
            let mut interner = StringInterner::new();
            let mut stack = ScopeStack::new();
            let target = interner.intern("outer_anchor");
            assert!(stack.define(target).is_ok());
            for d in 0..depth {
                stack.push_scope();
                let sym = interner.intern(&format!("inner_{d}"));
                assert!(stack.define(sym).is_ok());
            }
            (stack, target)
        },
        |(stack, target)| {
            let mut acc = 0usize;
            for _ in 0..512 {
                if let Some(id) = stack.lookup(*target) {
                    acc = acc.wrapping_add(id.0 as usize);
                }
            }
            black_box(acc)
        },
    )?;
    assert_scaling(&rep, BytesExpectation::ExpectZero, 1.5, 1.5);
    Ok(())
}

fn bench_foreign_node_by_symbol_ologn() -> TestRes {
    let rep = check_scaling(
        "foreign_node_by_symbol_ologn_1x_8x",
        64,
        512,
        |n| {
            let mut interner = StringInterner::new();
            let prelude = PreludeConfig::standard(&mut interner);
            let src = gen_foreign_source(n);
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let probes: Vec<(&'static str, String)> = (0..64)
                .map(|k| {
                    let idx = (k * 7) % n;
                    let lib = if idx % 2 == 0 { "libalpha" } else { "libbeta" };
                    (lib, format!("sym_{idx:05}"))
                })
                .collect();
            (resolved, probes)
        },
        |(resolved, probes)| {
            let sg = resolved.scope_graph();
            let mut hits = 0usize;
            for _ in 0..8 {
                for (lib, sym) in probes {
                    if let Some(node) = sg.foreign_node_by_symbol(lib, sym) {
                        hits = hits.wrapping_add(node.def_id.0 as usize);
                    }
                }
            }
            black_box(hits)
        },
    )?;
    assert_scaling(&rep, BytesExpectation::ExpectZero, 2.0, 2.0);
    Ok(())
}

fn bench_export_hash_closed_summaries() -> TestRes {
    let rep = check_scaling_allocating(
        "export_hash_closed_summaries_1x_8x",
        32,
        256,
        |n| {
            let mut interner = StringInterner::new();
            let src = gen_export_hash_source(n);
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            (interner, parsed)
        },
        |(interner, parsed)| {
            let closed =
                compute_closed_export_summaries(&parsed.arena, &parsed.top_decls, interner);
            let len = closed.len();
            keep(&closed);
            black_box(len)
        },
    )?;
    assert_scaling(&rep, BytesExpectation::MustAllocate, 9.0, 9.0);
    Ok(())
}

fn bench_extract_unit_symbol_queries() -> TestRes {
    let rep = check_scaling_allocating(
        "extract_unit_symbol_queries_1x_8x",
        32,
        256,
        |n| {
            let mut interner = StringInterner::new();
            let prelude = PreludeConfig::standard(&mut interner);
            let src = gen_query_source(n);
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let dep_src = (0..n).fold(String::new(), |mut acc, i| {
                let _ = writeln!(acc, "fn_{i}(x: int) -> int = x + {i};");
                acc
            });
            let dep_parsed = parse_module(FileId(1), &dep_src, &mut interner);
            let dep_fps = UnitExportFingerprints::from_ast(
                &dep_parsed.arena,
                &dep_parsed.top_decls,
                &interner,
            );
            let unit_names: FastHashMap<UnitId, String> = FastHashMap::default();
            (interner, parsed, resolved, dep_fps, unit_names)
        },
        |(interner, parsed, resolved, dep_fps, unit_names)| {
            let queries = extract_unit_symbol_queries(
                &parsed.arena,
                &parsed.top_decls,
                resolved,
                interner,
                unit_names,
                &[],
                |u| (u == "dep").then_some(dep_fps),
            );
            let len = queries.len();
            keep(&queries);
            black_box(len)
        },
    )?;
    assert_scaling(&rep, BytesExpectation::MustAllocate, 9.0, 9.0);
    Ok(())
}

fn bench_symbol_queries_all_unchanged_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "symbol_queries_all_unchanged_zero_alloc_1x_8x",
        32,
        256,
        |n| {
            let mut interner = StringInterner::new();
            let prelude = PreludeConfig::standard(&mut interner);
            let src = gen_query_source(n);
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let dep_src = (0..n).fold(String::new(), |mut acc, i| {
                let _ = writeln!(acc, "fn_{i}(x: int) -> int = x + {i};");
                acc
            });
            let dep_parsed = parse_module(FileId(1), &dep_src, &mut interner);
            let dep_fps = UnitExportFingerprints::from_ast(
                &dep_parsed.arena,
                &dep_parsed.top_decls,
                &interner,
            );
            let unit_names: FastHashMap<UnitId, String> = FastHashMap::default();
            let queries = extract_unit_symbol_queries(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &interner,
                &unit_names,
                &[],
                |u| (u == "dep").then_some(&dep_fps),
            );
            (queries, dep_fps)
        },
        |(queries, dep_fps)| {
            let unchanged = queries.all_unchanged(|u| (u == "dep").then_some(dep_fps));
            assert!(unchanged);
            black_box(unchanged)
        },
    )?;
    assert_scaling(&rep, BytesExpectation::ExpectZero, 9.0, 9.0);
    Ok(())
}

fn verify_negative_controls() -> TestRes {
    // 1. Fail-closed WorkLimitExceeded on an O(n^2) workload.
    let quad = check_scaling(
        "neg_control_quadratic_work",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic negative control, got {quad:?}"
    );

    // 2. Fail-closed UnexpectedAllocation when ExpectZero sees heap allocation.
    let alloc_rep = check_scaling_allocating(
        "neg_control_unexpected_alloc",
        32,
        256,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            let sum: u64 = v.iter().copied().sum();
            keep(&v);
            black_box(sum)
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation negative control"
    );

    // 3. Fail-closed UnexpectedZeroBytes when MustAllocate sees zero heap allocation.
    let zero_rep = check_scaling(
        "neg_control_unexpected_zero_bytes",
        32,
        256,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(
        matches!(
            zero_rep.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "expected UnexpectedZeroBytes negative control"
    );
    Ok(())
}

#[test]
fn audit_resolve_speed_pmu_scaling_and_negative_controls() -> TestRes {
    bench_resolve_scope_graph_build()?;
    bench_scope_stack_lookup_o1()?;
    bench_foreign_node_by_symbol_ologn()?;
    bench_export_hash_closed_summaries()?;
    bench_extract_unit_symbol_queries()?;
    bench_symbol_queries_all_unchanged_zero_alloc()?;
    verify_negative_controls()?;
    Ok(())
}

#[test]
fn scope_stack_and_export_hash_edge_coverage() {
    // 1. Verify DefFingerprint::absent() const digest matches live BLAKE3 computation.
    let mut h = Hasher::new(Domain::Module);
    h.write_tag(0xF0);
    h.write_str("zed.export.absent.v1");
    let expected_absent = h.finish();
    assert_eq!(DefFingerprint::absent().0, expected_absent);
    assert!(DefFingerprint::absent().is_absent());

    // 2. ScopeStack default, pop at root, duplicate error, shadow/restore, miss lookup.
    let mut interner = StringInterner::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let missing = interner.intern("missing");
    let mut stack = ScopeStack::default();
    stack.pop_scope(); // no-op at root
    let a0 = stack.define(a).ok();
    assert!(a0.is_some());
    assert!(stack.define(a).is_err());
    assert_eq!(stack.lookup(a), a0);
    assert_eq!(stack.lookup(missing), None);

    stack.push_scope();
    let a1 = stack.define(a).ok();
    let b1 = stack.define(b).ok();
    assert!(a1.is_some() && b1.is_some());
    assert_eq!(stack.lookup(a), a1);
    assert_eq!(stack.lookup(b), b1);
    stack.pop_scope();
    assert_eq!(stack.lookup(a), a0);
    assert_eq!(stack.lookup(b), None);

    // 3. foreign_node_by_symbol hit, miss, and duplicate-key deterministic ordering.
    let prelude = PreludeConfig::standard(&mut interner);
    let fsrc = "@foreign(\"libc\", \"puts\")\nputs_a: (x: int) -> int;\n\
                @foreign(\"libc\", \"puts\")\nputs_b: (x: int) -> int;\n\
                @foreign(\"libm\", \"sin\")\nsin_fn: (x: int) -> int;\n";
    let fparsed = parse_module(FileId(0), fsrc, &mut interner);
    let fres = resolve_unit(&fparsed.arena, &fparsed.top_decls, &interner, &prelude);
    let sg = fres.scope_graph();
    let first_puts = sg.foreign_node_by_symbol("libc", "puts");
    assert!(first_puts.is_some());
    assert_eq!(
        first_puts.map(|n| n.def_id),
        sg.foreign_nodes().first().map(|n| n.def_id)
    );
    assert!(sg.foreign_node_by_symbol("libm", "sin").is_some());
    assert!(sg.foreign_node_by_symbol("libc", "missing").is_none());
    assert!(sg.foreign_node_by_symbol("other", "puts").is_none());

    // 4. Export hash alias expansion, closed summaries, and symbol query deduplication.
    let src = "import dep as d;\nimport dep.{Alpha};\n\
               type Boxed = d.Item;\n\
               calc(x: int) -> int = d.helper(x) + d.helper(x + 1);\n\
               other(x: int) -> int = calc(x) + 1;\n";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let open = compute_export_summaries(&parsed.arena, &parsed.top_decls, &interner);
    let closed = compute_closed_export_summaries(&parsed.arena, &parsed.top_decls, &interner);
    assert_eq!(open.len(), closed.len());

    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let dep_src = "helper(x: int) -> int = x + 1;\ntype Item = int;\n";
    let dep_parsed = parse_module(FileId(1), dep_src, &mut interner);
    let dep_fps =
        UnitExportFingerprints::from_ast(&dep_parsed.arena, &dep_parsed.top_decls, &interner);
    let unit_names: FastHashMap<UnitId, String> = FastHashMap::default();
    let queries = extract_unit_symbol_queries(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        &unit_names,
        &["wild".to_string()],
        |u| (u == "dep").then_some(&dep_fps),
    );
    assert!(!queries.is_empty());
    assert!(queries.all_unchanged(|u| (u == "dep").then_some(&dep_fps)));
    let dep_src_v2 = "helper(x: int) -> int = x + 2;\ntype Item = int;\n";
    let dep_parsed_v2 = parse_module(FileId(2), dep_src_v2, &mut interner);
    let dep_fps_v2 =
        UnitExportFingerprints::from_ast(&dep_parsed_v2.arena, &dep_parsed_v2.top_decls, &interner);
    assert!(!queries.all_unchanged(|u| (u == "dep").then_some(&dep_fps_v2)));
    assert_eq!(
        dep_fps.fingerprint("nonexistent", Namespace::Value),
        DefFingerprint::absent()
    );
}
