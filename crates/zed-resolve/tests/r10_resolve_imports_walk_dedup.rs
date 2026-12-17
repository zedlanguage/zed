//! Regression and Hardware-PMU `1x -> 8x` scaling suite for
//! `crates/zed-resolve/src/imports_walk.rs` (`build_workspace_topo_graph`
//! span-based import deduplication with synthetic-span preservation).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_intern::Interner;
use zed_resolve::{
    ImportSpec, ImportTarget, PreludeConfig, ResolveError, UnitGraph, WorkspaceUnitInput,
    extract_all_imports_from_ast, extract_imports_from_ast, resolve_workspace,
};
use zed_span::{FileId, Span};
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[r10_resolve_imports_walk_dedup] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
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

#[test]
fn t01_rewritten_top_level_import_suppresses_raw_ast_duplicate() {
    let mut interner = Interner::new();
    let graph_src = "count() -> int = 42;\n";
    let main_src = "import libzed.algo.graph as lg;\nmain() -> int = lg.count();\n";

    let p_graph = parse_module(FileId(1), graph_src, &mut interner);
    let p_main = parse_module(FileId(2), main_src, &mut interner);

    let mut graph = UnitGraph::new();
    let u_graph = graph.add_unit(
        ["libzed", "src", "algo", "graph"]
            .into_iter()
            .map(|s| interner.intern(s))
            .collect(),
    );
    let u_main = graph.add_unit(vec![interner.intern("main")]);

    // Rewrite top-level import from `libzed.algo.graph` to `libzed.src.algo.graph`
    // while preserving the original source span (exact zed-driver pattern).
    for mut spec in extract_imports_from_ast(&p_main.arena, &p_main.top_decls) {
        spec.path = ["libzed", "src", "algo", "graph"]
            .into_iter()
            .map(|s| interner.intern(s))
            .collect();
        graph.add_import(u_main, spec);
    }

    let prelude = PreludeConfig::standard(&mut interner);
    let inputs = [
        WorkspaceUnitInput {
            unit: u_graph,
            arena: &p_graph.arena,
            top_decls: &p_graph.top_decls,
        },
        WorkspaceUnitInput {
            unit: u_main,
            arena: &p_main.arena,
            top_decls: &p_main.top_decls,
        },
    ];
    let ws = resolve_workspace(&mut graph, &inputs, &interner, &prelude);
    assert!(
        ws.errors.is_empty(),
        "rewritten import must not trigger UnknownUnit from raw AST copy: {:?}",
        ws.errors
    );
    assert_eq!(ws.compile_order, vec![u_graph, u_main]);
}

#[test]
fn t02_distinct_synthetic_imports_are_preserved_without_collapsing() {
    let mut interner = Interner::new();
    let p_a = parse_module(FileId(1), "fa() -> int = 1;\n", &mut interner);
    let p_b = parse_module(FileId(2), "fb() -> int = 2;\n", &mut interner);
    let p_c = parse_module(FileId(3), "fc() -> int = a.fa() + b.fb();\n", &mut interner);

    let mut graph = UnitGraph::new();
    let sym_a = interner.intern("a");
    let sym_b = interner.intern("b");
    let sym_c = interner.intern("c");
    let u_a = graph.add_unit(vec![sym_a]);
    let u_b = graph.add_unit(vec![sym_b]);
    let u_c = graph.add_unit(vec![sym_c]);

    // Both imports use `Span::synthetic()` with distinct paths.
    graph.add_import(
        u_c,
        ImportSpec {
            path: vec![sym_a],
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: Span::synthetic(),
        },
    );
    graph.add_import(
        u_c,
        ImportSpec {
            path: vec![sym_b],
            target: ImportTarget::Unit { alias: None },
            pin: None,
            span: Span::synthetic(),
        },
    );

    let prelude = PreludeConfig::standard(&mut interner);
    let inputs = [
        WorkspaceUnitInput {
            unit: u_a,
            arena: &p_a.arena,
            top_decls: &p_a.top_decls,
        },
        WorkspaceUnitInput {
            unit: u_b,
            arena: &p_b.arena,
            top_decls: &p_b.top_decls,
        },
        WorkspaceUnitInput {
            unit: u_c,
            arena: &p_c.arena,
            top_decls: &p_c.top_decls,
        },
    ];
    let ws = resolve_workspace(&mut graph, &inputs, &interner, &prelude);
    assert!(
        ws.errors.is_empty(),
        "distinct synthetic imports must both resolve: {:?}",
        ws.errors
    );
    let pos_a = ws.compile_order.iter().position(|&u| u == u_a);
    let pos_b = ws.compile_order.iter().position(|&u| u == u_b);
    let pos_c = ws.compile_order.iter().position(|&u| u == u_c);
    assert!(pos_a < pos_c && pos_b < pos_c);
}

#[test]
fn t03_nested_block_imports_still_enter_topo_order_and_detect_cycles() {
    let mut interner = Interner::new();
    let p_a = parse_module(
        FileId(1),
        "import libzed.b as lb;\nfa() -> int = lb.fb();\n",
        &mut interner,
    );
    let p_b = parse_module(
        FileId(2),
        "fb() -> int = { import a as la; la.fa() };\n",
        &mut interner,
    );

    let mut graph = UnitGraph::new();
    let u_a = graph.add_unit(vec![interner.intern("a")]);
    let u_b = graph.add_unit(
        ["libzed", "src", "b"]
            .into_iter()
            .map(|s| interner.intern(s))
            .collect(),
    );

    for mut spec in extract_imports_from_ast(&p_a.arena, &p_a.top_decls) {
        spec.path = ["libzed", "src", "b"]
            .into_iter()
            .map(|s| interner.intern(s))
            .collect();
        graph.add_import(u_a, spec);
    }

    let prelude = PreludeConfig::standard(&mut interner);
    let inputs = [
        WorkspaceUnitInput {
            unit: u_a,
            arena: &p_a.arena,
            top_decls: &p_a.top_decls,
        },
        WorkspaceUnitInput {
            unit: u_b,
            arena: &p_b.arena,
            top_decls: &p_b.top_decls,
        },
    ];
    let ws = resolve_workspace(&mut graph, &inputs, &interner, &prelude);
    assert!(
        ws.errors
            .iter()
            .any(|e| matches!(e, ResolveError::UnitImportCycle { .. })),
        "nested block import must still trigger cycle detection: {:?}",
        ws.errors
    );
}

struct PreparedRewrittenWs {
    interner: Interner,
    parsed: Vec<ParseOutput>,
    graph: UnitGraph,
    prelude: PreludeConfig,
}

fn build_rewritten_workspace_fixture(n: usize) -> PreparedRewrittenWs {
    let mut interner = Interner::new();
    let mut parsed = Vec::with_capacity(n + 1);
    let mut graph = UnitGraph::new();
    let mut main_src = String::with_capacity(n * 48 + 32);

    for i in 0..n {
        let mod_src = format!("f_{i}() -> int = {i};\n");
        parsed.push(parse_module(
            FileId((i + 1) as u32),
            &mod_src,
            &mut interner,
        ));
        let mod_name = format!("m_{i}");
        let _ = graph.add_unit(vec![
            interner.intern("libzed"),
            interner.intern("src"),
            interner.intern(&mod_name),
        ]);
        let _ = writeln!(main_src, "import libzed.m_{i} as u_{i};");
    }
    main_src.push_str("main() -> int = u_0.f_0();\n");
    let p_main = parse_module(FileId((n + 1) as u32), &main_src, &mut interner);
    let u_main = graph.add_unit(vec![interner.intern("main")]);

    for (i, mut spec) in extract_imports_from_ast(&p_main.arena, &p_main.top_decls)
        .into_iter()
        .enumerate()
    {
        let mod_name = format!("m_{i}");
        spec.path = vec![
            interner.intern("libzed"),
            interner.intern("src"),
            interner.intern(&mod_name),
        ];
        graph.add_import(u_main, spec);
    }
    parsed.push(p_main);

    let prelude = PreludeConfig::standard(&mut interner);
    PreparedRewrittenWs {
        interner,
        parsed,
        graph,
        prelude,
    }
}

#[test]
fn t04_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. `resolve_workspace` with N rewritten top-level imports (O(N log N), MustAllocate).
    let r_ws = check_scaling_allocating(
        "resolve_workspace_rewritten_imports_linear",
        32,
        3,
        build_rewritten_workspace_fixture,
        |fix| {
            let mut g = fix.graph.clone();
            let inputs: Vec<WorkspaceUnitInput<'_>> = fix
                .parsed
                .iter()
                .enumerate()
                .map(|(i, p)| WorkspaceUnitInput {
                    unit: zed_resolve::UnitId(i as u32),
                    arena: &p.arena,
                    top_decls: &p.top_decls,
                })
                .collect();
            let ws = resolve_workspace(&mut g, &inputs, &fix.interner, &fix.prelude);
            let _ = black_box((ws.errors.len(), ws.compile_order.len()));
        },
    )?;
    assert_scaling(
        &r_ws,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 2. O(1) `UnitGraph::lookup_path` on N-unit graph (<= 1.5x work, ExpectZero).
    let r_lookup = check_scaling(
        "unit_graph_lookup_path_o1_zero_alloc",
        64,
        3,
        |n| {
            let mut fix = build_rewritten_workspace_fixture(n);
            let key = vec![
                fix.interner.intern("libzed"),
                fix.interner.intern("src"),
                fix.interner.intern("m_0"),
            ];
            (fix.graph, key)
        },
        |(g, key)| {
            let mut hits = 0usize;
            for _ in 0..256 {
                if g.lookup_path(black_box(key)).is_some() {
                    hits += 1;
                }
            }
            let _ = black_box(hits);
        },
    )?;
    assert_scaling(&r_lookup, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 3. Negative control #1: O(N^2) workload MUST fail closed with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_control_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );

    // 4. Negative control #2: Allocating closure MUST fail ExpectZero assertion.
    let neg_alloc = check_scaling_allocating(
        "neg_control_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u8; n * 64];
            keep(&v);
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocation negative control must fail ExpectZero, got {:?}",
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero)
    );

    Ok(())
}

#[test]
fn t05_extract_all_imports_covers_indexed_def_loop_initial_and_map_lit() {
    let mut interner = Interner::new();
    let src = "
dp[i in 0..<4] = { import m_decl; i } with dp[0] = { import m_b; 0 };
f() -> int = loop i {
    initial .a = { import m_i0; 0 };
    initial b[0][k in 0..<2] = { import m_i1; k };
    while i < 2;
    c[j in 0..<2] = { import m_sdef; j } with c[0] = { import m_sb; 0 };
    a' = a + 1;
};
";
    let parsed = parse_module(FileId(10), src, &mut interner);
    let specs = extract_all_imports_from_ast(&parsed.arena, &parsed.top_decls);
    let names: Vec<String> = specs
        .iter()
        .map(|sp| {
            sp.path
                .iter()
                .map(|&sym| interner.resolve_or_empty(sym))
                .collect::<Vec<_>>()
                .join(".")
        })
        .collect();
    for expected in ["m_decl", "m_b", "m_i0", "m_i1", "m_sdef", "m_sb"] {
        assert!(
            names.iter().any(|n| n == expected),
            "missing extracted import `{expected}` in {names:?}"
        );
    }
}
