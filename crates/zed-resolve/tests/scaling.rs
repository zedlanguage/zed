//! `O(n log n)` 1x-vs-8x scaling tests for `zed-resolve` measuring both retired
//! CPU instructions and allocated heap bytes via `zed-benchkit`.
//!
//! All benchmarks execute sequentially from one test entry point so concurrent
//! test threads cannot contaminate [`CountingAllocator`]'s process-wide counter.

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_intern::StringInterner;
use zed_resolve::{ImportSpec, ImportTarget, PreludeConfig, UnitGraph, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, BinOp, BindTarget, Decl, Expr, Param, Stmt};
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) {
    println!(
        "{}: metric={:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work scaling exceeded preferred {:.1}x: {:.2}x ({:?}: {} -> {})",
        report.name,
        PREFERRED_RATIO,
        report.work_ratio,
        report.metric,
        report.work_small,
        report.work_large
    );
    assert!(
        report.bytes_ratio.is_some(),
        "{} expected CountingAllocator to observe heap allocations",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} byte scaling exceeded preferred {:.1}x: {:.2}x ({} -> {})",
            report.name,
            PREFERRED_RATIO,
            br,
            report.bytes_small,
            report.bytes_large
        );
    }
}

fn bench_large_single_unit_resolution() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_large_single_unit",
        128,
        3,
        |n| {
            let mut src = String::with_capacity(n * 80);
            for i in 0..n {
                let prev = i.saturating_sub(1);
                let _ = writeln!(src, "struct S{i:04} {{ v: int }}");
                let _ = writeln!(src, "f{i:04}(x: int) -> int = x + 1;");
                let _ = writeln!(src, "g{i:04}(a: S{i:04}) -> int = f{prev:04}(a.v);");
            }
            let mut interner = StringInterner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let prelude = PreludeConfig::standard(&mut interner);
            (interner, parsed, prelude)
        },
        |(interner, parsed, prelude)| {
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, prelude);
            assert!(!resolved.has_errors());
            black_box(resolved);
        },
    )?;
    assert_scaling(&report);
    Ok(())
}

fn bench_deep_lexical_nesting_and_shadowing() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_deep_nesting_shadowing",
        256,
        3,
        |depth| {
            let mut interner = StringInterner::new();
            let prelude = PreludeConfig::standard(&mut interner);
            let outer_x = interner.intern("outer_x");
            let shadow = interner.intern("shadow");
            let fn_name = interner.intern("deep");
            let span = Span::new(FileId(0), BytePos(0), BytePos(1));

            let mut arena = AstArena::new();
            // Build depth nested blocks referencing both `outer_x` (at depth 0!) and `shadow`.
            let mut inner = {
                let a = arena.alloc_expr(Expr::Name(outer_x), span);
                let b = arena.alloc_expr(Expr::Name(shadow), span);
                arena.alloc_expr(
                    Expr::Binary {
                        op: BinOp::Add,
                        lhs: a,
                        rhs: b,
                    },
                    span,
                )
            };
            for _ in 0..depth {
                let lhs = arena.alloc_expr(Expr::Name(outer_x), span);
                let rhs = arena.alloc_expr(Expr::Name(shadow), span);
                let sum = arena.alloc_expr(
                    Expr::Binary {
                        op: BinOp::Add,
                        lhs,
                        rhs,
                    },
                    span,
                );
                let bind = arena.alloc_stmt(
                    Stmt::Bind {
                        targets: vec![BindTarget::Name(shadow)],
                        ty: None,
                        value: sum,
                    },
                    span,
                );
                inner = arena.alloc_expr(
                    Expr::Block {
                        stmts: vec![bind],
                        tail: Some(inner),
                    },
                    span,
                );
            }
            let decl = arena.alloc_decl(
                Decl::Function {
                    local: false,
                    name: fn_name,
                    params: vec![
                        Param {
                            positional: false,
                            name: outer_x,
                            ty: None,
                            default: None,
                            span,
                        },
                        Param {
                            positional: false,
                            name: shadow,
                            ty: None,
                            default: None,
                            span,
                        },
                    ],
                    ret_ty: None,
                    body: inner,
                    tests: Vec::new(),
                },
                span,
            );
            (interner, arena, vec![decl], prelude)
        },
        |(interner, arena, top_decls, prelude)| {
            let resolved = resolve_unit(arena, top_decls, interner, prelude);
            assert!(!resolved.has_errors());
            black_box(resolved);
        },
    )?;
    assert_scaling(&report);
    Ok(())
}

fn bench_overload_and_ufcs_resolution() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_overload_and_ufcs",
        128,
        3,
        |n| {
            let mut src = String::with_capacity(n * 140);
            src.push_str("struct Item { v: int }\n");
            for i in 0..n {
                let _ = writeln!(src, "op{i:04}(a: int) -> int = a + 1;");
                let _ = writeln!(src, "op{i:04}(a: f64) -> f64 = a;");
                let _ = writeln!(src, "Item.op{i:04}() -> int = this.v;");
                let _ = writeln!(
                    src,
                    "call{i:04}(it: Item, x: int) -> int = op{i:04}(x) + it.op{i:04}();"
                );
            }
            let mut interner = StringInterner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let prelude = PreludeConfig::standard(&mut interner);
            (interner, parsed, prelude)
        },
        |(interner, parsed, prelude)| {
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, prelude);
            assert!(!resolved.has_errors());
            black_box(resolved);
        },
    )?;
    assert_scaling(&report);
    Ok(())
}

fn bench_multi_unit_import_graph_topo_and_cycle() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_unit_graph_topo_cycle",
        512,
        3,
        |n| {
            let mut interner = StringInterner::new();
            let span = Span::new(FileId(0), BytePos(0), BytePos(1));
            let names: Vec<_> = (0..n)
                .map(|i| interner.intern(&format!("u{i:05}")))
                .collect();

            let mut dag = UnitGraph::new();
            let mut cyclic = UnitGraph::new();
            let ids_dag: Vec<_> = names.iter().map(|&s| dag.add_unit(vec![s])).collect();
            let ids_cyc: Vec<_> = names.iter().map(|&s| cyclic.add_unit(vec![s])).collect();

            for i in 1..n {
                let dep = names[i - 1];
                let spec = ImportSpec {
                    path: vec![dep],
                    target: ImportTarget::Unit { alias: None },
                    pin: None,
                    span,
                };
                dag.add_import(ids_dag[i], spec.clone());
                cyclic.add_import(ids_cyc[i], spec);
                if i >= 2 {
                    let dep2 = names[i - 2];
                    let spec2 = ImportSpec {
                        path: vec![dep2],
                        target: ImportTarget::Unit { alias: None },
                        pin: None,
                        span,
                    };
                    dag.add_import(ids_dag[i], spec2.clone());
                    cyclic.add_import(ids_cyc[i], spec2);
                }
            }
            // Close a single cycle in `cyclic`.
            cyclic.add_import(
                ids_cyc[0],
                ImportSpec {
                    path: vec![names[n - 1]],
                    target: ImportTarget::Unit { alias: None },
                    pin: None,
                    span,
                },
            );
            (dag, cyclic)
        },
        |(dag, cyclic)| {
            let order = dag.topo_order();
            assert!(order.is_ok());
            let cyc = cyclic.topo_order();
            assert!(cyc.is_err());
            let sccs = dag.strongly_connected();
            let _ = black_box((order.ok(), cyc.err(), sccs));
        },
    )?;
    assert_scaling(&report);
    Ok(())
}

#[test]
fn zed_resolve_scaling_suite() -> Result<(), BenchError> {
    bench_large_single_unit_resolution()?;
    bench_deep_lexical_nesting_and_shadowing()?;
    bench_overload_and_ufcs_resolution()?;
    bench_multi_unit_import_graph_topo_and_cycle()?;
    Ok(())
}
