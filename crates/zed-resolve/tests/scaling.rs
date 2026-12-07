//! `O(n log n)` 1x-vs-8x scaling tests for `zed-resolve` measuring both retired
//! CPU instructions and allocated heap bytes via `zed-benchkit`.
//!
//! All benchmarks execute sequentially from one test entry point so concurrent
//! test threads cannot contaminate [`CountingAllocator`]'s process-wide counter.

use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh, keep,
};
use zed_intern::StringInterner;
use zed_resolve::{
    ByteEntryKind, GrantPolicy, ImportSpec, ImportTarget, PackageByteEntry, PinFile, PinKind,
    PreludeConfig, UnitGrantInput, UnitGraph, UnitId, WorkspaceUnitInput, canonical_import_cycles,
    check_package_grants, compute_unit_export_address, hash_package_byte_entries, parse_manifest,
    resolve_unit, resolve_workspace,
};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, BinOp, BindTarget, Decl, Expr, Param, Stmt};
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x > {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn parse_with_prelude(src: &str) -> (StringInterner, zed_syntax::ParseOutput, PreludeConfig) {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    (interner, parsed, prelude)
}

fn run_resolve_unit_bench(
    name: &'static str,
    base_n: usize,
    make_src: impl Fn(usize) -> String,
) -> Result<(), BenchError> {
    let report = check_scaling(
        name,
        base_n,
        3,
        |n| parse_with_prelude(&make_src(n)),
        |(interner, parsed, prelude)| {
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, prelude);
            assert!(!resolved.has_errors(), "{:?}", resolved.errors);
            black_box(resolved)
        },
    )?;
    assert_scaling(&report)
}

fn bench_large_single_unit_resolution() -> Result<(), BenchError> {
    run_resolve_unit_bench("zed_resolve_large_single_unit", 128, |n| {
        let mut src = String::with_capacity(n * 80);
        for i in 0..n {
            let prev = i.saturating_sub(1);
            let _ = writeln!(src, "struct S{i:04} {{ v: int }}");
            let _ = writeln!(src, "f{i:04}(x: int) -> int = x + 1;");
            let _ = writeln!(src, "g{i:04}(a: S{i:04}) -> int = f{prev:04}(a.v);");
        }
        src
    })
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
            let mk_sum = |arena: &mut AstArena| {
                let (lhs, rhs) = (
                    arena.alloc_expr(Expr::Name(outer_x), span),
                    arena.alloc_expr(Expr::Name(shadow), span),
                );
                arena.alloc_expr(
                    Expr::Binary {
                        op: BinOp::Add,
                        lhs,
                        rhs,
                    },
                    span,
                )
            };
            let mut inner = mk_sum(&mut arena);
            for _ in 0..depth {
                let value = mk_sum(&mut arena);
                let bind = arena.alloc_stmt(
                    Stmt::Bind {
                        local: false,
                        targets: vec![BindTarget::Name(shadow)],
                        ty: None,
                        value,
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
            let mk_param = |name| Param {
                positional: false,
                name,
                ty: None,
                default: None,
                span,
            };
            let decl = arena.alloc_decl(
                Decl::Function {
                    local: false,
                    name: fn_name,
                    params: vec![mk_param(outer_x), mk_param(shadow)],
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
            black_box(resolved)
        },
    )?;
    assert_scaling(&report)
}

fn bench_overload_and_ufcs_resolution() -> Result<(), BenchError> {
    run_resolve_unit_bench("zed_resolve_overload_and_ufcs", 128, |n| {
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
        src
    })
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

            let mk_spec = |dep| ImportSpec {
                path: vec![dep],
                target: ImportTarget::Unit { alias: None },
                pin: None,
                span,
            };
            for i in 1..n {
                let spec = mk_spec(names[i - 1]);
                dag.add_import(ids_dag[i], spec.clone());
                cyclic.add_import(ids_cyc[i], spec);
                if i >= 2 {
                    let spec2 = mk_spec(names[i - 2]);
                    dag.add_import(ids_dag[i], spec2.clone());
                    cyclic.add_import(ids_cyc[i], spec2);
                }
            }
            // Close a single cycle in `cyclic`.
            cyclic.add_import(ids_cyc[0], mk_spec(names[n - 1]));
            (dag, cyclic)
        },
        |(dag, cyclic)| {
            let order = dag.topo_order();
            assert!(order.is_ok());
            let cyc = cyclic.topo_order();
            assert!(cyc.is_err());
            let sccs = dag.strongly_connected();
            black_box((order.ok(), cyc.err(), sccs))
        },
    )?;
    assert_scaling(&report)
}

fn bench_r2_canonical_cycles_and_grants() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_r2_cycles_and_grants",
        128,
        3,
        |n| {
            let (mut interner, mut graph) = (StringInterner::new(), UnitGraph::new());
            let prelude = PreludeConfig::standard(&mut interner);
            let mut units = Vec::with_capacity(n + 1);
            let dep_sym = interner.intern("dep");

            let aux_p = parse_module(FileId(0), "noop() -> int = 1;\n", &mut interner);
            assert!(aux_p.errors.is_empty());
            units.push((
                graph.add_unit(vec![interner.intern("aux")]),
                vec!["aux".to_owned()],
                aux_p,
            ));

            for i in 0..n {
                let name = format!("u{i:04}");
                let sym = interner.intern(&name);
                let is_root = i + 1 == n;
                let (uid, path) = if is_root {
                    (graph.add_unit(vec![sym]), vec![name])
                } else {
                    (
                        graph.add_unit(vec![dep_sym, sym]),
                        vec!["dep".to_owned(), name],
                    )
                };
                let prev = i.saturating_sub(1);
                let src = if i == 0 {
                    "step() -> int = now();\n".to_owned()
                } else if is_root {
                    format!(
                        "import aux;\nimport dep.u{prev:04};\nmain() -> int = aux.noop() + u{prev:04}.step();\n"
                    )
                } else {
                    format!("import dep.u{prev:04};\nstep() -> int = now() + u{prev:04}.step();\n")
                };
                let parsed = parse_module(FileId((i + 1) as u32), &src, &mut interner);
                assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
                units.push((uid, path, parsed));
            }
            let inputs: Vec<_> = units
                .iter()
                .map(|(unit, _, p)| WorkspaceUnitInput {
                    unit: *unit,
                    arena: &p.arena,
                    top_decls: &p.top_decls,
                })
                .collect();
            let resolved = resolve_workspace(&mut graph, &inputs, &interner, &prelude);
            let dep_m =
                parse_manifest(FileId(0), "grants = \"dep: clock;\";\n").unwrap_or_default();
            let empty_m = parse_manifest(FileId(1), "version = \"0.1.0\";\n").unwrap_or_default();
            (interner, graph, units, resolved, dep_m, empty_m)
        },
        |(interner, graph, units, resolved, dep_m, empty_m)| {
            let cyc = canonical_import_cycles(graph, interner);
            assert!(cyc.is_empty());
            let last = units.len().saturating_sub(1);
            let grant_inputs: Vec<_> = units
                .iter()
                .enumerate()
                .map(|(i, (unit, path, p))| UnitGrantInput {
                    unit: *unit,
                    path,
                    arena: &p.arena,
                    top_decls: &p.top_decls,
                    package_id: if i == last { 0 } else { (i + 1) as u32 },
                    own_manifest: (i != last).then_some(if i == 0 { empty_m } else { dep_m }),
                    is_dependency: i != last,
                    is_prelude: false,
                })
                .collect();
            let entry = units.last().map_or(UnitId(0), |(u, _, _)| *u);
            let violations = check_package_grants(
                entry,
                Some(dep_m),
                GrantPolicy::AllNonPrelude,
                graph,
                resolved,
                &grant_inputs,
                interner,
            );
            assert!(violations.is_empty(), "violations: {violations:?}");
            black_box((cyc, violations))
        },
    )?;
    assert_scaling(&report)
}

fn bench_r2_pin_file_parse_and_serialize() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_r2_pin_file_roundtrip",
        512,
        3,
        |n| {
            let mut pf = PinFile::new();
            pf.upsert_many((0..n).map(|i| {
                let k = format!("pkg.u{i:05}");
                let d = zed_hash::Hasher::hash_str(zed_hash::Domain::Module, &k);
                (PinKind::Unit, k, d)
            }));
            pf.format_canonical()
        },
        |text| {
            let parsed = PinFile::parse(FileId(0), text).unwrap_or_default();
            assert!(!parsed.entries.is_empty());
            let canonical = parsed.format_canonical();
            black_box((parsed, canonical))
        },
    )?;
    assert_scaling(&report)
}

fn bench_r2_pin_batch_upsert_and_index() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_r2_pin_batch_upsert_and_index",
        512,
        3,
        |n| {
            (0..n)
                .map(|i| {
                    let k = format!("pkg.u{:05}", n - 1 - i);
                    let d = zed_hash::Hasher::hash_str(zed_hash::Domain::Module, &k);
                    (PinKind::Unit, k, d)
                })
                .collect::<Vec<_>>()
        },
        |updates| {
            let mut pf = PinFile::new();
            pf.upsert_many(
                updates
                    .iter()
                    .map(|(k, key, d)| (k.clone(), key.clone(), *d)),
            );
            let hits = {
                let idx = pf.index();
                updates
                    .iter()
                    .filter(|(k, key, _)| idx.contains(k, key))
                    .count()
            };
            assert_eq!(hits, updates.len());
            black_box((pf, hits))
        },
    )?;
    assert_scaling(&report)
}

fn bench_r2_export_address_hash() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_r2_export_address_hash",
        256,
        3,
        |n| {
            let mut src = String::with_capacity(n * 112);
            for i in 0..n {
                let _ = writeln!(src, "local type T{i:04} = int;");
                if i == 0 {
                    let _ = writeln!(src, "local h{i:04}(x: T{i:04}) -> T{i:04} = x + 1;");
                } else {
                    let _ = writeln!(
                        src,
                        "local h{i:04}(x: T{i:04}) -> T{i:04} = x.h{:04}() + 1;",
                        i - 1
                    );
                }
            }
            let _ = writeln!(src, "pub_api(b0: T{:04}) -> int {{", n - 1);
            for i in 0..n {
                let _ = writeln!(src, "    b{} = b{i} + 1;", i + 1);
            }
            let _ = writeln!(src, "    return h{:04}(b{n});\n}}", n - 1);
            let (interner, parsed, _) = parse_with_prelude(&src);
            (interner, parsed)
        },
        |(interner, parsed)| {
            let d = compute_unit_export_address(&parsed.arena, &parsed.top_decls, interner);
            black_box(d)
        },
    )?;
    assert_scaling(&report)
}

fn bench_r2_package_byte_tree_hash() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_r2_package_byte_tree_hash",
        512,
        3,
        |n| {
            (0..n)
                .map(|i| PackageByteEntry {
                    rel_path: format!("dir/file_{:05}.zed", n - 1 - i),
                    kind: ByteEntryKind::File,
                    content: format!("v = {i};\n").into_bytes(),
                })
                .collect::<Vec<_>>()
        },
        |entries| black_box(hash_package_byte_entries(entries)),
    )?;
    assert_scaling(&report)
}

fn bench_shared_name_ufcs_resolution() -> Result<(), BenchError> {
    run_resolve_unit_bench("zed_resolve_shared_name_ufcs_end_to_end", 64, |n| {
        let mut src = String::with_capacity(n * 110);
        for i in 0..n {
            let _ = writeln!(src, "struct T{i:04} {{ v: int }}");
            let _ = writeln!(src, "T{i:04}.show() -> int = this.v;");
        }
        src.push_str("run(a: T0000) -> int {\n  v0000 = a.show();\n");
        for i in 1..n {
            let prev = i - 1;
            let _ = writeln!(src, "  v{i:04} = v{prev:04} + a.show();");
        }
        let last = n - 1;
        let _ = writeln!(src, "  v{last:04}\n}}");
        src
    })
}

fn bench_interleaved_local_overloads() -> Result<(), BenchError> {
    run_resolve_unit_bench("zed_resolve_interleaved_local_overloads", 1000, |k| {
        let mut src = String::with_capacity(k * 64);
        for i in 0..k {
            let _ = writeln!(src, "struct S{i} {{ x: int }}");
        }
        src.push_str("main(s: S0) -> int {\n");
        for i in 0..k {
            let _ = writeln!(src, "  local f(a: S{i}) -> int = f(a);");
        }
        src.push_str("  f(s)\n}\n");
        src
    })
}

fn bench_wide_multi_target_bind() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_wide_multi_target_bind",
        1024,
        3,
        |n| {
            let mut interner = StringInterner::new();
            let prelude = PreludeConfig::standard(&mut interner);
            let span = Span::new(FileId(0), BytePos(0), BytePos(1));
            let mut arena = AstArena::new();
            let zero = interner.intern("0");
            let value = arena.alloc_expr(Expr::Int(zero), span);
            let targets: Vec<BindTarget> = (0..n)
                .map(|i| BindTarget::Name(interner.intern(&format!("t{i:05}"))))
                .collect();
            let decl = arena.alloc_decl(
                Decl::Bind {
                    local: false,
                    targets,
                    ty: None,
                    value,
                },
                span,
            );
            (interner, arena, vec![decl], prelude, n)
        },
        |(interner, arena, top_decls, prelude, n)| {
            let resolved = resolve_unit(arena, top_decls, interner, prelude);
            assert!(!resolved.has_errors(), "{:?}", resolved.errors);
            assert_eq!(resolved.decl_all_defs(top_decls[0]).len(), *n);
            black_box(resolved)
        },
    )?;
    assert_scaling(&report)
}

fn bench_nested_local_decl_reads() -> Result<(), BenchError> {
    // R2-A12: `depth` nested local functions (`32 -> 256`) with `64 * depth` reads
    // of `x` at the innermost depth (`2,048 -> 16,384` reads while all `depth` local
    // decls are active). `O(1)` dense `active_decl_counts` scales linearly (`~8x`);
    // reverting to `Vec::contains` triggers `Theta(depth^2)` (`> 15x`) failure.
    let report = check_scaling(
        "zed_resolve_nested_local_decl_reads",
        32,
        3,
        |depth| {
            let mut interner = StringInterner::new();
            let prelude = PreludeConfig::standard(&mut interner);
            let span = Span::new(FileId(0), BytePos(0), BytePos(1));
            let mut arena = AstArena::new();
            let x_sym = interner.intern("x");
            let root_sym = interner.intern("outer_fn");
            let read_count = 64 * depth;
            let reads: Vec<_> = (0..read_count)
                .map(|_| arena.alloc_expr(Expr::Name(x_sym), span))
                .collect();
            let mut body = arena.alloc_expr(Expr::Array(reads), span);
            for i in (0..depth).rev() {
                let fname = interner.intern(&format!("inner_{i:04}"));
                let decl = arena.alloc_decl(
                    Decl::Function {
                        local: true,
                        name: fname,
                        params: Vec::new(),
                        ret_ty: None,
                        body,
                        tests: Vec::new(),
                    },
                    span,
                );
                let decl_stmt = arena.alloc_stmt(Stmt::Decl(decl), span);
                let callee = arena.alloc_expr(Expr::Name(fname), span);
                let call = arena.alloc_expr(
                    Expr::Call {
                        callee,
                        args: Vec::new(),
                    },
                    span,
                );
                body = arena.alloc_expr(
                    Expr::Block {
                        stmts: vec![decl_stmt],
                        tail: Some(call),
                    },
                    span,
                );
            }
            let root = arena.alloc_decl(
                Decl::Function {
                    local: false,
                    name: root_sym,
                    params: vec![Param {
                        positional: false,
                        name: x_sym,
                        ty: None,
                        default: None,
                        span,
                    }],
                    ret_ty: None,
                    body,
                    tests: Vec::new(),
                },
                span,
            );
            (interner, arena, vec![root], prelude)
        },
        |(interner, arena, top_decls, prelude)| {
            let resolved = resolve_unit(arena, top_decls, interner, prelude);
            assert!(!resolved.has_errors(), "{:?}", resolved.errors);
            black_box(resolved)
        },
    )?;
    assert_scaling(&report)
}

fn bench_interleaved_local_ufcs_calls() -> Result<(), BenchError> {
    run_resolve_unit_bench("zed_resolve_interleaved_local_ufcs", 256, |k| {
        let mut src = String::with_capacity(k * 72 + 64);
        for i in 0..k {
            let _ = writeln!(src, "struct S{i} {{ x: int }}");
        }
        src.push_str("S0.f() -> int = this.x;\nmain(s: S0) -> int {\n");
        for i in 0..k {
            let _ = writeln!(src, "  local f(a: S{i}) -> int = a.f();");
        }
        src.push_str("  s.f()\n}\n");
        src
    })
}

fn bench_sibling_nested_scope_overloads() -> Result<(), BenchError> {
    run_resolve_unit_bench("zed_resolve_sibling_nested_overloads", 256, |k| {
        let mut src = String::with_capacity(k * 128 + 128);
        for i in 0..k {
            let _ = writeln!(src, "struct S{i} {{ x: int }}");
            let _ = writeln!(src, "f(a: S{i}) -> int = a.x;");
        }
        src.push_str("main(s: S0) -> int {\n");
        for i in 0..k {
            let _ = writeln!(
                src,
                "  r{i} = {{ local f(a: S{i}) -> int = a.x; f(S{i}(x: {i})) }};"
            );
        }
        src.push_str("  f(s)");
        for i in 0..k {
            let _ = write!(src, " + r{i}");
        }
        src.push_str("\n}\n");
        src
    })
}

fn bench_methods_sibling_blocks_ufcs() -> Result<(), BenchError> {
    run_resolve_unit_bench("zed_resolve_methods_sibling_blocks_ufcs", 128, |k| {
        let mut src = String::with_capacity(k * 160 + 128);
        src.push_str("struct T { v: int }\n");
        for i in 0..k {
            let _ = writeln!(src, "struct S{i} {{ x: int }}");
            let _ = writeln!(src, "S{i}.f() -> int = this.x;");
        }
        src.push_str("main(s: S0) -> int {\n");
        for i in 0..k {
            let _ = writeln!(src, "  r{i} = {{ local f(a: T) -> int = a.v; s.f() }};");
        }
        src.push_str("  r0");
        for i in 1..k {
            let _ = write!(src, " + r{i}");
        }
        src.push_str("\n}\n");
        src
    })
}

fn bench_alternating_block_and_outer_ufcs() -> Result<(), BenchError> {
    run_resolve_unit_bench("zed_resolve_alternating_block_and_outer_ufcs", 128, |k| {
        let mut src = String::with_capacity(k * 160 + 128);
        src.push_str("struct T { v: int }\nT.f() -> int = this.v;\n");
        for i in 0..k {
            let _ = writeln!(src, "struct S{i} {{ x: int }}");
            let _ = writeln!(src, "f(a: S{i}) -> int = a.x;");
        }
        src.push_str("main(t: T) -> int {\n");
        for i in 0..k {
            let _ = writeln!(
                src,
                "  r{i} = {{ local f(a: T) -> int = a.v; t.f() }} + t.f();"
            );
        }
        src.push_str("  r0");
        for i in 1..k {
            let _ = write!(src, " + r{i}");
        }
        src.push_str("\n}\n");
        src
    })
}

fn bench_resolve_workspace_chain() -> Result<(), BenchError> {
    let report = check_scaling_fresh(
        "zed_resolve_workspace_chain",
        128,
        3,
        |n| {
            let (mut interner, mut graph) = (StringInterner::new(), UnitGraph::new());
            let prelude = PreludeConfig::standard(&mut interner);
            let mut units = Vec::with_capacity(n);
            for i in 0..n {
                let name = format!("w{i:04}");
                let uid = graph.add_unit(vec![interner.intern(&name)]);
                let src = if i == 0 {
                    "val() -> int = 1;\n".to_owned()
                } else {
                    let prev = i - 1;
                    format!("import w{prev:04};\nval() -> int = w{prev:04}.val() + 1;\n")
                };
                let parsed = parse_module(FileId(i as u32), &src, &mut interner);
                assert!(parsed.errors.is_empty());
                units.push((uid, parsed));
            }
            (interner, graph, units, prelude)
        },
        |(interner, mut graph, units, prelude)| {
            let inputs: Vec<_> = units
                .iter()
                .map(|(unit, p)| WorkspaceUnitInput {
                    unit: *unit,
                    arena: &p.arena,
                    top_decls: &p.top_decls,
                })
                .collect();
            let resolved = resolve_workspace(
                black_box(&mut graph),
                black_box(&inputs),
                black_box(&interner),
                black_box(&prelude),
            );
            assert!(resolved.errors.is_empty());
            keep(&resolved);
            (resolved, (interner, graph, units, prelude))
        },
    )?;
    assert_scaling(&report)
}

fn bench_canonical_import_cycles_ring() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_canonical_import_cycles_ring",
        128,
        3,
        |n| {
            let (mut interner, mut graph) = (StringInterner::new(), UnitGraph::new());
            let mut syms = Vec::with_capacity(n);
            let mut uids = Vec::with_capacity(n);
            for i in 0..n {
                let sym = interner.intern(&format!("c{i:04}"));
                syms.push(sym);
                uids.push(graph.add_unit(vec![sym]));
            }
            for i in 0..n {
                graph.add_import(
                    uids[i],
                    ImportSpec {
                        path: vec![syms[(i + 1) % n]],
                        target: ImportTarget::Unit { alias: None },
                        pin: None,
                        span: Span::synthetic(),
                    },
                );
            }
            (interner, graph)
        },
        |(interner, graph)| {
            let cycles = canonical_import_cycles(black_box(graph), black_box(interner));
            assert_eq!(cycles.len(), 1);
            keep(&cycles);
            cycles
        },
    )?;
    assert_scaling(&report)
}

fn bench_quadratic_negative_control() -> Result<(), BenchError> {
    let res = check_scaling(
        "zed_resolve_quadratic_negative_control",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic workload must fail check_scaling with WorkLimitExceeded, got {res:?}",
    );
    Ok(())
}

#[test]
fn zed_resolve_scaling_suite() -> Result<(), BenchError> {
    bench_large_single_unit_resolution()?;
    bench_deep_lexical_nesting_and_shadowing()?;
    bench_overload_and_ufcs_resolution()?;
    bench_multi_unit_import_graph_topo_and_cycle()?;
    bench_r2_canonical_cycles_and_grants()?;
    bench_r2_pin_file_parse_and_serialize()?;
    bench_r2_pin_batch_upsert_and_index()?;
    bench_r2_export_address_hash()?;
    bench_r2_package_byte_tree_hash()?;
    bench_shared_name_ufcs_resolution()?;
    bench_interleaved_local_overloads()?;
    bench_interleaved_local_ufcs_calls()?;
    bench_sibling_nested_scope_overloads()?;
    bench_methods_sibling_blocks_ufcs()?;
    bench_alternating_block_and_outer_ufcs()?;
    bench_wide_multi_target_bind()?;
    bench_nested_local_decl_reads()?;
    bench_resolve_workspace_chain()?;
    bench_canonical_import_cycles_ring()?;
    bench_quadratic_negative_control()?;
    Ok(())
}
