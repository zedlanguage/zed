//! Pinned `1x -> 8x` hardware-PMU scaling benchmark proving `check_package_grants`
//! scales linearly (`O(V + E)`) when a dependency package manifest contains `U`
//! per-unit grant lines across `U` reached units (`128 -> 1,024`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, keep,
};
use zed_intern::StringInterner;
use zed_resolve::{
    GrantPolicy, PreludeConfig, UnitGrantInput, UnitGraph, WorkspaceUnitInput,
    check_package_grants, parse_manifest, resolve_workspace,
};
use zed_span::FileId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct GrantsBenchInput {
    interner: StringInterner,
    graph: UnitGraph,
    units: Vec<(zed_resolve::UnitId, Vec<String>, zed_syntax::ParseOutput)>,
    ws: zed_resolve::ResolvedWorkspace,
    root_uid: zed_resolve::UnitId,
    root_m: zed_resolve::PackageManifest,
    caller_m: zed_resolve::PackageManifest,
}

fn build_grants_bench_input(u_count: usize) -> GrantsBenchInput {
    let mut interner = StringInterner::new();
    let mut graph = UnitGraph::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let dep_sym = interner.intern("dep");

    let mut units = Vec::with_capacity(u_count + 2);
    let mut pkg_grants = String::with_capacity(u_count * 26);
    for i in 0..u_count {
        let name = format!("u_{i}");
        let uid = graph.add_unit(vec![dep_sym, interner.intern(&name)]);
        let p = parse_module(FileId(i as u32), "go() -> int = now();\n", &mut interner);
        assert!(p.errors.is_empty());
        units.push((uid, vec!["dep".to_owned(), name], p));
        let _ = write!(pkg_grants, "dep.u_{i}: port(Clock); ");
    }
    let caller_uid = graph.add_unit(vec![interner.intern("caller")]);
    let mut caller_src = String::with_capacity(u_count * 32);
    for i in 0..u_count {
        let _ = writeln!(caller_src, "import dep.u_{i};");
    }
    caller_src.push_str("run() -> int = u_0.go()");
    for i in 1..u_count {
        let _ = write!(caller_src, " + u_{i}.go()");
    }
    caller_src.push_str(";\n");
    let caller_p = parse_module(FileId((u_count + 1) as u32), &caller_src, &mut interner);
    assert!(caller_p.errors.is_empty());
    units.push((caller_uid, vec!["caller".to_owned()], caller_p));

    let root_uid = graph.add_unit(vec![interner.intern("main")]);
    let root_p = parse_module(
        FileId((u_count + 2) as u32),
        "import caller;\nmain() -> int = caller.run();\n",
        &mut interner,
    );
    assert!(root_p.errors.is_empty());
    units.push((root_uid, vec!["main".to_owned()], root_p));

    let ws_in: Vec<_> = units
        .iter()
        .map(|(u, _, p)| WorkspaceUnitInput {
            unit: *u,
            arena: &p.arena,
            top_decls: &p.top_decls,
        })
        .collect();
    let ws = resolve_workspace(&mut graph, &ws_in, &interner, &prelude);
    let root_m =
        parse_manifest(FileId(900_000), "grants = \"dep: port(Clock);\";\n").unwrap_or_default();
    let caller_m = parse_manifest(FileId(900_001), &format!("grants = \"{pkg_grants}\";\n"))
        .unwrap_or_default();
    GrantsBenchInput {
        interner,
        graph,
        units,
        ws,
        root_uid,
        root_m,
        caller_m,
    }
}

fn measure_grants_bench(inp: &GrantsBenchInput) -> usize {
    let g_in: Vec<_> = inp
        .units
        .iter()
        .enumerate()
        .map(|(idx, (u, path, p))| {
            let is_root = idx + 1 == inp.units.len();
            let is_caller = idx + 2 == inp.units.len();
            UnitGrantInput {
                unit: *u,
                path,
                arena: &p.arena,
                top_decls: &p.top_decls,
                package_id: if is_root {
                    0
                } else if is_caller {
                    1
                } else {
                    2
                },
                own_manifest: is_caller.then_some(&inp.caller_m),
                is_dependency: !is_root,
                is_prelude: false,
            }
        })
        .collect();
    let viols = check_package_grants(
        *black_box(&inp.root_uid),
        Some(black_box(&inp.root_m)),
        GrantPolicy::DependenciesOnly,
        black_box(&inp.graph),
        black_box(&inp.ws),
        black_box(&g_in),
        black_box(&inp.interner),
    );
    assert!(viols.is_empty(), "expected 0 violations: {viols:?}");
    keep(&viols);
    viols.len()
}

#[test]
fn zed_resolve_grant_buckets_linear_scaling() -> Result<(), BenchError> {
    let report = check_scaling(
        "zed_resolve_grant_buckets_128_to_1024",
        128,
        3,
        build_grants_bench_input,
        measure_grants_bench,
    )?;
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
    assert!(report.work_ratio <= PREFERRED_RATIO);
    assert!(report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_grants",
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
            keep(&acc);
            acc
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_grants",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
            v.len()
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
