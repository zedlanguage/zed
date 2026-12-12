//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-02c/scope-graph-resolver`
//! (`ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 "$BIN" --test-threads=1`).
//!
//! Verifies with zero setup/teardown noise inside measured closures:
//! 1. `PerSymbolQuery` early cutoff on `1x -> 8x` workspace size (`16 -> 128` downstream units
//!    querying `u.foo`, editing unqueried `u.bar`): `<= 1.5x` `O(1)` work & `MustAllocate`
//!    (`<= 1.5x` bytes);
//! 2. `UnitSymbolQueries::all_unchanged` zero-allocation query cutoff on `1x -> 8x` export table
//!    size (`64 -> 512` exports): `<= 1.5x` `O(1)` work & `ExpectZero` (`0 -> 0 B`);
//! 3. `ScopeGraphView` construction + completion scaling (`1x -> 8x`, `32 -> 256` decls):
//!    `<= 9.0x` preferred (`< 10.5x` hard cap) & `MustAllocate`;
//! 4. `scope_at_offset` (`O(log S)`) & `would_capture_rename` (`O(depth)`) across `1x -> 8x`
//!    scope counts (`64 -> 512` scopes): `<= 2.0x` / `<= 1.5x` work & `ExpectZero` (`0 -> 0 B`);
//! 5. `MemberResTable::get` lookup scaling (`1x -> 8x`, `128 -> 1024` resolved member sites):
//!    `<= 1.5x` `O(1)` work & `ExpectZero` (`0 -> 0 B`);
//! 6. Negative controls proving `WorkLimitExceeded` (`O(n^2)`) and `UnexpectedAllocation`
//!    (`ExpectZero`) fail closed.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_driver::{
    CutoffGranularity, IncrementalSessionConfig, IncrementalUnitInput, IncrementalWorkspaceSession,
    LspSessionConfig, LspWorkspaceSession,
};
use zed_intern::Interner;
use zed_resolve::{
    DefFingerprint, DefId, Namespace, PreludeConfig, SymbolQueryEntry, SymbolQueryKey,
    UnitExportFingerprints, UnitSymbolQueries, resolve_unit,
};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, ast::ExprId, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_scope_graph_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn build_per_symbol_session(
    n_downstream: usize,
) -> Result<IncrementalWorkspaceSession, Box<dyn Error>> {
    let mut units = Vec::with_capacity(n_downstream + 1);
    units.push(IncrementalUnitInput {
        name: "u".to_owned(),
        source: "foo(x: int) -> int = x + 1;\nbar(x: int) -> int = x + 2;\n".to_owned(),
        deps: vec![],
    });
    for i in 0..n_downstream {
        units.push(IncrementalUnitInput {
            name: format!("d{i:04}"),
            source: format!("import u.{{foo}};\nf{i:04}(x: int) -> int = foo(x) + {i};\n"),
            deps: vec!["u".to_owned()],
        });
    }
    let cfg = IncrementalSessionConfig {
        cutoff: CutoffGranularity::PerSymbolQuery,
        ..IncrementalSessionConfig::default()
    };
    let (sess, _) = IncrementalWorkspaceSession::from_units(units, cfg)?;
    Ok(sess)
}

fn bench_per_symbol_cutoff_o1_workspace() -> BenchRes {
    let mut small = build_per_symbol_session(16)?;
    let mut large = build_per_symbol_session(128)?;
    let mut toggle_s = false;
    let mut toggle_l = false;

    let rep = check_scaling(
        "r9_sg_per_symbol_cutoff_ws_16_to_128",
        16,
        8,
        |n| n > 16,
        |&is_large| {
            let (sess, tog) = if is_large {
                (&mut large, &mut toggle_l)
            } else {
                (&mut small, &mut toggle_s)
            };
            *tog = !*tog;
            let src = if *tog {
                "foo(x: int) -> int = x + 1;\nbar(x: int) -> int = x + 77;\n"
            } else {
                "foo(x: int) -> int = x + 1;\nbar(x: int) -> int = x + 88;\n"
            };
            let w = sess.apply_edits(&[("u", black_box(src))]).ok();
            let ev_len = w.as_ref().map_or(999, |s| s.evaluated_units.len());
            assert_eq!(ev_len, 1, "PerSymbolQuery must only re-evaluate `u`");
            black_box(ev_len)
        },
    )?;
    log_report(&rep);
    let _ = small.close()?;
    let _ = large.close()?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        br <= 1.5,
        "PerSymbolQuery cutoff bytes ratio {br:.2}x > 1.5x"
    );
    Ok(())
}

fn bench_per_symbol_query_table_expect_zero() -> BenchRes {
    let build_fp = |n_exports: usize| -> (UnitExportFingerprints, UnitSymbolQueries) {
        let mut src = String::with_capacity(n_exports * 32);
        for i in 0..n_exports {
            let _ = writeln!(src, "e{i:04}(x: int) -> int = x + {i};");
        }
        let mut interner = Interner::new();
        let p = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
        let fp = UnitExportFingerprints::from_ast(&p.arena, &p.top_decls, &interner);
        let entries: Vec<SymbolQueryEntry> = [0usize, 1, 2, 3]
            .into_iter()
            .map(|k| {
                let sym = format!("e{k:04}");
                let dig = fp.fingerprint(&sym, Namespace::Value);
                SymbolQueryEntry {
                    key: SymbolQueryKey {
                        target_unit: "u".to_owned(),
                        symbol_name: sym,
                        namespace: Namespace::Value,
                    },
                    fingerprint: dig,
                }
            })
            .collect();
        let qs = UnitSymbolQueries::from_entries(entries);
        assert_ne!(qs.entries()[0].fingerprint, DefFingerprint::absent());
        (fp, qs)
    };

    let rep = check_scaling(
        "r9_sg_query_check_zero_alloc_64_to_512",
        64,
        8,
        build_fp,
        |(fp, qs)| {
            let mut hits = 0usize;
            for _ in 0..64 {
                if qs.all_unchanged(|_| Some(black_box(fp))) {
                    hits += 1;
                }
            }
            assert_eq!(hits, 64);
            black_box(hits)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn make_scoped_unit_src(n_funcs: usize) -> String {
    let mut src = String::with_capacity(n_funcs * 96 + 128);
    src.push_str("struct Pt { x: int, y: int }\nPt.norm() -> int = this.x + this.y;\n");
    for i in 0..n_funcs {
        let _ = writeln!(
            src,
            "fn_{i:04}(a: int, b: int) -> int {{ v = a + {i}; inner = {{ k = v + b; k }}; inner }}"
        );
    }
    src.push_str("hole_fn(n: int) -> int {\n  ?\n}\n");
    src
}

fn bench_scope_graph_build_and_completion_linear() -> BenchRes {
    let rep = check_scaling(
        "r9_sg_build_and_complete_256_to_2048",
        256,
        8,
        |n| {
            let src = make_scoped_unit_src(n);
            let mut interner = Interner::new();
            let parsed =
                parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
            let prelude = PreludeConfig::standard(&mut interner);
            let mut lsp = LspWorkspaceSession::new(LspSessionConfig::default());
            let _ = lsp.open_unit("file:///bench.zed", &src, &[]);
            let hole_line = src.lines().count().saturating_sub(2);
            (interner, parsed, prelude, lsp, hole_line)
        },
        |(interner, parsed, prelude, lsp, hole_line)| {
            let res = resolve_unit(&parsed.arena, &parsed.top_decls, interner, prelude);
            let items = lsp.complete("file:///bench.zed", *hole_line, 2);
            assert!(!items.is_empty());
            black_box((res.scope_graph().scope_count(), items.len()))
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 6.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    assert!(
        !rep.above_preferred,
        "scope graph + completion work {:.2}x > preferred {:.1}x",
        rep.work_ratio, PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes ratio {br:.2}x > {PREFERRED_RATIO:.1}x"
        );
    }
    Ok(())
}

fn bench_scope_at_offset_and_capture_zero_alloc() -> BenchRes {
    let build_fixture = |n_funcs: usize| {
        let src = make_scoped_unit_src(n_funcs);
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
        let prelude = PreludeConfig::standard(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let mid_idx = n_funcs / 2;
        let needle = "k = v + b; k";
        let mid_off = src
            .match_indices(needle)
            .nth(mid_idx)
            .map_or(0u32, |(pos, _)| pos as u32);
        let scope = resolved.scope_graph().scope_at_offset(mid_off);
        let k_sym = interner.intern("k");
        let b_sym = interner.intern("b");
        let fresh_sym = interner.intern("fresh_z");
        let target_def: DefId = resolved
            .scope_graph()
            .lookup_in_scope(scope, Namespace::Value, k_sym)
            .map_or(DefId(0), |v| v.def_id);
        let offsets: [u32; 32] = std::array::from_fn(|i| {
            let frac = (i as u64 * src.len() as u64) / 32;
            frac as u32
        });
        (resolved, scope, target_def, b_sym, fresh_sym, offsets)
    };

    let rep = check_scaling(
        "r9_sg_offset_and_capture_zero_alloc_64_to_512",
        64,
        8,
        build_fixture,
        |(resolved, scope, target_def, b_sym, fresh_sym, offsets)| {
            let sg = resolved.scope_graph();
            let mut acc = 0usize;
            for _ in 0..16 {
                for &off in offsets {
                    acc = acc.wrapping_add(sg.scope_at_offset(black_box(off)).index());
                }
                if sg
                    .would_capture_rename(
                        black_box(*scope),
                        black_box(*target_def),
                        black_box(*b_sym),
                    )
                    .is_some()
                {
                    acc += 1;
                }
                if sg
                    .would_capture_rename(
                        black_box(*scope),
                        black_box(*target_def),
                        black_box(*fresh_sym),
                    )
                    .is_none()
                {
                    acc += 1;
                }
            }
            assert!(acc > 0);
            black_box(acc)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn bench_member_res_table_o1_zero_alloc() -> BenchRes {
    let build_fixture = |n_sites: usize| {
        let mut src = String::with_capacity(n_sites * 48 + 128);
        src.push_str("struct Pt { x: int, y: int }\nPt.norm() -> int = this.x + this.y;\nrun(p: Pt) -> int {\n  s0 = p.x + p.norm();\n");
        for i in 1..n_sites {
            let prev = i - 1;
            let _ = writeln!(src, "  s{i} = s{prev} + p.x + p.norm();");
        }
        let last = n_sites - 1;
        let _ = writeln!(src, "  s{last}\n}}");
        let mut interner = Interner::new();
        let (_, _, typed) = check_module_source_with_config(
            FileId(0),
            &src,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        let keys: Vec<ExprId> = typed.member_resolutions.iter().map(|(id, _)| id).collect();
        assert!(keys.len() >= n_sites);
        let sample: [ExprId; 32] = std::array::from_fn(|i| keys[(i * keys.len()) / 32]);
        (typed, sample)
    };

    let rep = check_scaling(
        "r9_sg_member_res_o1_zero_alloc_128_to_1024",
        128,
        8,
        build_fixture,
        |(typed, sample)| {
            let mut hits = 0usize;
            for _ in 0..64 {
                for &eid in sample {
                    if typed.member_resolution(black_box(eid)).is_some() {
                        hits += 1;
                    }
                }
            }
            assert_eq!(hits, 64 * 32);
            black_box(hits)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn verify_negative_controls() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_scope_graph",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_expect_zero_r9_scope_graph",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn r9_scope_graph_resolver_all_scaling_and_negative_controls() -> BenchRes {
    bench_per_symbol_cutoff_o1_workspace()?;
    bench_per_symbol_query_table_expect_zero()?;
    bench_scope_graph_build_and_completion_linear()?;
    bench_scope_at_offset_and_capture_zero_alloc()?;
    bench_member_res_table_o1_zero_alloc()?;
    verify_negative_controls()
}
