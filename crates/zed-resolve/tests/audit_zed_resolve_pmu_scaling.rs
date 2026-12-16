//! Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`) and
//! fail-closed negative controls for `crates/zed-resolve`:
//! 1. Multi-unit import resolution DAG (`N` units with selective + qualified imports).
//! 2. Deep lexical scope shadowing chain (`N` nested scopes with outer + shadowed refs).
//! 3. `O(1)` zero-allocation symbol lookups (`LexicalEnv::lookup_value` & `lookup_unit_alias`).
//! 4. Negative controls: `WorkLimitExceeded` (`O(n^2)`) & `UnexpectedAllocation` (`ExpectZero`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_intern::{StringInterner, SymId};
use zed_resolve::{
    DefKind, LexicalEnv, PreludeConfig, ScopeKind, UnitGraph, UnitId, Visibility,
    WorkspaceUnitInput, resolve_unit, resolve_workspace,
};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, BinOp, BindTarget, Decl, Expr, Param, Stmt};
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[audit_zed_resolve_pmu_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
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

fn build_multi_unit_dag(
    n: usize,
) -> (
    StringInterner,
    PreludeConfig,
    Vec<(Vec<SymId>, zed_syntax::ParseOutput)>,
) {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let mut units = Vec::with_capacity(n);
    for i in 0..n {
        let mut src = String::with_capacity(128);
        if i > 0 {
            let prev = i - 1;
            let _ = writeln!(src, "import u{prev}.{{f{prev}}};");
            let _ = writeln!(src, "f{i}(x: int) -> int = f{prev}(x) + 1;");
        } else {
            let _ = writeln!(src, "f0(x: int) -> int = x + 1;");
        }
        let parsed = parse_module(FileId(u32::try_from(i).unwrap_or(0)), &src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let sym = interner.intern(&format!("u{i}"));
        units.push((vec![sym], parsed));
    }
    (interner, prelude, units)
}

fn build_deep_scope_chain(
    depth: usize,
) -> (
    StringInterner,
    PreludeConfig,
    AstArena,
    Vec<zed_syntax::ast::DeclId>,
) {
    let mut interner = StringInterner::new();
    let prelude = PreludeConfig::standard(&mut interner);
    let outer = interner.intern("outer_v");
    let shadow = interner.intern("shadow_v");
    let fname = interner.intern("chain_fn");
    let syn = Span::synthetic();

    let mut arena = AstArena::new();
    let mk_add = |a: &mut AstArena| {
        let l = a.alloc_expr(Expr::Name(outer), syn);
        let r = a.alloc_expr(Expr::Name(shadow), syn);
        a.alloc_expr(
            Expr::Binary {
                op: BinOp::Add,
                lhs: l,
                rhs: r,
            },
            syn,
        )
    };
    let mut expr = mk_add(&mut arena);
    for _ in 0..depth {
        let rhs = mk_add(&mut arena);
        let st = arena.alloc_stmt(
            Stmt::Bind {
                local: false,
                targets: vec![BindTarget::Name(shadow)],
                ty: None,
                value: rhs,
            },
            syn,
        );
        expr = arena.alloc_expr(
            Expr::Block {
                stmts: vec![st],
                tail: Some(expr),
            },
            syn,
        );
    }
    let decl = arena.alloc_decl(
        Decl::Function {
            local: false,
            name: fname,
            params: vec![
                Param {
                    name: outer,
                    ty: None,
                    default: None,
                    span: syn,
                },
                Param {
                    name: shadow,
                    ty: None,
                    default: None,
                    span: syn,
                },
            ],
            ret_ty: None,
            body: expr,
            tests: vec![],
        },
        syn,
    );
    (interner, prelude, arena, vec![decl])
}

#[test]
fn zed_resolve_deep_audit_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Multi-unit import resolution DAG (1x -> 8x units).
    let r_multi = check_scaling_allocating(
        "multi_unit_import_dag",
        64,
        3,
        build_multi_unit_dag,
        |(interner, prelude, units)| {
            let mut graph = UnitGraph::new();
            let mut inputs = Vec::with_capacity(units.len());
            for (path, parsed) in units {
                let uid = graph.add_unit(path.clone());
                inputs.push(WorkspaceUnitInput {
                    unit: uid,
                    arena: &parsed.arena,
                    top_decls: &parsed.top_decls,
                });
            }
            let res = resolve_workspace(
                black_box(&mut graph),
                black_box(&inputs),
                black_box(interner),
                black_box(prelude),
            );
            assert!(res.errors.is_empty());
            let _ = black_box(res.compile_order.len());
        },
    )?;
    assert_scaling(
        &r_multi,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 2. Deep lexical scope shadowing chains (1x -> 8x nesting depth).
    let r_scopes = check_scaling_allocating(
        "lexical_scope_shadow_chain",
        256,
        3,
        build_deep_scope_chain,
        |(interner, prelude, arena, top_decls)| {
            let resolved = resolve_unit(
                black_box(arena),
                black_box(top_decls),
                black_box(interner),
                black_box(prelude),
            );
            assert!(resolved.errors.is_empty());
            let _ = black_box(resolved.scope_graph().scope_count());
        },
    )?;
    assert_scaling(
        &r_scopes,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 3. O(1) zero-allocation symbol + unit-alias lookups across 1x -> 8x table sizes.
    let r_lookup = check_scaling(
        "lexical_env_o1_symbol_lookup",
        256,
        5,
        |n| {
            let mut interner = StringInterner::new();
            let prelude = PreludeConfig::standard(&mut interner);
            let mut env = LexicalEnv::with_prelude(&prelude);
            let _ = env.enter_scope(ScopeKind::Unit, UnitId(0), Span::synthetic());
            let mut probe_val = SymId(0);
            let mut probe_unit = SymId(0);
            for i in 0..n {
                let vs = interner.intern(&format!("sym_{i}"));
                let _ = env.define_value(
                    vs,
                    DefKind::Value,
                    Visibility::Public,
                    Span::synthetic(),
                    false,
                    false,
                );
                let us = interner.intern(&format!("unit_{i}"));
                let _ = env.define_unit_alias(
                    us,
                    UnitId(u32::try_from(i).unwrap_or(0)),
                    Span::synthetic(),
                );
                if i == n / 2 {
                    probe_val = vs;
                    probe_unit = us;
                }
            }
            (env, probe_val, probe_unit)
        },
        |(env, probe_val, probe_unit)| {
            let mut acc = 0usize;
            for _ in 0..512 {
                if env.lookup_unit_alias(black_box(*probe_unit)).is_some() {
                    acc = acc.wrapping_add(1);
                }
                if env.has_non_prelude_value(black_box(*probe_val)) {
                    acc = acc.wrapping_add(1);
                }
            }
            let _ = black_box(acc);
        },
    )?;
    assert_scaling(&r_lookup, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 4. Negative control A: quadratic O(n^2) work must fail closed.
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_audit",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_err:?}"
    );

    // 5. Negative control B: ExpectZero must fail closed on heap allocation.
    let alloc_rep = check_scaling(
        "neg_ctrl_alloc_audit",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n) as u64).collect();
            keep(&v);
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );
    Ok(())
}
