//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R6-00b/dead-branch-facts` (`design/04-04 §7`, `design/05-02 §2.5`):
//! 1. `O(|AST| + V + E)` path-sensitive dead-branch recording, `@cryptosafe`
//!    secret scan, and live SCC effect/fact inference across all 4 control
//!    constructs (`<= 9.0x`, `MustAllocate`).
//! 2. `O(n)` deep `if`/`else if` dead-branch chain checking (`<= 9.0x`, `MustAllocate`).
//! 3. `O(1)` steady-state `is_branch_dead`, `dead_branch_reason`, and
//!    `expr_fact_summary` queries (`<= 1.5x`, `ExpectZero` `0 -> 0 B`).
//! 4. Quadratic work negative control AND `ExpectZero` allocation negative control.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast::ExprId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn gen_dead_branch_unit_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(260).saturating_add(256));
    src.push_str("DEBUG = false;\n");
    src.push_str("sink_write(x: int) -> int { local _t = x with taint(#untrusted) with capability(#io); print(x); x }\n");
    src.push_str("secret_sink(x: int) -> int { local _t = x with taint(#leak); print(x); x }\n");
    for i in 0..n {
        match i % 4 {
            0 => {
                let _ = writeln!(
                    src,
                    "f_{i}(x: int[0..=5]) -> int = if DEBUG {{ sink_write(x) }} else if x > 10 {{ sink_write(x) }} else {{ x + {i} }};"
                );
            }
            1 => {
                let _ = writeln!(
                    src,
                    "f_{i}(x: int) -> int = match x {{ 1 where false -> sink_write(x), _ -> x + {i} }};"
                );
            }
            2 => {
                let _ = writeln!(
                    src,
                    "f_{i}(x: int, y: int) -> int = ((x / y) else #other -> sink_write(0) else #divByZero -> {i});"
                );
            }
            _ => {
                let _ = writeln!(
                    src,
                    "@cryptosafe\nf_{i}(s: bool with taint(#secret), x: int) -> int = if false {{ sink_write(x) }} else {{ if s {{ if !s {{ secret_sink(x) }} else {{ x + {i} }} }} else {{ x }} }};"
                );
            }
        }
    }
    src
}

fn gen_deep_dead_if_chain_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(64).saturating_add(160));
    src.push_str("sink_w(x: int) -> int { local _t = x with taint(#untrusted); print(x); x }\n");
    src.push_str("deep_dead(v: int) -> int =\n");
    for i in 0..n {
        if i == 0 {
            let _ = write!(src, "  if false {{ sink_w(v + {i}) }}");
        } else {
            let _ = write!(src, "\n  else if 1 == 2 {{ sink_w(v + {i}) }}");
        }
    }
    let _ = writeln!(src, "\n  else {{ v + {n} }};");
    src
}

#[test]
fn r6_dead_branch_facts_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Full check + dead-branch recording + @cryptosafe scan + live SCC effect/fact inference (32 -> 256).
    let unit_rep = check_scaling_fresh(
        "r6_dead_branch_facts_unit_32_to_256",
        32,
        3,
        |n| {
            let src = gen_dead_branch_unit_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            (parsed, resolved, interner)
        },
        |(parsed, resolved, mut interner)| {
            let typed = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
                CheckConfig::UNIFORM_BLOCKS,
            );
            black_box((typed, parsed, resolved, interner))
        },
    )?;
    eprintln!("{unit_rep:?}");
    assert_linear(&unit_rep, BytesExpectation::MustAllocate)?;

    // 2. Deep dead `if`/`else if` chain (32 -> 256) proving zero quadratic blowup.
    let chain_rep = check_scaling_fresh(
        "r6_dead_branch_deep_chain_32_to_256",
        32,
        3,
        |n| {
            let src = gen_deep_dead_if_chain_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            (parsed, resolved, interner)
        },
        |(parsed, resolved, mut interner)| {
            let typed = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
                CheckConfig::UNIFORM_BLOCKS,
            );
            black_box((typed, parsed, resolved, interner))
        },
    )?;
    eprintln!("{chain_rep:?}");
    assert_linear(&chain_rep, BytesExpectation::MustAllocate)?;

    // 3. Steady-state `O(1)` query scaling (`ExpectZero` `0 -> 0 B`, `<= 1.5x` work).
    let query_rep = check_scaling(
        "r6_dead_branch_o1_queries_32_to_256",
        32,
        5,
        |n| {
            let src = gen_dead_branch_unit_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let typed = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
                CheckConfig::UNIFORM_BLOCKS,
            );
            let sym_untrusted = interner.intern("untrusted");
            let sym_io = interner.intern("io");
            let sym_taint = interner.intern("taint");
            let sample_roots: Vec<ExprId> = typed
                .dead_branches()
                .entries()
                .keys()
                .take(16)
                .copied()
                .collect();
            (typed, sample_roots, sym_untrusted, sym_io, sym_taint)
        },
        |(typed, sample_roots, sym_untrusted, sym_io, sym_taint)| {
            let mut acc = 0u64;
            for _ in 0..64 {
                for &eid in sample_roots {
                    if typed.is_branch_dead(eid) {
                        acc += 1;
                    }
                    if typed.dead_branch_reason(eid).is_some() {
                        acc += 1;
                    }
                    let fs = typed.expr_fact_summary(eid);
                    if fs.has_taint(*sym_untrusted)
                        || fs.has_capability_grant(*sym_io)
                        || fs.has_facet(*sym_taint)
                    {
                        acc += 1;
                    }
                }
            }
            black_box(acc);
        },
    )?;
    eprintln!("{query_rep:?}");
    query_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    query_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Negative controls: prove BOTH quadratic work and unexpected allocation fail loudly!
    let quad_res = check_scaling(
        "r6_dead_branch_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        other => {
            return Err(
                format!("expected WorkLimitExceeded negative control, got {other:?}").into(),
            );
        }
    }

    let alloc_rep = check_scaling(
        "r6_dead_branch_neg_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {}
        other => {
            return Err(
                format!("expected UnexpectedAllocation negative control, got {other:?}").into(),
            );
        }
    }
    Ok(())
}
