//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R6-00/block-check` (`design/03-02 §2.1`, `design/03-06 §6.1`):
//! 1. `O(|AST| + V + E)` SCC transitive external-effect inference (`<= 9.0x`, `MustAllocate`).
//! 2. `O(|AST| + V + E)` uniform four-form block + nested `if..else` checking (`<= 9.0x`, `MustAllocate`).
//! 3. Steady-state `EffectTable` & `BlockTable` queries (`<= 9.0x`, `ExpectZero` `0 -> 0 B`).
//! 4. Quadratic work negative control AND `ExpectZero` allocation negative control.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{
    CheckConfig, analyze_unit_effects, check_unit_with_config, standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::{DefId, resolve_unit};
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

fn gen_effect_scc_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(160));
    let _ = writeln!(src, "leaf_write(v: int) {{ m.stdout <- v; }}");
    let _ = writeln!(src, "apply_cb(cb: int -> int, x: int) -> int {{ cb(x) }}");
    for i in 0..n {
        if i == 0 {
            let _ = writeln!(src, "fn_{i}(x: int) -> int {{ leaf_write(x); x + 1 }}");
        } else if i % 4 == 0 {
            let prev = i - 1;
            let _ = writeln!(
                src,
                "fn_{i}(x: int) -> int {{ apply_cb(v -> fn_{prev}(v), x) }}"
            );
        } else if i % 4 == 2 && i + 1 < n {
            let next = i + 1;
            let _ = writeln!(
                src,
                "fn_{i}(x: int) -> int {{ if x <= 0 {{ 0 }} else {{ fn_{next}(x - 1) }} }}"
            );
        } else {
            let prev = i - 1;
            let _ = writeln!(src, "fn_{i}(x: int) -> int {{ fn_{prev}(x) + 1 }}");
        }
    }
    src
}

fn gen_uniform_blocks_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(220));
    let _ = writeln!(src, "log_val(v: int) {{ m.stdout <- v; }}");
    for i in 0..n {
        let _ = writeln!(
            src,
            "blk_{i}(c1: bool, c2: bool, v: int) -> int {{\n  local rec = if c1 {{\n    if c2 {{ local t = v + 1; a = t; b = t + 2; }} else {{ a = v; b = v + 3; }}\n  }} else {{\n    a = v + 4; b = v + 5;\n  }};\n  if c2 {{ log_val(rec.a); }};\n  rec.a + rec.b\n}}"
        );
    }
    src
}

fn gen_single_form2_many_bindings_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(24).saturating_add(64));
    let _ = writeln!(src, "big_form2(x: int) {{");
    for i in 0..n {
        let _ = writeln!(src, "  f_{i} = x + {i};");
    }
    let _ = writeln!(src, "}}");
    src
}

fn gen_deep_else_if_chain_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(48).saturating_add(96));
    src.push_str("pred(k: int) -> bool = k < 0;\n");
    src.push_str("deep_chain(v: int) -> int =\n");
    for i in 0..n {
        if i == 0 {
            let _ = write!(src, "  if pred({i}) {{ local t = v + {i}; t }}");
        } else {
            let _ = write!(src, "\n  else if pred({i}) {{ local t = v + {i}; t }}");
        }
    }
    let _ = writeln!(src, "\n  else {{ v + {n} }};");
    src
}

#[test]
fn r6_block_check_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. `O(|AST| + V + E)` SCC transitive external-effect inference (64 -> 512).
    let eff_rep = check_scaling_fresh(
        "r6_effects_scc_inference_64_to_512",
        64,
        3,
        |n| {
            let src = gen_effect_scc_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            (parsed, resolved, interner)
        },
        |(parsed, resolved, mut interner)| {
            let table =
                analyze_unit_effects(&parsed.arena, &parsed.top_decls, &resolved, &mut interner);
            black_box((table, interner))
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        eff_rep.name,
        eff_rep.metric,
        eff_rep.work_ratio,
        eff_rep.work_small,
        eff_rep.work_large,
        eff_rep.bytes_ratio,
        eff_rep.bytes_small,
        eff_rep.bytes_large
    );
    assert_linear(&eff_rep, BytesExpectation::MustAllocate)?;

    // 2. Uniform four-form block + nested `if..else` checking (32 -> 256).
    let blk_rep = check_scaling_fresh(
        "r6_uniform_block_and_nested_if_check_32_to_256",
        32,
        3,
        |n| {
            let src = gen_uniform_blocks_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            (src, parsed, resolved, interner)
        },
        |(src, parsed, resolved, mut interner)| {
            let typed = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&src),
                CheckConfig::UNIFORM_BLOCKS,
            );
            black_box((typed, interner))
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        blk_rep.name,
        blk_rep.metric,
        blk_rep.work_ratio,
        blk_rep.work_small,
        blk_rep.work_large,
        blk_rep.bytes_ratio,
        blk_rep.bytes_small,
        blk_rep.bytes_large
    );
    assert_linear(&blk_rep, BytesExpectation::MustAllocate)?;

    // 2b. Single Form 2 block with many exposed bindings (64 -> 512): proves O(K) record synthesis.
    let form2_rep = check_scaling_fresh(
        "r6_form2_single_block_many_bindings_64_to_512",
        64,
        3,
        |n| {
            let src = gen_single_form2_many_bindings_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            (src, parsed, resolved, interner)
        },
        |(src, parsed, resolved, mut interner)| {
            let typed = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&src),
                CheckConfig::UNIFORM_BLOCKS,
            );
            black_box((typed, interner))
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        form2_rep.name,
        form2_rep.metric,
        form2_rep.work_ratio,
        form2_rep.work_small,
        form2_rep.work_large,
        form2_rep.bytes_ratio,
        form2_rep.bytes_small,
        form2_rep.bytes_large
    );
    assert_linear(&form2_rep, BytesExpectation::MustAllocate)?;

    // 2c. Deep `n`-branch `if / else if / ... / else` chain (64 -> 512): proves O(1)
    //     bottom-up `BlockTable::diverging_exprs` lookup with zero O(n^2) subtree re-walking.
    let elif_rep = check_scaling_fresh(
        "r6_deep_else_if_chain_64_to_512",
        64,
        3,
        |n| {
            let src = gen_deep_else_if_chain_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
            (src, parsed, resolved, interner)
        },
        |(src, parsed, resolved, mut interner)| {
            let typed = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&src),
                CheckConfig::UNIFORM_BLOCKS,
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags);
            black_box((typed, interner))
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        elif_rep.name,
        elif_rep.metric,
        elif_rep.work_ratio,
        elif_rep.work_small,
        elif_rep.work_large,
        elif_rep.bytes_ratio,
        elif_rep.bytes_small,
        elif_rep.bytes_large
    );
    assert_linear(&elif_rep, BytesExpectation::MustAllocate)?;

    // 3. Steady-state `EffectTable` & `BlockTable` queries: zero heap allocation (512 -> 4,096).
    let query_rep = check_scaling(
        "r6_effect_and_block_table_query_zero_alloc_512_to_4096",
        512,
        3,
        |n| {
            let src = gen_uniform_blocks_source(64);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let typed = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&src),
                CheckConfig::UNIFORM_BLOCKS,
            );
            let expr_ids: Vec<ExprId> = (0..n).map(|i| ExprId((i % 256) as u32)).collect();
            let def_ids: Vec<DefId> = (0..n).map(|i| DefId((i % 64) as u32)).collect();
            (typed, expr_ids, def_ids)
        },
        |(typed, expr_ids, def_ids)| {
            let mut acc = 0usize;
            for (&e, &d) in expr_ids.iter().zip(def_ids.iter()) {
                acc = acc
                    .wrapping_add(usize::from(typed.expr_reads_external(e)))
                    .wrapping_add(usize::from(typed.expr_writes_external(e)))
                    .wrapping_add(usize::from(typed.def_reads_external(d)))
                    .wrapping_add(usize::from(typed.def_writes_external(d)))
                    .wrapping_add(usize::from(typed.block_form(e).is_some()));
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        query_rep.name,
        query_rep.metric,
        query_rep.work_ratio,
        query_rep.work_small,
        query_rep.work_large,
        query_rep.bytes_ratio,
        query_rep.bytes_small,
        query_rep.bytes_large
    );
    assert_linear(&query_rep, BytesExpectation::ExpectZero)?;

    // 4a. Negative control: quadratic O(n^2) work MUST be rejected by `check_scaling`.
    let quad_res = check_scaling(
        "r6_block_check_negative_control_quadratic",
        128,
        2,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    sum = sum.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(sum)
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[scaling] quadratic negative control rejected at {ratio:.2}x");
        }
        Ok(rep) => {
            return Err(format!(
                "quadratic negative control unexpectedly passed at {:.2}x",
                rep.work_ratio
            )
            .into());
        }
        Err(other) => return Err(other.into()),
    }

    // 4b. Negative control: heap allocation MUST fail `BytesExpectation::ExpectZero`.
    let alloc_rep = check_scaling(
        "r6_block_check_negative_control_alloc_under_expect_zero",
        128,
        2,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    if alloc_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok() {
        return Err("ExpectZero negative control unexpectedly passed with allocations".into());
    }
    Ok(())
}
