//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for `BLITZ-P0-T8` (`P04`):
//! 1. `dead_branch_loop_rollback`: `O(V + E)` dead-branch rollback across `N` loops (`P0-1`).
//! 2. `taint_global_readers`: `O(V + E)` `N` functions reading one global (`P1-6`).
//! 3. `taint_primed_locals`: `O(V + E)` `N` primed locals in one loop (`P1-6`).
//! 4. `taint_param_fn_calls`: `O(V + E)` `N` distinct calls through a fn param (`NEW-P1-1`).
//! 5. `taint_lambda_capture`: `O(V + E)` `N` two-owner nested closures (`P0-7`).
//! 6. `obligations_nested_fns`: `O(V + E)` `N` nested functions with `@ensure` (`P0-8`).
//! 7. `erased_nested_structs`: `O(V + E)` `N` nested `@erased` structs (`P1-5`).
//! 8. `o1_steady_state_queries`: `O(1)` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`).
//! 9. All 3 negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `Sublinear` rejection).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::erased::check_unit_erased;
use zed_check::obligations::{
    CheckBuildPolicy, check_unit_obligations, semantic_ast_digest_erasing_call_location,
};
use zed_check::taint::{TaintConfig, analyze_unit_taint_with_config};
use zed_check::{
    CheckConfig, check_module_source_with_config, check_unit_with_config,
    standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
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

fn parse_and_resolve(src: &str) -> (zed_syntax::ParseOutput, zed_resolve::ResolvedUnit, Interner) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "scaling fixture parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    (parsed, resolved, interner)
}

fn prepare_checked(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let (parsed, resolved, mut interner) = parse_and_resolve(src);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::UNIFORM_BLOCKS,
    );
    (parsed, resolved, typed, interner)
}

fn gen_loop_rollback_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 170 + 64);
    for i in 0..n {
        let _ = writeln!(
            src,
            "lp_{i}() -> int {{ _ = loop {{ initial x = 0; while x < 2; local _ = if x > 0 {{ 1 }} else {{ 0 }}; x' = x + 1; }}; 0 }}"
        );
    }
    src
}

fn gen_global_readers_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 80 + 64);
    src.push_str("g_shared = readLine();\n");
    for i in 0..n {
        let _ = writeln!(src, "r_{i}() -> Utf8String = g_shared;");
    }
    src
}

fn gen_primed_locals_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 72 + 160);
    src.push_str(
        "many_primed(u: Utf8String with taint(#untrusted)) -> Utf8String {\n  local r = loop {\n",
    );
    for i in 0..n {
        let _ = writeln!(src, "    initial v{i}: Utf8String = \"ok\";");
    }
    src.push_str("    initial k: int = 0;\n    while k < 2;\n");
    for i in 0..n {
        let _ = writeln!(src, "    v{i}' = u;");
    }
    src.push_str("    k' = k + 1;\n  };\n  r.v0\n}\n");
    src
}

fn gen_param_fn_calls_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 48 + 128);
    src.push_str("many_calls(cb: Utf8String -> Utf8String, x: Utf8String) -> Utf8String {\n");
    for i in 0..n {
        let _ = writeln!(src, "  local _c{i} = cb(x);");
    }
    src.push_str("  x\n}\n");
    src
}

fn gen_two_owner_captures_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 180 + 64);
    for i in 0..n {
        let _ = writeln!(
            src,
            "cap_{i}(a: Utf8String, b: Utf8String) -> Utf8String {{ local g = (x: Utf8String) -> {{ local h = () -> a ++ x; h() }}; g(b) }}"
        );
    }
    src
}

fn gen_nested_obligations_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 90 + 64);
    src.push_str("host() -> int {\n");
    for i in 0..n {
        let _ = writeln!(src, "  @ensure(x == x)\n  inner_{i}(x: int) -> int = x;");
    }
    src.push_str("  0\n}\n");
    src
}

fn gen_nested_erased_structs_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 130 + 64);
    src.push_str("host() -> int {\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "  @erased(g)\n  struct S_{i} {{ g: int = {i}, v: int = {i} }}\n  local s_{i}: S_{i} = S_{i}(g: 1, v: 2);"
        );
    }
    src.push_str("  0\n}\n");
    src
}

fn run_taint_bench(name: &str, base_n: usize, make_src: fn(usize) -> String) -> TestRes {
    let cfg = TaintConfig::standard();
    let rep = check_scaling_fresh(
        name,
        base_n,
        3,
        |n| prepare_checked(&make_src(n)),
        |(parsed, resolved, typed, interner)| {
            let table = analyze_unit_taint_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                Some(&typed.selected_calls),
                &typed.effects,
                &interner,
                &cfg,
            );
            black_box((table, parsed, resolved, typed, interner))
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep)
}

#[test]
fn p04_all_pmu_scaling_benchmarks_and_negative_controls() -> TestRes {
    // 1. Dead-branch rollback across `N` loops (`32 -> 256`).
    let rb_rep = check_scaling_fresh(
        "p04_dead_branch_loop_rollback_32_to_256",
        32,
        3,
        |n| parse_and_resolve(&gen_loop_rollback_src(n)),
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
    eprintln!("{rb_rep:?}");
    assert_linear(&rb_rep)?;

    // 2–5. Taint P1-6, NEW-P1-1, and P0-7 linear scaling benchmarks.
    run_taint_bench(
        "p04_taint_global_readers_64_to_512",
        64,
        gen_global_readers_src,
    )?;
    run_taint_bench(
        "p04_taint_primed_locals_32_to_256",
        32,
        gen_primed_locals_src,
    )?;
    run_taint_bench(
        "p04_taint_param_fn_calls_32_to_256",
        32,
        gen_param_fn_calls_src,
    )?;
    run_taint_bench(
        "p04_taint_lambda_capture_32_to_256",
        32,
        gen_two_owner_captures_src,
    )?;

    // 6–8. Nested obligations, nested `@erased` structs, and O(1) lookup.
    run_p04_obligations_erased_and_lookup()?;

    // 8b. `impthin` (`250 -> 2000`) `O(N)` memoized struct-import chains across all 5 passes.
    run_p04_impthin_scaling()?;

    // 9. Negative controls: quadratic work, unexpected allocation, and sublinear cap.
    verify_negative_controls()
}

fn run_p04_obligations_erased_and_lookup() -> TestRes {
    // 6. Nested obligations (`64 -> 512`).
    let ob_rep = check_scaling_fresh(
        "p04_obligations_nested_fns_64_to_512",
        64,
        3,
        |n| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &gen_nested_obligations_src(n), &mut interner);
            (parsed, interner)
        },
        |(parsed, interner)| {
            let rep = check_unit_obligations(
                &parsed.arena,
                &parsed.top_decls,
                &interner,
                None,
                CheckBuildPolicy::default(),
            );
            black_box((rep, parsed, interner))
        },
    )?;
    eprintln!("{ob_rep:?}");
    assert_linear(&ob_rep)?;

    // 7. Nested `@erased` structs (`64 -> 512`).
    let er_rep = check_scaling_fresh(
        "p04_erased_nested_structs_64_to_512",
        64,
        3,
        |n| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &gen_nested_erased_structs_src(n), &mut interner);
            (parsed, interner)
        },
        |(parsed, interner)| {
            let rep = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
            black_box((rep, parsed, interner))
        },
    )?;
    eprintln!("{er_rep:?}");
    assert_linear(&er_rep)?;

    // 8. `O(1)` steady-state zero-alloc lookup (`ExpectZero`, `<= 1.5x`).
    let q_rep = check_scaling(
        "p04_o1_erased_field_lookup_64_to_512",
        64,
        5,
        |n| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &gen_nested_erased_structs_src(n), &mut interner);
            let rep = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
            let s0 = interner.intern("S_0");
            let g = interner.intern("g");
            (rep, s0, g)
        },
        |(rep, s0, g)| {
            let mut hits = 0u64;
            for _ in 0..512 {
                if rep.is_field_erased(*s0, *g) {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    )?;
    eprintln!("{q_rep:?}");
    q_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    q_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn gen_impthin_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 32 + 64);
    src.push_str("struct S0 { f: int = 0 }\n");
    for i in 1..n {
        let _ = writeln!(src, "struct S{i} {{ import S{} }}", i - 1);
    }
    let _ = writeln!(src, "use_top(s: S{}) -> int = s.f;", n - 1);
    src
}

fn run_p04_impthin_scaling() -> TestRes {
    let fe_rep = check_scaling_fresh(
        "p04_impthin_frontend_250_to_2000",
        250,
        3,
        gen_impthin_src,
        |src| {
            let mut interner = Interner::new();
            let out = check_module_source_with_config(
                FileId(0),
                &src,
                &mut interner,
                CheckConfig::UNIFORM_BLOCKS,
            );
            black_box((out, src, interner))
        },
    )?;
    eprintln!("{fe_rep:?}");
    assert_linear(&fe_rep)?;

    run_taint_bench("p04_impthin_taint_250_to_2000", 250, gen_impthin_src)?;
    run_p04_impthin_erased_obligations_digest()
}

fn run_p04_impthin_erased_obligations_digest() -> TestRes {
    let parse_impthin = |n: usize| {
        let src = gen_impthin_src(n);
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), &src, &mut interner);
        (parsed, interner)
    };
    let ob_rep = check_scaling_fresh(
        "p04_impthin_obligations_250_to_2000",
        250,
        3,
        parse_impthin,
        |(parsed, interner)| {
            let rep = check_unit_obligations(
                &parsed.arena,
                &parsed.top_decls,
                &interner,
                None,
                CheckBuildPolicy::default(),
            );
            black_box((rep, parsed, interner))
        },
    )?;
    eprintln!("{ob_rep:?}");
    assert_linear(&ob_rep)?;

    let dg_rep = check_scaling_fresh(
        "p04_impthin_digest_250_to_2000",
        250,
        3,
        parse_impthin,
        |(parsed, interner)| {
            let dig = semantic_ast_digest_erasing_call_location(
                &parsed.arena,
                &parsed.top_decls,
                &interner,
            );
            black_box((dig, parsed, interner))
        },
    )?;
    eprintln!("{dg_rep:?}");
    assert_linear(&dg_rep)?;

    let er_rep = check_scaling_fresh(
        "p04_impthin_erased_250_to_2000",
        250,
        3,
        parse_impthin,
        |(parsed, interner)| {
            let rep = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
            black_box((rep, parsed, interner))
        },
    )?;
    eprintln!("{er_rep:?}");
    assert_linear(&er_rep)
}

fn verify_negative_controls() -> TestRes {
    let quad = check_scaling(
        "p04_neg_quadratic",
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
    if !matches!(quad, Err(BenchError::WorkLimitExceeded { .. })) {
        return Err(format!("expected WorkLimitExceeded, got {quad:?}").into());
    }

    let alloc_rep = check_scaling(
        "p04_neg_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    if !matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ) {
        return Err("expected UnexpectedAllocation on ExpectZero negative control".into());
    }

    let sub_rep = check_scaling(
        "p04_neg_sublinear_rejects_linear",
        256,
        3,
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
    if !matches!(
        sub_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ) {
        return Err("expected SublinearLimitExceeded on linear workload".into());
    }
    Ok(())
}
