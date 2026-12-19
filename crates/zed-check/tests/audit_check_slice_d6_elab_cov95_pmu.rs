//! Slice D6 elaboration coverage closure, ZIR-vs-Kernel parity, and Core-0
//! Hardware-PMU `1x -> 8x` scaling suite for `crates/zed-check/src/elab/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    black_box, check_scaling,
};
use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_check::{CheckConfig, TypedUnit, check_unit_with_config};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct PipelineUnit {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: TypedUnit,
    interner: Interner,
}

fn check_and_elab_both(src: &str) -> Result<PipelineUnit, String> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    if !parsed.errors.is_empty() {
        return Err(format!("parse errors: {:?}", parsed.errors));
    }
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::default(),
    );
    if typed.diags.has_errors() {
        return Err(format!("typecheck errors: {:?}", typed.diags));
    }
    let (zir, fn_map) = lower_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .map_err(|e| format!("ZIR elab error: {e:?}"))?;
    if zir.nodes.is_empty() || fn_map.is_empty() {
        return Err("expected at least one ZIR function".to_owned());
    }
    let kernel = lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .map_err(|e| format!("Kernel elab error: {e:?}"))?;
    if kernel.functions.is_empty() {
        return Err("expected at least one Kernel function".to_owned());
    }
    if fn_map.len() != kernel.functions.len() {
        return Err(format!(
            "ZIR/Kernel function count drift: {} vs {}",
            fn_map.len(),
            kernel.functions.len()
        ));
    }
    Ok(PipelineUnit {
        parsed,
        resolved,
        typed,
        interner,
    })
}

#[test]
fn r3_joins_seq_and_coll_part_win_zir_and_kernel_parity() -> TestRes {
    let src = r#"
f_joins(a: Map(int, int), b: Map(int, int), c: Map(int, int), r1: [(int, int)], r2: [(int, int)]) = {
    j1 = a.join3(b, #keep, #drop, #assertEmpty);
    j2 = join3(a, b, #keep, #keep, #drop, x -> x, (x, y) -> x + y, y -> y);
    j3 = a.innerJoin(b);
    j4 = a.leftSemiJoin(b);
    d1 = a.diff(b, #symmetric);
    d2 = a.diff(b, #leftOnly);
    d3 = a.diff(b, #rightOnly);
    d4 = a.diff(b, #addedOrChanged);
    d5 = a.diff(b);
    d6 = diff(a, b, #symmetric);
    n1 = joinN(a, b, c);
    z1 = zipN(a, b);
    ru = rangeUnion(r1, r2);
    (j1, j2, j3, j4, d1, d2, d3, d4, d5, d6, n1, z1, ru)
};

f_seq_ops(xs: [int], m: Map(int, int)) = {
    s_asc = xs.sort();
    s_desc = xs.sort(#desc);
    s_noop = s_asc.sort();
    s_rev = xs.reverse;
    s_by = xs.sortBy(x -> x + 1);
    s_by_desc = xs.sortByDesc(x -> x + 1);
    s_chunk = xs.chunkBy(x -> x);
    s_vals = m.orderedValues;
    s_take = xs.take(2);
    s_drop = xs.drop(1);
    s_slice = xs.slice(1..=3);
    s_key_rng = s_asc.sliceByKey(1..=5);
    s_key_2 = s_asc.sliceByKey(1, 5);
    s_key_fn = s_by.sliceByKey(x -> x + 1, 1, 5);
    s_fail_sorted = xs.sortBy(x -> if x < 0 { #bad } else { x });
    s_key_fail = s_fail_sorted.sliceByKey(x -> if x < 0 { #bad } else { x }, 1, 5);
    s_key_desc = s_desc.sliceByKey(5, 1);
    r_neg = (0..<10).map(x -> -x);
    s_rev_only = r_neg.sort();
    r_strict = (0..<10).reverse();
    s_rev_by = r_strict.sortBy(x -> x);
    (s_noop, s_rev, s_by_desc, s_chunk, s_vals, s_take, s_drop, s_slice, s_key_rng, s_key_2, s_key_fn, s_key_fail, s_key_desc, s_rev_only, s_rev_by)
};

f_part_win(xs: [int]) = {
    p1 = xs.partition(x -> x > 0);
    p2 = xs.dedup;
    p3 = xs.distinct;
    p4 = xs.isSorted;
    p5 = xs.pairs;
    p6 = xs.takeWhile(x -> x > 0);
    p7 = xs.dropWhile(x -> x > 0);
    (p1, p2, p3, p4, p5, p6, p7)
};
"#;
    let unit = check_and_elab_both(src)?;
    assert_eq!(unit.parsed.top_decls.len(), 3);
    assert!(!unit.resolved.defs.is_empty());
    assert!(!unit.typed.diags.has_errors());
    assert!(!unit.interner.is_empty());
    Ok(())
}

#[test]
fn for_loop_where_until_break_discard_and_unit_zir_and_kernel_parity() -> TestRes {
    let src = r#"
check_ok(x: int) -> () | #err = if x < 0 { #err } else { () };

f_for_multi_while_until(xs: [int]) -> [int] =
    for x in xs where x > 0 {
        while x < 100;
        while x != 42;
        until x > 50;
        until x > 80;
        x + 1
    };

f_for_bare_break(xs: [int]) -> int = {
    for x in xs {
        break;
    };
    0
};

f_for_discard_guard(xs: [int]) =
    for x in xs {
        _ = check_ok(x);
        .y = x + 1;
    };

f_for_post_effect_guard(xs: [int]) =
    for x in xs {
        y = x + 1;
        check_ok(y)
    };
"#;
    let _unit = check_and_elab_both(src)?;
    Ok(())
}

#[test]
fn remap_captures_gen_loop_tree_and_block_norm_edges() -> TestRes {
    let src = r#"
check_ok(x: int) -> () | #err = if x < 0 { #err } else { () };

f_remap_capture(m: Map(int, int), bias: int) = {
    add_bias(a: int, b: int) -> int = a + b + bias;
    clo = () -> (m as k -> v into (v + bias) -> (k + bias) >< add_bias);
    clo()
};

f_loop_short_circuit_break(n: int) -> int =
    loop {
        initial x = 0;
        while x < n;
        if x > 0 {
            type LocalAlias = int;
            a: LocalAlias = x;
            if a > 3 { break; };
            if x > 10 { break; };
        };
        if x > 0 { if x > 9 { break; }; @inline if x > 3 { break; } };
        match x { 1 where x > 0 -> { break; }, _ -> { if x > 12 { break; }; } };
        x' = x + 1;
        return x;
    };

f_loop_multi_checkpoint_primed(n: int) -> int =
    loop {
        initial x = 0;
        initial y = 0;
        while x < n;
        x' = x + 1;
        y' = y + 2;
        if x' > 5 { break; };
        if x' > 8 { break; };
        return x + y;
    };

f_block_norm_diverge(flag: bool, n: int) -> int = {
    a = n + 1;
    if flag {
        b = a + 2;
        return b;
    };
    a
};

f_block_norm_form2_post(flag: bool, n: int) -> { x: int } | #stop = {
    .x = n + 1;
    if flag { return #stop; };
};

f_block_norm_bare_then_return(flag: bool, n: int) -> int | #err = {
    if flag { return n; };
    a = n + 1;
    a;
    _ = check_ok(a);
};

f_block_norm_unit_post(flag: bool) -> () | #err = {
    if flag { return #err; };
    _ = check_ok(1);
    ()
};
"#;
    let _unit = check_and_elab_both(src)?;
    let k_src = r#"
f_loop_match_unit_in_if(n: int) -> int =
    loop {
        initial x = 0;
        while x < n;
        if x >= 0 {
            _ = match x {
                1 -> { break; },
                _ -> ()
            };
            if x > 3 { break; };
        };
        x' = x + 1;
        return x;
    };
"#;
    let _k_unit = check_and_elab_both(k_src)?;
    Ok(())
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_check_slice_d6_elab_cov95_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn gen_elab_scaling_src(n: usize) -> String {
    let mut s = String::with_capacity(n * 220);
    for i in 0..n {
        let _ = writeln!(
            s,
            "fn_{i}(xs: [int], a: Map(int, int), b: Map(int, int)) = {{\n\
             \tacc = for x in xs where x > 0 {{ x + {i} }};\n\
             \tj = a.innerJoin(b);\n\
             \td = a.diff(b, #symmetric);\n\
             \ts = xs.take(2);\n\
             \t(acc, j, d, s)\n\
             }};"
        );
    }
    s
}

struct ElabBenchFixture {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: TypedUnit,
    interner: Interner,
}

fn build_fixture(n: usize) -> ElabBenchFixture {
    let src = gen_elab_scaling_src(n);
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse error: {:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(&src),
        CheckConfig::default(),
    );
    assert!(
        !typed.diags.has_errors(),
        "typecheck error: {:?}",
        typed.diags
    );
    ElabBenchFixture {
        parsed,
        resolved,
        typed,
        interner,
    }
}

#[test]
fn d6_elab_core0_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let rep_zir = check_scaling("d6_zir_elab_16_to_128", 16, 3, build_fixture, |fx| {
        let interner = fx.interner.clone();
        let out = lower_unit_to_zir(
            &fx.parsed.arena,
            &fx.parsed.top_decls,
            &fx.resolved,
            &fx.typed,
            &interner,
        );
        black_box(out.is_ok())
    })?;
    assert_linear(&rep_zir, BytesExpectation::MustAllocate)?;

    let rep_kernel = check_scaling("d6_kernel_elab_16_to_128", 16, 3, build_fixture, |fx| {
        let interner = fx.interner.clone();
        let out = lower_unit_to_kernel(
            &fx.parsed.arena,
            &fx.parsed.top_decls,
            &fx.resolved,
            &fx.typed,
            &interner,
        );
        black_box(out.is_ok())
    })?;
    assert_linear(&rep_kernel, BytesExpectation::MustAllocate)?;

    // Fail-closed negative control: synthetic O(n^2) must be rejected by Linear assertion.
    let quad_rejected = match check_scaling(
        "d6_negative_control_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            black_box(acc)
        },
    ) {
        Err(_) => true,
        Ok(rep_quad) => rep_quad
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err(),
    };
    assert!(
        quad_rejected,
        "negative control failed: quadratic scaling was not rejected"
    );
    Ok(())
}
