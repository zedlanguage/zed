//! Pinned hardware-PMU `1x -> 8x` scaling verification suite and negative
//! controls for `R9-04/dot-assign-compiler` (`design/03-05b §5.5–§5.6`):
//!
//! 1. `N`-statement dot-exposed Form 2 blocks (`N = 32 -> 256`, `MustAllocate`).
//! 2. `N`-branch nested `if..else` trees with `.a, .b` lifting (`N = 32 -> 256`).
//! 3. `N`-variable single-mutation lattice & automatic carry-forward loops (`N = 32 -> 256`).
//! 4. `N`-binding downstream-consumer `W_UNUSED_VALUE` analysis (`N = 64 -> 512`).
//! 5. `O(1)` `BlockTable::block_form` lookup (`N = 32 -> 256`, `ExpectZero`, `<= 1.5x`).
//! 6. Three negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`,
//!    and `SublinearLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::{CheckConfig, TypedUnit, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::ExprId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    println!(
        "[r9_dot_assign_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear(rep: &ScalingReport, min_work: f64, max_work: f64, max_bytes: f64) -> TestRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn gen_dot_exposed_block_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 48 + 128);
    let _ = writeln!(src, "build(x: int) = {{");
    let _ = writeln!(src, "    t0 = x + 1;");
    for i in 1..n {
        let prev = i - 1;
        let _ = writeln!(src, "    t{i} = t{prev} + 1;");
        let _ = writeln!(src, "    .f{i} = t{i};");
    }
    let _ = writeln!(src, "    .f0 = t0;");
    let _ = writeln!(src, "}};");
    let _ = writeln!(src, "main() -> int {{ r = build(3); r.f0 }}");
    src
}

fn gen_nested_if_tree_src(leaves: usize) -> String {
    enum Step {
        Node(usize, usize),
        Text(&'static str),
    }
    let mut src = String::with_capacity(leaves * 80 + 128);
    let _ = writeln!(src, "lift(x: int, y: int) {{");
    let mut stack = vec![Step::Node(0, leaves)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Text(t) => src.push_str(t),
            Step::Node(lo, hi) if hi - lo <= 1 => {
                let _ = write!(src, "h = y + {lo}; .a = h; .b = h * 2;");
            }
            Step::Node(lo, hi) => {
                let mid = lo + (hi - lo) / 2;
                let _ = write!(src, "if x < {mid} {{ ");
                stack.push(Step::Text(" }"));
                stack.push(Step::Node(mid, hi));
                stack.push(Step::Text(" } else { "));
                stack.push(Step::Node(lo, mid));
            }
        }
    }
    let _ = writeln!(src, "\n}}");
    let _ = writeln!(src, "main() -> int {{ r = lift(0, 5); r.a + r.b }}");
    src
}

fn gen_single_write_loop_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 80 + 160);
    let _ = writeln!(src, "run(k: int) -> int = loop i {{");
    for j in 0..n {
        let _ = writeln!(src, "    initial v{j} = {j};");
    }
    let _ = writeln!(src, "    while i < k;");
    for j in 0..n {
        if j % 2 == 0 {
            let _ = writeln!(src, "    if i < {j} {{ v{j}' = v{j} + 1; }};");
        } else {
            let _ = writeln!(src, "    v{j}' = v{j} + 2;");
        }
    }
    let _ = writeln!(src, "    v0");
    let _ = writeln!(src, "}};");
    let _ = writeln!(src, "main() -> int = run(4);");
    src
}

fn gen_unused_val_chain_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 56 + 128);
    let _ = writeln!(src, "main(c: bool) -> int {{");
    let _ = writeln!(src, "    a0 = 1;");
    for i in 1..n {
        let prev = i - 1;
        let _ = writeln!(src, "    a{i} = a{prev} + 1;");
    }
    let last = n - 1;
    let _ = writeln!(src, "    if c {{ a{last} }} else {{ 0 }}");
    let _ = writeln!(src, "}}");
    src
}

fn check_dot_clean(src: &str) -> usize {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    assert!(!typed.has_errors(), "check: {:?}", typed.diags.as_slice());
    typed.expr_types.len()
}

fn setup_block_table(n: usize) -> (TypedUnit, ExprId) {
    let src = gen_nested_if_tree_src(n);
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), &src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    assert!(!typed.has_errors(), "check: {:?}", typed.diags.as_slice());
    let probe = typed
        .blocks
        .block_forms
        .keys()
        .next()
        .copied()
        .unwrap_or(ExprId(0));
    (typed, probe)
}

#[test]
fn dot_assign_workloads_scale_linearly_and_o1_1x_to_8x() -> TestRes {
    let rep_o1 = check_scaling(
        "r9_dot_block_form_o1_lookup_32_to_256",
        32,
        5,
        setup_block_table,
        |(typed, probe)| {
            let mut acc = 0usize;
            for _ in 0..512 {
                if typed.blocks.block_form(black_box(*probe)).is_some() {
                    acc += 1;
                }
            }
            black_box(acc)
        },
    )?;
    log_report(&rep_o1);
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    let rep_blk = check_scaling(
        "r9_dot_exposed_block_32_to_256",
        32,
        5,
        gen_dot_exposed_block_src,
        |src| black_box(check_dot_clean(src)),
    )?;
    assert_linear(&rep_blk, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;

    let rep_tree = check_scaling(
        "r9_dot_nested_if_tree_32_to_256",
        32,
        5,
        gen_nested_if_tree_src,
        |src| black_box(check_dot_clean(src)),
    )?;
    assert_linear(&rep_tree, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;

    let rep_loop = check_scaling(
        "r9_dot_single_write_loop_32_to_256",
        32,
        5,
        gen_single_write_loop_src,
        |src| black_box(check_dot_clean(src)),
    )?;
    assert_linear(&rep_loop, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;

    let rep_uv = check_scaling(
        "r9_dot_unused_val_64_to_512",
        64,
        5,
        gen_unused_val_chain_src,
        |src| black_box(check_dot_clean(src)),
    )?;
    assert_linear(&rep_uv, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;
    Ok(())
}

#[test]
fn dot_assign_scaling_negative_controls_prove_checks_fail() -> TestRes {
    // 1. Quadratic work MUST fail with WorkLimitExceeded.
    let quad_res = check_scaling(
        "r9_dot_neg_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must trigger WorkLimitExceeded, got {quad_res:?}"
    );

    // 2. Unexpected heap allocation MUST fail with UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "r9_dot_neg_unexpected_alloc_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    log_report(&alloc_rep);
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "alloc negative control must trigger UnexpectedAllocation"
    );

    // 3. Linear work tested against O(1) Sublinear cap MUST fail with SublinearLimitExceeded.
    assert!(
        matches!(
            alloc_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "sublinear negative control must trigger SublinearLimitExceeded"
    );
    Ok(())
}
