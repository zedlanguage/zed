//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for `crates/zed-check` Slice E1 (`block_check/`, `effects/`, and `gen/`):
//! 1. `block_check`: `O(n)` `DotAssign` Form 2 + branch merging (`<= 9.0x`, `MustAllocate`).
//! 2. `effects`: `O(n)` `#distinctKeys` batch demand-cone merging (`<= 9.0x`, `MustAllocate`).
//! 3. `gen`: `O(n)` indexed-def + loop fixpoint dependency checking (`<= 9.0x`, `MustAllocate`).
//! 4. Steady-state zero-alloc `EffectTable`/`BlockTable` queries (`ExpectZero`, `0 -> 0 B`).
//! 5. Fail-closed `WorkLimitExceeded` and `UnexpectedAllocation` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{DefId, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::ExprId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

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

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[e1-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
}

fn gen_dot_assign_branches(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(220));
    for i in 0..n {
        let _ = writeln!(
            src,
            "blk_{i}(c: bool, x: int) -> int {{\n  r = if c {{ t = x + {i}; .a = t; .b = t + 1; }} else {{ .a = x; .b = x + 2; }};\n  r.a + r.b\n}}"
        );
    }
    src
}

fn gen_distinct_keys_writes(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(96).saturating_add(128));
    let _ = writeln!(src, "dk_batch(raw: int) -> int | #ioError {{");
    let _ = writeln!(src, "  p = raw with commutes(#distinctKeys);");
    let _ = writeln!(src, "  _ = for i in 0..<4 {{");
    for k in 0..n {
        let _ = writeln!(src, "    p[i + {k}] <- {k};");
    }
    let _ = writeln!(src, "    i");
    let _ = writeln!(src, "  }};");
    let _ = writeln!(src, "  0");
    let _ = writeln!(src, "}}");
    src
}

fn gen_indexed_and_loop_deps(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(140));
    for i in 0..n {
        let _ = writeln!(
            src,
            "seq_{i}(k: int) -> int {{\n  a[j in 1..<8] = a[j - 1] + j with a[0] = k;\n  a[7]\n}}"
        );
    }
    src
}

#[test]
fn r10_check_slice_e1_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. block_check: O(n) DotAssign Form 2 + branch merging (32 -> 256).
    let blk_rep = check_scaling_fresh(
        "e1_block_check_dot_assign_32_to_256",
        32,
        3,
        |n| {
            let src = gen_dot_assign_branches(n);
            let mut interner = Interner::new();
            let parsed =
                parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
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
            assert!(!typed.has_errors(), "{:?}", typed.diags);
            black_box((typed, interner))
        },
    )?;
    log_rep(&blk_rep);
    assert_linear(&blk_rep, BytesExpectation::MustAllocate)?;

    // 2. effects: O(n) #distinctKeys batch demand-cone merging (16 -> 128 writes in one loop).
    let dk_rep = check_scaling_fresh(
        "e1_effects_distinct_keys_batch_64_to_512",
        64,
        3,
        |n| {
            let src = gen_distinct_keys_writes(n);
            let mut interner = Interner::new();
            let parsed =
                parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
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
    log_rep(&dk_rep);
    assert_linear(&dk_rep, BytesExpectation::MustAllocate)?;

    // 3. gen: O(n) indexed-def boundary + piecewise checking (16 -> 128).
    let gen_rep = check_scaling_fresh(
        "e1_gen_indexed_bounds_16_to_128",
        16,
        3,
        |n| {
            let src = gen_indexed_and_loop_deps(n);
            let mut interner = Interner::new();
            let parsed =
                parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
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
            assert!(!typed.has_errors(), "{:?}", typed.diags);
            black_box((typed, interner))
        },
    )?;
    log_rep(&gen_rep);
    assert_linear(&gen_rep, BytesExpectation::MustAllocate)?;

    // 4. Steady-state zero-alloc queries (`ExpectZero`, 512 -> 4,096).
    let q_rep = check_scaling(
        "e1_steady_state_queries_zero_alloc_512_to_4096",
        512,
        3,
        |n| {
            let src = gen_dot_assign_branches(32);
            let mut interner = Interner::new();
            let parsed =
                parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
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
            let def_ids: Vec<DefId> = (0..n).map(|i| DefId((i % 32) as u32)).collect();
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
    log_rep(&q_rep);
    assert_linear(&q_rep, BytesExpectation::ExpectZero)?;

    // 5a. Fail-closed negative control: quadratic O(n^2) work MUST fail with WorkLimitExceeded.
    let quad_res = check_scaling(
        "e1_neg_ctrl_quadratic",
        128,
        2,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i.wrapping_mul(j)));
                }
            }
            black_box(acc)
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[e1-pmu] quadratic negative control rejected at {ratio:.2}x");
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

    // 5b. Fail-closed negative control: heap allocation MUST fail ExpectZero.
    let alloc_rep = check_scaling(
        "e1_neg_ctrl_unexpected_alloc",
        128,
        2,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(err) => {
            eprintln!("[e1-pmu] ExpectZero negative control rejected as expected: {err}");
        }
        Ok(()) => {
            return Err("ExpectZero negative control unexpectedly passed with allocations".into());
        }
    }
    Ok(())
}
