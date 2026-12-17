//! Hardware-PMU `1x -> 8x` scaling & negative-control suite for `zed-check` Slice D2
//! (`elab/kernel_*` and `elab/block_elab/**`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_check::{
    TypedUnit, check_unit,
    elab::{lower_unit_to_kernel, lower_unit_to_zir, zir_to_kernel::zir_module_to_kernel_oracle},
    elaborate_unit_checked, standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct PreparedChecked {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: TypedUnit,
    interner: Interner,
}

fn prepare_checked(src: &str) -> PreparedChecked {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    let _ = interner.intern("notFound");
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
    );
    assert!(
        !typed.has_errors(),
        "type errors: {:?}",
        typed.diags.as_slice()
    );
    PreparedChecked {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn build_block_dot_assign_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 48 + 128);
    src.push_str("main() -> int = {\n    a0 = 0;\n");
    for i in 0..n {
        let next = i + 1;
        let _ = writeln!(src, "    v{i} = {i} + 1;\n    a{next} = a{i} + v{i};");
    }
    let _ = writeln!(src, "    a{n}\n}};");
    src
}

fn build_kernel_bridge_calls_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 112 + 256);
    for i in 0..n {
        let _ = writeln!(
            src,
            "f{i}(x: int, y: int = {i}) -> int = {{ p = {{ .a = x; .b = y; }}; p.a + p.b }};"
        );
    }
    src.push_str("main() -> int = {\n    a0 = 0;\n");
    for i in 0..n {
        let next = i + 1;
        let _ = writeln!(src, "    a{next} = a{i} + f{i}({i});");
    }
    let _ = writeln!(src, "    a{n}\n}};");
    src
}

fn build_gen_loop_steps_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 64 + 128);
    src.push_str("main() -> int = {\n    r = loop t {\n        while t < 4;\n");
    for i in 0..n {
        let _ = writeln!(src, "        initial .s{i} = {i};");
    }
    for i in 0..n {
        let _ = writeln!(src, "        .s{i}' = s{i} + t;");
    }
    src.push_str("    };\n    r.s0\n};\n");
    src
}

#[test]
fn pmu_scaling_slice_d2_block_elab_and_kernel_bridge() -> TestRes {
    // 1. Block elaboration (`block_elab/**` + `zir_to_kernel`): `n = 32 -> 256` (8x).
    let rep_block = check_scaling_fresh(
        "slice_d2_block_elab_dot_assign_32_to_256",
        32,
        3,
        |n| prepare_checked(&build_block_dot_assign_src(n)),
        |prep| {
            let zir = lower_unit_to_zir(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &prep.typed,
                &prep.interner,
            );
            assert!(zir.is_ok(), "zir failed: {:?}", zir.err());
            let z2k = zir_module_to_kernel_oracle(
                zir.as_ref()
                    .map(|z| &z.0)
                    .unwrap_or_else(|_| unreachable!()),
                &prep.interner,
            );
            assert!(z2k.is_ok(), "z2k failed: {:?}", z2k.err());
            let kern = lower_unit_to_kernel(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &prep.typed,
                &prep.interner,
            );
            assert!(kern.is_ok(), "kern failed: {:?}", kern.err());
            black_box((prep, zir, z2k, kern))
        },
    )?;
    eprintln!(
        "[pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?}",
        rep_block.name,
        rep_block.metric,
        rep_block.work_ratio,
        rep_block.work_small,
        rep_block.work_large,
        rep_block.bytes_ratio
    );
    rep_block.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_block.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep_block.work_ratio <= PREFERRED_RATIO,
        "block elab work ratio {:.2}x > {:.1}x",
        rep_block.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep_block.bytes_ratio.is_some_and(|b| b <= PREFERRED_RATIO),
        "block elab bytes ratio exceeded {:.1}x: {rep_block:?}",
        PREFERRED_RATIO
    );

    // 2. Kernel bridge calls + record ctors (`kernel_call_args`, `kernel_bridge_record`,
    //    `kernel_bridge_rec`): `n = 16 -> 128` (8x).
    let rep_calls = check_scaling_fresh(
        "slice_d2_kernel_bridge_calls_records_16_to_128",
        16,
        3,
        |n| prepare_checked(&build_kernel_bridge_calls_src(n)),
        |prep| {
            let kern = lower_unit_to_kernel(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &prep.typed,
                &prep.interner,
            );
            assert!(kern.is_ok(), "kern failed: {:?}", kern.err());
            let elab = elaborate_unit_checked(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &prep.typed,
                &prep.interner,
            );
            assert!(elab.is_ok(), "elab failed: {:?}", elab.err());
            black_box((prep, kern, elab))
        },
    )?;
    eprintln!(
        "[pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?}",
        rep_calls.name,
        rep_calls.metric,
        rep_calls.work_ratio,
        rep_calls.work_small,
        rep_calls.work_large,
        rep_calls.bytes_ratio
    );
    rep_calls.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_calls.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep_calls.work_ratio <= PREFERRED_RATIO,
        "kernel bridge calls work ratio {:.2}x > {:.1}x",
        rep_calls.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep_calls.bytes_ratio.is_some_and(|b| b <= PREFERRED_RATIO),
        "kernel bridge calls bytes ratio exceeded {:.1}x: {rep_calls:?}",
        PREFERRED_RATIO
    );

    // 3. Gen-loop step dedup (`gen_loop_step_ops`, `gen_loop_facets`): `n = 8 -> 64` (8x).
    let rep_loop = check_scaling_fresh(
        "slice_d2_gen_loop_steps_8_to_64",
        8,
        3,
        |n| prepare_checked(&build_gen_loop_steps_src(n)),
        |prep| {
            let kern = lower_unit_to_kernel(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &prep.typed,
                &prep.interner,
            );
            assert!(kern.is_ok(), "gen_loop kern failed: {:?}", kern.err());
            black_box((prep, kern))
        },
    )?;
    eprintln!(
        "[pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?}",
        rep_loop.name,
        rep_loop.metric,
        rep_loop.work_ratio,
        rep_loop.work_small,
        rep_loop.work_large,
        rep_loop.bytes_ratio
    );
    rep_loop.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_loop.work_ratio <= 10.5,
        "gen_loop work ratio {:.2}x > 10.5x",
        rep_loop.work_ratio
    );
    assert!(
        rep_loop.bytes_ratio.is_some_and(|b| b <= 10.5),
        "gen_loop bytes ratio exceeded 10.5x: {rep_loop:?}"
    );
    Ok(())
}

#[test]
fn pmu_o1_zero_alloc_and_negative_controls() -> TestRes {
    // 1. O(1) zero-allocation lookup (1x -> 8x table size, 0 -> 0 bytes, <= 1.5x work).
    let rep_o1 = check_scaling(
        "slice_d2_o1_zero_alloc_slot_bitmask_lookup",
        1024,
        3,
        |n| (0..n).map(|i| (i & 1) == 0).collect::<Vec<bool>>(),
        |mask| {
            let mut acc = 0usize;
            let len = mask.len();
            for step in 0..256 {
                let idx = (step * 7) % len;
                acc += usize::from(mask[idx]);
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes=({}->{})",
        rep_o1.name,
        rep_o1.metric,
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_small,
        rep_o1.bytes_large
    );
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_o1.work_ratio <= 1.5,
        "O(1) lookup work ratio {:.2}x > 1.5x",
        rep_o1.work_ratio
    );

    // 2. Negative control 1: O(n^2) work must trigger `BenchError::WorkLimitExceeded`.
    let neg_work = check_scaling(
        "slice_d2_negative_control_quadratic_work",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut sum = 0u64;
            for &a in xs {
                for &b in xs {
                    sum = sum.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(sum)
        },
    );
    assert!(
        matches!(neg_work, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_work:?}"
    );

    // 3. Negative control 2: unexpected allocation under `BytesExpectation::ExpectZero`.
    let rep_alloc = check_scaling(
        "slice_d2_negative_control_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    let neg_alloc = rep_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_alloc, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {neg_alloc:?}"
    );
    Ok(())
}
