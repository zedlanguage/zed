//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification suite for
//! Track 2 Wavefront DP & Loop-Lowering Frontend/Elaboration Fixes (`W1`–`W6`):
//!
//! 1. **W2 + W3 Unpacked Bounded Loop**: steady-state JIT execution of a
//!    multi-generation-variable bounded `loop` (`N = 1_024 -> 8_192`,
//!    `BytesExpectation::ExpectZero`, `0 -> 0 B`, `live_objects() == 0`).
//! 2. **W5 Dense 1D Indexed Family**: steady-state JIT execution of a bounded
//!    non-escaping 1D `IndexedDef` (`N = 1_024 -> 8_192`, linear
//!    `RetiredInstructions` & linear heap bytes `<= 9.0x`, `live_objects() == 0`).
//! 3. **W6 `FixedRing(2)` 2D Wavefront DP**: steady-state JIT execution of a
//!    lag-1 2D recurrence (`m = 32 -> 256` rows at fixed width `n = 16`, linear
//!    `RetiredInstructions` `<= 9.0x`, `O(1)` heap bytes `<= 1.5x`,
//!    `live_objects() == 0`), proving two-row `O(n)` ping-pong retention.
//! 4. Three explicit negative controls proving `WorkLimitExceeded`,
//!    `UnexpectedAllocation`, and `SublinearLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};

const O1_RATIO: f64 = 1.5;
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn unpacked_loop_src(n: usize) -> String {
    format!(
        "main() -> int = loop i {{\n\
           initial a: int[0..=1073741823] = 1;\n\
           initial b: int[0..=1073741823] = 2;\n\
           while i < {n};\n\
           a' = bitAnd(a + b + i, 1073741823);\n\
           b' = bitAnd(b * 3 + 1, 1073741823);\n\
           a' + b'\n\
         }};\n"
    )
}

fn dense_1d_src(n: usize) -> String {
    let mid = n / 2;
    format!(
        "main() -> int {{\n\
           dp[i in 1..={n}] = bitAnd(dp[i - 1] + i, 1073741823) with dp[0] = 1;\n\
           (dp[{mid}] else #notFound -> 0) + (dp[{n}] else #notFound -> 0)\n\
         }}\n"
    )
}

fn ring2_2d_src(m: usize) -> String {
    format!(
        "main() -> int {{\n\
           n = 16;\n\
           d[i in 1..={m}][j in 1..=n] = {{\n\
             sub = if (i + j) mod 3 == 0 then 0 else 1;\n\
             min(min(d[i - 1][j] + 1, d[i][j - 1] + 1), d[i - 1][j - 1] + sub)\n\
           }} with d[0][j in 0..=n] = j, d[i in 1..={m}][0] = i;\n\
           d[{m}][n] else #notFound -> 0\n\
         }}\n"
    )
}

fn log_report(rep: &ScalingReport) {
    println!(
        "[r10_wavefront_elab_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn compile_jit(src: &str) -> Result<JitModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(!typed.has_errors(), "type: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?;
    Ok(jit)
}

#[test]
fn wavefront_elab_hardware_pmu_scaling_suite() -> TestRes {
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. W2 + W3: Unpacked bounded multi-gen-var loop -> 0 -> 0 B & linear work.
    let jit_loop_s = compile_jit(&unpacked_loop_src(1_024))?;
    let jit_loop_l = compile_jit(&unpacked_loop_src(8_192))?;
    let rep_loop = check_scaling(
        "w2_w3_unpacked_bounded_loop",
        1_024,
        5,
        |n| if n == 1_024 { &jit_loop_s } else { &jit_loop_l },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "unpacked loop failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    log_report(&rep_loop);
    rep_loop.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_loop.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_loop.work_ratio <= PREFERRED_RATIO,
        "w2_w3_unpacked_bounded_loop work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep_loop.work_ratio
    );

    // 2. W5: Dense 1D indexed family -> linear work & linear heap bytes.
    let jit_1d_s = compile_jit(&dense_1d_src(1_024))?;
    let jit_1d_l = compile_jit(&dense_1d_src(8_192))?;
    let rep_1d = check_scaling(
        "w5_dense_1d_indexed_family",
        1_024,
        5,
        |n| if n == 1_024 { &jit_1d_s } else { &jit_1d_l },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "dense 1d failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    log_report(&rep_1d);
    rep_1d.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_1d.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_1d.work_ratio <= PREFERRED_RATIO,
        "w5_dense_1d_indexed_family work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep_1d.work_ratio
    );
    if let Some(br) = rep_1d.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "w5_dense_1d_indexed_family bytes {br:.2}x > {PREFERRED_RATIO:.2}x"
        );
    }

    // 3. W6: FixedRing(2) 2D DP -> linear work in m, O(1) heap bytes as m scales 8x!
    let jit_ring_s = compile_jit(&ring2_2d_src(32))?;
    let jit_ring_l = compile_jit(&ring2_2d_src(256))?;
    let rep_ring = check_scaling(
        "w6_fixed_ring2_2d_dp_rows",
        32,
        5,
        |m| if m == 32 { &jit_ring_s } else { &jit_ring_l },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "ring2 2d failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    log_report(&rep_ring);
    rep_ring.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_ring.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep_ring.work_ratio <= PREFERRED_RATIO,
        "w6_fixed_ring2_2d_dp_rows work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep_ring.work_ratio
    );
    let ring_br = rep_ring.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        ring_br <= O1_RATIO,
        "w6_fixed_ring2_2d_dp_rows bytes {ring_br:.2}x > {O1_RATIO:.2}x (expected O(1) ring)"
    );

    // 4. Negative controls proving every scaling check can fail.
    let neg_quad = check_scaling(
        "neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i * j) as u64);
                }
            }
            black_box(s);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    assert!(matches!(
        neg_alloc.assert_work(WorkExpectation::Sublinear {
            max_ratio: O1_RATIO
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
