//! `zed-benchkit` `1x -> 8x` scaling & negative-control suite for Offline Z3 SMT
//! Pass 4 (`Or(Le, Gt)` / `Or(Le, Ge)` fused range checks, non-negative `Shr`,
//! and same-SSA self-cancellation in a zero-allocation tight loop).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn benchkit_smt_pass4_audit_1x_to_8x_zero_alloc_with_negative_controls() -> TestRes {
    let src = r#"
pass4_range_loop(i: int[0..=200000], n: int[0..=200000], acc: int[-1000000000..=1000000000]) -> int =
    if i >= n { acc } else {
        ni = if i < 200000 then i + 1 else 200000;
        out_gt = if i <= 10 || i > 50 then 1 else 0;
        out_ge = if i <= 5 || i >= 100 then 2 else 0;
        sh = shr(i, 3);
        z = (i - i) + bitXor(i, i);
        step = (out_gt + out_ge + (sh mod 7) + z) mod 17;
        next_acc = if acc < 900000000 && acc > -900000000 then acc + step else step;
        pass4_range_loop(ni, n, next_acc)
    };
main() -> int = pass4_range_loop(0, 100, 0);
"#;
    let unit = compile_source_with_mode(
        "smt_pass4_audit_scaling.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let sym = unit
        .interner
        .get("pass4_range_loop")
        .ok_or("missing pass4_range_loop")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let zero_arg = OwnedWord::int(0);
    let small: usize = 8_192;
    let n_s = OwnedWord::int(small as i64);
    let n_l = OwnedWord::int((small * 8) as i64);

    // Warm up outside the measured closure.
    let _ = jit.call_by_name_owned(sym, &mut ctx, &[&zero_arg, &n_s, &zero_arg])?;

    let rep = check_scaling(
        "smt_pass4_range_loop_1x_8x",
        small,
        5,
        |n| n,
        |&n| {
            let n_arg = if n == small { &n_s } else { &n_l };
            let v = jit
                .call_by_name_owned(sym, &mut ctx, &[&zero_arg, n_arg, &zero_arg])
                .expect("pass4_range_loop");
            black_box(v.as_int().expect("int"))
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO, "{rep:?}");
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Negative control: ExpectZero must reject a deliberate heap allocation.
    let alloc_rep = check_scaling(
        "smt_pass4_neg_control_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
