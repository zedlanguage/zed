//! `zed-benchkit` `1x -> 8x` scaling suite for Offline Z3 Superoptimization
//! Pass 4 (`ExpectZero` tight loop + `MustAllocate` e-graph saturation/cert
//! scaling + negative controls proving every check can fail).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_num::Int;
use zed_opt::{BackoffScheduler, EAcOp, EGraph, ENode, EUnaryOp, standard_algebraic_rules};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn benchkit_pass4_1x_to_8x_zero_alloc_and_must_allocate_with_negative_controls() -> TestRes {
    // 1. Zero-alloc tight integer/bitwise loop exercising Pass 4 identities.
    let src = r#"
pass4_kernel(i: int[0..=200000], n: int[0..=200000], acc: int[-1000000000..=1000000000]) -> int =
    if i >= n { acc } else {
        ni = if i < 200000 then i + 1 else 200000;
        t0 = bitAnd(i, bitOr(i, 7));
        t1 = bitXor(t0, bitXor(t0, i));
        t2 = abs(-t1);
        t3 = bitXor(-t2, -1) + 1;
        m = t3 mod 17;
        next_acc = if acc < 900000000 && acc > -900000000 then acc + m else m;
        pass4_kernel(ni, n, next_acc)
    };
main() -> int = pass4_kernel(0, 100, 0);
"#;
    let unit = compile_source_with_mode(
        "pass4_scaling.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let sym_k = unit
        .interner
        .get("pass4_kernel")
        .ok_or("missing pass4_kernel")?;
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
    let small: usize = 4_096;
    let n_s = OwnedWord::int(small as i64);
    let n_l = OwnedWord::int((small * 8) as i64);

    // Warm up outside the measured closure.
    let _ = jit.call_by_name_owned(sym_k, &mut ctx, &[&zero_arg, &n_s, &zero_arg])?;

    let rep_zero = check_scaling(
        "z3_pass4_kernel_1x_8x_zero_alloc",
        small,
        5,
        |n| n,
        |&n| {
            let n_arg = if n == small { &n_s } else { &n_l };
            let v = jit
                .call_by_name_owned(sym_k, &mut ctx, &[&zero_arg, n_arg, &zero_arg])
                .expect("pass4_kernel");
            black_box(v.as_int().expect("int"))
        },
    )?;
    rep_zero.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep_zero.work_ratio <= PREFERRED_RATIO, "{rep_zero:?}");
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2. Allocating e-graph Pass 4 saturation (`MustAllocate` linear 1x -> 8x).
    let rules = standard_algebraic_rules();
    let rep_alloc = check_scaling(
        "z3_pass4_egraph_saturate_1x_8x",
        16,
        3,
        |n| n,
        |&n| {
            let mut eg = EGraph::default();
            let neg1 = eg.add(ENode::ConstInt(Int::from(-1i64))).expect("-1");
            let mut last = neg1;
            for i in 0..(n as u32) {
                let v = eg.add(ENode::Var(i)).expect("var");
                let nv = eg.add(ENode::Unary(EUnaryOp::Neg, v)).expect("neg");
                let a = eg
                    .add(ENode::AcMulti(EAcOp::Add, vec![v, nv]))
                    .expect("add");
                let bx = eg
                    .add(ENode::AcMulti(EAcOp::BitXor, vec![v, neg1]))
                    .expect("xor");
                last = eg
                    .add(ENode::AcMulti(EAcOp::BitOr, vec![a, bx]))
                    .expect("or");
            }
            BackoffScheduler::default()
                .saturate(&mut eg, &rules)
                .expect("saturate");
            black_box(eg.find(last))
        },
    )?;
    rep_alloc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;

    // 3. Negative control A: quadratic workload MUST fail Linear work check.
    let neg_quad = check_scaling(
        "z3_pass4_negative_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_quad:?}"
    );

    // 4. Negative control B: ExpectZero MUST fail on allocating report.
    assert!(
        rep_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "ExpectZero must reject allocating report"
    );
    // 5. Negative control C: MustAllocate MUST fail on zero-alloc report.
    assert!(
        rep_zero
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "MustAllocate must reject zero-alloc report"
    );
    Ok(())
}
