//! Soundness, 4-way differential parity, and pinned Core-0 hardware-PMU
//! `1x -> 8x` scaling proof for single-pass `O(n)` `PrimOp::StrJoin` + `zed_rt_str_join`.
//!
//! Run Core-0 hardware PMU verification with:
//! `ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-driver --test str_join_linear_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    run_zir_jit, verify_differential,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::{FuncId, NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[str_join_linear_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn compile_jit(name: &str, src: &str) -> Result<(JitModule, FuncId, bool), Box<dyn Error>> {
    let compiled = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{name} compile errors:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let res = compiled.residual().ok_or("missing residual")?;
    let has_str_join = res
        .residual_module
        .nodes
        .values()
        .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::StrJoin)));
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: compiled.atoms,
        },
    )?;
    let entry = res.residual_module.entry.ok_or("missing entry")?;
    Ok((jit, entry, has_str_join))
}

#[test]
fn str_join_4way_differential_parity_and_edge_cases() -> TestRes {
    let src = r#"
fail_arr() -> [Utf8String] | #boom = #boom;
fail_sep() -> Utf8String | #badSep = #badSep;

main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, int, int) = {
    empty_xs: [Utf8String] = [];
    r_empty = empty_xs.concat(",");
    r_one_small = ["hi"].concat(",");
    r_one_heap = ["0123456789abcdef_long_single"].concat(",");
    r_inline = ["a", "b", "c"].concat("-");
    r_heap = ["alpha_0123456789", "beta_0123456789", "gamma"].concat(", ");
    r_nosep = ["a", "é", "🚀"].concat("");
    r_utf8 = ["α", "β", "🚀"].concat("—🌟—");
    f1 = (fail_arr().concat(",") else #boom -> "caught_arr");
    f2 = (["x", "y"].concat(fail_sep()) else #badSep -> "caught_sep");
    ok1 = if f1 == "caught_arr" then 1 else 0;
    ok2 = if f2 == "caught_sep" then 1 else 0;
    (r_empty, r_one_small, r_one_heap, r_inline, r_heap, r_nosep, r_utf8, ok1, ok2)
};
"#;
    let want = "tuple:(str:\"\",str:\"hi\",str:\"0123456789abcdef_long_single\",str:\"a-b-c\",str:\"alpha_0123456789, beta_0123456789, gamma\",str:\"aé🚀\",str:\"α—🌟—β—🌟—🚀\",int:1,int:1)";
    let rep = verify_differential("str_join_parity.zed", src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want, "kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "pre-PE JIT mismatch");
    assert_eq!(rep.jit_post_pe_canonical, want, "post-PE JIT mismatch");
    assert_eq!(rep.aot_canonical, want, "AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF exceeded 1 MB: {} bytes",
        rep.aot_size_bytes
    );
    assert!(rep.max_check_executions <= 1);

    let compiled = compile_source("str_join_rc.zed", src, CompileConfig::default())?;
    let res = compiled.residual().ok_or("missing residual")?;
    let jit_out = run_zir_jit(
        &res.residual_module,
        &res.residual_rc_plan,
        compiled.atoms,
        &compiled.interner,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit_out.live_objects, 0, "RC leak in str_join parity test");
    assert_eq!(jit_out.canonical, want);
    Ok(())
}

fn build_str_array(ctx: &mut RtContext, n: usize) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(n);
    for i in 0..n {
        let s = format!("tok_{i:04}_payload_str");
        elems.push(ctx.heap.alloc_rope_str_owned(&s)?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_pvec_owned(&refs)?;
    for e in elems {
        ctx.heap.release(e)?;
    }
    Ok(arr)
}

#[test]
fn str_join_hardware_pmu_linear_1x_to_8x_scaling() -> TestRes {
    let (jit, entry, has_str_join) = compile_jit(
        "str_join_pmu.zed",
        "main(xs: [Utf8String], sep: Utf8String) -> Utf8String = xs.concat(sep);\n",
    )?;
    assert!(
        has_str_join,
        "expected PrimOp::StrJoin in residual ZIR for [Utf8String].concat(sep)"
    );

    let mut ctx = RtContext::default();
    let (seq_jit, seq_entry, _) = compile_jit(
        "str_join_to_seq.zed",
        "main(xs: [Utf8String]) -> [Utf8String] = xs.reverse();\n",
    )?;
    let raw_128 = build_str_array(&mut ctx, 128)?;
    let raw_1024 = build_str_array(&mut ctx, 1024)?;
    let xs_128 = seq_jit.call_func_owned(seq_entry, &mut ctx, &[&raw_128])?;
    let xs_1024 = seq_jit.call_func_owned(seq_entry, &mut ctx, &[&raw_1024])?;
    ctx.heap.release(raw_128)?;
    ctx.heap.release(raw_1024)?;
    let sep = ctx.heap.alloc_rope_str_owned(", ")?;

    // Sanity check exact output byte length before measuring.
    let check_128 = jit.call_func_owned(entry, &mut ctx, &[&xs_128, &sep])?;
    let got_128 = ctx
        .heap
        .inspect_rope_to_string(check_128.as_ref(&ctx.heap)?)?;
    assert!(got_128.starts_with("tok_0127_payload_str, tok_0126_payload_str"));
    assert_eq!(got_128.len(), 128 * 20 + 127 * 2);
    ctx.heap.release(check_128)?;

    // 1. O(n) single-pass StrJoin scaling: N = 128 -> 1024 (8x).
    let rep_linear = check_scaling(
        "str_join_linear_128_to_1024",
        128,
        8,
        |n| if n == 128 { &xs_128 } else { &xs_1024 },
        |arr| {
            let mut acc = 0usize;
            for _ in 0..16 {
                if let Ok(out) = jit.call_func_owned(entry, &mut ctx, &[arr, &sep]) {
                    acc = acc.wrapping_add(out.as_raw_word().payload() as usize);
                    let _ = ctx.heap.release(out);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_linear);
    rep_linear.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_linear.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_linear.work_ratio <= 9.0,
        "expected linear work <= 9.0x, got {:.2}x",
        rep_linear.work_ratio
    );
    assert!(
        rep_linear.bytes_ratio.is_some_and(|r| r <= 9.0),
        "expected linear bytes <= 9.0x, got {:?}",
        rep_linear.bytes_ratio
    );

    // 2. O(1) empty array join -> inline SmallString "" with ExpectZero heap bytes.
    let (empty_jit, empty_entry, _) = compile_jit(
        "str_join_empty_seq.zed",
        "main(xs: [Utf8String]) -> [Utf8String] = xs.reverse();\n",
    )?;
    let empty_pvec = ctx.heap.alloc_pvec_owned(&[])?;
    let empty_arr = empty_jit.call_func_owned(empty_entry, &mut ctx, &[&empty_pvec])?;
    ctx.heap.release(empty_pvec)?;
    let rep_empty = check_scaling(
        "str_join_empty_o1_expect_zero",
        128,
        8,
        |_| &empty_arr,
        |arr| {
            let mut acc = 0u64;
            for _ in 0..256 {
                if let Ok(out) = jit.call_func_owned(entry, &mut ctx, &[arr, &sep]) {
                    acc = acc.wrapping_add(out.as_raw_word().tag());
                    let _ = ctx.heap.release(out);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_empty);
    rep_empty.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_empty.assert_bytes(BytesExpectation::ExpectZero)?;

    // Release all pre-built inputs and verify zero RC leaks.
    ctx.heap.release(empty_arr)?;
    ctx.heap.release(xs_128)?;
    ctx.heap.release(xs_1024)?;
    ctx.heap.release(sep)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak after PMU suite");

    // 3. Fail-closed negative control: quadratic work must be rejected.
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        8,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum)
        },
    );
    let quad_ratio = match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => ratio,
        Ok(rep) => match rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }) {
            Err(BenchError::WorkLimitExceeded { ratio, .. }) => ratio,
            other => return Err(format!("quadratic control was not rejected: {other:?}").into()),
        },
        Err(other) => return Err(format!("unexpected quadratic control error: {other:?}").into()),
    };
    eprintln!("[str_join_linear_pmu] neg_ctrl_quadratic: rejected at {quad_ratio:.2}x");

    // 4. Fail-closed negative control: unexpected heap allocation must be rejected.
    let rep_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "unexpected allocation control was not rejected"
    );
    Ok(())
}
