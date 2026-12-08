//! Pinned hardware-PMU `1x -> 8x` scaling suite for `R9-04/string-char-primitives`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Pre-builds all JIT modules and rope/`Bytes` inputs outside measured closures:
//! 1. `O(1)` (`<= 1.5x`): `from_codepoint` across `1x -> 8x` scalar magnitude
//!    (`MustAllocate`) and bitwise/shift narrowing (`ExpectZero` heap).
//! 2. `O(log N)` (`<= 2.0x`): `char_at`, `slice`, and `byte_at` on `4,096` vs
//!    `32,768` char balanced multi-byte ropes (`1x -> 8x`).
//! 3. `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`):
//!    `s.bytes()` + `str_from_bytes(bs)` and `bytes_to_hex(bs)` on `512` vs `4,096` bytes.
//! 4. Three negative controls proving `O(1)`, `O(N)`, and `ExpectZero` checks can fail.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, compile_source};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const CALL_ITERS: usize = 256;

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_string_char_primitives_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn compile_jit(name: &str, src: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let compiled = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{name} compile errors: {}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = compiled.residual().ok_or("missing residual")?;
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
    Ok((jit, entry))
}

#[test]
fn scaling_o1_from_codepoint_and_bitwise_narrowing() -> BenchRes {
    let (jit_cp, fid_cp) = compile_jit(
        "o1_cp.zed",
        "main(cp: int[0..=55295]) -> Utf8String = from_codepoint(cp);\n",
    )?;
    let mut ctx = RtContext::default();
    let cp_s = OwnedWord::int(0x0041);
    let cp_l = OwnedWord::int(0x4E2D);
    let rep_cp = check_scaling(
        "o1_str_from_codepoint",
        16,
        8,
        |n| if n == 16 { &cp_s } else { &cp_l },
        |arg| {
            let mut acc = 0u64;
            for _ in 0..CALL_ITERS {
                if let Ok(w) = jit_cp.call_func_owned(fid_cp, &mut ctx, &[arg]) {
                    acc = acc.wrapping_add(w.as_raw_word().payload());
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_cp);
    rep_cp.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_cp.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let (jit_bw, fid_bw) = compile_jit(
        "o1_bw.zed",
        "main(v: int) -> int = shl(shr(bitAnd(v, 255), 4), 4) + bitAnd(v, 15);\n",
    )?;
    let v_s = OwnedWord::int(0x5A);
    let v_l = OwnedWord::int(0x7FFF_FFFF_FFFF_FF5A_i64);
    let rep_bw = check_scaling(
        "o1_bitwise_shift_narrow_zero_alloc",
        16,
        8,
        |n| if n == 16 { &v_s } else { &v_l },
        |arg| {
            let mut sum = 0i64;
            for _ in 0..CALL_ITERS {
                if let Ok(w) = jit_bw.call_func_owned(fid_bw, &mut ctx, &[arg]) {
                    sum = sum.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(sum)
        },
    )?;
    log_rep(&rep_bw);
    rep_bw.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_bw.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_ologn_char_at_and_slice_on_balanced_ropes() -> BenchRes {
    let (jit_char, fid_char) = compile_jit(
        "logn_char.zed",
        "main(s: Utf8String, i: int) -> Utf8String = s.char_at(i) else #outOfBounds -> \"\";\n",
    )?;
    let (jit_slice, fid_slice) = compile_jit(
        "logn_slice.zed",
        "main(s: Utf8String, lo: int, hi: int) -> Utf8String = s.slice(lo, hi);\n",
    )?;
    let mut ctx = RtContext::default();
    let txt_small = "aé中🚀".repeat(4096);
    let txt_large = "aé中🚀".repeat(32_768);
    let rope_s = ctx.heap.alloc_rope_str_owned(&txt_small)?;
    let rope_l = ctx.heap.alloc_rope_str_owned(&txt_large)?;
    let (idx_s, idx_l) = (OwnedWord::int(8191), OwnedWord::int(65_535));
    let (hi_s, hi_l) = (OwnedWord::int(8207), OwnedWord::int(65_551));

    let rep_char = check_scaling(
        "ologn_str_char_at_16k_to_128k",
        16_384,
        8,
        |n| {
            if n == 16_384 {
                (&rope_s, &idx_s)
            } else {
                (&rope_l, &idx_l)
            }
        },
        |(r, idx)| {
            let mut acc = 0u64;
            for _ in 0..CALL_ITERS {
                if let Ok(w) = jit_char.call_func_owned(fid_char, &mut ctx, &[r, idx]) {
                    acc = acc.wrapping_add(w.as_raw_word().payload());
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_char);
    rep_char.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep_char.assert_bytes(BytesExpectation::MustAllocate)?;

    let rep_slice = check_scaling(
        "ologn_str_slice_16k_to_128k",
        16_384,
        8,
        |n| {
            if n == 16_384 {
                (&rope_s, &idx_s, &hi_s)
            } else {
                (&rope_l, &idx_l, &hi_l)
            }
        },
        |(r, lo, hi)| {
            let mut acc = 0u64;
            for _ in 0..CALL_ITERS {
                if let Ok(w) = jit_slice.call_func_owned(fid_slice, &mut ctx, &[r, lo, hi]) {
                    acc = acc.wrapping_add(w.as_raw_word().payload());
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_slice);
    rep_slice.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep_slice.assert_bytes(BytesExpectation::MustAllocate)?;

    ctx.heap.release(rope_s)?;
    ctx.heap.release(rope_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_ologn_byte_at_zero_alloc_on_balanced_ropes() -> BenchRes {
    let (jit_byte, fid_byte) = compile_jit(
        "logn_byte.zed",
        "main(s: Utf8String, i: int) -> int = s.byte_at(i) else #outOfBounds -> -1;\n",
    )?;
    let mut ctx = RtContext::default();
    let txt_small = "aé中🚀".repeat(1024);
    let txt_large = "aé中🚀".repeat(8192);
    let rope_s = ctx.heap.alloc_rope_str_owned(&txt_small)?;
    let rope_l = ctx.heap.alloc_rope_str_owned(&txt_large)?;
    let (bidx_s, bidx_l) = (OwnedWord::int(5120), OwnedWord::int(40_960));

    let rep_byte = check_scaling(
        "ologn_str_byte_at_4k_to_32k",
        4096,
        8,
        |n| {
            if n == 4096 {
                (&rope_s, &bidx_s)
            } else {
                (&rope_l, &bidx_l)
            }
        },
        |(r, idx)| {
            let mut sum = 0i64;
            for _ in 0..CALL_ITERS {
                if let Ok(w) = jit_byte.call_func_owned(fid_byte, &mut ctx, &[r, idx]) {
                    sum = sum.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(sum)
        },
    )?;
    log_rep(&rep_byte);
    rep_byte.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep_byte.assert_bytes(BytesExpectation::ExpectZero)?;

    ctx.heap.release(rope_s)?;
    ctx.heap.release(rope_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_on_bytes_roundtrip_and_bytes_to_hex() -> BenchRes {
    let (jit_rt, fid_rt) = compile_jit(
        "on_bytes_rt.zed",
        "main(s: Utf8String) -> Utf8String = str_from_bytes(s.bytes()) else #badEncoding -> \"\";\n",
    )?;
    let (jit_hex, fid_hex) = compile_jit(
        "on_bytes_hex.zed",
        "main(bs: Bytes) -> Utf8String = bytes_to_hex(bs);\n",
    )?;

    let mut ctx = RtContext::default();
    let txt_s = "aé中🚀".repeat(64);
    let txt_l = "aé中🚀".repeat(512);
    let rope_s = ctx.heap.alloc_rope_str_owned(&txt_s)?;
    let rope_l = ctx.heap.alloc_rope_str_owned(&txt_l)?;
    let rep_rt = check_scaling(
        "on_str_bytes_roundtrip_640b_to_5120b",
        640,
        8,
        |n| if n == 640 { &rope_s } else { &rope_l },
        |r| {
            let mut acc = 0u64;
            for _ in 0..32 {
                if let Ok(w) = jit_rt.call_func_owned(fid_rt, &mut ctx, &[r]) {
                    acc = acc.wrapping_add(w.as_raw_word().payload());
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_rt);
    rep_rt.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_rt.assert_bytes(BytesExpectation::MustAllocate)?;

    let raw_s: Vec<u8> = (0..512).map(|i| (i & 255) as u8).collect();
    let raw_l: Vec<u8> = (0..4096).map(|i| (i & 255) as u8).collect();
    let bs_s = ctx.heap.alloc_bytes_owned(&raw_s)?;
    let bs_l = ctx.heap.alloc_bytes_owned(&raw_l)?;
    let rep_hex = check_scaling(
        "on_bytes_to_hex_512b_to_4096b",
        512,
        8,
        |n| if n == 512 { &bs_s } else { &bs_l },
        |b| {
            let mut acc = 0u64;
            for _ in 0..8 {
                if let Ok(w) = jit_hex.call_func_owned(fid_hex, &mut ctx, &[b]) {
                    acc = acc.wrapping_add(w.as_raw_word().payload());
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_hex);
    rep_hex.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_hex.assert_bytes(BytesExpectation::MustAllocate)?;

    for w in [rope_s, rope_l, bs_s, bs_l] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_checks_fail() -> BenchRes {
    // 1. O(N) work must fail `Sublinear { max_ratio: 1.5 }`.
    let rep_lin = check_scaling(
        "neg_ctrl_linear_vs_o1",
        512,
        8,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                s = s.wrapping_add(black_box(i as u64).wrapping_mul(31));
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // 2. O(N^2) work must fail hard `< 10.5x` ceiling inside `check_scaling`.
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_vs_linear",
        64,
        8,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 3. Constant work with zero allocs fails both `Linear` and `MustAllocate`.
    let rep_const = check_scaling(
        "neg_ctrl_const_vs_linear_and_alloc",
        64,
        8,
        |n| n,
        |&n| black_box((n as u64).wrapping_mul(7)),
    )?;
    assert!(matches!(
        rep_const.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));
    assert!(matches!(
        rep_const.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    // 4. Unexpected allocation must fail `BytesExpectation::ExpectZero`.
    let rep_alloc = check_scaling(
        "neg_ctrl_alloc_vs_zero",
        16,
        8,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1u8; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
