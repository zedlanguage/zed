//! Pinned hardware-PMU `1x -> 8x` scaling suite for `R9-04c` (`A1`, `A4`, `A8`, `C4`)
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Directly benchmarks our new implementations with zero setup/teardown inside
//! measured closures:
//! 1. `O(1)` (`<= 1.5x`, `ExpectZero` heap): unboxed SSA `f64(n)` / `f32(n)` casts
//!    and `s::len` over `4,096 -> 32,768` char ropes.
//! 2. `O(N)` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`):
//!    `s::codepoints`, `s.split(",")`, `s.lower`, `s.upper`, `s.trim` over
//!    `512 -> 4,096` Unicode characters.
//! 3. `O(N)` (`<= 9.0x`, `MustAllocate`): `A1` `Utf8String(int)` + `int(f64)` loop
//!    (`128 -> 1,024`) and `A8` two-phase elaboration of `32 -> 256` calls with
//!    chained dependent sibling parameter defaults.
//! 4. Three negative controls proving `WorkExpectation`, `Sublinear`, and
//!    `BytesExpectation::ExpectZero` genuinely reject bad scaling/allocations.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling,
};
use zed_check::elab::elaborate_module_source;
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const CALL_ITERS: usize = 256;

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_04c_a1_a4_a8_c4_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        "{name} compile errors:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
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
fn scaling_o1_numeric_casts_and_str_len_expect_zero() -> BenchRes {
    let (jit_cast, fid_cast) = compile_jit(
        "o1_cast.zed",
        "main(n: int) -> f64 = f64(n) + f64(f32(n));\n",
    )?;
    let (jit_len, fid_len) = compile_jit("o1_slen.zed", "main(s: Utf8String) -> int = s::len;\n")?;
    let mut ctx = RtContext::default();
    let n_s = OwnedWord::int(1024);
    let n_l = OwnedWord::int(8192);
    let rep_cast = check_scaling(
        "o1_a1_f64_f32_unboxed_casts",
        1024,
        8,
        |n| if n == 1024 { &n_s } else { &n_l },
        |arg| {
            let mut acc = 0u64;
            for _ in 0..CALL_ITERS {
                if let Ok(w) = jit_cast.call_func_owned(fid_cast, &mut ctx, &[arg]) {
                    acc = acc.wrapping_add(w.as_raw_word().payload());
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep_cast);
    rep_cast.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_cast.assert_bytes(BytesExpectation::ExpectZero)?;

    let rope_s = ctx.heap.alloc_rope_str_owned(&"aé中🚀".repeat(1024))?;
    let rope_l = ctx.heap.alloc_rope_str_owned(&"aé中🚀".repeat(8192))?;
    let rep_len = check_scaling(
        "o1_a4_str_len_view_4k_to_32k",
        4096,
        8,
        |n| if n == 4096 { &rope_s } else { &rope_l },
        |arg| {
            let mut total = 0i64;
            for _ in 0..CALL_ITERS {
                if let Ok(w) = jit_len.call_func_owned(fid_len, &mut ctx, &[arg]) {
                    total = total.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(total)
        },
    )?;
    log_rep(&rep_len);
    rep_len.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_len.assert_bytes(BytesExpectation::ExpectZero)?;

    ctx.heap.release(rope_s)?;
    ctx.heap.release(rope_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_on_a4_codepoints_and_split() -> BenchRes {
    let (jit_cp, fid_cp) = compile_jit(
        "on_cp.zed",
        "main(s: Utf8String) -> int = s::codepoints.len;\n",
    )?;
    let (jit_sp, fid_sp) = compile_jit(
        "on_sp.zed",
        "main(s: Utf8String, sep: Utf8String) -> int = s.split(sep).len;\n",
    )?;
    let mut ctx = RtContext::default();
    let txt_s = format!("  {}  ", "Ab,é中,".repeat(85));
    let txt_l = format!("  {}  ", "Ab,é中,".repeat(680));
    let rope_s = ctx.heap.alloc_rope_str_owned(&txt_s)?;
    let rope_l = ctx.heap.alloc_rope_str_owned(&txt_l)?;
    let sep = ctx.heap.alloc_rope_str_owned(",")?;

    let rep_cp = check_scaling(
        "on_a4_str_codepoints_512_to_4096",
        512,
        8,
        |n| if n == 512 { &rope_s } else { &rope_l },
        |arg| {
            let mut sum = 0i64;
            for _ in 0..8 {
                if let Ok(w) = jit_cp.call_func_owned(fid_cp, &mut ctx, &[arg]) {
                    sum = sum.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(sum)
        },
    )?;
    log_rep(&rep_cp);
    rep_cp.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_cp.assert_bytes(BytesExpectation::MustAllocate)?;

    let rep_sp = check_scaling(
        "on_a4_str_split_512_to_4096",
        512,
        8,
        |n| if n == 512 { &rope_s } else { &rope_l },
        |arg| {
            let mut sum = 0i64;
            for _ in 0..8 {
                if let Ok(w) = jit_sp.call_func_owned(fid_sp, &mut ctx, &[arg, &sep]) {
                    sum = sum.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(sum)
        },
    )?;
    log_rep(&rep_sp);
    rep_sp.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_sp.assert_bytes(BytesExpectation::MustAllocate)?;

    ctx.heap.release(rope_s)?;
    ctx.heap.release(rope_l)?;
    ctx.heap.release(sep)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_on_a4_trim_lower_upper() -> BenchRes {
    let (jit_txt, fid_txt) = compile_jit(
        "on_txt.zed",
        "main(s: Utf8String) -> int = s.trim.lower.upper::len;\n",
    )?;
    let mut ctx = RtContext::default();
    let txt_s = format!("  {}  ", "Ab,é中,".repeat(85));
    let txt_l = format!("  {}  ", "Ab,é中,".repeat(680));
    let rope_s = ctx.heap.alloc_rope_str_owned(&txt_s)?;
    let rope_l = ctx.heap.alloc_rope_str_owned(&txt_l)?;

    let rep_txt = check_scaling(
        "on_a4_str_trim_lower_upper_512_to_4096",
        512,
        8,
        |n| if n == 512 { &rope_s } else { &rope_l },
        |arg| {
            let mut sum = 0i64;
            for _ in 0..8 {
                if let Ok(w) = jit_txt.call_func_owned(fid_txt, &mut ctx, &[arg]) {
                    sum = sum.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = ctx.heap.release(w);
                }
            }
            black_box(sum)
        },
    )?;
    log_rep(&rep_txt);
    rep_txt.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_txt.assert_bytes(BytesExpectation::MustAllocate)?;

    ctx.heap.release(rope_s)?;
    ctx.heap.release(rope_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn build_a8_default_calls_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 48 + 256);
    src.push_str(
        "g(a: int = 1, b: int = a + 10, c: int = b * 2, d: int) -> int = a + b + c + d;\n",
    );
    src.push_str("main() -> int = {\n");
    src.push_str("    local s0 = 0;\n");
    for i in 0..n {
        let next = i + 1;
        let _ = writeln!(src, "    local s{next} = s{i} + g(d: {i}, a: {next});");
    }
    let _ = writeln!(src, "    s{n}\n}};");
    src
}

#[test]
fn scaling_on_a1_cast_str_loop_and_a8_two_phase_elab() -> BenchRes {
    let (jit_loop, fid_loop) = compile_jit(
        "on_cast_loop.zed",
        r#"
step_len(t: int) -> int = {
    local d = f64(t) + 0.75;
    local k = int(d) else #notFinite -> 0;
    local s = Utf8String(k);
    s::len
};
main(n: int) -> int = {
    local r = loop t {
        initial acc = 0;
        while t < n;
        acc' = acc + step_len(t);
    };
    r.acc
};
"#,
    )?;
    let mut ctx = RtContext::default();
    let n_s = OwnedWord::int(128);
    let n_l = OwnedWord::int(1024);
    let rep_loop = check_scaling(
        "on_a1_f64_int_utf8str_loop_128_to_1024",
        128,
        8,
        |n| if n == 128 { &n_s } else { &n_l },
        |arg| {
            let mut out = 0i64;
            if let Ok(w) = jit_loop.call_func_owned(fid_loop, &mut ctx, &[arg]) {
                out = w.as_int().unwrap_or(0);
                let _ = ctx.heap.release(w);
            }
            black_box(out)
        },
    )?;
    log_rep(&rep_loop);
    rep_loop.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_loop.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Pre-build A8 source strings outside the measured closure.
    let src_s = build_a8_default_calls_source(32);
    let src_l = build_a8_default_calls_source(256);
    let rep_a8 = check_scaling(
        "on_a8_two_phase_sibling_defaults_elab_32_to_256",
        32,
        8,
        |n| {
            if n == 32 {
                src_s.as_str()
            } else {
                src_l.as_str()
            }
        },
        |src| {
            let mut interner = Interner::new();
            let nodes = elaborate_module_source(FileId(0), src, &mut interner)
                .map_or(0, |(_, _, _, u)| u.module.nodes.len());
            assert!(nodes > 0, "A8 elaboration must succeed");
            black_box(nodes)
        },
    )?;
    log_rep(&rep_a8);
    rep_a8.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_a8.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn scaling_negative_controls_3_of_3() -> BenchRes {
    // 1. Quadratic work MUST fail `check_scaling` with `WorkLimitExceeded`.
    let quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = black_box(acc).wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Linear work MUST fail `WorkExpectation::Sublinear { max_ratio: 1.5 }`.
    let lin = check_scaling(
        "neg_ctrl_linear_fails_o1",
        512,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = black_box(acc).wrapping_add(i as u64);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // 3. Heap-allocating closure MUST fail `BytesExpectation::ExpectZero`.
    let alloc_rep = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        64,
        8,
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
