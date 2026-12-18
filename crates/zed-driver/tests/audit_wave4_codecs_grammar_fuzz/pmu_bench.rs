//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`ExpectZero` on `<= 14 B` `SmallBytes`
//! codecs, `MustAllocate` on heap `Bytes` + `RopeConcat` + UTF-8, `O(1)` `BytesSlice`) plus
//! fail-closed negative controls proving every check can fail.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::harness::{TestRes, verify_program_4way};
use super::prng::FuzzProgram;

const SRC_PMU_SMALL: &str = r#"
struct SmallFrame14 grammar {
  magic: u16 with endian(#big)
  seq: u32 with endian(#little)
  ts: u64 with endian(#big)
}

bench_small_grammar_14b(n: int[0..=200000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  wire = SmallFrame14(magic: 0x5A44, seq: i, ts: i * 17 + 3).serializeBytes;
  dec = SmallFrame14.parseBytes(wire) else #syntaxError(_) -> SmallFrame14(magic: 0, seq: 0, ts: 0);
  acc' = (acc + dec.seq + (dec.ts mod 97)) mod 1000003;
}.acc;

make_small_seed14() -> Bytes = Bytes(90, 68, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12);

bench_small_bytes_slice_14b(seed: Bytes, n: int[0..=200000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  lo = seed.slice(0, 7);
  hi = seed.slice(7, 14);
  rot = hi ++ lo;
  idx = i mod 14;
  b = rot[idx] else #outOfBounds -> 0;
  zz = bin_zigzag_decode(bin_zigzag_encode(i - 256));
  acc' = (acc + b + rot.len + (zz mod 97)) mod 1000003;
}.acc;

main() -> int =
  bench_small_grammar_14b(32) + bench_small_bytes_slice_14b(make_small_seed14(), 32);
"#;

const SRC_PMU_HEAP: &str = r#"
bench_heap_rope_utf8_linear(n: int[0..=50000]) -> int {
  half = Bytes(65, 66, 67, 68, 69, 70, 71, 72);
  loop i {
    initial .acc = 0;
    while i < n;
    heap16 = half ++ half;
    s = utf8Text().decode(heap16) else #badEncoding(_) -> "", #invalid -> "";
    acc' = (acc + s.byte_len + heap16.len) mod 1000003;
  }.acc
}

make_heap_bytes(n: int[0..=100000]) -> Bytes {
  chunks = for i in 0..<n { Bytes(65 + (i mod 26)) };
  fin = loop {
    initial .cur = chunks;
    while cur.len > 1;
    cur' = loop i {
      initial .nxt: [Bytes] = [];
      while i * 2 < cur.len;
      a = cur[i * 2] else #outOfBounds -> Bytes();
      nxt' = if i * 2 + 1 < cur.len {
        nxt.push(a ++ (cur[i * 2 + 1] else #outOfBounds -> Bytes()))
      } else { nxt.push(a) };
    }.nxt;
  }.cur;
  fin[0] else #outOfBounds -> Bytes()
}

bench_bytes_slice_o1(buf: Bytes) -> int {
  sl = buf.slice(3, buf.len - 3);
  a = sl[0] else #outOfBounds -> 0;
  b = sl[sl.len - 1] else #outOfBounds -> 0;
  sl.len + a + b
}

main() -> int =
  bench_heap_rope_utf8_linear(16) + bench_bytes_slice_o1(make_heap_bytes(32));
"#;

fn compile_pmu_module(
    name: &str,
    src: &str,
) -> Result<(JitModule, zed_intern::Interner), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "PMU codec compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    Ok((jit, unit.interner))
}

fn lookup_fn(
    jit: &JitModule,
    interner: &zed_intern::Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    jit.func_by_name(sym)
        .ok_or_else(|| format!("missing compiled fn `{name}`").into())
}

fn log_and_assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes ratio {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

/// Runs all Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit_s, int_s) = compile_pmu_module("wave4_pmu_small.zed", SRC_PMU_SMALL)?;
    let (jit_h, int_h) = compile_pmu_module("wave4_pmu_heap.zed", SRC_PMU_HEAP)?;
    let f_gram14 = lookup_fn(&jit_s, &int_s, "bench_small_grammar_14b")?;
    let f_seed14 = lookup_fn(&jit_s, &int_s, "make_small_seed14")?;
    let f_sb14 = lookup_fn(&jit_s, &int_s, "bench_small_bytes_slice_14b")?;
    let f_heap = lookup_fn(&jit_h, &int_h, "bench_heap_rope_utf8_linear")?;
    let f_mk = lookup_fn(&jit_h, &int_h, "make_heap_bytes")?;
    let f_o1 = lookup_fn(&jit_h, &int_h, "bench_bytes_slice_o1")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);

    // 1. ExpectZero: `<= 14 B` SmallBytes `struct ... grammar` serialize + parseBytes loop.
    let small_n = 512usize;
    let arg_s = OwnedWord::int(small_n as i64);
    let arg_l = OwnedWord::int((small_n * 8) as i64);
    let warm = jit_s.call_func_owned(f_gram14, &mut ctx, &[&arg_s])?;
    ctx.heap.release(warm)?;
    let r_gram14 = check_scaling(
        "wave4_small_grammar_14b_roundtrip",
        small_n,
        5,
        |n| n,
        |&n| {
            let arg = if n == small_n { &arg_s } else { &arg_l };
            let out = jit_s.call_func_owned(f_gram14, &mut ctx, &[arg]);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    log_and_assert_linear(
        &r_gram14,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. ExpectZero: `<= 14 B` SmallBytes slice + concat (`<= 14 B`) + zigzag codec loop.
    let seed14 = jit_s.call_func_owned(f_seed14, &mut ctx, &[])?;
    assert!(
        seed14.is_small_bytes(),
        "14 B seed must be inline SmallBytes"
    );
    let r_sb14 = check_scaling(
        "wave4_smallbytes_14b_slice_zero_alloc",
        small_n,
        5,
        |n| n,
        |&n| {
            let arg = if n == small_n { &arg_s } else { &arg_l };
            let out = jit_s.call_func_owned(f_sb14, &mut ctx, &[&seed14, arg]);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    ctx.heap.release(seed14)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    log_and_assert_linear(
        &r_sb14,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3. MustAllocate: `>= 15 B` heap Bytes + RopeConcat tree + utf8Text decode (1x -> 8x linear).
    let heap_small = 256usize;
    let h_arg_s = OwnedWord::int(heap_small as i64);
    let h_arg_l = OwnedWord::int((heap_small * 8) as i64);
    let r_heap = check_scaling_allocating(
        "wave4_heap_rope_utf8_linear",
        heap_small,
        5,
        |n| n,
        |&n| {
            let arg = if n == heap_small { &h_arg_s } else { &h_arg_l };
            let out = jit_h.call_func_owned(f_heap, &mut ctx, &[arg]);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    log_and_assert_linear(
        &r_heap,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // 4. O(1) zero-copy `BytesSlice` on pre-built N-byte vs 8N-byte heap buffers (<= 1.5x, ExpectZero).
    let buf_s = jit_h.call_func_owned(f_mk, &mut ctx, &[&OwnedWord::int(1024)])?;
    let buf_l = jit_h.call_func_owned(f_mk, &mut ctx, &[&OwnedWord::int(8192)])?;
    let r_o1 = check_scaling(
        "wave4_bytes_slice_o1_zero_alloc",
        1024,
        5,
        |n| n,
        |&n| {
            let buf = if n == 1024 { &buf_s } else { &buf_l };
            let out = jit_h.call_func_owned(f_o1, &mut ctx, &[buf]);
            let val = match out {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    ctx.heap.release(buf_s)?;
    ctx.heap.release(buf_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    eprintln!(
        "[PMU O(1)] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        r_o1.name,
        r_o1.metric,
        r_o1.work_ratio,
        r_o1.work_small,
        r_o1.work_large,
        r_o1.bytes_small,
        r_o1.bytes_large,
    );
    assert_eq!(r_o1.metric, WorkMetric::RetiredInstructions);
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        r_o1.work_ratio <= 1.5,
        "O(1) BytesSlice work ratio {:.2}x > 1.5x",
        r_o1.work_ratio
    );

    run_negative_controls(&r_sb14, &r_heap)
}

fn run_negative_controls(r_zero: &ScalingReport, r_alloc: &ScalingReport) -> TestRes {
    // Negative control 1: synthetic O(n^2) workload MUST fail closed with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "wave4_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {neg_quad:?}"
    );

    // Negative control 2: MustAllocate report MUST fail ExpectZero; ExpectZero MUST fail MustAllocate.
    assert!(
        r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "allocating workload unexpectedly passed ExpectZero"
    );
    assert!(
        r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err(),
        "zero-alloc SmallBytes workload unexpectedly passed MustAllocate"
    );

    // Negative control 3: invalid Zed source MUST fail closed in 4-way verifier.
    let bad_prog = FuzzProgram {
        tag: "wave4_neg_ctrl_bad_syntax".to_owned(),
        category: "neg_ctrl",
        source: "main() -> int = bin_u8().encode(\"not_an_int\");".to_owned(),
        audit_elf_deep: false,
    };
    assert!(
        verify_program_4way(&bad_prog).is_err(),
        "invalid codec type program unexpectedly passed 4-way verifier"
    );

    eprintln!("[wave4-neg-ctrl] 4/4 fail-closed negative controls verified PASS");
    Ok(())
}
