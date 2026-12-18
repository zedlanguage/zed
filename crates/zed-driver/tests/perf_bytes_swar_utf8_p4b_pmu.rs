//! Core-0 Hardware-PMU & 4-Way `< 1 MB` Stripped ELF Parity Suite for Wave P4B:
//! - `ssa_bytes_fast.rs`: hoisted `BytesLen` O(1) register path, inline `SmallBytes` /
//!   `BytesBuf` / `BytesSlice` `BytesGet` + fused `ElseHandle(BytesGet)`, `@cryptosafe` guard.
//! - `ssa_str_fast.rs` + `ssa_str_licm.rs` + `ssa_str_scan.rs`: unboxed `StrByteLen` /
//!   `StrByteAt` fast paths, hoisted `StrByteLen` O(1) register path, zero-spill non-hoisted
//!   fused `ElseHandle(StrByteAt)`, `RopeConcat` flattening, and `@cryptosafe` fail-closed guard.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, SyntaxMode, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_BYTES_STR_PARITY: &str = r#"
bytes_parse_loop(bs: Bytes, reps: int[0..=100000]) -> int = loop r {
  initial .acc = 0;
  while r < reps;
  inner = loop i {
    initial .s = 0;
    while i < bs.len;
    b0 = bs[i] else #outOfBounds -> 0;
    b1 = bs[i + 1] else #outOfBounds -> 0;
    s' = (s + b0 + (b1 * 3)) mod 1000003;
  }.s;
  acc' = (acc + inner) mod 1000003;
}.acc;

str_ascii_scan_loop(s: Utf8String, reps: int[0..=100000]) -> int = loop r {
  initial .acc = 0;
  while r < reps;
  inner = loop i {
    initial .cnt = 0;
    while i < s.byte_len;
    b = s.byte_at(i) else #outOfBounds -> 0;
    cnt' = if b < 128 { cnt + 1 } else { cnt + b };
  }.cnt;
  acc' = (acc + inner) mod 1000003;
}.acc;

str_small_probe(s: Utf8String, idx: int) -> int {
  n = s.byte_len;
  b = s.byte_at(idx) else #outOfBounds -> -1;
  n * 1000 + b
}

@cryptosafe
cs_bytes_and_str(bs: Bytes, s: Utf8String) -> int {
  b0 = bs[0] else #outOfBounds -> 0;
  bl = bs.len;
  s0 = s.byte_at(0) else #outOfBounds -> 0;
  sl = s.byte_len;
  b0 + bl + s0 + sl
}

main() -> int {
  b0 = Bytes();
  b5 = Bytes(10, 20, 30, 40, 50);
  b14 = Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14);
  b15 = Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
  b16 = Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16);
  s0 = "";
  s14 = "0123456789abcd";
  s15 = "0123456789abcde";
  s_utf8 = "café-日本語-🚀";
  r_bytes = bytes_parse_loop(b0, 1)
    + bytes_parse_loop(b5, 2)
    + bytes_parse_loop(b14, 2)
    + bytes_parse_loop(b15, 2)
    + bytes_parse_loop(b16, 2);
  r_str = str_ascii_scan_loop(s0, 1)
    + str_ascii_scan_loop(s14, 2)
    + str_ascii_scan_loop(s15, 2)
    + str_ascii_scan_loop(s_utf8, 2);
  r_probe = str_small_probe(s14, 13) + str_small_probe(s14, -1) + str_small_probe(s14, 14);
  r_cs = cs_bytes_and_str(b14, s14) + cs_bytes_and_str(b15, s15);
  r_bytes + r_str + r_probe + r_cs
}
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

#[test]
fn p4b_4way_parity_small_heap_utf8_oob_and_cryptosafe() -> TestRes {
    let rep = verify_differential_with_mode(
        "perf_bytes_swar_utf8_p4b_4way",
        SRC_BYTES_STR_PARITY,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    eprintln!(
        "[p4b-4way] canonical={} aot_size={} B",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn p4b_core0_pmu_bytes_and_str_hot_loops_1x_to_8x() -> TestRes {
    let rel = compile_at("p4b_rel", SRC_BYTES_STR_PARITY, MiddleEndLevel::Release)?;
    let rel_res = rel.residual().ok_or("missing rel residual")?;
    let jit_rel = JitModule::compile(
        &rel_res.residual_module,
        &rel_res.residual_rc_plan,
        JitConfig {
            atoms: rel.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let off = compile_at("p4b_off", SRC_BYTES_STR_PARITY, MiddleEndLevel::Off)?;
    let off_res = off.residual().ok_or("missing off residual")?;
    let jit_off = JitModule::compile(
        &off_res.residual_module,
        &off_res.residual_rc_plan,
        JitConfig {
            atoms: off.atoms,
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
        },
    )?;

    let f_bytes_rel = find_func(&rel, "bytes_parse_loop")?;
    let f_bytes_off = find_func(&off, "bytes_parse_loop")?;
    let f_str_rel = find_func(&rel, "str_ascii_scan_loop")?;
    let f_str_off = find_func(&off, "str_ascii_scan_loop")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let payload: Vec<u8> = (0u8..=255).cycle().take(512).collect();
    let bs_word = ctx.heap.alloc_bytes_owned(&payload)?;
    let ascii_str = "protobuf_telemetry_payload_key_value_0123456789_".repeat(12);
    let str_word = ctx.heap.alloc_rope_str_owned(&ascii_str)?;

    let small: usize = 32;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );

    // Parity check between Release and --opt off
    let b_rel_v = jit_rel.call_func_owned(f_bytes_rel, &mut ctx, &[&bs_word, &n_s])?;
    let b_off_v = jit_off.call_func_owned(f_bytes_off, &mut ctx, &[&bs_word, &n_s])?;
    assert_eq!(b_rel_v.as_int(), b_off_v.as_int());
    let s_rel_v = jit_rel.call_func_owned(f_str_rel, &mut ctx, &[&str_word, &n_s])?;
    let s_off_v = jit_off.call_func_owned(f_str_off, &mut ctx, &[&str_word, &n_s])?;
    assert_eq!(s_rel_v.as_int(), s_off_v.as_int());
    for w in [b_rel_v, b_off_v, s_rel_v, s_off_v] {
        ctx.heap.release(w)?;
    }

    // 1. Bytes hot loop: Release vs --opt off
    let b_rel = check_scaling(
        "p4b_bytes_parse_rel_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_rel
                .call_func_owned(f_bytes_rel, &mut ctx, &[&bs_word, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let b_off = check_scaling(
        "p4b_bytes_parse_off_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_off
                .call_func_owned(f_bytes_off, &mut ctx, &[&bs_word, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let b_speedup = b_off.work_large as f64 / b_rel.work_large.max(1) as f64;
    eprintln!(
        "[p4b-bytes] metric={:?} rel={}->{} ({:.2}x) off_large={} speedup={:.2}x bytes={}->{}",
        b_rel.metric,
        b_rel.work_small,
        b_rel.work_large,
        b_rel.work_ratio,
        b_off.work_large,
        b_speedup,
        b_rel.bytes_small,
        b_rel.bytes_large,
    );
    b_rel.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(b_rel.work_ratio <= PREFERRED_RATIO);
    b_rel.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. Utf8String ASCII scan hot loop: Release vs --opt off
    let s_rel = check_scaling(
        "p4b_str_ascii_scan_rel_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_rel
                .call_func_owned(f_str_rel, &mut ctx, &[&str_word, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let s_off = check_scaling(
        "p4b_str_ascii_scan_off_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_off
                .call_func_owned(f_str_off, &mut ctx, &[&str_word, arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    let s_speedup = s_off.work_large as f64 / s_rel.work_large.max(1) as f64;
    eprintln!(
        "[p4b-str] metric={:?} rel={}->{} ({:.2}x) off_large={} speedup={:.2}x bytes={}->{}",
        s_rel.metric,
        s_rel.work_small,
        s_rel.work_large,
        s_rel.work_ratio,
        s_off.work_large,
        s_speedup,
        s_rel.bytes_small,
        s_rel.bytes_large,
    );
    s_rel.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(s_rel.work_ratio <= PREFERRED_RATIO);
    s_rel.assert_bytes(BytesExpectation::ExpectZero)?;

    for w in [bs_word, str_word, n_s, n_l] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Fail-closed negative controls: WorkLimitExceeded & UnexpectedAllocation.
    let err_work = check_scaling(
        "p4b_neg_ctrl_quadratic_work",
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
    assert!(matches!(
        err_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let rep_alloc = check_scaling(
        "p4b_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len())
        },
    )?;
    let err_alloc = rep_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(
        err_alloc,
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
