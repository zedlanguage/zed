//! Codegen cold-path splitting (`ssa_prim.rs`, `ssa_coll.rs`, `coll_ops.rs`)
//! and inline ASCII `SmallStr` / `SmallBytes` slice fast-path 4-way differential
//! parity (`< 1 MB` stripped AOT ELF) + Core-0 hardware-PMU `1x -> 8x` scaling
//! & fail-closed negative-control suite.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, WorkMetric,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SLICE_PARITY_SRC: &str = r#"
slice_ascii_cases() -> int {
  s = "hello world!";
  a = s.slice(0, 6);
  b = s.slice(3, 10);
  c = s.slice(8, 12);
  d = s.slice(0, 14);
  e = s.slice(-5, 4);
  f = s.slice(6, 99);
  g = s.slice(9, 3);
  h = "".slice(0, 5);
  ok1 = if a == "hello " && b == "lo worl" && c == "rld!" && d == "hello world!" { 1 } else { 0 };
  ok2 = if e == "hell" && f == "world!" && g == "" && h == "" { 1 } else { 0 };
  ok1 * 10 + ok2
}

slice_unicode_and_heap_cases() -> int {
  u = "héllo!";
  u1 = u.slice(0, 2);
  u2 = u.slice(1, 5);
  long_s = "abcdefghijklmnopqrstuvwxyz";
  l1 = long_s.slice(3, 12);
  l2 = long_s.slice(20, 40);
  ok1 = if u1 == "hé" && u2 == "éllo" { 1 } else { 0 };
  ok2 = if l1 == "defghijkl" && l2 == "uvwxyz" { 1 } else { 0 };
  ok1 * 10 + ok2
}

slice_bytes_cases() -> int {
  sb = "hello world!".bytes();
  b1 = sb.slice(0, 5);
  b2 = sb.slice(6, 12);
  b3 = sb.slice(-2, 3);
  b4 = sb.slice(9, 2);
  lb = "abcdefghijklmnopqrstuvwxyz".bytes();
  b5 = lb.slice(4, 10);
  ok1 = if b1.len == 5 && b2.len == 6 && b3.len == 3 && b4.len == 0 { 1 } else { 0 };
  c1 = b1[0] else #_ -> -1;
  c2 = b2[0] else #_ -> -1;
  c5 = b5[0] else #_ -> -1;
  ok2 = if c1 == 104 && c2 == 119 && b5.len == 6 && c5 == 101 { 1 } else { 0 };
  ok1 * 10 + ok2
}

@cryptosafe
slice_cryptosafe_ascii(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  s = "hello world!";
  lo = i mod 5;
  hi = lo + 6;
  sub = s.slice(lo, hi);
  b = sub.byte_at(0) else #_ -> 0;
  acc' = acc + b;
  acc'
};

slice_fast_ascii_loop(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  s = "hello world!";
  lo = i mod 5;
  hi = lo + 6;
  sub = s.slice(lo, hi);
  b = sub.byte_at(0) else #_ -> 0;
  acc' = acc + b;
  acc'
};

slice_fast_bytes_loop(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  bs = "hello world!".bytes();
  lo = i mod 5;
  hi = lo + 6;
  sub = bs.slice(lo, hi);
  b = sub[0] else #_ -> 0;
  acc' = acc + b;
  acc'
};

slice_heap_str_loop(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  s = "abcdefghijklmnopqrstuvwxyz";
  lo = i mod 8;
  hi = lo + 10;
  sub = s.slice(lo, hi);
  b = sub.byte_at(0) else #_ -> 0;
  acc' = acc + b;
  acc'
};

atom_check_cases() -> int {
  x: int | #missing = #missing;
  y: int | #missing = 42;
  a = x else #_ -> 7;
  b = y else #_ -> 9;
  a * 100 + b
}

main() -> int {
  r1 = slice_ascii_cases();
  r2 = slice_unicode_and_heap_cases();
  r3 = slice_bytes_cases();
  r4 = slice_cryptosafe_ascii(16);
  r5 = slice_fast_ascii_loop(16);
  r6 = slice_fast_bytes_loop(16);
  r7 = slice_heap_str_loop(16);
  r8 = atom_check_cases();
  r1 * 10000 + r2 * 100 + r3 + (r4 - r5) + r6 + r7 + r8
}
"#;

fn compile_unit(name: &str, src: &str, me: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: me,
        ..CompileConfig::default()
    };
    let cu = compile_source_with_mode(name, src, cfg, DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn compile_jit(cu: &CompiledUnit, opt_level: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level,
            enable_proof_opts: opt_level == OptLevel::Speed,
            atoms: cu.atoms,
        },
    )?)
}

fn call_i64(
    cu: &CompiledUnit,
    jit: &JitModule,
    name: &str,
    args: &[i64],
) -> Result<i64, Box<dyn Error>> {
    let fid = find_func(cu, name)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned: Vec<OwnedWord> = args.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out = jit.call_func_owned(fid, &mut ctx, &refs)?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "live_objects leak in {name}");
    Ok(val)
}

fn verify_four_way_and_tiny_elf() -> TestRes {
    let oracle_cfg = OracleConfig::default();
    let rep =
        verify_differential_with_mode("slice_parity", SLICE_PARITY_SRC, &oracle_cfg, DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let cu = compile_unit("slice_parity", SLICE_PARITY_SRC, MiddleEndLevel::Release)?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;
    assert_eq!(call_i64(&cu, &jit, "slice_ascii_cases", &[])?, 11);
    assert_eq!(
        call_i64(&cu, &jit, "slice_unicode_and_heap_cases", &[])?,
        11
    );
    assert_eq!(call_i64(&cu, &jit, "slice_bytes_cases", &[])?, 11);
    assert_eq!(
        call_i64(&cu, &jit, "slice_fast_ascii_loop", &[64])?,
        call_i64(&cu, &jit, "slice_cryptosafe_ascii", &[64])?
    );
    assert_eq!(
        call_i64(&cu, &jit, "slice_fast_ascii_loop", &[64])?,
        call_i64(&cu, &jit, "slice_fast_bytes_loop", &[64])?
    );
    assert_eq!(call_i64(&cu, &jit, "atom_check_cases", &[])?, 742);

    // Emit stripped AOT ELF and audit size < 1 MB, 0 debug bytes, 0 RPATHs, 0 compiler symbols.
    let res = cu.residual().ok_or("missing residual")?;
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &AotConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let tmp = std::env::temp_dir().join(format!("zed_str_slice_{}.elf", std::process::id()));
    let _ = fs::remove_file(&tmp);
    let mut link_cfg = LinkConfig::new(&tmp);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&tmp)?;
    assert!(
        (elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} bytes > {MAX_STANDALONE_AOT_BYTES}",
        elf_bytes.len()
    );
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0, "expected 0 debug bytes");
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.contains(denied),
                "leaked compiler symbol {}",
                sym.name
            );
        }
    }
    let out = Command::new(&tmp).output()?;
    let _ = fs::remove_file(&tmp);
    assert!(out.status.success(), "AOT ELF failed: {:?}", out);
    let aot_stdout = String::from_utf8(out.stdout)?.trim().to_string();
    let jit_main = call_i64(&cu, &jit, "main", &[])?;
    assert_eq!(aot_stdout, format!("int:{jit_main}"));
    assert_eq!(aot_stdout, rep.kernel_canonical);
    eprintln!(
        "FOUR_WAY_ELF_AUDIT: size={}B debug=0 rpaths=0 main={jit_main}",
        elf_bytes.len()
    );
    Ok(())
}

fn assert_linear(rep: &zed_benchkit::ScalingReport, bytes: BytesExpectation) -> TestRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes)?;
    eprintln!("PMU_REPORT: {rep:?}");
    Ok(())
}

fn call_i64_bench(
    jit: &JitModule,
    fid: zed_zir::FuncId,
    ctx_cell: &RefCell<RtContext>,
    n: i64,
) -> i64 {
    let mut ctx = ctx_cell.borrow_mut();
    let out_res = jit.call_func_owned(fid, &mut ctx, &[&OwnedWord::int(n)]);
    assert!(out_res.is_ok(), "jit call failed: {:?}", out_res.err());
    let Ok(out) = out_res else { return 0 };
    let val_opt = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int());
    assert!(val_opt.is_some(), "expected int result");
    let rel_res = ctx.heap.release(out);
    assert!(rel_res.is_ok(), "release failed: {:?}", rel_res.err());
    black_box(val_opt.unwrap_or(0))
}

fn verify_pmu_scaling_and_speedup() -> TestRes {
    let cu = compile_unit("slice_pmu", SLICE_PARITY_SRC, MiddleEndLevel::Release)?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;
    let f_ascii = find_func(&cu, "slice_fast_ascii_loop")?;
    let f_bytes = find_func(&cu, "slice_fast_bytes_loop")?;
    let f_slow = find_func(&cu, "slice_cryptosafe_ascii")?;
    let f_heap = find_func(&cu, "slice_heap_str_loop")?;
    let ctx_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    let rep_str = check_scaling(
        "small_ascii_str_slice_loop_zero_alloc",
        512,
        3,
        |n| n as i64,
        |&n| call_i64_bench(&jit, f_ascii, &ctx_cell, n),
    )?;
    assert_linear(&rep_str, BytesExpectation::ExpectZero)?;

    let rep_bytes = check_scaling(
        "small_bytes_slice_loop_zero_alloc",
        512,
        3,
        |n| n as i64,
        |&n| call_i64_bench(&jit, f_bytes, &ctx_cell, n),
    )?;
    assert_linear(&rep_bytes, BytesExpectation::ExpectZero)?;

    // Compare BEFORE (@cryptosafe C-ABI slow path) vs AFTER (inline register fast path) at N=4096.
    let rep_slow = check_scaling(
        "cryptosafe_cabi_str_slice_baseline",
        512,
        3,
        |n| n as i64,
        |&n| call_i64_bench(&jit, f_slow, &ctx_cell, n),
    )?;
    let speedup = rep_slow.work_large as f64 / rep_str.work_large as f64;
    eprintln!(
        "PMU_SPEEDUP: slow_cabi={} insns -> fast_inline={} insns ({speedup:.2}x faster)",
        rep_slow.work_large, rep_str.work_large
    );
    assert!(
        speedup >= 2.0,
        "expected >= 2.0x RetiredInstructions speedup over C-ABI slow path, got {speedup:.2}x"
    );

    let rep_heap = check_scaling(
        "heap_str_slice_loop_alloc",
        128,
        3,
        |n| n as i64,
        |&n| call_i64_bench(&jit, f_heap, &ctx_cell, n),
    )?;
    assert_linear(&rep_heap, BytesExpectation::MustAllocate)?;
    assert_eq!(ctx_cell.borrow().heap.live_objects(), 0);
    Ok(())
}

fn verify_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quadratic_exceeds_cap",
        128,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(quad.is_err(), "quadratic control must fail closed");

    let alloc_neg = check_scaling(
        "neg_alloc_under_expect_zero",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "ExpectZero must reject heap allocation"
    );

    let zero_neg = check_scaling(
        "neg_zero_under_must_allocate",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| black_box(xs.iter().copied().sum::<u64>()),
    )?;
    assert!(
        zero_neg
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "MustAllocate must reject zero-alloc closure"
    );
    Ok(())
}

#[test]
fn perf_ssa_coll_prim_cold_four_way_and_core0_pmu() {
    verify_four_way_and_tiny_elf().expect("4-way parity and tiny ELF");
    verify_pmu_scaling_and_speedup().expect("Core-0 PMU scaling and speedup");
    verify_negative_controls_fail_closed().expect("fail-closed negative controls");
}
