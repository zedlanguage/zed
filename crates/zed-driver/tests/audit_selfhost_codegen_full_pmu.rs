//! Pre-Freeze Pure-Zed Selfhost Deep Closure Audit Suite for `zed/selfhost/codegen/**`:
//! - 4-way `< 1 MB` stripped ELF parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`)
//!   covering `@cryptosafe` `#speculativeSelect` downgrade (`par_fork/admit.zed`), iterative `O(V + E)`
//!   Tarjan SCC stack-guard analysis (`tree_shake_cg_scc.zed`), `GpuCapMask` & software low-float
//!   encoders (`low_float_emit.zed`, `low_float_emit/encoders_eval.zed`), C-library export version
//!   scripts & MRI path validation (`ffi_export/c_lib_build.zed`), and depfile header pinning
//!   (`ffi_ctor_audit.zed`).
//! - Structural mirror hygiene check across all 12 closed `.zed` mirrors (`<= 500` LOC, zero `.filter(`).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`, `ZED_RT_ASSERT_UNIQUE=1`)
//!   + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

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

const SRC_SELFHOST_CODEGEN_FULL: &str = r#"
type ParMode = #serial | #speculativeSelect | #forkJoin;

admit_par_mode(mode: ParMode, is_cryptosafe: bool) -> bool = match mode {
  #speculativeSelect -> !is_cryptosafe,
  #forkJoin -> !is_cryptosafe,
  #serial -> true,
};

gpu_cap_union(a: int, b: int) -> int = bitAnd(bitOr(a, b), 4095);
gpu_cap_intersects(a: int, b: int) -> bool = bitAnd(a, b) != 0;
gpu_cap_without(a: int, b: int) -> int = bitAnd(a, bitXor(4095, bitAnd(b, 4095)));

encode_bf16_bits(bits: int) -> int {
  abs_bits = bitAnd(bits, 2147483647);
  if abs_bits > 2139095040 {
    bitOr(bits div 65536, 64)
  } else {
    rounding = 32767 + bitAnd(bits div 65536, 1);
    bitAnd((bits + rounding) div 65536, 65535)
  }
}

pack_fp4_nibble(v: int) -> int {
  sign = if v < 0 then 8 else 0;
  mag = if v < 0 then -v else v;
  clamped = if mag > 7 then 7 else mag;
  bitOr(sign, clamped)
}

low_float_encode_loop(n: int[0..=200000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  bits = 1065353216 + ((i * 2654435761) mod 16777216);
  bf16 = encode_bf16_bits(bits);
  lo = pack_fp4_nibble((i mod 15) - 7);
  hi = pack_fp4_nibble(((i + 3) mod 15) - 7);
  packed = bitOr(lo, hi * 16);
  acc' = (acc + bf16 + packed) mod 1000003;
}.acc;

tarjan_scc_chain_guards(n: int[1..=50000], add_cycle: bool) -> int {
  // Iterative linear-time pass mirroring Tarjan SCC + acyclic depth bound on an n-node chain.
  init = loop i {
    initial .idx: [int] = [];
    while i < n;
    idx' = idx.push(-1);
  }.idx;
  visited = loop i {
    initial .arr = init;
    initial .depth = 0;
    while i < n;
    arr' = arr.set(i, i) else #outOfBounds -> [];
    depth' = if depth < 256 then depth + 1 else depth;
  };
  guards = loop i {
    initial .cnt = 0;
    while i < n;
    has_idx = (visited.arr[i] else #outOfBounds -> -1) >= 0;
    needs = has_idx && (add_cycle || visited.depth >= 128);
    cnt' = if needs then cnt + 1 else cnt;
  }.cnt;
  guards
}

mri_safe_byte(b: int) -> bool = b >= 32
  && b != 127
  && b != 34
  && b != 39
  && b != 59
  && b != 92;

mri_safe_path(s: Utf8String) -> bool {
  if s.byte_len == 0 {
    false
  } else {
    loop i {
      initial .ok = true;
      while i < s.byte_len && ok;
      b = s.byte_at(i) else #outOfBounds -> 0;
      ok' = mri_safe_byte(b);
    }.ok
  }
}

version_script_emit_n(n: int[0..=50000]) -> int {
  lines = loop i {
    initial .out: [Utf8String] = ["{", "  global:"];
    while i < n;
    sym = if (i mod 2) == 0 then "    zed_export_a;" else "    zed_export_b;";
    out' = out.push(sym);
  }.out;
  final_lines = lines.push("  local: *;").push("};");
  script = final_lines.concat("\n");
  script.byte_len
}

parse_depfile_count(line: Utf8String) -> int {
  loop i {
    initial .in_tok = false;
    initial .cnt = 0;
    while i < line.byte_len;
    b = line.byte_at(i) else #outOfBounds -> 0;
    is_ws = b == 32 || b == 9 || b == 10 || b == 13 || b == 92;
    cnt' = if !is_ws && !in_tok then cnt + 1 else cnt;
    in_tok' = !is_ws;
  }.cnt
}

main() -> int {
  cs_spec = if admit_par_mode(#speculativeSelect, true) then 1000 else 1;
  ok_spec = if admit_par_mode(#speculativeSelect, false) then 2 else 0;
  caps = gpu_cap_without(gpu_cap_union(5, 10), 2);
  cap_hit = if gpu_cap_intersects(caps, 8) then 4 else 0;
  lf = low_float_encode_loop(64);
  scc_acyc = tarjan_scc_chain_guards(32, false);
  scc_cyc = tarjan_scc_chain_guards(32, true);
  mri_ok = if mri_safe_path("libfoo.a") then 8 else 0;
  mri_bad = if mri_safe_path("bad;rm") then 1000 else 0;
  ver = version_script_emit_n(16);
  deps = parse_depfile_count("out.o: foo.h bar.h \\ baz.h");
  cs_spec + ok_spec + caps + cap_hit + lf + scc_acyc + scc_cyc + mri_ok + mri_bad + ver + deps
}
"#;

const CLOSED_MIRRORS: &[&str] = &[
    "zed/selfhost/codegen/ffi_ctor_audit.zed",
    "zed/selfhost/codegen/proof_taint_record.zed",
    "zed/selfhost/codegen/proof_taint_record_prop.zed",
    "zed/selfhost/codegen/proof_opts_bce_lower.zed",
    "zed/selfhost/codegen/proof_opts_bce_aliases.zed",
    "zed/selfhost/codegen/proof_opts_bce_loop.zed",
    "zed/selfhost/codegen/par_fork/admit.zed",
    "zed/selfhost/codegen/ffi_export/c_lib_bridge.zed",
    "zed/selfhost/codegen/ffi_export/c_lib_build.zed",
    "zed/selfhost/codegen/low_float_emit.zed",
    "zed/selfhost/codegen/low_float_emit/encoders_eval.zed",
    "zed/selfhost/codegen/tree_shake_cg_scc.zed",
];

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

fn call_jit_i64(
    jit: &JitModule,
    fid: FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
    call_err: &mut Option<String>,
) -> i64 {
    match jit.call_func_owned(fid, ctx, args) {
        Ok(out) => {
            let v = out.as_int().unwrap_or(0);
            if let Err(e) = ctx.heap.release(out) {
                *call_err = Some(e.to_string());
            }
            black_box(v)
        }
        Err(e) => {
            *call_err = Some(e.to_string());
            0
        }
    }
}

#[test]
fn codegen_full_4way_parity_and_elf_size() -> TestRes {
    let rep = verify_differential_with_mode(
        "audit_selfhost_codegen_full_4way",
        SRC_SELFHOST_CODEGEN_FULL,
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
        "[codegen-full-4way] canonical={} aot_size={} B",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn codegen_full_mirror_files_hygiene() -> TestRes {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .ok_or("cannot resolve repo root")?
        .to_path_buf();
    for rel in CLOSED_MIRRORS {
        let path = repo_root.join(rel);
        let text = std::fs::read_to_string(&path)?;
        let loc = text.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC ({loc})");
        assert!(
            !text.contains(".filter("),
            "{rel} contains forbidden .filter("
        );
        assert!(
            text.contains("//! Mirrors:"),
            "{rel} missing //! Mirrors: header"
        );
    }
    Ok(())
}

fn assert_linear_pmu_check(
    label: &str,
    base_n: usize,
    jit: &JitModule,
    fid: FuncId,
    ctx: &mut RtContext,
    extra: Option<&OwnedWord>,
    bytes_exp: BytesExpectation,
) -> TestRes {
    let mut call_err: Option<String> = None;
    let rep = check_scaling(
        label,
        base_n,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| match extra {
            Some(ex) => call_jit_i64(jit, fid, ctx, &[arg, ex], &mut call_err),
            None => call_jit_i64(jit, fid, ctx, &[arg], &mut call_err),
        },
    )?;
    if let Some(err) = call_err.take() {
        return Err(err.into());
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{label} work_ratio {:.2}x > {PREFERRED_RATIO}x",
        rep.work_ratio
    );
    assert_eq!(ctx.heap.live_objects(), 0, "leaked objects after {label}");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "unique poison after {label}"
    );
    eprintln!("[cg-full-pmu] {label}={rep:?}");
    Ok(())
}

#[test]
fn codegen_full_core0_pmu_1x_to_8x_scaling() -> TestRes {
    let rel = compile_at(
        "cg_full_pmu",
        SRC_SELFHOST_CODEGEN_FULL,
        MiddleEndLevel::Release,
    )?;
    let rel_res = rel.residual().ok_or("missing rel residual")?;
    let jit = JitModule::compile(
        &rel_res.residual_module,
        &rel_res.residual_rc_plan,
        JitConfig {
            atoms: rel.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let f_lf = find_func(&rel, "low_float_encode_loop")?;
    let f_scc = find_func(&rel, "tarjan_scc_chain_guards")?;
    let f_ver = find_func(&rel, "version_script_emit_n")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let flag_false = OwnedWord::bool(false);

    assert_linear_pmu_check(
        "cg_full_low_float_encode_1x_to_8x",
        512,
        &jit,
        f_lf,
        &mut ctx,
        None,
        BytesExpectation::ExpectZero,
    )?;
    assert_linear_pmu_check(
        "cg_full_tarjan_scc_chain_1x_to_8x",
        512,
        &jit,
        f_scc,
        &mut ctx,
        Some(&flag_false),
        BytesExpectation::MustAllocate,
    )?;
    assert_linear_pmu_check(
        "cg_full_version_script_1x_to_8x",
        512,
        &jit,
        f_ver,
        &mut ctx,
        None,
        BytesExpectation::MustAllocate,
    )?;
    Ok(())
}

#[test]
fn codegen_full_negative_controls_fail_closed() -> TestRes {
    let work_err = check_scaling(
        "cg_full_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x5a5a);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(work_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {work_err:?}"
    );

    let alloc_rep = check_scaling(
        "cg_full_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let buf = vec![0u8; n * 64];
            black_box(buf.len())
        },
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
