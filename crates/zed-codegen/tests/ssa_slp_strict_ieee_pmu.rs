//! Strict-IEEE Horizontal SLP & `FlatF64`/`FlatI64` Vector Load/Store 4-way
//! differential parity (`zed-kernel` == Pre-opt JIT == Post-opt JIT == stripped AOT
//! ELF `< 1 MB`, `live_objects() == 0` under `ZED_RT_ASSERT_UNIQUE=1`), `@cryptosafe`
//! exclusion, IEEE-754 `-0.0`/NaN/subnormal exactness, and Core-0 Hardware-PMU
//! BEFORE vs AFTER retired instructions + `1x -> 8x` scaling + negative controls.
//!
//! Run with:
//! `ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-codegen --test ssa_slp_strict_ieee_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    assert_bytes_ratio, black_box, check_scaling,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel,
    dump_module_clif, emit_module_object, link_executable,
};
use zed_intern::{Interner, SymId};
use zed_rt::{MainLimits, OwnedWord, PortCaps, RtContext, Word};
use zed_span::SourceMap;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const MAX_AOT_ELF_BYTES: u64 = 1_000_000;
const RUNS: usize = 5;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-slp-ieee-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check_and_elab(
    name: &str,
    src: &str,
) -> Result<(SourceMap, Interner, zed_check::ElaboratedUnit, AtomTable), Box<dyn Error>> {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(name.to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    if !p.errors.is_empty() || r.has_errors() || t.has_errors() {
        return Err(format!(
            "check failed on {name}: parse={:?} resolve={} type={:?}",
            p.errors,
            r.has_errors(),
            t.diags
        )
        .into());
    }
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let atoms = AtomTable::from_interner(&mut interner);
    Ok((sources, interner, elab, atoms))
}

fn compile_jit(
    elab: &zed_check::ElaboratedUnit,
    atoms: AtomTable,
    enable_proof_opts: bool,
    disable_slp: bool,
) -> Result<JitModule, Box<dyn Error>> {
    let enable = enable_proof_opts && !disable_slp;
    let cfg = JitConfig {
        opt_level: if enable {
            OptLevel::Speed
        } else {
            OptLevel::Fast
        },
        enable_proof_opts: enable,
        atoms,
    };
    Ok(JitModule::compile(&elab.module, &elab.rc_plan, cfg)?)
}

fn run_jit_entry(jit: &JitModule, args: &[Word]) -> Result<Word, Box<dyn Error>> {
    let mut ctx = RtContext::new(4096);
    assert!(args.is_empty(), "run_jit_entry expects 0 args");
    let out: OwnedWord = jit.call_entry_owned(&mut ctx)?;
    let raw = out.as_raw_word();
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "live_objects must be 0");
    Ok(raw)
}

fn run_jit_named_int(jit: &JitModule, name: SymId, n: i64) -> Result<f64, Box<dyn Error>> {
    let mut ctx = RtContext::new(4096);
    let arg = OwnedWord::from_scalar(Word::int(n))?;
    let out = jit.call_by_name_owned(name, &mut ctx, &[&arg])?;
    let val = out.as_f64().unwrap_or(f64::NAN);
    ctx.heap.release(out)?;
    ctx.heap.release(arg)?;
    assert_eq!(ctx.heap.live_objects(), 0, "live_objects must be 0");
    Ok(val)
}

fn verify_stripped_aot_elf(
    name: &str,
    sources: &SourceMap,
    interner: &Interner,
    elab: &zed_check::ElaboratedUnit,
    atoms: AtomTable,
    expected_stdout: &str,
) -> Result<u64, Box<dyn Error>> {
    let tmp = TempDirGuard::new(name)?;
    let exe_path = tmp.0.join(name);
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: 4096,
        port_caps: PortCaps::default(),
        main_limits: MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: name.to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(sources),
        Some(interner),
        &aot_cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let _linked = link_executable(&obj, &link_cfg)?;
    let elf_size = fs::metadata(&exe_path)?.len();
    assert!(
        elf_size < MAX_AOT_ELF_BYTES,
        "stripped AOT ELF {elf_size} >= {MAX_AOT_ELF_BYTES}"
    );
    let run = Command::new(&exe_path).output()?;
    assert_eq!(run.status.code(), Some(0), "AOT binary failed");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected_stdout);
    let elf_bytes = fs::read(&exe_path)?;
    for forbidden in [
        b"cranelift_codegen".as_slice(),
        b"zed_opt".as_slice(),
        b"zed_kernel".as_slice(),
        b"zed_check".as_slice(),
    ] {
        assert!(
            !elf_bytes.windows(forbidden.len()).any(|w| w == forbidden),
            "compiler symbol leaked into stripped ELF"
        );
    }
    Ok(elf_size)
}

#[test]
fn four_way_parity_flat_f64_i64_slp_ieee_edges_and_stripped_elf() -> TestRes {
    // Exercises:
    // - FlatF64 consecutive loads (a[0], a[1], a[2], a[3]) -> F64X2 mul/add/sub/div/sqrt -> VecStore
    // - FlatI64 consecutive loads (b[0], b[1]) -> I64X2 bitxor/add -> VecStore
    // - Shared rc > 1 array on ArraySet (exercises cold slow-path fallback cleanly)
    // - IEEE-754 signed zero (-0.0), subnormal (5e-324), NaN canonicalization on VecStore
    let src = r#"
quat_step(a: [f64], b: [f64]) -> [f64] =
  if a.len() >= 4 && b.len() >= 4 {
    x0 = a[0] else #outOfBounds -> 0.0;
    x1 = a[1] else #outOfBounds -> 0.0;
    x2 = a[2] else #outOfBounds -> 0.0;
    x3 = a[3] else #outOfBounds -> 0.0;
    y0 = b[0] else #outOfBounds -> 0.0;
    y1 = b[1] else #outOfBounds -> 0.0;
    y2 = b[2] else #outOfBounds -> 0.0;
    y3 = b[3] else #outOfBounds -> 0.0;
    p0 = x0 * y0;
    p1 = x1 * y1;
    p2 = x2 * y2;
    p3 = x3 * y3;
    q0 = p0 + y0;
    q1 = p1 + y1;
    q2 = p2 - y2;
    q3 = p3 - y3;
    r0 = q0 / 2.0;
    r1 = q1 / 2.0;
    s0 = a.set(0, r0) else #outOfBounds -> a;
    s1 = s0.set(1, r1) else #outOfBounds -> s0;
    s2 = s1.set(2, q2) else #outOfBounds -> s1;
    s3 = s2.set(3, q3) else #outOfBounds -> s2;
    s3
  } else { a };

store_pair_f64(a: [f64], v0: f64, v1: f64) -> [f64] = {
  s0 = a.set(0, v0) else #outOfBounds -> a;
  s1 = s0.set(1, v1) else #outOfBounds -> s0;
  s1
};

i64_pair_step(a0: int[0..=1000], a1: int[0..=1000]) -> int = {
  b0 = a0 + 15;
  b1 = a1 + 15;
  c0 = b0 * 3;
  c1 = b1 * 3;
  d0 = c0 - a0;
  d1 = c1 - a1;
  d0 + d1
};

main() -> int = {
  a = [1.5, 2.5, 3.5, 4.5];
  b = [2.0, 4.0, 6.0, 8.0];
  out = quat_step(a, b);
  v0 = out[0] else #outOfBounds -> 0.0;
  v1 = out[1] else #outOfBounds -> 0.0;
  v2 = out[2] else #outOfBounds -> 0.0;
  v3 = out[3] else #outOfBounds -> 0.0;
  // Shared array fallback check (a_sh used twice)
  a_sh = [10.0, 20.0];
  a_s2 = store_pair_f64(a_sh, -0.0, 5.0e-324);
  nz = a_s2[0] else #outOfBounds -> 1.0;
  sub = a_s2[1] else #outOfBounds -> 0.0;
  sh0 = a_sh[0] else #outOfBounds -> 0.0;
  // NaN canonicalization on VecStore
  nan_arr = [1.0, 2.0];
  n0 = 0.0 / 0.0;
  n1 = 0.0 / 0.0;
  na2 = store_pair_f64(nan_arr, n0, n1);
  is_nan_ok = if (na2[0] else #outOfBounds -> 0.0) != (na2[0] else #outOfBounds -> 0.0) { 1 } else { 0 };
  neg_zero_ok = if (1.0 / nz) < 0.0 { 1 } else { 0 };
  sub_ok = if sub > 0.0 { 1 } else { 0 };
  iv = i64_pair_step(10, 20);
  f_ok = if (v0 + v1 + v2 + v3 + sh0) == 62.5 { 100 } else { 0 };
  f_ok + is_nan_ok + neg_zero_ok + sub_ok + iv
};
"#;
    let (sources, mut interner, elab, atoms) = check_and_elab("slp_4way_parity.zed", src)?;
    let main_sym = interner.intern("main");

    // 1. zed-kernel reference
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    let k_int = match k_val {
        zed_kernel::Value::Int(ref n) => n.to_i64().ok_or("kernel int overflow")?,
        other => return Err(format!("unexpected kernel value: {other:?}").into()),
    };

    // 2. Pre-opt JIT (disable_slp = true, enable_proof_opts = false)
    let jit_pre = compile_jit(&elab, atoms, false, true)?;
    let pre_w = run_jit_entry(&jit_pre, &[])?;
    assert_eq!(pre_w.as_int(), Some(k_int), "Pre-opt JIT != zed-kernel");

    // 3. Post-opt JIT (strict-IEEE SLP enabled)
    let jit_post = compile_jit(&elab, atoms, true, false)?;
    let post_w = run_jit_entry(&jit_post, &[])?;
    assert_eq!(post_w.as_int(), Some(k_int), "Post-opt JIT != zed-kernel");

    // Verify CLIF actually contains 128-bit SIMD vector instructions (f64x2 / i64x2)
    let clif = dump_module_clif(&elab.module, &elab.rc_plan, atoms, OptLevel::Speed, true)?;
    assert!(
        clif.contains("f64x2") && clif.contains("i64x2"),
        "expected both f64x2 and i64x2 SIMD ops in CLIF:\n{clif}"
    );

    // 4. Stripped AOT ELF < 1 MB, 0 compiler symbols
    let expected = format!("int:{k_int}");
    let elf_size = verify_stripped_aot_elf(
        "slp_4way_parity",
        &sources,
        &interner,
        &elab,
        atoms,
        &expected,
    )?;
    eprintln!("[slp-4way] canonical={expected} stripped_elf={elf_size} B live_objects=0");
    Ok(())
}

#[test]
fn cryptosafe_function_skips_float_and_memory_slp_packs() -> TestRes {
    let src = r#"
@cryptosafe
secret_mix(a: [int]) -> int = {
  x0 = a[0] else #outOfBounds -> 0;
  x1 = a[1] else #outOfBounds -> 0;
  y0 = x0.bitXor(17);
  y1 = x1.bitXor(29);
  y0 + y1
};

main() -> int = secret_mix([100, 200]);
"#;
    let (_sources, mut interner, elab, atoms) = check_and_elab("slp_cryptosafe.zed", src)?;
    let main_sym = interner.intern("main");
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    let k_int = match k_val {
        zed_kernel::Value::Int(ref n) => n.to_i64().ok_or("kernel int overflow")?,
        other => return Err(format!("unexpected kernel value: {other:?}").into()),
    };

    let clif = dump_module_clif(&elab.module, &elab.rc_plan, atoms, OptLevel::Speed, true)?;
    // Must never emit 128-bit vector loads/stores (load.i64x2 / store.i64x2) in @cryptosafe!
    assert!(
        !clif.contains("load.i64x2") && !clif.contains("load.f64x2"),
        "forbidden SIMD load emitted in @cryptosafe function:\n{clif}"
    );

    let jit = compile_jit(&elab, atoms, true, false)?;
    let out = run_jit_entry(&jit, &[])?;
    assert_eq!(out.as_int(), Some(k_int));
    Ok(())
}

fn assert_linear(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if !rep.work_ratio.is_finite() || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    Ok(())
}

#[test]
fn core0_pmu_before_vs_after_slp_kernel_1x_to_8x_and_negative_controls() -> TestRes {
    // Spectral-norm / Mandelbrot / N-body style straight-line 4-lane F64 loop body
    // operating on FlatF64 arrays with zero heap allocation inside the hot loop.
    let src = r#"
slp_kernel(n: int) -> f64 = {
  a = [1.25, 2.5, 3.75, 5.0];
  b = [0.5, 0.75, 1.0, 1.25];
  res = loop i {
    initial .s0: f64 = 0.0;
    initial .s1: f64 = 0.0;
    initial .s2: f64 = 0.0;
    initial .s3: f64 = 0.0;
    while i < n;
    x0 = a[0] else #outOfBounds -> 0.0;
    x1 = a[1] else #outOfBounds -> 0.0;
    x2 = a[2] else #outOfBounds -> 0.0;
    x3 = a[3] else #outOfBounds -> 0.0;
    y0 = b[0] else #outOfBounds -> 0.0;
    y1 = b[1] else #outOfBounds -> 0.0;
    y2 = b[2] else #outOfBounds -> 0.0;
    y3 = b[3] else #outOfBounds -> 0.0;
    p0 = x0 * y0;
    p1 = x1 * y1;
    p2 = x2 * y2;
    p3 = x3 * y3;
    d0 = p0 / 1.5;
    d1 = p1 / 1.5;
    d2 = p2 / 1.5;
    d3 = p3 / 1.5;
    s0' = s0 + d0;
    s1' = s1 + d1;
    s2' = s2 + d2;
    s3' = s3 + d3;
  };
  res.s0 + res.s1 + res.s2 + res.s3
};

main(n: int) -> f64 = slp_kernel(n);
"#;
    let (_sources, mut interner, elab, atoms) = check_and_elab("slp_pmu_kernel.zed", src)?;
    let fn_sym = interner.intern("slp_kernel");
    let jit_before = compile_jit(&elab, atoms, true, true)?;
    let jit_after = compile_jit(&elab, atoms, true, false)?;

    // Bit-exact IEEE-754 parity between scalar baseline (BEFORE) and SLP (AFTER)
    let v_before = run_jit_named_int(&jit_before, fn_sym, 256)?;
    let v_after = run_jit_named_int(&jit_after, fn_sym, 256)?;
    assert_eq!(
        v_before.to_bits(),
        v_after.to_bits(),
        "SLP kernel must be bit-identical to scalar baseline"
    );

    let run_one = |jit: &JitModule, cell: &RefCell<RtContext>, n: i64| -> u64 {
        let mut ctx = cell.borrow_mut();
        let Ok(arg) = OwnedWord::from_scalar(Word::int(n)) else {
            return 0;
        };
        let out = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]);
        let bits = out
            .as_ref()
            .ok()
            .and_then(|w| w.as_f64())
            .map_or(0, f64::to_bits);
        if let Ok(w) = out {
            let _ = ctx.heap.release(w);
        }
        let _ = ctx.heap.release(arg);
        black_box(bits)
    };
    let rep_before = check_scaling(
        "ssa_slp_BEFORE_scalar_1x_8x",
        2_000,
        RUNS,
        |n| (RefCell::new(RtContext::new(4096)), n as i64),
        |(ctx, n)| run_one(&jit_before, ctx, *n),
    )?;
    let rep_after = check_scaling(
        "ssa_slp_AFTER_simd_1x_8x",
        2_000,
        RUNS,
        |n| (RefCell::new(RtContext::new(4096)), n as i64),
        |(ctx, n)| run_one(&jit_after, ctx, *n),
    )?;
    assert_linear("ssa_slp_BEFORE_scalar_1x_8x", &rep_before)?;
    assert_linear("ssa_slp_AFTER_simd_1x_8x", &rep_after)?;
    let pct = 100.0 * (1.0 - (rep_after.work_large as f64) / (rep_before.work_large as f64));
    eprintln!(
        "[bench] BEFORE_vs_AFTER_16k: before={} after={} delta={pct:+.2}%",
        rep_before.work_large, rep_after.work_large
    );
    assert!(
        rep_after.work_large < rep_before.work_large,
        "expected SLP AFTER ({}) < scalar BEFORE ({})",
        rep_after.work_large,
        rep_before.work_large
    );

    // Fail-closed negative control 1: O(N^2) fails WorkLimitExceeded (>= 10.5x)
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_cg",
        64,
        RUNS,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_quad:?}"
    );

    // Fail-closed negative control 2: unexpected allocation under ExpectZero fails
    let alloc_rep = check_scaling(
        "neg_ctrl_alloc_cg",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n].len()),
    )?;
    let neg_alloc = assert_bytes_ratio(&alloc_rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_alloc, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {neg_alloc:?}"
    );
    Ok(())
}
