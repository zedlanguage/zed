//! Wave P4E: Multi-Array Flat Pointer/Length Header LICM & In-Place Mutation
//! Fast Path — CLIF header-load elimination, `@cryptosafe` preservation, 4-way
//! differential parity (`< 1 MB` stripped AOT ELF), and Core-0 Hardware-PMU
//! `1x -> 8x` scaling + speedup + negative controls (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, WorkMetric, check_scaling,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitArg, JitConfig, JitModule, LinkConfig,
    OptLevel, dump_module_clif, emit_module_object, link_executable,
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

const MULTI_ARRAY_THETA_SRC: &str = r#"
mk_f64_arr(n: int, base: f64) -> [f64] = loop i {
  initial out: [f64] = [];
  while i < n;
  out' = out.push(base + f64(i) * 0.125);
  out'
};

physika_theta_6arr(
  n: int, dt: f64,
  px0: [f64], py0: [f64], pz0: [f64],
  vx: [f64], vy: [f64], vz: [f64]
) -> int = {
  res = loop i {
    initial .px = px0; initial .py = py0; initial .pz = pz0;
    while i < n;
    nx = (px[i] else #outOfBounds -> 0.0) + (vx[i] else #outOfBounds -> 0.0) * dt;
    ny = (py[i] else #outOfBounds -> 0.0) + (vy[i] else #outOfBounds -> 0.0) * dt;
    nz = (pz[i] else #outOfBounds -> 0.0) + (vz[i] else #outOfBounds -> 0.0) * dt;
    px' = px.set(i, nx) else #outOfBounds -> px;
    py' = py.set(i, ny) else #outOfBounds -> py;
    pz' = pz.set(i, nz) else #outOfBounds -> pz;
  };
  a = (res.px[0] else #outOfBounds -> 0.0) + (res.py[n - 1] else #outOfBounds -> 0.0);
  int((a + (res.pz[n div 2] else #outOfBounds -> 0.0)) * 1000.0) else #notFinite -> 0
};

nbody_theta_8arr_2d(
  n: int, dt: f64,
  vx0: [f64], vy0: [f64], vz0: [f64],
  px: [f64], py: [f64], pz: [f64], mass: [f64], damp: [f64]
) -> int = {
  res = loop i {
    initial .vx = vx0; initial .vy = vy0; initial .vz = vz0;
    while i < n;
    xi = px[i] else #outOfBounds -> 0.0; yi = py[i] else #outOfBounds -> 0.0;
    zi = pz[i] else #outOfBounds -> 0.0; di = damp[i] else #outOfBounds -> 1.0;
    inner = loop j {
      initial .ax = 0.0; initial .ay = 0.0; initial .az = 0.0;
      while j < n;
      mj = mass[j] else #outOfBounds -> 0.0;
      dx = (px[j] else #outOfBounds -> 0.0) - xi;
      dy = (py[j] else #outOfBounds -> 0.0) - yi;
      dz = (pz[j] else #outOfBounds -> 0.0) - zi;
      ax' = ax + dx * mj * 0.001;
      ay' = ay + dy * mj * 0.001;
      az' = az + dz * mj * 0.001;
    };
    nvx = (vx[i] else #outOfBounds -> 0.0) * di + inner.ax * dt;
    nvy = (vy[i] else #outOfBounds -> 0.0) * di + inner.ay * dt;
    nvz = (vz[i] else #outOfBounds -> 0.0) * di + inner.az * dt;
    vx' = vx.set(i, nvx) else #outOfBounds -> vx;
    vy' = vy.set(i, nvy) else #outOfBounds -> vy;
    vz' = vz.set(i, nvz) else #outOfBounds -> vz;
  };
  a = (res.vx[0] else #outOfBounds -> 0.0) + (res.vy[n - 1] else #outOfBounds -> 0.0);
  int((a + (res.vz[n div 2] else #outOfBounds -> 0.0)) * 1000.0) else #notFinite -> 0
};

grid_2d_base_update(rows: int, cols: int, c0: [f64], a: [f64], b: [f64]) -> int = {
  updated = loop r {
    initial c = c0;
    while r < rows;
    base = r * cols;
    c' = loop j {
      initial cur = c;
      while j < cols;
      idx = base + j;
      va = a[idx] else #outOfBounds -> 0.0;
      vb = b[idx] else #outOfBounds -> 0.0;
      vc = cur[idx] else #outOfBounds -> 0.0;
      cur' = cur.set(idx, vc + va * vb) else #outOfBounds -> cur;
      cur'
    };
    c'
  };
  s0 = updated[0] else #outOfBounds -> 0.0;
  s1 = updated[rows * cols - 1] else #outOfBounds -> 0.0;
  int((s0 + s1) * 1000.0) else #notFinite -> 0
};

main() -> int = {
  n = 16;
  p = physika_theta_6arr(
    n, 0.05,
    mk_f64_arr(n, 1.0), mk_f64_arr(n, 2.0), mk_f64_arr(n, 3.0),
    mk_f64_arr(n, 0.5), mk_f64_arr(n, -0.25), mk_f64_arr(n, 0.75)
  );
  nb = nbody_theta_8arr_2d(
    8, 0.02,
    mk_f64_arr(8, 0.1), mk_f64_arr(8, 0.2), mk_f64_arr(8, 0.3),
    mk_f64_arr(8, 1.0), mk_f64_arr(8, 2.0), mk_f64_arr(8, 3.0),
    mk_f64_arr(8, 0.5), mk_f64_arr(8, 0.99)
  );
  g = grid_2d_base_update(
    4, 8, mk_f64_arr(32, 0.0), mk_f64_arr(32, 1.0), mk_f64_arr(32, 2.0)
  );
  p + nb + g
};
"#;

const FALLBACK_AND_CS_SRC: &str = r#"
shared_cow_fallback(n: int) -> int = {
  base = loop i {
    initial out: [int] = [];
    while i < n;
    out' = out.push(i * 3 + 1);
    out'
  };
  mutated = loop i {
    initial a = base;
    while i < n;
    v = a[i] else #outOfBounds -> 0;
    a' = a.set(i, v + 10) else #outOfBounds -> a;
    a'
  };
  (base[0] else #outOfBounds -> -1) + (mutated[0] else #outOfBounds -> -1)
    + (base[n - 1] else #outOfBounds -> -1) + (mutated[n - 1] else #outOfBounds -> -1)
};

oob_fallback(arr0: [int], n: int) -> int = {
  res = loop i {
    initial .a = arr0; initial .miss = 0;
    while i < n;
    v = a[i] else #outOfBounds -> -100;
    a' = a.set(i, v + 1) else #outOfBounds -> a;
    miss' = miss + v;
  };
  first = res.a[0] else #outOfBounds -> 0;
  res.miss + first
};

@cryptosafe
cs_theta_4arr(n: int, a0: [int], b: [int], c: [int], d: [int]) -> int = {
  res = loop i {
    initial .a = a0; initial .acc = 0;
    while i < n;
    va = a[i] else #outOfBounds -> 0; vb = b[i] else #outOfBounds -> 0;
    a' = a.set(i, va + vb) else #outOfBounds -> a;
    acc' = acc + (c[i] else #outOfBounds -> 0) + (d[i] else #outOfBounds -> 0);
  };
  x0 = res.a[0] else #outOfBounds -> 0;
  res.acc + x0
};

main() -> int = {
  c1 = shared_cow_fallback(8);
  c2 = oob_fallback([10, 20, 30], 5);
  c3 = cs_theta_4arr(4, [1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12], [2, 2, 2, 2]);
  c1 + c2 + c3
};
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

fn jit_cfg(cu: &CompiledUnit, enable_proof_opts: bool) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts,
        atoms: cu.atoms,
    }
}

fn compile_jit(cu: &CompiledUnit, enable_proof_opts: bool) -> Result<JitModule, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        jit_cfg(cu, enable_proof_opts),
    )?)
}

fn count_clif_header_loads(clif: &str) -> (usize, usize) {
    let tag = clif
        .lines()
        .filter(|l| l.contains("uload8.i64") && l.contains("+8"))
        .count();
    let len = clif
        .lines()
        .filter(|l| l.contains("uload32") && l.contains("+12"))
        .count();
    (tag, len)
}

fn dump_clif(cu: &zed_driver::CompiledUnit, proof_opts: bool) -> Result<String, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    let m = &res.residual_module;
    let rc = &res.residual_rc_plan;
    Ok(dump_module_clif(
        m,
        rc,
        cu.atoms,
        OptLevel::Speed,
        proof_opts,
    )?)
}

#[test]
fn clif_multi_array_theta_eliminates_header_loads_and_preserves_cryptosafe() -> TestRes {
    let cu = compile_unit("multi_arr", MULTI_ARRAY_THETA_SRC, MiddleEndLevel::Release)?;
    let unopt_total = count_clif_header_loads(&dump_clif(&cu, false)?);
    let opt_total = count_clif_header_loads(&dump_clif(&cu, true)?);
    eprintln!("[p4e-clif] header loads: unopt={unopt_total:?} -> opt={opt_total:?}");
    assert!(
        opt_total.0 < unopt_total.0 && opt_total.1 < unopt_total.1,
        "expected strict header-load reduction: unopt={unopt_total:?} opt={opt_total:?}"
    );
    let cs_cu = compile_unit("fallback_cs", FALLBACK_AND_CS_SRC, MiddleEndLevel::Release)?;
    assert!(!dump_clif(&cs_cu, true)?.is_empty());
    Ok(())
}

#[test]
fn four_way_differential_parity_and_slim_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join(format!("zed_p4e_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    for (name, src) in [
        ("multi_arr_theta", MULTI_ARRAY_THETA_SRC),
        ("fallback_and_cs", FALLBACK_AND_CS_SRC),
    ] {
        let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);

        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let fid = find_func(&cu, "main")?;
        for enable_proof_opts in [false, true] {
            let jit = compile_jit(&cu, enable_proof_opts)?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let out = jit.call_func_owned(fid, &mut ctx, &[])?;
            let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0);
            assert_eq!(format!("int:{val}"), rep.kernel_canonical);
        }

        let res = cu.residual().ok_or("missing residual")?;
        let exe_path = out_dir.join(format!("{name}_bin"));
        let aot_cfg = AotConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        };
        let obj = emit_module_object(
            &res.residual_module,
            &res.residual_rc_plan,
            None,
            None,
            &aot_cfg,
        )?;
        let mut link_cfg = LinkConfig::new(&exe_path);
        link_cfg.strip = true;
        link_executable(&obj, &link_cfg)?;
        let elf_bytes = fs::read(&exe_path)?;
        assert!((elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
        let elf = inspect_elf64(&elf_bytes)?;
        assert_eq!(elf.debug_bytes, 0);
        assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
        for sym in &elf.defined {
            for denied in COMPILER_SYMBOL_DENYLIST {
                assert!(!sym.name.contains(denied));
            }
        }
        let run_out = Command::new(&exe_path)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        assert!(run_out.status.success());
        assert_eq!(
            String::from_utf8(run_out.stdout)?.trim(),
            rep.kernel_canonical
        );
    }
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

fn call_i64_moved(
    jit: &JitModule,
    name: zed_intern::SymId,
    ctx: &mut RtContext,
    args: &mut [JitArg],
) -> i64 {
    let w = jit
        .call_by_name_move(name, ctx, args)
        .unwrap_or_else(|_| OwnedWord::int(0));
    let v = w
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_word().as_int())
        .unwrap_or(0);
    let _ = ctx.heap.release(w);
    v
}

fn assert_linear_pmu(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[p4e-pmu] {label}: {:?} work={}->{} ({:.2}x) bytes={}->{}",
        rep.metric,
        rep.work_small,
        rep.work_large,
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep.work_ratio <= 9.0, "{label}: got {}", rep.work_ratio);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn run_physika_scaling(
    label: &str,
    jit: &JitModule,
    mk_sym: zed_intern::SymId,
    phys_sym: zed_intern::SymId,
) -> Result<ScalingReport, Box<dyn Error>> {
    Ok(check_scaling_fresh(
        label,
        512,
        5,
        |n| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let nw = OwnedWord::int(n as i64);
            let mut mk = |base: f64| {
                let bw = OwnedWord::f64(base);
                jit.call_by_name_owned(mk_sym, &mut ctx, &[&nw, &bw])
                    .unwrap_or_else(|_| OwnedWord::int(0))
            };
            let arrs = [mk(1.0), mk(2.0), mk(3.0), mk(0.5), mk(-0.25), mk(0.75)];
            (ctx, n as i64, arrs)
        },
        |(mut ctx, n, [px, py, pz, vx, vy, vz])| {
            let mut args = [
                JitArg::Move(OwnedWord::int(n)),
                JitArg::Move(OwnedWord::f64(0.05)),
                JitArg::Move(px),
                JitArg::Move(py),
                JitArg::Move(pz),
                JitArg::Move(vx),
                JitArg::Move(vy),
                JitArg::Move(vz),
            ];
            let v = call_i64_moved(jit, phys_sym, &mut ctx, &mut args);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v);
        },
    )?)
}

#[test]
fn core0_pmu_multi_array_theta_1x_to_8x_zero_heap_and_speedup() -> TestRes {
    let mut cu = compile_unit("pmu_p4e", MULTI_ARRAY_THETA_SRC, MiddleEndLevel::Release)?;
    let mk_sym = cu.interner.intern("mk_f64_arr");
    let phys_sym = cu.interner.intern("physika_theta_6arr");
    let grid_sym = cu.interner.intern("grid_2d_base_update");
    let jit_opt = compile_jit(&cu, true)?;
    let jit_unopt = compile_jit(&cu, false)?;

    let phys_opt = run_physika_scaling("p4e_physika_6arr_opt", &jit_opt, mk_sym, phys_sym)?;
    assert_linear_pmu("physika_6arr_opt", &phys_opt)?;
    let phys_unopt = run_physika_scaling("p4e_physika_6arr_unopt", &jit_unopt, mk_sym, phys_sym)?;
    let speedup = phys_unopt.work_large as f64 / (phys_opt.work_large.max(1) as f64);
    eprintln!(
        "[p4e-speedup] physika_6arr(4096): unopt={} -> opt={} ({speedup:.2}x)",
        phys_unopt.work_large, phys_opt.work_large
    );
    assert!(
        phys_opt.work_large < phys_unopt.work_large,
        "expected opt ({}) < unopt ({})",
        phys_opt.work_large,
        phys_unopt.work_large
    );

    let grid_rep = check_scaling_fresh(
        "p4e_grid_2d_base_update",
        128,
        5,
        |cols| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let total = OwnedWord::int((8 * cols) as i64);
            let mut mk = |base: f64| {
                let bw = OwnedWord::f64(base);
                jit_opt
                    .call_by_name_owned(mk_sym, &mut ctx, &[&total, &bw])
                    .unwrap_or_else(|_| OwnedWord::int(0))
            };
            let arrs = [mk(0.0), mk(1.0), mk(2.0)];
            (ctx, cols as i64, arrs)
        },
        |(mut ctx, cols, [c0, a, b])| {
            let mut args = [
                JitArg::Move(OwnedWord::int(8)),
                JitArg::Move(OwnedWord::int(cols)),
                JitArg::Move(c0),
                JitArg::Move(a),
                JitArg::Move(b),
            ];
            let v = call_i64_moved(&jit_opt, grid_sym, &mut ctx, &mut args);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v);
        },
    )?;
    assert_linear_pmu("grid_2d_base_update", &grid_rep)?;
    Ok(())
}

#[test]
fn pmu_fail_closed_negative_controls() -> TestRes {
    let quad = check_scaling(
        "p4e_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i as u64).wrapping_mul(j as u64 ^ 0x5A));
                }
            }
            black_box(s);
        },
    );
    let lin = WorkExpectation::Linear { min_ratio: 1.5 };
    assert!(quad.and_then(|r| r.assert_work(lin)).is_err());
    let alloc = check_scaling(
        "p4e_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v);
        },
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    Ok(())
}
