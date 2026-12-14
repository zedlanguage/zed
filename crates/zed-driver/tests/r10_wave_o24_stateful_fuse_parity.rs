//! Wave O24 stateful cross-function stream fusion parity & PMU scaling suite:
//! - Verifies `stream_diff(stream_integrate(xs))`, `stream_integrate(stream_diff(xs))`,
//!   3-stage stateful chains (mixed `out` slots), filtering stateful consumers,
//!   empty/singleton/negative inputs, and `f64` stateful chains.
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler symbols, `live_objects() == 0`).
//! - Residual ZIR proof (`0` `ArrayPush` in `sum_all(stream_diff(stream_integrate(xs)))`).
//! - Hardware-PMU `1x -> 8x` (`1024 -> 8192`) `BytesExpectation::ExpectZero` and `MustAllocate`
//!   scaling plus negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, build_aot, compile_source, run_jit, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{FuncId, NodeKind, PrimOp, RegionId, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_STATEFUL_PARITY: &str = r#"
stream_integrate(xs: [int]) -> [int] {
  st = loop i {
    initial .acc = 0;
    initial .out: [int] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    acc' = acc + v;
    out' = out.push(acc');
  };
  st.out
}

stream_diff(xs: [int]) -> [int] {
  st = loop i {
    initial .prev = 0;
    initial .out: [int] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    out' = out.push(v - prev);
    prev' = v;
  };
  st.out
}

stream_scale_shift(xs: [int]) -> [int] {
  st = loop i {
    initial .out: [int] = [];
    initial .prev = 1;
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    out' = out.push(v * 2 + prev);
    prev' = v;
  };
  st.out
}

stream_filter_diff(xs: [int]) -> [int] {
  st = loop i {
    initial .prev = 0;
    initial .out: [int] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    d = v - prev;
    if d >= 0 {
      out' = out.push(d);
    };
    prev' = v;
  };
  st.out
}

stream_integrate_f64(xs: [f64]) -> [f64] {
  st = loop i {
    initial .acc = 0.0;
    initial .out: [f64] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0.0;
    acc' = acc + v;
    out' = out.push(acc');
  };
  st.out
}

stream_diff_f64(xs: [f64]) -> [f64] {
  st = loop i {
    initial .prev = 0.0;
    initial .out: [f64] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0.0;
    out' = out.push(v - prev);
    prev' = v;
  };
  st.out
}

sum_all(xs: [int]) -> int = loop i {
  initial acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + v;
  acc'
};

check_all() -> int {
  xs = [3, -1, 4, 0, -5, 2, 7];
  e: [int] = [];
  ok1 = stream_diff(stream_integrate(xs)) == xs;
  ok2 = stream_integrate(stream_diff(xs)) == xs;
  ok3 = stream_diff(stream_integrate(stream_scale_shift([2, -3, 5]))) == [5, -4, 7];
  ok4 = stream_filter_diff(stream_integrate(xs)) == [3, 4, 0, 2, 7];
  ok5 = stream_diff(stream_integrate(e)) == e && stream_diff(stream_integrate([42])) == [42];
  ok6 = stream_integrate(stream_diff([-17])) == [-17];
  f_out = stream_diff_f64(stream_integrate_f64([1.5, -0.5, 2.25, -3.0]));
  f0 = f_out[0] else #outOfBounds -> 99.0;
  f3 = f_out[3] else #outOfBounds -> 99.0;
  ok7 = f_out.len == 4 && fabs(f0 - 1.5) <= 1.0e-9 && fabs(f3 - (-3.0)) <= 1.0e-9;
  ok8 = sum_all(stream_diff(stream_integrate(xs))) == 10;
  if ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 then 8 else 0
}

main() -> int = check_all();
"#;

const SRC_STATEFUL_BENCH: &str = r#"
make_xs(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push((i mod 19) - 9);
  out'
};

stream_integrate(xs: [int]) -> [int] {
  st = loop i {
    initial .acc = 0;
    initial .out: [int] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    acc' = acc + v;
    out' = out.push(acc');
  };
  st.out
}

stream_diff(xs: [int]) -> [int] {
  st = loop i {
    initial .prev = 0;
    initial .out: [int] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    out' = out.push(v - prev);
    prev' = v;
  };
  st.out
}

sum_all(xs: [int]) -> int = loop i {
  initial acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + v;
  acc'
};

bench_zero_ram_di(xs: [int]) -> int = sum_all(stream_diff(stream_integrate(xs)));
bench_zero_ram_id(xs: [int]) -> int = sum_all(stream_integrate(stream_diff(xs)));
bench_alloc_di(xs: [int]) -> [int] = stream_diff(stream_integrate(xs));
main() -> int = bench_zero_ram_di(make_xs(16));
"#;

fn compile_release(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    Ok(compile_source(
        name,
        src,
        CompileConfig {
            middle_end: MiddleEndLevel::Release,
            ..CompileConfig::default()
        },
    )?)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (unit.interner.resolve(f.name) == Some(name)).then_some(fid))
        .ok_or_else(|| format!("missing function `{name}`").into())
}

fn count_array_pushes(module: &ZirModule, root: RegionId) -> usize {
    let mut stack = vec![root];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Prim(PrimOp::ArrayPush) => count += 1,
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push(a.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                _ => {}
            }
        }
    }
    count
}

#[test]
fn wave_o24_stateful_4way_differential_parity_and_stripped_elf() -> TestRes {
    let unit = compile_release("o24_stateful_parity", SRC_STATEFUL_PARITY)?;
    let me = unit.middle_end.ok_or("missing MiddleEndReport")?;
    assert!(
        me.cross_fn_collections_fused >= 1,
        "expected fusion: {me:?}"
    );

    let pre = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(pre.surface, "8");
    assert_eq!(pre.live_objects, 0);

    let report = verify_differential(
        "o24_stateful_parity",
        SRC_STATEFUL_PARITY,
        &OracleConfig::default(),
    )?;
    assert_eq!(report.kernel_canonical, report.jit_pre_pe_canonical);
    assert_eq!(report.kernel_canonical, report.jit_post_pe_canonical);
    assert_eq!(report.kernel_canonical, report.aot_canonical);
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF too large: {}",
        report.aot_size_bytes
    );

    let aot_path = std::env::temp_dir().join("zedc_o24_stateful_parity_aot");
    let mut bcfg = BuildConfig::new(aot_path.clone());
    bcfg.opt_level = OptLevel::Speed;
    bcfg.strip = true;
    let build = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&build.binary.path)?;
    let _ = fs::remove_file(&build.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;

    Ok(())
}

#[test]
fn wave_o24_stateful_zero_ram_pmu_scaling_and_negative_controls() -> TestRes {
    let unit = compile_release("o24_stateful_bench", SRC_STATEFUL_BENCH)?;
    let res = unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing bench residual")?;
    let f_make = find_func(&unit, "make_xs")?;
    let f_di = find_func(&unit, "bench_zero_ram_di")?;
    let f_id = find_func(&unit, "bench_zero_ram_id")?;
    let f_alloc = find_func(&unit, "bench_alloc_di")?;

    let di_body = res.residual_module.funcs.get(f_di).ok_or("f_di")?.body;
    let id_body = res.residual_module.funcs.get(f_id).ok_or("f_id")?.body;
    assert_eq!(
        count_array_pushes(&res.residual_module, di_body),
        0,
        "sum_all(stream_diff(stream_integrate(xs))) must have 0 ArrayPush"
    );
    assert_eq!(
        count_array_pushes(&res.residual_module, id_body),
        0,
        "sum_all(stream_integrate(stream_diff(xs))) must have 0 ArrayPush"
    );

    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small: usize = 1_024;
    let n_s = OwnedWord::int(small as i64);
    let n_l = OwnedWord::int((small * 8) as i64);
    let xs_s = jit.call_func_owned(f_make, &mut ctx, &[&n_s])?;
    let xs_l = jit.call_func_owned(f_make, &mut ctx, &[&n_l])?;

    for (label, fid) in [
        ("o24_stateful_di_1k_8k", f_di),
        ("o24_stateful_id_1k_8k", f_id),
    ] {
        let warm = jit.call_func_owned(fid, &mut ctx, &[&xs_s])?;
        ctx.heap.release(warm)?;
        let rep = check_scaling(
            label,
            small,
            5,
            |n| n,
            |&n| {
                let arg = if n == small { &xs_s } else { &xs_l };
                let w = jit
                    .call_func_owned(fid, &mut ctx, &[arg])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                black_box(w.as_int().unwrap_or(0))
            },
        )?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
        assert!(rep.work_ratio <= PREFERRED_RATIO, "{label}: {rep:?}");
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
    }

    let rep_alloc = check_scaling(
        "o24_stateful_alloc_di_1k_8k",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &xs_s } else { &xs_l };
            let w = jit
                .call_func_owned(f_alloc, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let _ = ctx.heap.release(w);
            black_box(n)
        },
    )?;
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    let neg_quad = check_scaling(
        "o24_stateful_neg_quadratic",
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
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    ctx.heap.release(xs_s)?;
    ctx.heap.release(xs_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
