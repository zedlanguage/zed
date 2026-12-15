//! Wave O24 regression & soundness suite for `cross_fn_fuse` with `for i in 0..<n`
//! comprehension producers, `loop` filter/map/reduce consumers, zipped producers,
//! `ParFold` chains, 4-way differential parity (`< 1 MB` stripped AOT ELF, `0`
//! compiler symbols, `live_objects() == 0`), residual ZIR proof, and hardware-PMU
//! `1x -> 8x` `BytesExpectation::ExpectZero` scaling + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, build_aot, compile_source, inspect_elf64, run_jit,
    verify_differential,
};
use zed_opt::{CrossFnFuseConfig, fuse_cross_function_collections};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{FuncId, NodeKind, PrimOp, RegionId, ZirModule, validate_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_MULTI_CLUSTER_FOR: &str = r#"
produce_seq(n: int) -> [int] = for i in 0..<n { i };

filter_odd(xs: [int]) -> [int] = loop i {
  initial out: [int] = [];
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  if v mod 2 != 0 {
    out' = out.push(v);
  };
  out'
};

map_affine(xs: [int]) -> [int] {
  st = loop i {
    initial .out: [int] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    out' = out.push(v * 3 + 1);
  };
  st.out
}

map_sum_affine(xs: [int]) -> int = loop i {
  initial acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + v * 3 + 1;
  acc'
};

zip_weighted_sum(xs: [int], ys: [int]) -> int {
  lim = if xs.len < ys.len then xs.len else ys.len;
  loop i {
    initial .acc = 0;
    while i < lim;
    a = xs[i] else #outOfBounds -> 0;
    b = ys[i] else #outOfBounds -> 0;
    acc' = acc + a * b;
  }.acc
}

test_case() -> bool {
  fused = map_sum_affine(filter_odd(produce_seq(12)));
  odds = filter_odd(produce_seq(12));
  par_sum = map_affine(odds) >< (+) else #empty -> 0;
  a = map_affine(produce_seq(6));
  dot = zip_weighted_sum(a, odds);
  fused == 114 && par_sum == 114 && dot == 411 && map_sum_affine(filter_odd(produce_seq(0))) == 0
}

main() -> int = if test_case() then 1 else 0;
"#;

const SRC_ZIP_FOR: &str = r#"
produce_seq(n: int) -> [int] = for i in 0..<n { i };
filter_odd(xs: [int]) -> [int] = loop i {
  initial out: [int] = [];
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  if v mod 2 != 0 { out' = out.push(v); };
  out'
};
map_affine(xs: [int]) -> [int] {
  st = loop i {
    initial .out: [int] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    out' = out.push(v * 3 + 1);
  };
  st.out
}
zip_weighted_sum(xs: [int], ys: [int]) -> int {
  lim = if xs.len < ys.len then xs.len else ys.len;
  loop i {
    initial .acc = 0;
    while i < lim;
    a = xs[i] else #outOfBounds -> 0;
    b = ys[i] else #outOfBounds -> 0;
    acc' = acc + a * b;
  }.acc
}
main() -> int {
  odds = filter_odd(produce_seq(12));
  a = map_affine(produce_seq(6));
  zip_weighted_sum(a, odds)
}
"#;

const SRC_FOR_SHAPES: &str = r#"
produce_seq(n: int) -> [int] = for i in 0..<n { i };
produce_scaled(n: int, k: int, bias: int) -> [int] = for i in 0..<n { i * k + bias };
produce_guarded(n: int, m: int) -> [int] = for i in 0..<n where i mod 2 != 0 { i * m };
row_sums(n: int, m: int) -> [int] = for i in 0..<n {
  inner = for j in 0..<m { i * m + j };
  inner >< (+) else #empty -> 0
};
scale_sum(xs: [int], k: int, bias: int) -> int = loop i {
  initial acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + v * k + bias;
  acc'
};
diff_sum(xs: [int]) -> int = loop i {
  initial acc = 0;
  initial prev = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + (v - prev);
  prev' = v;
  acc'
};
zip_dot(xs: [int], ys: [int]) -> int {
  lim = if xs.len < ys.len then xs.len else ys.len;
  loop i {
    initial .acc = 0;
    while i < lim;
    a = xs[i] else #outOfBounds -> 0;
    b = ys[i] else #outOfBounds -> 0;
    acc' = acc + a * b;
  }.acc
}
main() -> int {
  r1 = scale_sum(produce_seq(10), 4, 2);
  r2 = scale_sum(produce_guarded(12, 3), 1, 0);
  r3 = scale_sum(produce_seq(-5), 1, 0) + scale_sum(produce_seq(0), 1, 0);
  r4 = scale_sum(row_sums(4, 3), 1, 0);
  r5 = diff_sum(for i in 0..<7 { i * i });
  r6 = zip_dot(produce_scaled(6, 3, 1), produce_guarded(12, 1));
  r1 + r2 + r3 + r4 + r5 + r6
}
"#;

const SRC_PMU_FOR_FUSE: &str = r#"
produce_seq(n: int) -> [int] = for i in 0..<n { i };
produce_scaled(n: int, k: int, bias: int) -> [int] = for i in 0..<n { i * k + bias };
filter_odd(xs: [int]) -> [int] = loop i {
  initial out: [int] = [];
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  if v mod 2 != 0 { out' = out.push(v); };
  out'
};
map_sum_affine(xs: [int]) -> int = loop i {
  initial acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + v * 3 + 1;
  acc'
};
zip_dot(xs: [int], ys: [int]) -> int {
  lim = if xs.len < ys.len then xs.len else ys.len;
  loop i {
    initial .acc = 0;
    while i < lim;
    a = xs[i] else #outOfBounds -> 0;
    b = ys[i] else #outOfBounds -> 0;
    acc' = acc + a * b;
  }.acc
}
bench_for_filter_sum(n: int) -> int = map_sum_affine(filter_odd(produce_seq(n)));
bench_for_zip_dot(n: int) -> int = zip_dot(produce_scaled(n, 3, 1), produce_scaled(n, 2, 5));
bench_escape_alloc(n: int) -> int {
  xs = produce_seq(n);
  head = xs[0] else #outOfBounds -> 0;
  map_sum_affine(xs) + head
}
main() -> int = bench_for_filter_sum(12);
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(level))?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual module")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing interned symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing residual function `{name}`").into())
}

fn count_array_alloc_ops(module: &ZirModule, root: RegionId) -> (usize, usize) {
    let mut work = vec![root];
    let (mut makes, mut pushes) = (0usize, 0usize);
    while let Some(rid) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Prim(PrimOp::ArrayMake) => makes += 1,
                NodeKind::Prim(PrimOp::ArrayPush) => pushes += 1,
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => work.push(body),
                NodeKind::Gamma { branches } => {
                    work.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    work.push(body);
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        work.push(a.handler);
                    }
                    work.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    (makes, pushes)
}

fn verify_four_way_parity(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let diff = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        diff.kernel_canonical, diff.jit_pre_pe_canonical,
        "{tag}: kernel != pre-PE"
    );
    assert_eq!(
        diff.jit_pre_pe_canonical, diff.jit_post_pe_canonical,
        "{tag}: pre != post PE"
    );
    assert_eq!(
        diff.jit_post_pe_canonical, diff.aot_canonical,
        "{tag}: JIT != AOT"
    );
    assert_eq!(diff.aot_canonical, want_canon, "{tag}: canonical mismatch");
    assert!(
        diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT >= 1 MB ({})",
        diff.aot_size_bytes
    );

    let unit = compile_at(tag, src, MiddleEndLevel::Release)?;
    let zir = &unit.residual().ok_or("missing residual")?.residual_module;
    validate_module(zir)?;
    let jit_run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_run.canonical, want_canon, "{tag}: run_jit");
    assert_eq!(jit_run.live_objects, 0, "{tag}: Perceus RC leak");

    let tmp_bin =
        std::env::temp_dir().join(format!("zed_r10_for_scope_{tag}_{}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&tmp_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0, "{tag}: stripped AOT ELF contains debug");
    Ok(())
}

#[test]
fn for_comprehension_cross_fn_fuse_four_way_parity_and_residual_zir() -> TestRes {
    verify_four_way_parity("zip_for", SRC_ZIP_FOR, "int:411")?;
    verify_four_way_parity("multi_cluster_for", SRC_MULTI_CLUSTER_FOR, "int:1")?;
    verify_four_way_parity("for_shapes", SRC_FOR_SHAPES, "int:821")?;

    // Verify zero intermediate ArrayMake/ArrayPush in fused `for -> filter -> sum` and `for where -> sum`.
    let unit = compile_at("pmu_zir_check", SRC_PMU_FOR_FUSE, MiddleEndLevel::Release)?;
    let zir = &unit.residual().ok_or("missing residual")?.residual_module;
    validate_module(zir)?;
    for fname in ["bench_for_filter_sum", "bench_for_zip_dot"] {
        let fid = find_func(&unit, fname)?;
        let body = zir.funcs.get(fid).ok_or("missing func")?.body;
        let (makes, pushes) = count_array_alloc_ops(zir, body);
        assert_eq!(
            (makes, pushes),
            (0, 0),
            "{fname} should fuse to 0 ArrayMake/ArrayPush, got ({makes}, {pushes})"
        );
    }

    // Also verify standalone `fuse_cross_function_collections` on Off ZIR is validate_module-clean.
    let off = compile_at("multi_off", SRC_MULTI_CLUSTER_FOR, MiddleEndLevel::Off)?;
    let off_zir = &off
        .residual()
        .ok_or("missing off residual")?
        .residual_module;
    let fused =
        fuse_cross_function_collections(off_zir, &off.interner, &CrossFnFuseConfig::release())?;
    validate_module(&fused.module)?;
    assert!(fused.stats.cross_fn_collections_fused >= 3);
    Ok(())
}

#[test]
fn for_comprehension_cross_fn_fuse_hardware_pmu_expect_zero_scaling() -> TestRes {
    let unit = compile_at("for_scope_pmu", SRC_PMU_FOR_FUSE, MiddleEndLevel::Release)?;
    let res = unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing bench residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let f_filter = find_func(&unit, "bench_for_filter_sum")?;
    let f_zip = find_func(&unit, "bench_for_zip_dot")?;
    let f_esc = find_func(&unit, "bench_escape_alloc")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small: usize = 1_024;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );
    for fid in [f_filter, f_zip, f_esc] {
        let warm = jit.call_func_owned(fid, &mut ctx, &[&n_s])?;
        ctx.heap.release(warm)?;
    }

    for (label, fid) in [
        ("for_filter_sum_1k_8k", f_filter),
        ("for_zip_dot_1k_8k", f_zip),
    ] {
        let rep = check_scaling(
            label,
            small,
            3,
            |n| n,
            |&n| {
                let arg = if n == small { &n_s } else { &n_l };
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

    // Negative control #1: escaping `for` producer MUST allocate and MUST fail `ExpectZero`.
    let rep_esc = check_scaling(
        "for_escape_must_alloc",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit
                .call_func_owned(f_esc, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    rep_esc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_esc.assert_bytes(BytesExpectation::ExpectZero).is_err());

    // Negative control #2: O(n^2) workload MUST trip WorkLimitExceeded.
    let neg_quad = check_scaling(
        "for_scope_neg_quadratic",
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
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
