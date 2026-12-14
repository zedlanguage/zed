//! Wave O24 end-to-end verification suite:
//! - Inter-procedural producer-consumer collection deforestation & stream consumer hoisting
//!   (`consume(produce(xs))`, 3-stage `sum_all(keep_even(scale_up(xs)))`, range generator
//!   `sum_all(gen_squares(n))`, and horizontal `sum_all(p) + max_all(p)`),
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler symbols, `live_objects() == 0`) including selfhost `opt.cross_fn_fuse`,
//! - Residual ZIR proof (`0` `ArrayPush` / `ArrayMake` in fused callers),
//! - Fail-closed negative controls (escaping intermediate, `@cryptosafe`, recursion, `Debug`/`Off`),
//! - Hardware-PMU `1x -> 8x` (`1024 -> 8192`) `BytesExpectation::ExpectZero` (`0 B` RAM!) scaling.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared selfhost workspace staging helper")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod selfhost_helpers;

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::middle_end::optimize_residual;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, build_aot, compile_source, inspect_elf64, run_jit,
    verify_differential,
};
use zed_opt::{CrossFnFuseConfig, fuse_cross_function_collections};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{FuncId, NodeKind, PrimOp, RegionId, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_2STAGE: &str = r#"
produce(xs: [int]) -> [int] = for x in xs { x * 2 + 1 };
consume(zs: [int]) -> int =
  loop i { initial acc: int = 0; while i < zs.len; acc' = acc + (zs[i] else #outOfBounds -> 0); acc' };
pipeline_2stage(xs: [int]) -> int = consume(produce(xs));
main() -> int = pipeline_2stage([1, 2, 3, 4, 5]);
"#;

const SRC_3STAGE: &str = r#"
scale_up(xs: [int]) -> [int] = for x in xs { x * 3 + 1 };
keep_even(ys: [int]) -> [int] = for y in ys where y mod 2 == 0 { y };
sum_all(zs: [int]) -> int =
  loop i { initial acc: int = 0; while i < zs.len; acc' = acc + (zs[i] else #outOfBounds -> 0); acc' };
pipeline_3stage(xs: [int]) -> int = sum_all(keep_even(scale_up(xs)));
main() -> int = pipeline_3stage([1, 2, 3, 4, 5, 6]);
"#;

const SRC_RANGE: &str = r#"
gen_squares(n: int) -> [int] =
  loop i { initial out: [int] = []; while i < n; out' = out.push(i * i); out' };
sum_all(zs: [int]) -> int =
  loop i { initial acc: int = 0; while i < zs.len; acc' = acc + (zs[i] else #outOfBounds -> 0); acc' };
pipeline_range(n: int) -> int = sum_all(gen_squares(n));
main() -> int = pipeline_range(8);
"#;

const SRC_HORIZ: &str = r#"
produce(xs: [int]) -> [int] = for x in xs { x * 2 + 3 };
sum_all(zs: [int]) -> int =
  loop i { initial acc: int = 0; while i < zs.len; acc' = acc + (zs[i] else #outOfBounds -> 0); acc' };
max_all(zs: [int]) -> int = loop i {
  initial best: int = 0;
  while i < zs.len;
  v = zs[i] else #outOfBounds -> 0;
  best' = if v > best then v else best;
  best'
};
pipeline_horiz(xs: [int]) -> int { p = produce(xs); sum_all(p) + max_all(p) }
main() -> int = pipeline_horiz([1, 4, 2, 7, 3]);
"#;

const SRC_BENCH_ALL: &str = r#"
make_xs(n: int) -> [int] =
  loop i { initial out: [int] = []; while i < n; out' = out.push((i mod 19) + 1); out' };
produce(xs: [int]) -> [int] = for x in xs { x * 2 + 1 };
scale_up(xs: [int]) -> [int] = for x in xs { x * 3 + 1 };
keep_even(ys: [int]) -> [int] = for y in ys where y mod 2 == 0 { y };
gen_squares(n: int) -> [int] =
  loop i { initial out: [int] = []; while i < n; out' = out.push((i mod 31) * (i mod 31)); out' };
consume(zs: [int]) -> int =
  loop i { initial acc: int = 0; while i < zs.len; acc' = acc + (zs[i] else #outOfBounds -> 0); acc' };
bench_2stage(xs: [int]) -> int = consume(produce(xs));
bench_3stage(xs: [int]) -> int = consume(keep_even(scale_up(xs)));
bench_range(n: int) -> int = consume(gen_squares(n));
bench_escape_alloc(xs: [int]) -> int {
  p = produce(xs);
  head = p[0] else #outOfBounds -> 0;
  consume(p) + head
}
main() -> int = bench_range(16);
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

fn count_array_alloc_ops_in_func(module: &ZirModule, root: RegionId) -> (usize, usize) {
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

fn assert_4way_and_zero_intermediate(
    tag: &str,
    src: &str,
    pipeline_fn: &str,
    want_canon: &str,
    min_eliminated: usize,
) -> TestRes {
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
    assert_eq!(
        diff.aot_canonical, want_canon,
        "{tag}: wrong canonical value"
    );
    assert!(
        diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT >= 1 MB"
    );

    let unit = compile_at(tag, src, MiddleEndLevel::Release)?;
    let me = unit.middle_end.as_ref().ok_or("missing MiddleEndReport")?;
    assert!(
        me.cross_fn_collections_fused >= 1,
        "{tag}: expected cross_fn_collections_fused >= 1, got {me:?}"
    );
    assert!(
        me.cross_fn_intermediate_arrays_eliminated >= min_eliminated,
        "{tag}: expected >= {min_eliminated} eliminated arrays, got {me:?}"
    );
    let fid = find_func(&unit, pipeline_fn)?;
    let res_mod = &unit.residual().ok_or("missing residual")?.residual_module;
    let fn_body = res_mod.funcs.get(fid).ok_or("missing pipeline func")?.body;
    let (makes, pushes) = count_array_alloc_ops_in_func(res_mod, fn_body);
    assert_eq!(
        (makes, pushes),
        (0, 0),
        "{tag}: residual `{pipeline_fn}` still allocates arrays"
    );

    let jit_run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_run.canonical, want_canon);
    assert_eq!(jit_run.live_objects, 0, "{tag}: Perceus RC leak");

    let tmp_bin = std::env::temp_dir().join(format!("zed_o24_{tag}_{}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&tmp_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(
        elf.debug_bytes, 0,
        "{tag}: stripped AOT ELF contains debug sections"
    );
    Ok(())
}

#[test]
fn wave_o24_four_way_parity_ir_proof_and_selfhost_lockstep() -> TestRes {
    assert_4way_and_zero_intermediate("o24_2stage", SRC_2STAGE, "pipeline_2stage", "int:35", 1)?;
    assert_4way_and_zero_intermediate("o24_3stage", SRC_3STAGE, "pipeline_3stage", "int:30", 2)?;
    assert_4way_and_zero_intermediate("o24_range", SRC_RANGE, "pipeline_range", "int:140", 1)?;
    assert_4way_and_zero_intermediate("o24_horiz", SRC_HORIZ, "pipeline_horiz", "int:66", 1)?;

    // Selfhost lockstep 4-way differential parity + stripped AOT ELF audit (`SyntaxMode::DotAssign`).
    let selfhost_entry = concat!(
        "//! Selfhost Wave O24 4-way lockstep driver.\n",
        "import opt.cross_fn_fuse.{test_cross_fn_fuse};\n\n",
        "/// Entry point.\n",
        "main() -> bool = test_cross_fn_fuse();\n",
    );
    selfhost_helpers::assert_4way_and_elf("o24_selfhost_cross_fn_fuse", selfhost_entry, "true")?;
    Ok(())
}

#[test]
fn wave_o24_negative_controls_escape_cryptosafe_recursive_and_debug_off() -> TestRes {
    // 1. Debug and Off middle-end levels MUST NOT run cross-function collection fusion.
    for level in [MiddleEndLevel::Off, MiddleEndLevel::Debug] {
        let unit = compile_at("o24_level_guard", SRC_2STAGE, level)?;
        let me = unit.middle_end.as_ref().ok_or("missing report")?;
        assert_eq!(
            me.cross_fn_collections_fused, 0,
            "level {level:?} must not fuse"
        );
        assert_eq!(
            run_jit(&unit, &RunConfig::default(), None)?.canonical,
            "int:35"
        );
    }

    // 2. Escaping intermediate collection (`(consume(p), p.len)` and returning `p`) MUST refuse safely.
    let esc_src = r#"
produce(xs: [int]) -> [int] = for x in xs { x * 2 + 1 };
consume(zs: [int]) -> int =
  loop i { initial acc: int = 0; while i < zs.len; acc' = acc + (zs[i] else #outOfBounds -> 0); acc' };
esc_pair(xs: [int]) -> (int, int) { p = produce(xs); (consume(p), p.len) }
esc_ret(xs: [int]) -> [int] { p = produce(xs); if consume(p) >= 0 then p else [] }
main() -> int { (s, l) = esc_pair([1, 2, 3, 4]); r = esc_ret([10, 20]); s + l + r.len }
"#;
    let esc_unit = compile_at("o24_escape", esc_src, MiddleEndLevel::Release)?;
    let esc_me = esc_unit.middle_end.as_ref().ok_or("missing esc report")?;
    assert_eq!(
        esc_me.cross_fn_collections_fused, 0,
        "escaping intermediate must not fuse"
    );
    let esc_run = run_jit(&esc_unit, &RunConfig::default(), None)?;
    assert_eq!(esc_run.canonical, "int:30");
    assert_eq!(esc_run.live_objects, 0);

    // 3. `@cryptosafe` boundary and recursive producer/consumer MUST fail closed.
    let guard_src = r#"
produce(xs: [int]) -> [int] = for x in xs { x * 2 };

@cryptosafe
crypto_sum(zs: [int]) -> int = zs.len;

rec_sum(zs: [int], idx: int) -> int =
  if idx >= zs.len then 0 else (zs[idx] else #outOfBounds -> 0) + rec_sum(zs, idx + 1);

caller_crypto(xs: [int]) -> int = crypto_sum(produce(xs));
caller_rec(xs: [int]) -> int = rec_sum(produce(xs), 0);
main() -> int = caller_crypto([1, 2, 3]) + caller_rec([1, 2, 3]);
"#;
    let raw = compile_at("o24_guards", guard_src, MiddleEndLevel::Off)?;
    let raw_mod = &raw
        .residual()
        .ok_or("missing guard residual")?
        .residual_module;
    let pass_out =
        fuse_cross_function_collections(raw_mod, &raw.interner, &CrossFnFuseConfig::release())?;
    assert_eq!(pass_out.stats.cross_fn_collections_fused, 0);
    assert!(pass_out.stats.skipped_cryptosafe >= 1);
    assert!(pass_out.stats.skipped_recursive >= 1);
    verify_driver_cryptosafe_fuel_and_ddg(guard_src)?;
    Ok(())
}

fn verify_driver_cryptosafe_fuel_and_ddg(guard_src: &str) -> TestRes {
    let guard_rel = compile_at("o24_guards_rel", guard_src, MiddleEndLevel::Release)?;
    assert_eq!(
        guard_rel
            .middle_end
            .ok_or("missing guard_rel")?
            .cross_fn_collections_fused,
        0
    );
    let fuel_src = concat!(
        "@fuel(4)\n",
        "f(n: int) -> int | #fuelExhausted = ",
        "if n <= 0 then 0 else ((f(n - 1) else #fuelExhausted -> 0) + 1);\n",
        "main() -> int = f(2) else #fuelExhausted -> 0;\n",
    );
    let fuel_rel = compile_at("o24_fuel_rel", fuel_src, MiddleEndLevel::Release)?;
    assert_eq!(
        fuel_rel
            .middle_end
            .ok_or("missing fuel_rel")?
            .cross_fn_collections_fused,
        0
    );
    let ddg_raw = compile_at("o24_ddg_raw", SRC_2STAGE, MiddleEndLevel::Off)?;
    let ddg_mod = &ddg_raw.residual().ok_or("missing ddg_raw")?.residual_module;
    let (_, ddg_rep) = optimize_residual(ddg_mod, &ddg_raw.interner, MiddleEndLevel::Release)?;
    assert!(ddg_rep.cross_fn_collections_fused >= 1);
    Ok(())
}

fn assert_1k_8k_expect_zero(
    label: &str,
    jit: &JitModule,
    ctx: &mut RtContext,
    fid: FuncId,
    small: usize,
    arg_s: &OwnedWord,
    arg_l: &OwnedWord,
) -> TestRes {
    let rep = check_scaling(
        label,
        small,
        5,
        |n| n,
        |&n| {
            let arg = if n == small { arg_s } else { arg_l };
            let w = jit
                .call_func_owned(fid, ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO, "{label}: {rep:?}");
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn verify_pmu_negative_controls(
    jit: &JitModule,
    ctx: &mut RtContext,
    f_esc: FuncId,
    small: usize,
    xs_s: &OwnedWord,
    xs_l: &OwnedWord,
) -> TestRes {
    let rep_esc = check_scaling(
        "o24_escape_must_alloc",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { xs_s } else { xs_l };
            let w = jit
                .call_func_owned(f_esc, ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    rep_esc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_esc.assert_bytes(BytesExpectation::ExpectZero).is_err());

    let neg_quad = check_scaling(
        "o24_neg_quadratic",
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
    Ok(())
}

#[test]
fn wave_o24_hardware_pmu_1x_to_8x_expect_zero_ram_scaling() -> TestRes {
    let unit = compile_at("o24_pmu_bench", SRC_BENCH_ALL, MiddleEndLevel::Release)?;
    let me = unit.middle_end.ok_or("missing bench MiddleEndReport")?;
    assert!(me.cross_fn_collections_fused >= 3, "got {me:?}");

    let (f_make, f_2s) = (
        find_func(&unit, "make_xs")?,
        find_func(&unit, "bench_2stage")?,
    );
    let (f_3s, f_rng) = (
        find_func(&unit, "bench_3stage")?,
        find_func(&unit, "bench_range")?,
    );
    let f_esc = find_func(&unit, "bench_escape_alloc")?;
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

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small: usize = 1_024;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );
    let xs_s = jit.call_func_owned(f_make, &mut ctx, &[&n_s])?;
    let xs_l = jit.call_func_owned(f_make, &mut ctx, &[&n_l])?;
    for (fid, arg) in [(f_2s, &xs_s), (f_3s, &xs_s), (f_rng, &n_s)] {
        let warm = jit.call_func_owned(fid, &mut ctx, &[arg])?;
        ctx.heap.release(warm)?;
    }

    assert_1k_8k_expect_zero(
        "o24_2stage_1k_8k",
        &jit,
        &mut ctx,
        f_2s,
        small,
        &xs_s,
        &xs_l,
    )?;
    assert_1k_8k_expect_zero(
        "o24_3stage_1k_8k",
        &jit,
        &mut ctx,
        f_3s,
        small,
        &xs_s,
        &xs_l,
    )?;
    assert_1k_8k_expect_zero("o24_range_1k_8k", &jit, &mut ctx, f_rng, small, &n_s, &n_l)?;
    verify_pmu_negative_controls(&jit, &mut ctx, f_esc, small, &xs_s, &xs_l)?;

    ctx.heap.release(xs_s)?;
    ctx.heap.release(xs_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
