//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//! < 1 MB`, `debug_bytes == 0`, `0` RPATHs, `0` compiler symbols, `live_objects() == 0`) and
//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks for:
//!
//! 1. `RemapReducerKind::CustomFn` (`>< f`) on `as`/`into` remaps (named fn, capturing closure,
//!    empty source `#empty`).
//! 2. Block-local `Decl::Method` (§9.1) including outer lexical captures, self-recursion,
//!    forward references, and mutual recursion with sibling local functions/methods.
//! 3. All 3 fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!    `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn verify_four_way_int(tag: &str, src: &str, expected: i64) -> TestRes {
    let canon = format!("int:{expected}");
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, canon, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, canon,
        "[{tag}] pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, canon,
        "[{tag}] post-PE JIT mismatch"
    );

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned = jit.call_entry_owned(&mut ctx)?;
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_elab_pmu_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF too large: {}",
        audit.total_bytes
    );
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), canon);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn compile_jit_funcs(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<zed_zir::FuncId>), Box<dyn Error>> {
    let cu: CompiledUnit = compile_source_with_mode(
        "feature_elab_custom_reducer_local_method_pmu.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let mut interner = cu.interner;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mixed residual")?;
    let (opt_mod, _) = zed_driver::middle_end::optimize_residual(
        &mixed.residual.residual_module,
        &interner,
        MiddleEndLevel::Release,
    )?;
    let (module, rc_plan) = opt_mod.unwrap_or_else(|| {
        (
            mixed.residual.residual_module.clone(),
            mixed.residual.residual_rc_plan.clone(),
        )
    });
    let mut fids = Vec::with_capacity(names.len());
    for &name in names {
        let fid = module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| interner.resolve(f.name) == Some(name))
            .map(|(id, _)| id)
            .ok_or_else(|| format!("missing func `{name}`"))?;
        fids.push(fid);
    }
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fids))
}

/// 4-way differential parity for `RemapReducerKind::CustomFn` (`as`/`into` `><`) across
/// named reducer functions, capturing local closures, and `#empty` fallback.
#[test]
fn custom_fn_remap_named_closure_and_empty_four_way_parity() -> TestRes {
    let src = r#"
comb(a: int, b: int) -> int = a * 10 + b;

main() -> int {
  m = { 0 -> 10, 1 -> 20, 2 -> 30, 3 -> 40 };
  grouped = (m as k -> v into (k mod 2) -> v >< comb) else #empty -> m;
  g0 = grouped[0] else #notFound -> -1;
  g1 = grouped[1] else #notFound -> -1;
  mult = 3;
  clos = (a: int, b: int) -> a * mult + b;
  g_clos = (m as k -> v into (k mod 2) -> v >< clos) else #empty -> m;
  c0 = g_clos[0] else #notFound -> -1;
  empty_m: Map(int, int) = Map();
  e_res = (empty_m as k -> v into k -> v >< comb) else #empty -> ({ 0 -> 7 });
  e0 = e_res[0] else #notFound -> 7;
  g0 * 10000 + g1 * 10 + c0 + e0
}
"#;
    // g0 = 130, g1 = 240, c0 = 60, e0 = 7 -> 1300000 + 2400 + 60 + 7 = 1302467
    verify_four_way_int("custom_fn_remap_parity", src, 1_302_467)
}

/// 4-way differential parity for block-local `Decl::Method` (§9.1): lexical captures,
/// forward references, self-recursion, and mutual recursion with a sibling local method.
#[test]
fn block_local_method_capture_self_rec_and_mutual_four_way_parity() -> TestRes {
    let src = r#"
compute(base: int, scale: int) -> int {
  fwd = base.affine(5);
  int.affine(delta: int) -> int = this * scale + delta;
  int.pow_acc(n: int) -> int =
    if n <= 0 then 1 else this * this.pow_acc(n - 1);
  int.even_step(n: int) -> int =
    if n <= 0 then this else (this + scale).odd_step(n - 1);
  int.odd_step(n: int) -> int =
    if n <= 0 then this else (this + 1).even_step(n - 1);
  p = 2.pow_acc(5);
  m = 10.even_step(4);
  fwd * 1000 + p * 10 + m
}

main() -> int = compute(4, 3);
"#;
    // fwd = 4 * 3 + 5 = 17
    // p = 2^5 = 32
    // m: 10 ->(even,4) 13 ->(odd,3) 14 ->(even,2) 17 ->(odd,1) 18 ->(even,0) 18
    // 17 * 1000 + 32 * 10 + 18 = 17338
    verify_four_way_int("local_method_rec_parity", src, 17_338)
}

/// Core-0 Hardware-PMU `1x -> 8x` linear scaling for `RemapReducerKind::CustomFn` (`as`/`into`)
/// with pre-built `Map(int, int)` inputs and `RefCell<RtContext>` in setup (zero setup noise).
#[test]
fn custom_fn_remap_pmu_linear_scaling() -> TestRes {
    let src = r#"
comb(a: int, b: int) -> int = (a * 3 + b) mod 1000003;

build_map(i: int, n: int, acc: Map(int, int)) -> Map(int, int) =
  if i >= n then acc else build_map(i + 1, n, acc.set(i, i));

mk_map(n: int) -> Map(int, int) = build_map(1, n, { 0 -> 0 });

hot_remap(xs: Map(int, int)) -> int {
  m = (xs as k -> v into (k mod 16) -> v >< comb) else #empty -> xs;
  m[0] else #notFound -> 0
}

main(m: MainArgs) -> int = m.args.len;
"#;
    let (jit, fids) = compile_jit_funcs(src, &["mk_map", "hot_remap"])?;
    let (mk_fid, hot_fid) = (fids[0], fids[1]);
    let rep = check_scaling(
        "custom_fn_remap_pmu_linear",
        256,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_word = OwnedWord::int(n as i64);
            let map_word = jit
                .call_func_owned(mk_fid, &mut ctx, &[&n_word])
                .unwrap_or_else(|_| OwnedWord::int(0));
            RefCell::new((ctx, map_word))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ctx, map_word) = &mut *guard;
            let out = jit
                .call_func_owned(hot_fid, ctx, &[map_word])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio < 10.5,
        "custom_fn_remap work ratio exceeded hard cap: {rep:?}"
    );
    Ok(())
}

/// Core-0 Hardware-PMU `1x -> 8x` linear scaling for self-recursive block-local `Decl::Method`
/// with zero heap allocation (`BytesExpectation::ExpectZero`).
#[test]
fn block_local_method_self_rec_pmu_linear_scaling() -> TestRes {
    let src = r#"
hot_method(n: int) -> int {
  step = 3;
  int.accum(rem: int) -> int =
    if rem <= 0 then this else ((this * 5 + step) mod 1000003).accum(rem - 1);
  1.accum(n)
}

main(m: MainArgs) -> int = m.args.len;
"#;
    let (jit, fids) = compile_jit_funcs(src, &["hot_method"])?;
    let hot_fid = fids[0];
    let rep = check_scaling(
        "block_local_method_self_rec_linear",
        256,
        3,
        |n| {
            let ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            RefCell::new((ctx, OwnedWord::int(n as i64)))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ctx, n_word) = &mut *guard;
            let out = jit
                .call_func_owned(hot_fid, ctx, &[n_word])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio < 10.5,
        "block_local_method work ratio exceeded hard cap: {rep:?}"
    );
    Ok(())
}

/// All 3 fail-closed negative controls: quadratic work (`WorkLimitExceeded`), unexpected heap
/// allocation (`UnexpectedAllocation`), and linear LCG work failing `Sublinear`
/// (`SublinearLimitExceeded`).
#[test]
fn elab_custom_reducer_local_method_pmu_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "elab_neg_quadratic",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic work must fail Linear budget: {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "elab_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating body must fail ExpectZero"
    );

    let neg_sub = check_scaling(
        "elab_neg_sublinear_fail",
        256,
        3,
        |n| n,
        |&n| {
            let mut s: u64 = 1;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear LCG work must fail Sublinear budget"
    );
    Ok(())
}
