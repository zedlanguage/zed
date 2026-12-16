//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls for Wave STUB-1:
//!
//! 1. `ascii_nfc_fast_path_zero_alloc_pmu_scaling`: `O(1)` (`<= 1.5x`) + `BytesExpectation::ExpectZero`
//!    for `s::nfc` / `s::nfd` / `s::nfkc` / `s::nfkd` on ASCII ropes of length `N` vs `8*N`.
//! 2. `unicode_nfc_nfkd_linear_pmu_scaling`: `O(n)` (`<= 9.5x`) + `BytesExpectation::MustAllocate`
//!    for `s::nfc` and `s::nfkd` on non-ASCII Unicode strings.
//! 3. `str_chars_linear_pmu_scaling`: `O(n)` (`<= 9.5x`) + `BytesExpectation::MustAllocate`
//!    for `s::chars`.
//! 4. `custom_fn_remap_linear_pmu_scaling`: `O(n)` (`<= 9.5x`) + `BytesExpectation::MustAllocate`
//!    for `CustomFn` `><` keyspace remap.
//! 5. `wave_stub1_negative_controls`: verifies `WorkLimitExceeded` on quadratic work and
//!    `UnexpectedAllocation` on `BytesExpectation::ExpectZero`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode,
};
use zed_rt::{OwnedWord, RtContext};
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn compile_jit(
    src: &str,
    entry_name: &str,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let cu: CompiledUnit = compile_source_with_mode(
        "wave_stub1_scaling.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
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
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(entry_name))
        .map(|(id, _)| id)
        .ok_or("missing entry func")?;
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}

#[test]
fn ascii_nfc_fast_path_zero_alloc_pmu_scaling() -> TestRes {
    let src = r#"
hot(s: Utf8String) -> int {
  n1 = s::nfc;
  n2 = n1::nfd;
  n3 = n2::nfkc;
  n4 = n3::nfkd;
  n4.byte_len
}

main(m: MainArgs) -> int = hot("seed");
"#;
    let (jit, fid) = compile_jit(src, "hot")?;
    let rep = check_scaling(
        "ascii_nfc_fast_path_zero_alloc",
        4_096,
        3,
        |n| {
            let mut ctx = RtContext::new(256);
            let s = "a".repeat(n);
            let w = ctx
                .heap
                .alloc_rope_str_owned(&s)
                .unwrap_or_else(|_| OwnedWord::int(0));
            RefCell::new((ctx, w))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ctx, w) = &mut *guard;
            let mut acc: i64 = 0;
            for _ in 0..64 {
                let out = jit
                    .call_func_owned(fid, ctx, &[w])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                acc = acc.wrapping_add(out.as_int().unwrap_or(0));
                let _ = ctx.heap.release(out);
            }
            black_box(acc)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(rep.work_ratio <= 1.5, "ASCII fast-path ratio: {rep:?}");
    Ok(())
}

#[test]
fn unicode_nfc_nfkd_linear_pmu_scaling() -> TestRes {
    let src = r#"
hot(s: Utf8String) -> int = s::nfc.byte_len + s::nfkd.byte_len;

main(m: MainArgs) -> int = hot("cafe\u{0301}");
"#;
    let (jit, fid) = compile_jit(src, "hot")?;
    let rep = check_scaling(
        "unicode_nfc_nfkd_linear",
        256,
        3,
        |n| {
            let mut ctx = RtContext::new(256);
            let s = "cafe\u{0301}\u{FB01}\u{D55C}".repeat(n);
            let w = ctx
                .heap
                .alloc_rope_str_owned(&s)
                .unwrap_or_else(|_| OwnedWord::int(0));
            RefCell::new((ctx, w))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ctx, w) = &mut *guard;
            let out = jit
                .call_func_owned(fid, ctx, &[w])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn str_chars_linear_pmu_scaling() -> TestRes {
    let src = r#"
hot(s: Utf8String) -> int = s::chars.len;

main(m: MainArgs) -> int = hot("seed");
"#;
    let (jit, fid) = compile_jit(src, "hot")?;
    let rep = check_scaling(
        "str_chars_linear",
        512,
        3,
        |n| {
            let mut ctx = RtContext::new(256);
            let s = "caf\u{00E9}".repeat(n);
            let w = ctx
                .heap
                .alloc_rope_str_owned(&s)
                .unwrap_or_else(|_| OwnedWord::int(0));
            RefCell::new((ctx, w))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ctx, w) = &mut *guard;
            let out = jit
                .call_func_owned(fid, ctx, &[w])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn custom_fn_remap_linear_pmu_scaling() -> TestRes {
    let src = r#"
comb(a: int, b: int) -> int = (a * 3 + b) mod 1000003;

build_map(i: int, n: int, acc: Map(int, int)) -> Map(int, int) =
  if i >= n then acc else build_map(i + 1, n, acc.set(i, i));

hot(n: int) -> int {
  xs = build_map(1, n, { 0 -> 0 });
  m = (xs as k -> v into (k mod 16) -> v >< comb) else #empty -> xs;
  m[0] else #notFound -> 0
}

main(m: MainArgs) -> int = m.args.len;
"#;
    let (jit, fid) = compile_jit(src, "hot")?;
    let rep = check_scaling(
        "custom_fn_remap_linear",
        256,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(256);
            let arg = OwnedWord::int(black_box(n));
            let out = jit
                .call_func_owned(fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn wave_stub1_negative_controls() -> TestRes {
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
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
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating body must fail ExpectZero"
    );

    let quad = check_scaling(
        "neg_ctrl_quadratic",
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
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic work must fail Linear budget: {quad:?}"
    );
    Ok(())
}
