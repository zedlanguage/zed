//! `zed-benchkit` `1x -> 8x` scaling suite for Wave O18 ML compiler pushdown
//! (`ExpectZero` tight hot loop exercising hardware `fcvt_to_sint_sat` + inline
//! record-field `FlatI64`/`FlatF64` loads + inlined `ElseHandle` wrappers, plus
//! `MustAllocate` 1x -> 8x workload and negative controls proving every check can fail).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{CompileConfig, DiagFormat, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SCALING_SRC: &str = r#"
type VecPair = { qs: [int], ds: [f64] };

local get_i(xs: [int], idx: int) -> int = xs[idx] else #outOfBounds -> 0;
local get_f(xs: [f64], idx: int) -> f64 = xs[idx] else #outOfBounds -> 0.0;

local build_qs(i: int, n: int, acc: [int]) -> [int] =
  if i >= n { acc } else { build_qs(i + 1, n, acc.push(i mod 13)) };

local build_ds(i: int, n: int, acc: [f64]) -> [f64] =
  if i >= n { acc } else { build_ds(i + 1, n, acc.push(f64(i mod 17) * 0.25 + 1.5)) };

make_pair(n: int) -> VecPair = { .qs = build_qs(0, n, []); .ds = build_ds(0, n, []); };

local hot_dot_loop(p: VecPair, i: int, n: int, acc: int) -> int =
  if i >= n { acc } else {
    qi = get_i(p.qs, i);
    df = get_f(p.ds, i);
    fi = int(df * 4.0) else #notFinite -> 0;
    hot_dot_loop(p, i + 1, n, acc + qi * fi)
  };

hot_dot(p: VecPair, n: int) -> int = hot_dot_loop(p, 0, n, 0);

alloc_dot(n: int) -> int {
  p = make_pair(n);
  hot_dot(p, n)
}

main() -> int = alloc_dot(16);
"#;

fn compile_scaling_jit() -> Result<(JitModule, SymId, SymId, SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "o18_benchkit.zed",
        SCALING_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let sym_make = unit.interner.get("make_pair").ok_or("missing make_pair")?;
    let sym_hot = unit.interner.get("hot_dot").ok_or("missing hot_dot")?;
    let sym_alloc = unit.interner.get("alloc_dot").ok_or("missing alloc_dot")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    Ok((jit, sym_make, sym_hot, sym_alloc))
}

fn check_negative_controls(rep_zero: &ScalingReport, rep_alloc: &ScalingReport) {
    let neg_quad = check_scaling(
        "wave_o18_negative_quadratic",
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
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "{neg_quad:?}"
    );
    assert!(
        rep_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    assert!(
        rep_zero
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
}

#[test]
fn benchkit_wave_o18_1x_to_8x_zero_alloc_and_must_allocate_with_negative_controls() -> TestRes {
    let (jit, sym_make, sym_hot, sym_alloc) = compile_scaling_jit()?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small: usize = 2_048;
    let n_s = OwnedWord::int(small as i64);
    let n_l = OwnedWord::int((small * 8) as i64);
    let pair_s = jit.call_by_name_owned(sym_make, &mut ctx, &[&n_s])?;
    let pair_l = jit.call_by_name_owned(sym_make, &mut ctx, &[&n_l])?;
    let warm = jit.call_by_name_owned(sym_hot, &mut ctx, &[&pair_s, &n_s])?;
    ctx.heap.release(warm)?;

    let rep_zero = check_scaling(
        "wave_o18_hot_fcvt_flat_load_1x_8x_zero_alloc",
        small,
        5,
        |n| n,
        |&n| {
            let (p_arg, n_arg) = if n == small {
                (&pair_s, &n_s)
            } else {
                (&pair_l, &n_l)
            };
            let v = jit
                .call_by_name_owned(sym_hot, &mut ctx, &[p_arg, n_arg])
                .expect("hot_dot");
            black_box(v.as_int().expect("int"))
        },
    )?;
    rep_zero.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep_zero.work_ratio <= PREFERRED_RATIO, "{rep_zero:?}");
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    ctx.heap.release(pair_s)?;
    ctx.heap.release(pair_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let alloc_small: usize = 512;
    let an_s = OwnedWord::int(alloc_small as i64);
    let an_l = OwnedWord::int((alloc_small * 8) as i64);
    let rep_alloc = check_scaling(
        "wave_o18_alloc_dot_1x_8x_must_allocate",
        alloc_small,
        3,
        |n| n,
        |&n| {
            let n_arg = if n == alloc_small { &an_s } else { &an_l };
            let v = jit
                .call_by_name_owned(sym_alloc, &mut ctx, &[n_arg])
                .expect("alloc_dot");
            black_box(v.as_int().expect("int"))
        },
    )?;
    rep_alloc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    check_negative_controls(&rep_zero, &rep_alloc);
    Ok(())
}
