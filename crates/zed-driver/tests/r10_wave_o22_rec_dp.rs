//! Wave O22A end-to-end 4-way differential parity, negative-control, and
//! hardware-PMU `1x -> 8x` scaling integration suite for `zed_opt::rec_dp`
//! and `ScalarRing1D`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    SyntaxMode, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const LOG_RATIO: f64 = 2.0;
const RING_BYTES_RATIO: f64 = 1.5;

const PARITY_1D_SRC: &str = r#"
fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };
trib(n: int) -> int =
    if n <= 0 { 0 } else if n <= 2 { 1 } else { trib(n - 1) + trib(n - 2) + trib(n - 3) };
aff(n: int) -> int =
    if n <= 1 { n + 1 } else { 2 * aff(n - 1) + aff(n - 2) + 3 };
nl1d(n: int) -> int =
    if n <= 1 { n + 1 } else { bitAnd(nl1d(n - 1) + nl1d(n - 2) + n, 1048575) };
scaled_fib(n: int) -> int =
    (if n <= 1 { n } else { scaled_fib(n - 1) + scaled_fib(n - 2) }) * 2;
ring1d(n: int[0..=64]) -> int {
    f[i in 2..=n] = bitAnd(f[i - 1] + f[i - 2] + i, 1048575) with f[0] = 1, f[1] = 2;
    f[n] else #notFound -> -1
}
main() -> int =
    fib(-3) + fib(0) + fib(1) + fib(2) + fib(10) + trib(9) + aff(8) + nl1d(12) + scaled_fib(3) + ring1d(12);
"#;

const FIB_BIGINT_SRC: &str = r#"
fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };
main() -> int = fib(45) + fib(80) + fib(120);
"#;

const PARITY_2D_SRC: &str = r#"
lev_eager(i: int, j: int, a: [int], b: [int]) -> int =
    if i <= 0 { j } else if j <= 0 { i } else {
        ca = a[i - 1] else #outOfBounds -> -1;
        cb = b[j - 1] else #outOfBounds -> -2;
        cost = if ca == cb { 0 } else { 1 };
        d1 = lev_eager(i - 1, j, a, b) + 1;
        d2 = lev_eager(i, j - 1, a, b) + 1;
        d3 = lev_eager(i - 1, j - 1, a, b) + cost;
        m = if d1 < d2 { d1 } else { d2 };
        if m < d3 { m } else { d3 }
    };
lev_early(i: int, j: int, a: [int], b: [int]) -> int =
    if i <= 0 { j } else if j <= 0 { i } else {
        ca = a[i - 1] else #outOfBounds -> -1;
        cb = b[j - 1] else #outOfBounds -> -2;
        if ca == cb { lev_early(i - 1, j - 1, a, b) } else {
            d1 = lev_early(i - 1, j, a, b);
            d2 = lev_early(i, j - 1, a, b);
            d3 = lev_early(i - 1, j - 1, a, b);
            m = if d1 < d2 { d1 } else { d2 };
            1 + (if m < d3 { m } else { d3 })
        }
    };
lcs2(i: int, j: int, a: [int], b: [int]) -> int =
    if i <= 0 || j <= 0 { 0 } else {
        ca = a[i - 1] else #outOfBounds -> -1;
        cb = b[j - 1] else #outOfBounds -> -2;
        if ca == cb { 1 + lcs2(i - 1, j - 1, a, b) } else {
            l1 = lcs2(i - 1, j, a, b);
            l2 = lcs2(i, j - 1, a, b);
            if l1 > l2 { l1 } else { l2 }
        }
    };
paths2(i: int, j: int) -> int =
    if i <= 0 || j <= 0 { 1 } else { paths2(i - 1, j) + paths2(i, j - 1) };
skew2(i: int, j: int) -> int =
    if i <= 0 { j + 3 } else { skew2(i - 1, j) + skew2(i - 1, j + 1) };
main() -> int = {
    a = [1, 2, 3, 2, 4, 1];
    b = [2, 3, 1, 2, 4];
    lev_eager(6, 5, a, b) * 1000 + lev_early(6, 5, a, b) * 100
        + lcs2(6, 5, a, b) * 10 + paths2(5, 4) + skew2(5, -2)
};
"#;

const PARITY_3D_SRC: &str = r#"
lcs3(i: int, j: int, k: int, a: [int], b: [int], c: [int]) -> int =
    if i <= 0 || j <= 0 || k <= 0 { 0 }
    else {
        ca = a[i - 1] else #outOfBounds -> -1;
        cb = b[j - 1] else #outOfBounds -> -2;
        cc = c[k - 1] else #outOfBounds -> -3;
        if ca == cb && cb == cc {
            1 + lcs3(i - 1, j - 1, k - 1, a, b, c)
        } else {
            l1 = lcs3(i - 1, j, k, a, b, c);
            l2 = lcs3(i, j - 1, k, a, b, c);
            l3 = lcs3(i, j, k - 1, a, b, c);
            m = if l1 > l2 { l1 } else { l2 };
            if m > l3 { m } else { l3 }
        }
    };

paths3(i: int, j: int, k: int) -> int =
    if i <= 0 || j <= 0 || k <= 0 { 1 }
    else {
        paths3(i - 1, j, k) + paths3(i, j - 1, k) + paths3(i, j, k - 1)
    };

main() -> int = {
    a = [1, 2, 3, 2];
    b = [2, 1, 2, 3];
    c = [1, 2, 2, 3];
    lcs3(4, 4, 4, a, b, c) * 1000 + paths3(3, 3, 2)
};
"#;

const NEG_CONTROLS_SRC: &str = r#"
@cryptosafe
local cs_fib(n: int) -> int =
    if n <= 1 { n } else { cs_fib(n - 1) + cs_fib(n - 2) };

local dyn_step(n: int, k: int) -> int =
    if n <= 1 { n } else { dyn_step(n - k, k) + dyn_step(n - 1, k) };

local mut_acc(n: int, acc: int) -> int =
    if n <= 1 { acc }
    else { mut_acc(n - 1, acc + n) + mut_acc(n - 2, acc + 1) };

local cyc_dead(n: int) -> int =
    if n <= 10 { n } else { cyc_dead(n - 1) + cyc_dead(n + 1) };

local excl_2d(i: int, j: int) -> int =
    if i <= 0 || j <= 0 { 0 }
    else if i > j { excl_2d(i - 1, j) + 1 }
    else { excl_2d(i, j - 1) + 1 };

main() -> int = cs_fib(8) + dyn_step(6, 2) + mut_acc(6, 0) + cyc_dead(5) + excl_2d(5, 4);
"#;

const SCALING_SRC: &str = r#"
local fib(n: int) -> int =
    if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };

bench_fib(n: int) -> int = loop i {
    initial acc: int = 0;
    while i < 1000;
    acc' = bitAnd(acc + fib(n), 1048575);
    acc'
};

bench_nl1d(n: int) -> int =
    if n <= 1 { n + 1 }
    else { bitAnd(bench_nl1d(n - 1) + bench_nl1d(n - 2) + n, 1048575) };

bench_ring1d(n: int[0..=16384]) -> int {
    f[i in 2..=n] = bitAnd(f[i - 1] + f[i - 2] + i, 1048575) with f[0] = 1, f[1] = 2;
    f[n] else #notFound -> -1
}

local lev_grid(i: int, j: int) -> int =
    if i <= 0 { j }
    else if j <= 0 { i }
    else {
        cost = if (i + j) mod 3 == 0 { 0 } else { 1 };
        d1 = lev_grid(i - 1, j) + 1;
        d2 = lev_grid(i, j - 1) + 1;
        d3 = lev_grid(i - 1, j - 1) + cost;
        m = if d1 < d2 { d1 } else { d2 };
        if m < d3 { m } else { d3 }
    };

bench_lev2d(m: int) -> int = lev_grid(m, 16);

local paths3_mod(i: int, j: int, k: int) -> int =
    if i <= 0 || j <= 0 || k <= 0 { 1 }
    else {
        bitAnd(
            paths3_mod(i - 1, j, k) + paths3_mod(i, j - 1, k) + paths3_mod(i, j, k - 1),
            1048575,
        )
    };

bench_paths3(m: int) -> int = paths3_mod(m, 6, 6);

main() -> int = bench_fib(10) + bench_nl1d(10) + bench_ring1d(10) + bench_lev2d(4) + bench_paths3(4);
"#;

fn assert_4way_and_counts(name: &str, src: &str, min_lowered: usize, min_wf: usize) -> TestRes {
    let unit = compile_source_with_mode(
        &format!("{name}_rel.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{name}: {:?}", unit.diagnostics);
    let rep = unit.middle_end.as_ref().ok_or("missing middle_end")?;
    assert!(
        rep.rec_dp_lowered >= min_lowered,
        "{name}: expected >= {min_lowered} rec_dp_lowered, got {}",
        rep.rec_dp_lowered
    );
    assert!(
        rep.rec_dp_wavefronts >= min_wf,
        "{name}: expected >= {min_wf} rec_dp_wavefronts, got {}",
        rep.rec_dp_wavefronts
    );

    let diff = verify_differential_with_mode(
        &format!("{name}.zed"),
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.aot_canonical);
    assert!(
        diff.aot_size_bytes <= MAX_STANDALONE_AOT_BYTES,
        "{name}: AOT ELF {} B > {} B",
        diff.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );

    let run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(run.live_objects, 0, "{name}: live_objects != 0");
    Ok(())
}

fn compile_jit_unit(src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let mut unit = compile_source_with_mode(
        "o22_scaling.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "compile: {:?}", unit.diagnostics);
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let jcfg = JitConfig {
        atoms: AtomTable::from_interner(&mut unit.interner),
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    Ok((unit, jit))
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some(name))
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn log_scaling(rep: &ScalingReport) {
    println!(
        "[r10_wave_o22_rec_dp] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

#[test]
fn four_way_parity_1d_2d_3d_skewed_and_bigint_fib() -> TestRes {
    assert_4way_and_counts("rec_dp_1d", PARITY_1D_SRC, 5, 0)?;
    assert_4way_and_counts("rec_dp_2d", PARITY_2D_SRC, 5, 5)?;
    assert_4way_and_counts("rec_dp_3d", PARITY_3D_SRC, 2, 2)?;

    // BigInt fib(45) + fib(80) + fib(120) under Release (O(log n) matrix squaring).
    let unit = compile_source_with_mode(
        "fib_bigint.zed",
        FIB_BIGINT_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let rep = unit.middle_end.as_ref().ok_or("missing middle_end")?;
    assert_eq!(rep.rec_dp_lowered, 1);
    let run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(run.live_objects, 0);
    // fib(45)=1134903170, fib(80)=23416728348467685, fib(120)=5358359254990966640871840.
    assert_eq!(run.canonical, "int:5358359278407696124242695");
    Ok(())
}

#[test]
fn negative_controls_and_middle_end_off_fail_closed() -> TestRes {
    let neg_rel = compile_source_with_mode(
        "neg_controls.zed",
        NEG_CONTROLS_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!neg_rel.has_errors(), "{:?}", neg_rel.diagnostics);
    let rep = neg_rel.middle_end.as_ref().ok_or("missing middle_end")?;
    assert_eq!(rep.rec_dp_lowered, 0, "negative controls must not lower");
    assert_4way_and_counts("neg_controls_parity", NEG_CONTROLS_SRC, 0, 0)?;

    let off = compile_source_with_mode(
        "fib_off.zed",
        PARITY_1D_SRC,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )?;
    assert!(!off.has_errors(), "{:?}", off.diagnostics);
    let off_lowered = off.middle_end.as_ref().map_or(0, |r| r.rec_dp_lowered);
    assert_eq!(off_lowered, 0, "MiddleEndLevel::Off must skip rec_dp");
    Ok(())
}

struct ScaleSpec {
    name: &'static str,
    small: usize,
    zero_bytes: bool,
    max_work: f64,
    max_bytes: Option<f64>,
}

fn check_jit_case(
    jit: &JitModule,
    fid: zed_zir::FuncId,
    rt: &mut RtContext,
    s: ScaleSpec,
) -> TestRes {
    let arg_s = OwnedWord::int(i64::try_from(s.small)?);
    let arg_l = OwnedWord::int(i64::try_from(s.small * 8)?);
    let rep = check_scaling(
        s.name,
        s.small,
        5,
        |n| if n == s.small { &arg_s } else { &arg_l },
        |arg| {
            let w = jit.call_func_owned(fid, rt, &[arg]);
            assert!(w.is_ok(), "{} failed: {:?}", s.name, w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0, "{}: live_objects != 0", s.name);
    log_scaling(&rep);
    if s.zero_bytes {
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
    } else {
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        if let Some(cap) = s.max_bytes {
            let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
            assert!(br <= cap, "{}: bytes {br:.2}x > {cap:.2}x", s.name);
        }
    }
    assert!(
        rep.work_ratio <= s.max_work,
        "{}: work {:.2}x > {:.2}x",
        s.name,
        rep.work_ratio,
        s.max_work
    );
    Ok(())
}

fn assert_scaling_negative_controls() -> TestRes {
    let neg_quad = check_scaling(
        "o22_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(s);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "o22_neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            black_box(vec![1u64; n].len());
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        neg_alloc.assert_work(WorkExpectation::Sublinear {
            max_ratio: LOG_RATIO
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn hardware_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let (unit, jit) = compile_jit_unit(SCALING_SRC)?;
    let rep = unit.middle_end.as_ref().ok_or("missing middle_end")?;
    assert!(rep.rec_dp_lowered >= 4 && rep.rec_dp_wavefronts >= 2);

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let cases = [
        (
            "bench_fib",
            "o22_fib_matrix_logn",
            10,
            true,
            LOG_RATIO,
            None,
        ),
        (
            "bench_nl1d",
            "o22_nl1d_rolling",
            1_024,
            true,
            PREFERRED_RATIO,
            None,
        ),
        (
            "bench_ring1d",
            "o22_scalar_ring1d",
            1_024,
            true,
            PREFERRED_RATIO,
            None,
        ),
        (
            "bench_lev2d",
            "o22_lev2d_slab_ring",
            16,
            false,
            PREFERRED_RATIO,
            Some(RING_BYTES_RATIO),
        ),
        (
            "bench_paths3",
            "o22_paths3_slab_ring",
            4,
            false,
            PREFERRED_RATIO,
            Some(RING_BYTES_RATIO),
        ),
    ];
    for (fn_name, name, small, zero_bytes, max_work, max_bytes) in cases {
        let fid = find_func(&unit, fn_name)?;
        check_jit_case(
            &jit,
            fid,
            &mut rt,
            ScaleSpec {
                name,
                small,
                zero_bytes,
                max_work,
                max_bytes,
            },
        )?;
    }
    assert_scaling_negative_controls()
}
