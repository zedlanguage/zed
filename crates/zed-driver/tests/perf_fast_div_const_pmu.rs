//! 4-way differential parity, `< 1 MB` stripped AOT ELF audit, CLIF zero-`sdiv`
//! verification, Core-0 hardware-PMU `1x -> 8x` scaling, and fail-closed
//! negative controls for Granlund-Montgomery `fast_div_const`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, keep,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, OptLevel, check_standalone_elf,
    inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, RunConfig, SyntaxMode, build_aot, compile_source,
    run_jit, verify_differential_with_mode,
};
use zed_opt::{FastDivConstPlan, compute_fast_div_const_plan};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const OLOGN_CAP: f64 = 2.0;
const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const FAST_DIV_BOUNDARIES_SRC: &str = r#"
type Bounded = int[0..=2147483647];

mix(acc: int, v: int) -> int = bitXor(acc * 31 + 17, v);

eval_divisors(x: Bounded) -> int = {
    h0 = mix(0, x div 2);
    h1 = mix(h0, x mod 2);
    h2 = mix(h1, x div 7);
    h3 = mix(h2, x mod 7);
    h4 = mix(h3, x div 8);
    h5 = mix(h4, x mod 8);
    h6 = mix(h5, x div 10);
    h7 = mix(h6, x mod 10);
    h8 = mix(h7, x div 31);
    h9 = mix(h8, x mod 31);
    h10 = mix(h9, x div 97);
    h11 = mix(h10, x mod 97);
    h12 = mix(h11, x div 100);
    h13 = mix(h12, x mod 100);
    h14 = mix(h13, x div 1000);
    mix(h14, x mod 1000)
};

base10_mod97_loop(n: Bounded, acc: int) -> int =
    if n <= 0 { acc } else {
        d = n mod 10;
        r = n mod 97;
        next = n div 10;
        base10_mod97_loop(next, acc + d * 100 + r)
    };

run_probes(xs: [Bounded], i: int[0..=32], acc: int) -> int =
    if i >= xs.len { acc } else {
        x = xs[i] else #outOfBounds -> 0;
        ni = if i < 32 then i + 1 else 32;
        run_probes(xs, ni, bitXor(acc, eval_divisors(x)))
    };

main() -> int = {
    xs: [Bounded] = [
        0, 1, 2, 6, 7, 8, 9, 10, 11, 30, 31, 32,
        96, 97, 98, 99, 100, 101, 999, 1000, 1001,
        65535, 1000000, 2147483646, 2147483647,
    ];
    bitXor(run_probes(xs, 0, 0), base10_mod97_loop(2147483647, 0))
};
"#;

const FAIL_CLOSED_SIGNED_SRC: &str = r#"
type I64 = int[-9223372036854775808..=9223372036854775807];

signed_div10(a: I64) -> int = (a div 10) * 10 + (a mod 10);
dyn_div(a: I64, b: I64) -> int = a div b else #divByZero -> -77;
dyn_mod(a: I64, b: I64) -> int = a mod b else #divByZero -> -88;

main() -> int = {
    s1 = signed_div10(-12345);
    s2 = signed_div10(-1);
    z1 = dyn_div(97, 0);
    z2 = dyn_mod(97, 0);
    ok = if s1 == -12345 && s2 == -1 && z1 == -77 && z2 == -88 then 1 else 0;
    ok
};
"#;

const CRYPTOSAFE_CT_SRC: &str = r#"
type Bounded = int[0..=1000000];

@cryptosafe
ct_reduce(x: Bounded) -> int = (x div 10) + (x mod 97);

main() -> int = ct_reduce(987654) + ct_reduce(0) + ct_reduce(96) + ct_reduce(97);
"#;

fn check_linear_report(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[perf_fast_div_const_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= WORK_CAP,
        "{}: work {:.2}x > {WORK_CAP:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= WORK_CAP,
            "{}: bytes {br:.2}x > {WORK_CAP:.2}x",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn t1_clif_zero_sdiv_srem_on_bounded_fast_div_const() -> TestRes {
    let unit = compile_source(
        "fast_div_clif.zed",
        FAST_DIV_BOUNDARIES_SRC,
        CompileConfig::default(),
    )?;
    assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    let inspected = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::Clif,
        },
    )?;
    for fname in ["eval_divisors", "base10_mod97_loop"] {
        let clif = inspected
            .iter()
            .find(|f| f.name == fname)
            .map(|f| f.clif.as_str())
            .ok_or_else(|| format!("missing CLIF for {fname}"))?;
        assert!(
            !clif.contains("sdiv") && !clif.contains("srem"),
            "{fname} must emit ZERO sdiv/srem:\n{clif}"
        );
    }
    let jit = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0);
    Ok(())
}

#[test]
fn t2_four_way_differential_parity_and_stripped_elf_under_1mb() -> TestRes {
    for (name, src, expected) in [
        ("fast_div_boundaries", FAST_DIV_BOUNDARIES_SRC, None),
        (
            "fast_div_signed_ctrl",
            FAIL_CLOSED_SIGNED_SRC,
            Some("int:1"),
        ),
        ("fast_div_cryptosafe", CRYPTOSAFE_CT_SRC, None),
    ] {
        let rep = verify_differential_with_mode(
            name,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        if let Some(want) = expected {
            assert_eq!(rep.kernel_canonical, want, "[{name}] unexpected result");
        }
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(!unit.has_errors());
        let jit = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(jit.live_objects, 0, "[{name}] leaked live_objects");

        let out_dir = std::env::temp_dir().join(format!("zed_fdc_{name}_{}", std::process::id()));
        std::fs::create_dir_all(&out_dir)?;
        let exe_path = out_dir.join(name);
        let aot = build_aot(&unit, &BuildConfig::new(&exe_path))?;
        let elf_bytes = std::fs::read(&aot.binary.path)?;
        let elf_audit =
            check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
        assert!(
            elf_audit.total_bytes < 1_000_000,
            "[{name}] ELF {} >= 1 MB",
            elf_audit.total_bytes
        );
        let output = Command::new(&aot.binary.path).output()?;
        assert!(output.status.success(), "[{name}] AOT exited non-zero");
        let stdout = String::from_utf8(output.stdout)?;
        assert_eq!(
            stdout.trim(),
            rep.kernel_canonical,
            "[{name}] AOT != kernel"
        );
        let _ = std::fs::remove_dir_all(&out_dir);
    }
    Ok(())
}

#[test]
fn t3_pmu_scaling_and_speedup_base10_mod97_zero_alloc() -> TestRes {
    let max_x = 1_000_000_u64;
    let plan10 = compute_fast_div_const_plan(max_x, 10).ok_or("missing plan10")?;
    let plan97 = compute_fast_div_const_plan(max_x, 97).ok_or("missing plan97")?;
    assert!(matches!(plan10, FastDivConstPlan::MulShift { .. }));
    assert!(matches!(plan97, FastDivConstPlan::MulShift { .. }));

    let inputs_s: Vec<u64> = (0..4_096_u64)
        .map(|i| (i.wrapping_mul(1_103_515_245).wrapping_add(12_345)) % max_x)
        .collect();
    let inputs_l: Vec<u64> = (0..32_768_u64)
        .map(|i| (i.wrapping_mul(1_103_515_245).wrapping_add(12_345)) % max_x)
        .collect();

    // Verify exact parity before benchmarking.
    let mut ref_acc = 0_u64;
    let mut fast_acc = 0_u64;
    for &x in &inputs_l {
        ref_acc = ref_acc.wrapping_add((x / 10) ^ (x % 97));
        fast_acc = fast_acc.wrapping_add(plan10.eval_div(x) ^ plan97.eval_mod(x, 97));
    }
    assert_eq!(ref_acc, fast_acc);

    let rep_fast = check_scaling(
        "fast_div_const_base10_mod97_4096_to_32768",
        4_096,
        7,
        |n| if n == 4_096 { &inputs_s } else { &inputs_l },
        |xs| {
            let mut acc = 0_u64;
            for &x in *xs {
                let q = plan10.eval_div(x);
                let r = plan97.eval_mod(x, 97);
                acc = acc.wrapping_add(q ^ r);
            }
            black_box(acc)
        },
    )?;
    check_linear_report(&rep_fast, BytesExpectation::ExpectZero)?;

    let rep_ref = check_scaling(
        "ref_div_base10_mod97_4096_to_32768",
        4_096,
        7,
        |n| if n == 4_096 { &inputs_s } else { &inputs_l },
        |xs| {
            let d10 = black_box(10_u64);
            let d97 = black_box(97_u64);
            let mut acc = 0_u64;
            for &x in *xs {
                let q = x / d10;
                let r = x % d97;
                acc = acc.wrapping_add(q ^ r);
            }
            black_box(acc)
        },
    )?;
    check_linear_report(&rep_ref, BytesExpectation::ExpectZero)?;
    // On x86-64, hardware `div r64` is 1 microcoded instruction (~25-40 cycles) while
    // Granlund-Montgomery mul-high-shift is ~4 ALU instructions (~4 cycles). Verify
    // wall-clock speedup alongside linear RetiredInstructions + 0 B heap scaling.
    let t_fast = std::time::Instant::now();
    for _ in 0..64 {
        let mut acc = 0_u64;
        for &x in &inputs_l {
            acc = acc.wrapping_add(plan10.eval_div(x) ^ plan97.eval_mod(x, 97));
        }
        black_box(acc);
    }
    let fast_ns = t_fast.elapsed().as_nanos();
    let t_ref = std::time::Instant::now();
    for _ in 0..64 {
        let (d10, d97) = (black_box(10_u64), black_box(97_u64));
        let mut acc = 0_u64;
        for &x in &inputs_l {
            acc = acc.wrapping_add((x / d10) ^ (x % d97));
        }
        black_box(acc);
    }
    let ref_ns = t_ref.elapsed().as_nanos();
    eprintln!(
        "[perf_fast_div_const_pmu] wall speedup: fast={}ns vs idiv={}ns ({:.2}x)",
        fast_ns,
        ref_ns,
        ref_ns as f64 / fast_ns.max(1) as f64
    );
    assert!(
        fast_ns < ref_ns,
        "expected fast_div_const wall time ({fast_ns}ns) < hardware idiv ({ref_ns}ns)"
    );

    // O(1) scaling of plan computation itself.
    let rep_plan = check_scaling(
        "compute_fast_div_const_plan_o1",
        1024,
        7,
        |n| n as u64,
        |&n| {
            let max_v = black_box(1_000_000_u64 + (n & 15));
            let p1 = compute_fast_div_const_plan(max_v, black_box(10));
            let p2 = compute_fast_div_const_plan(max_v, black_box(97));
            black_box((p1, p2))
        },
    )?;
    rep_plan.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    rep_plan.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn t4_fail_closed_negative_controls_super_sub_and_alloc() -> TestRes {
    // 1. neg_super: quadratic workload must fail WorkLimitExceeded.
    let neg_super = check_scaling(
        "neg_super_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i) ^ black_box(j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_super, Err(BenchError::WorkLimitExceeded { .. })),
        "neg_super did not fail WorkLimitExceeded: {neg_super:?}"
    );

    // 2. neg_sub: linear LCG loop must fail SublinearLimitExceeded at both 1.5x and 2.0x.
    let neg_sub = check_scaling(
        "neg_sub_lcg_linear",
        256,
        5,
        |n| n,
        |&n| {
            let mut s = 1_u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    for cap in [O1_CAP, OLOGN_CAP] {
        assert!(
            matches!(
                neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: cap }),
                Err(BenchError::SublinearLimitExceeded { .. })
            ),
            "neg_sub did not fail Sublinear({cap}x): ratio={:.2}x",
            neg_sub.work_ratio
        );
    }

    // 3. neg_alloc: allocating inside ExpectZero must fail UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "neg_alloc_unexpected",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            keep(&v);
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "neg_alloc did not fail UnexpectedAllocation: {}->{} B",
        neg_alloc.bytes_small,
        neg_alloc.bytes_large
    );
    Ok(())
}
