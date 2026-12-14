//! Adversarial audit verification: 4-way differential parity (`zed-kernel ==
//! Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, zero compiler symbols,
//! zero Perceus RC leaks) and `zed-benchkit` `1x -> 8x` hardware-PMU scaling
//! (with zero-alloc, allocating, and fail-closed negative controls).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, RunConfig, SyntaxMode, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const STAGE_CRYPTO_AND_PE_FAILURE_SRC: &str = r#"
@cryptosafe
ct_select(flag: bool, a: int, b: int) -> int =
    if flag { a + b } else { a - b };

safe_rat_div() -> int = {
    q = (1r / 0r) else #divByZero -> 7r;
    if q == 7r then 70 else 0
};

safe_nan_int() -> int = {
    n = int(0.0 / 0.0) else #notFinite -> 9;
    n
};

main() -> int = {
    c1 = ct_select(true, 10, 3);
    c2 = ct_select(false, 10, 3);
    c1 * 1000 + c2 * 100 + safe_rat_div() + safe_nan_int()
};
"#;

const KERNEL_AND_CODEGEN_LOOP_SRC: &str = r#"
sum_guarded(xs: [int]) -> int =
    loop i {
        initial .acc = 0;
        while i < xs.len;
        v = xs[i] else #outOfBounds -> -999;
        acc' = acc + v;
    }.acc;

count_oob_inclusive(xs: [int]) -> int =
    loop i {
        initial .oob = 0;
        while i <= xs.len;
        v = xs[i] else #outOfBounds -> -77;
        oob' = if v == -77 then oob + 1 else oob;
    }.oob;

tuple_order_and_eq() -> int = {
    eq = if (1, 2) == (1, 2) then 1 else 0;
    neq = if (1, 2) == (1, 3) then 0 else 1;
    m = min(1, 20);
    neq * 100 + eq * 10 + m
};

main() -> int = {
    xs = [3, 5, 7, 11];
    s = sum_guarded(xs);
    oob = count_oob_inclusive(xs);
    t = tuple_order_and_eq();
    s * 1000 + oob * 100 + t
};
"#;

fn verify_four_way_and_aot(name: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "[{name}] kernel != Pre-PE JIT"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "[{name}] kernel != Post-PE JIT"
    );
    assert_eq!(
        rep.kernel_canonical, rep.aot_canonical,
        "[{name}] kernel != stripped AOT ELF"
    );
    assert_eq!(rep.kernel_canonical, want, "[{name}] unexpected result");
    assert!(
        rep.aot_size_bytes < 1_000_000,
        "[{name}] stripped AOT ELF >= 1 MB: {}",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        &format!("{name}.zed"),
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{name}] compile errors: {:?}",
        unit.diagnostics
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, want, "[{name}] JIT result mismatch");
    assert_eq!(jit_out.live_objects, 0, "[{name}] JIT leaked objects");

    let tmp = std::env::temp_dir().join(format!("zed_audit_elf_{name}_{}", std::process::id()));
    let aot = build_aot(&unit, &BuildConfig::new(&tmp))?;
    assert!(aot.binary.size_bytes < 1_000_000);
    let elf = std::fs::read(&tmp)?;
    check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    let _ = std::fs::remove_file(&tmp);
    Ok(())
}

#[test]
fn four_way_parity_stage_pe_failure_and_cryptosafe() -> TestRes {
    // 13*1000 + 7*100 + 70 + 9 = 13779
    verify_four_way_and_aot(
        "audit_stage_crypto_pe",
        STAGE_CRYPTO_AND_PE_FAILURE_SRC,
        "int:13779",
    )
}

#[test]
fn four_way_parity_kernel_order_and_loop_bounds() -> TestRes {
    // s=26, oob=1, t=111 -> 26*1000 + 1*100 + 111 = 26211
    verify_four_way_and_aot(
        "audit_kernel_codegen_loop",
        KERNEL_AND_CODEGEN_LOOP_SRC,
        "int:26211",
    )
}

#[test]
fn benchkit_1x_to_8x_scaling_zero_alloc_alloc_and_negative_controls() -> TestRes {
    let src = r#"
@cryptosafe
ct_mix(a: int[0..=200000], b: int[-200000..=200000]) -> int[-400000..=400000] =
    if a < b { a + b } else { a - b };

zero_alloc_kernel(i: int[0..=200000], n: int[0..=200000], acc: int[-1000000000..=1000000000]) -> int =
    if i >= n { acc } else {
        ni = if i < 200000 then i + 1 else 200000;
        diff = if n >= i then n - i else 0;
        m = ct_mix(i, diff);
        next_acc = if acc < 900000000 && acc > -900000000 then acc + m else m;
        zero_alloc_kernel(ni, n, next_acc)
    };

alloc_kernel(n: int[0..=200000]) -> int = {
    xs = loop i {
        initial .out: [int] = [];
        while i < n;
        out' = out.push(i);
    }.out;
    xs.len
};

main() -> int = zero_alloc_kernel(0, 10, 0) + alloc_kernel(10);
"#;
    let unit = compile_source_with_mode(
        "audit_scaling.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let sym_zero = unit
        .interner
        .get("zero_alloc_kernel")
        .ok_or("missing zero_alloc_kernel")?;
    let sym_alloc = unit
        .interner
        .get("alloc_kernel")
        .ok_or("missing alloc_kernel")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Zero-alloc linear 1x -> 8x scaling.
    let small_z: usize = 2_048;
    let zero_arg = OwnedWord::int(0);
    let n_zs = OwnedWord::int(small_z as i64);
    let n_zl = OwnedWord::int((small_z * 8) as i64);
    let _ = jit.call_by_name_owned(sym_zero, &mut ctx, &[&zero_arg, &n_zs, &zero_arg])?;

    let rep_z = check_scaling(
        "audit_zero_alloc_crypto_loop_1x_8x",
        small_z,
        5,
        |n| n,
        |&n| {
            let arg = if n == small_z { &n_zs } else { &n_zl };
            let v = jit
                .call_by_name_owned(sym_zero, &mut ctx, &[&zero_arg, arg, &zero_arg])
                .expect("zero_alloc_kernel");
            black_box(v.as_int().expect("int"))
        },
    )?;
    rep_z.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep_z.work_ratio <= PREFERRED_RATIO, "{rep_z:?}");
    rep_z.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    eprintln!(
        "[benchkit] zero_alloc: work_ratio={:.3}x bytes_ratio={:?}",
        rep_z.work_ratio, rep_z.bytes_ratio
    );

    // 2. Allocating linear 1x -> 8x scaling (MustAllocate).
    let small_a: usize = 2_048;
    let n_as = OwnedWord::int(small_a as i64);
    let n_al = OwnedWord::int((small_a * 8) as i64);
    let _ = jit.call_by_name_owned(sym_alloc, &mut ctx, &[&n_as])?;

    let rep_a = check_scaling(
        "audit_alloc_push_loop_1x_8x",
        small_a,
        5,
        |n| n,
        |&n| {
            let arg = if n == small_a { &n_as } else { &n_al };
            let v = jit
                .call_by_name_owned(sym_alloc, &mut ctx, &[arg])
                .expect("alloc_kernel");
            black_box(v.as_int().expect("int"))
        },
    )?;
    rep_a.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep_a.work_ratio <= PREFERRED_RATIO, "{rep_a:?}");
    rep_a.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_a.bytes_ratio.unwrap_or(0.0) <= PREFERRED_RATIO,
        "{rep_a:?}"
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    eprintln!(
        "[benchkit] alloc_push: work_ratio={:.3}x bytes_ratio={:?}",
        rep_a.work_ratio, rep_a.bytes_ratio
    );

    // 3. Fail-closed negative controls:
    // (a) Allocating report MUST fail ExpectZero.
    assert!(
        rep_a.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "allocating workload must fail ExpectZero"
    );
    // (b) Quadratic 1x -> 8x workload MUST fail Linear work limit.
    let neg_res = check_scaling(
        "audit_negative_quadratic",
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
        matches!(neg_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_res:?}"
    );
    Ok(())
}
