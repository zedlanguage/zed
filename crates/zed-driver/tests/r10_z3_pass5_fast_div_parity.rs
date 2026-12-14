//! Offline Z3 Pass 5 verification suite for negative constant Euclidean
//! `FastDiv` (`d <= -2` and `d == i64::MIN`):
//! 1. CLIF zero-`sdiv` audit + dynamic-divisor negative control.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`,
//!    `< 1 MB` stripped ELF, 0 compiler symbols, `live_objects() == 0`).
//! 3. `zed-benchkit` `ZED_BENCH_REQUIRE_PMU=1` `1x -> 8x` `ExpectZero` scaling + negative control.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, RunConfig, SyntaxMode, build_aot, compile_source,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const NEG_DIV_CLIF_SRC: &str = r#"
type I64 = int[-9223372036854775808..=9223372036854775807];

neg_const_divs(a: I64) -> int = {
    min_d = -9223372036854775807 - 1;
    q_min = a div min_d;
    q_m2 = a div (-2);
    q_m8 = a div (-8);
    q_m3 = a div (-3);
    q_m7 = a div (-7);
    q_m10 = a div (-10);
    q_m255 = a div (-255);
    bitXor(
        bitXor(bitXor(q_min, q_m2), bitXor(q_m8, q_m3)),
        bitXor(bitXor(q_m7, q_m10), q_m255),
    )
};

dyn_div_neg_ctrl(a: I64, d: I64) -> int = a div d else #divByZero -> -1;

nonneg_and_arith(u: int[0..=100000], x: int[-1000..=1000], y: int[-1000..=1000]) -> int = {
    q = u div (-7);
    a = (x - y) + (x * y);
    b = (x * 0) + (x * 1) + (x * (-1)) + (x * 11) + (x + 5) + (x - 5);
    q + a + b
};

main() -> int = neg_const_divs(-123456789) + nonneg_and_arith(12345, 17, -9);
"#;

const NEG_DIV_PARITY_SRC: &str = r#"
type I64 = int[-9223372036854775808..=9223372036854775807];

mix(acc: int, v: int) -> int = bitXor(acc * 31 + 17, v);

check_neg_divs(a: I64) -> int = {
    min_d = -9223372036854775807 - 1;
    h0 = mix(0, a div min_d);
    h1 = mix(h0, a div (-2));
    h2 = mix(h1, a div (-3));
    h3 = mix(h2, a div (-5));
    h4 = mix(h3, a div (-7));
    h5 = mix(h4, a div (-8));
    h6 = mix(h5, a div (-10));
    h7 = mix(h6, a div (-255));
    mix(h7, a div (-1000000000))
};

run_all(xs: [I64], i: int[0..=32], acc: int) -> int =
    if i >= xs.len { acc } else {
        a = xs[i] else #outOfBounds -> 0;
        ni = if i < 32 then i + 1 else 32;
        run_all(xs, ni, bitXor(acc, check_neg_divs(a)))
    };

main() -> int = {
    min_i64 = -9223372036854775807 - 1;
    max_i64 = 9223372036854775807;
    xs: [I64] = [
        min_i64,
        min_i64 + 1,
        min_i64 + 2,
        -1000000000,
        -1024,
        -255,
        -15,
        -8,
        -7,
        -2,
        -1,
        0,
        1,
        2,
        7,
        8,
        15,
        255,
        1024,
        1000000000,
        max_i64 - 1,
        max_i64,
    ];
    run_all(xs, 0, 0)
};
"#;

#[test]
fn z3_pass5_neg_fast_div_clif_zero_sdiv_and_dynamic_negative_control() -> TestRes {
    let unit = compile_source(
        "z3_pass5_clif.zed",
        NEG_DIV_CLIF_SRC,
        CompileConfig::default(),
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let res = unit.residual().ok_or("missing residual")?;
    let inspected = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    let f_neg = inspected
        .iter()
        .find(|f| f.name == "neg_const_divs")
        .ok_or("missing neg_const_divs")?;
    assert!(
        !f_neg.clif.contains("sdiv"),
        "neg_const_divs must emit ZERO sdiv instructions:\n{}",
        f_neg.clif
    );
    assert!(
        f_neg.clif.contains("ushr ") && f_neg.clif.contains("umulhi"),
        "expected ushr (i64::MIN) and umulhi (odd neg divisors) in CLIF:\n{}",
        f_neg.clif
    );
    let f_dyn = inspected
        .iter()
        .find(|f| f.name == "dyn_div_neg_ctrl")
        .ok_or("missing dyn_div_neg_ctrl")?;
    assert!(
        f_dyn.clif.contains("sdiv"),
        "negative control: dynamic divisor must still emit sdiv:\n{}",
        f_dyn.clif
    );
    Ok(())
}

#[test]
fn z3_pass5_neg_fast_div_four_way_parity_and_sub1mb_elf() -> TestRes {
    let diff = verify_differential_with_mode(
        "z3_pass5_parity.zed",
        NEG_DIV_PARITY_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.jit_post_pe_canonical);

    let unit = compile_source(
        "z3_pass5_parity.zed",
        NEG_DIV_PARITY_SRC,
        CompileConfig::default(),
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "JIT leaked heap objects");
    assert_eq!(jit_out.canonical, diff.kernel_canonical);

    let out_dir = std::env::temp_dir().join(format!("zed_z3_pass5_aot_{}", std::process::id()));
    std::fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("z3_pass5_neg_div_aot");
    let aot = build_aot(&unit, &BuildConfig::new(&exe_path))?;
    let elf_bytes = std::fs::read(&aot.binary.path)?;
    let elf_audit = check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    assert!(
        elf_audit.total_bytes < 1_000_000,
        "stripped ELF must be < 1 MB, got {} bytes",
        elf_audit.total_bytes
    );
    let out = Command::new(&aot.binary.path).output()?;
    assert!(out.status.success(), "AOT ELF failed: {:?}", out.status);
    let stdout = String::from_utf8(out.stdout)?.trim().to_string();
    assert_eq!(stdout, diff.kernel_canonical, "AOT ELF output mismatch");
    eprintln!(
        "[z3_pass5_parity] 4-way canonical={} elf_bytes={} live_objects={}",
        diff.kernel_canonical, elf_audit.total_bytes, jit_out.live_objects
    );
    let _ = std::fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn z3_pass5_neg_fast_div_pmu_scaling_1x_to_8x_and_negative_control() -> TestRes {
    let src = r#"
neg_div_loop(i: int[0..=200000], n: int[0..=200000], acc: int[-1000000000..=1000000000]) -> int =
    if i >= n { acc } else {
        ni = if i < 200000 then i + 1 else 200000;
        q1 = i div (-7);
        q2 = i div (-8);
        q3 = i div (-9223372036854775807 - 1);
        step = q1 + q2 + q3;
        next_acc = if acc < 900000000 && acc > -900000000 then acc + step else step;
        neg_div_loop(ni, n, next_acc)
    };
main() -> int = neg_div_loop(0, 100, 0);
"#;
    let unit = compile_source_with_mode(
        "z3_pass5_scaling.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get("neg_div_loop")
        .ok_or("missing neg_div_loop")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    struct LoopFx {
        ctx: RefCell<RtContext>,
        n: i64,
    }
    let rep = check_scaling(
        "z3_pass5_neg_fast_div_zero_alloc",
        4_000,
        5,
        |n| LoopFx {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            n: n as i64,
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let a0 = OwnedWord::int(0);
            let a1 = OwnedWord::int(fx.n);
            let a2 = OwnedWord::int(0);
            let out = jit
                .call_by_name_owned(sym, &mut ctx, &[&a0, &a1, &a2])
                .expect("jit call");
            black_box(out.as_int());
            ctx.heap.release(out).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0);
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "work_ratio {:.2} > cap {:.2}",
        rep.work_ratio,
        LINEAR_WORK_CAP
    );
    eprintln!(
        "[z3_pass5_scaling] metric={:?} small={} large={} ratio={:.2}x bytes_large={}",
        rep.metric, rep.work_small, rep.work_large, rep.work_ratio, rep.bytes_large
    );

    // Negative control: ExpectZero MUST fail when the loop allocates per iteration.
    let neg_rep = check_scaling(
        "z3_pass5_neg_ctrl_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    let neg_err = neg_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_err, Err(BenchError::UnexpectedAllocation { .. })),
        "negative control must reject allocating workload, got {neg_err:?}"
    );
    Ok(())
}
