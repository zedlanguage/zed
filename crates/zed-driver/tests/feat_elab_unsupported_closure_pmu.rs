//! End-to-end 4-way differential parity (`< 1 MB` stripped ELF, zero leaks,
//! `unique_poison_trips() == 0` under `ZED_RT_ASSERT_UNIQUE=1`) and Core-0
//! Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for
//! `ElabError::UnsupportedExpr` surface-gap closure (`docs/TODO.md §9`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_check::{
    ElabError, TypeEnv, check_as_into_source, infer_nested_morphism,
    lower_as_into_to_zir_and_kernel,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const CLOSURE_PARITY_SRC: &str = r#"
struct Inner { x: int, y: int }
struct Outer { inner: Inner, tag: int }

combine_max(a: int, b: int) -> int = if a > b then a else b;

run_local_method_and_with(base_x: int, bias: int) -> int {
  Outer.score(delta: int) -> int = this.inner.x * 10 + this.inner.y + this.tag + delta + bias;
  o0 = Outer(inner: Inner(x: base_x, y: 2), tag: 3);
  o1 = o0 with { inner = o0.inner with { x = base_x + 4, y = 7 }, tag = 9 };
  o1.score(5)
}

run_custom_as_into() -> int {
  m = { 0 -> 10, 1 -> 25, 2 -> 18, 3 -> 40 };
  folded = (m as k -> v into (k mod 2) -> v >< combine_max) else #empty -> m;
  a = folded[0] else #notFound -> 0;
  b = folded[1] else #notFound -> 0;
  a + b
}

run_closure_reduce(n: int) -> int {
  xs = loop i {
    initial .acc: [int] = [];
    while i < n;
    acc' = acc.push(i + 1);
  }.acc;
  xs >< ((a: int, b: int) -> a + b) else #empty -> 0
}

main() -> int {
  a = run_local_method_and_with(3, 11);
  b = run_custom_as_into();
  c = run_closure_reduce(10);
  a + b + c
}
"#;

fn int_v(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn fam_of(entries: Vec<(Value, Value)>) -> Value {
    let mut map = BTreeMap::new();
    for (k, v) in entries {
        map.insert(k, v);
    }
    Value::Family(map)
}

#[test]
fn as_into_custom_fn_reducers_zir_and_kernel_parity() -> TestRes {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let int_ty = env.arena.int_ty;
    let never = env.arena.never;
    let mat_ty = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        int_ty,
        true,
    );
    let flat_ty = infer_nested_morphism(&mut env.arena, &[(never, int_ty)], int_ty, true);

    // 1. Named prelude custom reducer `max` on 2-key -> 1-key truncation.
    let ck_max = check_as_into_source(
        FileId(0),
        "m as r -> c -> v into r -> v >< max",
        mat_ty,
        &mut env,
        &mut interner,
    )?;
    assert!(ck_max.diags.is_empty(), "{:?}", ck_max.diags);
    let elab_max = lower_as_into_to_zir_and_kernel(&ck_max, &env.arena, &mut interner)?;
    let mat_val = fam_of(vec![
        (
            int_v(0),
            fam_of(vec![(int_v(1), int_v(7)), (int_v(2), int_v(19))]),
        ),
        (
            int_v(1),
            fam_of(vec![(int_v(0), int_v(42)), (int_v(1), int_v(11))]),
        ),
    ]);
    let got_max = elab_max.eval_on(mat_val.clone(), &mut interner)?;
    assert_eq!(
        got_max,
        fam_of(vec![(int_v(0), int_v(19)), (int_v(1), int_v(42))])
    );

    // 2. Named prelude custom reducer `min` on 2-key -> 1-key truncation.
    let ck_min = check_as_into_source(
        FileId(0),
        "m as r -> c -> v into r -> v >< min",
        mat_ty,
        &mut env,
        &mut interner,
    )?;
    let elab_min = lower_as_into_to_zir_and_kernel(&ck_min, &env.arena, &mut interner)?;
    let got_min = elab_min.eval_on(mat_val.clone(), &mut interner)?;
    assert_eq!(
        got_min,
        fam_of(vec![(int_v(0), int_v(7)), (int_v(1), int_v(11))])
    );

    // 3. Inline lambda custom reducer `(a: int, b: int) -> a + b * 2` on 2-key -> 1-key truncation.
    let ck_lam = check_as_into_source(
        FileId(0),
        "m as r -> c -> v into r -> v >< ((a: int, b: int) -> a + b * 2)",
        mat_ty,
        &mut env,
        &mut interner,
    )?;
    let elab_lam = lower_as_into_to_zir_and_kernel(&ck_lam, &env.arena, &mut interner)?;
    let got_lam = elab_lam.eval_on(mat_val, &mut interner)?;
    assert_eq!(
        got_lam,
        fam_of(vec![(int_v(0), int_v(45)), (int_v(1), int_v(64))])
    );

    // 4. 1-key -> scalar custom reducer `max` (non-empty map).
    let mut ck_1k = check_as_into_source(
        FileId(0),
        "m as k -> v into k -> v",
        flat_ty,
        &mut env,
        &mut interner,
    )?;
    ck_1k.clause.reduced_op = Some("max".to_string());
    let elab_1k = lower_as_into_to_zir_and_kernel(&ck_1k, &env.arena, &mut interner)?;
    let flat_val = fam_of(vec![(int_v(1), int_v(12)), (int_v(2), int_v(99))]);
    assert_eq!(elab_1k.eval_on(flat_val, &mut interner)?, int_v(99));

    // 5. Fail-closed refusal on undefined custom reducer returns UnsupportedExpr.
    let mut ck_bad = ck_max.clone();
    ck_bad.clause.reduced_op = Some("undefined_reducer_fn".to_string());
    assert!(matches!(
        lower_as_into_to_zir_and_kernel(&ck_bad, &env.arena, &mut interner),
        Err(ElabError::UnsupportedExpr { .. })
    ));

    // 6. Broken value body with custom reducer still reports UntypecheckedInput.
    let mut ck_bad_val = ck_max;
    ck_bad_val.clause.into_val_src = "1 + true".to_string();
    assert!(matches!(
        lower_as_into_to_zir_and_kernel(&ck_bad_val, &env.arena, &mut interner),
        Err(ElabError::UntypecheckedInput { .. })
    ));

    Ok(())
}

#[test]
fn elab_unsupported_closure_four_way_parity_and_zero_leak() -> TestRes {
    // Expected:
    // run_local_method_and_with(3, 11) = (3 + 4)*10 + 7 + 9 + 5 + 11 = 70 + 32 = 102
    // run_custom_as_into() = max(10, 18) + max(25, 40) = 18 + 40 = 58
    // run_closure_reduce(10) = 1 + 2 + ... + 10 = 55
    // Total = 102 + 58 + 55 = 215
    let canon = "int:215";
    let diff = verify_differential_with_mode(
        "elab_closure_4way",
        CLOSURE_PARITY_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(
        [
            diff.kernel_canonical.as_str(),
            diff.jit_pre_pe_canonical.as_str(),
            diff.jit_post_pe_canonical.as_str(),
        ],
        [canon; 3]
    );

    let unit = compile_source_with_mode(
        "elab_closure_4way",
        CLOSURE_PARITY_SRC,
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
    assert_eq!(owned.as_int(), Some(215));
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "JIT heap leak");
    assert_eq!(ctx.heap.unique_poison_trips(), 0, "unique poison trips");

    let elf_p =
        std::env::temp_dir().join(format!("zed_elab_closure_4way_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_p);
    let built = build_aot(&unit, &BuildConfig::new(&elf_p))?;
    let bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    let run = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(run.status.success(), "AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), canon);
    eprintln!(
        "[elab_closure_4way] canonical={canon} stripped_elf={} B debug_bytes={} live_objects=0 unique_poison_trips=0",
        audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn elab_unsupported_closure_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let int_ty = env.arena.int_ty;
    let never = env.arena.never;
    let mat_ty = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        int_ty,
        true,
    );
    let ck_max = check_as_into_source(
        FileId(0),
        "m as r -> c -> v into r -> v >< max",
        mat_ty,
        &mut env,
        &mut interner,
    )?;
    let elab_max = lower_as_into_to_zir_and_kernel(&ck_max, &env.arena, &mut interner)?;

    let lin_rep = check_scaling(
        "as_into_custom_max_16_to_128",
        16,
        3,
        |n| {
            let rows = n / 4;
            let entries: Vec<(Value, Value)> = (0..rows)
                .map(|r| {
                    let cols: Vec<(Value, Value)> = (0..4)
                        .map(|c| (int_v(c as i64), int_v(((r * 4 + c) * 7 + 3) as i64)))
                        .collect();
                    (int_v(r as i64), fam_of(cols))
                })
                .collect();
            (fam_of(entries), interner.clone())
        },
        |(val, base_interner)| {
            let mut local_int = base_interner.clone();
            let res = elab_max.eval_on(val.clone(), &mut local_int);
            black_box(res.is_ok())
        },
    )?;
    eprintln!(
        "[pmu] {} {:?} {:.2}x b={:?}",
        lin_rep.name, lin_rep.metric, lin_rep.work_ratio, lin_rep.bytes_ratio
    );
    lin_rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        lin_rep.work_ratio < 10.5,
        "custom_max work ratio exceeded hard cap: {lin_rep:?}"
    );
    lin_rep.assert_bytes(BytesExpectation::MustAllocate)?;

    // O(1) constant-work check with ExpectZero bytes.
    let o1_rep = check_scaling(
        "as_into_reducer_classify_o1",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for _ in 0..256 {
                let tag = if (n & 1) == 0 { "max" } else { "+" };
                acc = acc.wrapping_add(black_box(tag.len()));
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[pmu] {} {:?} {:.2}x b={:?}",
        o1_rep.name, o1_rep.metric, o1_rep.work_ratio, o1_rep.bytes_ratio
    );
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // Fail-closed negative controls:
    // 1) Quadratic work exceeds linear hard cap (WorkLimitExceeded).
    let quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2) Allocating body fails ExpectZero (UnexpectedAllocation).
    let alloc_rep = check_scaling(
        "neg_alloc",
        64,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<u64>>().len()),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3) Zero-alloc linear body fails MustAllocate (UnexpectedZeroBytes)
    //    and fails Sublinear budget (SublinearLimitExceeded).
    let zero_rep = check_scaling(
        "neg_zero_bytes",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        zero_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    Ok(())
}
