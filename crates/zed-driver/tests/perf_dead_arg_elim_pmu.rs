//! End-to-end ZIR, 4-way differential parity, `< 1 MB` stripped AOT ELF audit,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling suite for interprocedural
//! dead-argument and unused-return-slot elimination (`dead_arg_elim`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source, compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_opt::dead_arg_elim::eliminate_dead_args;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{FuncId, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

/// Multi-helper workload with dead context/tag/debug parameters threaded across
/// recursive/non-inlined private helpers (zero heap allocation in hot loop).
const MULTI_HELPER_DEAD_ARGS: &str = r#"
local step_inner(
    acc: int,
    i: int,
    unused_tag: int,
    unused_scale: int,
    unused_bias: int,
    unused_flag: int
) -> int {
    k = (i * 13 + 7) mod 97;
    if k < 48 then acc + k * 3 + 1 else acc + bitXor(k, 21) + 2
}

local step_mid(
    acc: int,
    i: int,
    unused_tag: int,
    unused_scale: int,
    unused_bias: int,
    unused_flag: int
) -> int {
    a1 = step_inner(acc, i, unused_tag, unused_scale, unused_bias, unused_flag);
    step_inner(a1, i + 1, unused_tag + 1, unused_scale, unused_bias, unused_flag)
}

bench_dead_args(n: int[0..=200000]) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = step_mid(acc, i, i * 7, i + 3, i * 11, 42);
    }.acc
}

main() -> int = bench_dead_args(64);
"#;

/// Heap-allocated array passed as a dead parameter to a private helper:
/// verifies RC-balanced drop (`ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`).
const DEAD_HEAP_ARRAY_ARG: &str = r#"
local keep_scalar(x: int, unused_buf: [int], unused_tag: int) -> int {
    x * 5 + 3
}

bench_heap_drop(n: int[0..=256]) -> int {
    buf = loop k {
        initial .a = [];
        while k < 8;
        a' = a.push(k * 2);
    }.a;
    loop i {
        initial .acc = 0;
        while i < n;
        acc' = acc + keep_scalar(i, buf, i + 9);
    }.acc
}

main() -> int = bench_heap_drop(16);
"#;

/// `@cryptosafe` private helper with dead parameter must NOT be rewritten.
const CRYPTOSAFE_DEAD_ARG: &str = r#"
@cryptosafe
local secret_mix(x: int, unused_pad: int) -> int {
    (x * 31 + 17) mod 1021
}

main() -> int = secret_mix(42, 99);
"#;

struct CompiledFn {
    jit: JitModule,
    interner: Interner,
}

impl CompiledFn {
    fn build(tag: &str, src: &str, level: MiddleEndLevel) -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing function `{name}`").into())
    }

    fn call_i64_to_i64(&self, ctx: &mut RtContext, sym: SymId, n: usize) -> i64 {
        let mut err_msg: Option<String> = None;
        let mut out_val = 0i64;
        match i64::try_from(n) {
            Ok(v) => {
                let arg = OwnedWord::int(v);
                match self.jit.call_by_name_owned(sym, ctx, &[&arg]) {
                    Ok(out) => {
                        match out.as_ref(&ctx.heap) {
                            Ok(wref) => match wref.as_int() {
                                Some(iv) => out_val = iv,
                                None => err_msg = Some("non-i64 JIT result".to_owned()),
                            },
                            Err(e) => err_msg = Some(e.to_string()),
                        }
                        if let Err(e) = ctx.heap.release(out) {
                            err_msg = Some(e.to_string());
                        }
                    }
                    Err(e) => err_msg = Some(e.to_string()),
                }
            }
            Err(e) => err_msg = Some(e.to_string()),
        }
        assert_eq!(err_msg, None, "JIT entry call failed");
        assert_eq!(ctx.heap.live_objects(), 0, "heap leak after call");
        out_val
    }
}

fn find_func(m: &ZirModule, interner: &Interner, name: &str) -> Option<FuncId> {
    let target = interner.get(name)?;
    m.funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == target).then_some(fid))
}

#[test]
fn dead_arg_elim_reduces_private_param_counts_and_respects_cryptosafe() -> TestRes {
    // 1. Multi-helper transitive dead-parameter elimination on unoptimized ZIR.
    let unit = compile_source_with_mode(
        "multi_helper",
        MULTI_HELPER_DEAD_ARGS,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let mut m = res.residual_module.clone();
    let inner_fid = find_func(&m, &unit.interner, "step_inner").ok_or("missing step_inner")?;
    let mid_fid = find_func(&m, &unit.interner, "step_mid").ok_or("missing step_mid")?;
    let before_inner = m
        .regions
        .get(m.funcs.get(inner_fid).expect("func").body)
        .expect("reg")
        .params
        .len();
    let before_mid = m
        .regions
        .get(m.funcs.get(mid_fid).expect("func").body)
        .expect("reg")
        .params
        .len();
    assert_eq!(before_inner, 6);
    assert_eq!(before_mid, 6);

    let rep = eliminate_dead_args(&mut m)?;
    assert!(rep.changed(), "expected dead_arg_elim to drop dead params");
    assert_eq!(rep.params_eliminated, 8, "4 params each from inner & mid");
    assert_eq!(
        m.regions
            .get(m.funcs.get(inner_fid).expect("func").body)
            .expect("reg")
            .params
            .len(),
        2
    );
    assert_eq!(
        m.regions
            .get(m.funcs.get(mid_fid).expect("func").body)
            .expect("reg")
            .params
            .len(),
        2
    );

    // 2. Heap-allocated array parameter drop preserves Perceus RC balance.
    let heap_unit = compile_source_with_mode(
        "heap_drop",
        DEAD_HEAP_ARRAY_ARG,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let heap_res = heap_unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing heap residual")?;
    let mut hm = heap_res.residual_module.clone();
    let h_rep = eliminate_dead_args(&mut hm)?;
    assert_eq!(h_rep.params_eliminated, 2);
    let h_rc = zed_zir::plan_module_rc(&hm)?;
    zed_zir::verify_rc_balance(&hm, &h_rc)?;

    // 3. @cryptosafe helper must never have parameters dropped.
    let crypto_unit = compile_source_with_mode(
        "crypto_dead",
        CRYPTOSAFE_DEAD_ARG,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let crypto_res = crypto_unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing crypto residual")?;
    let mut cm = crypto_res.residual_module.clone();
    let c_fid = find_func(&cm, &crypto_unit.interner, "secret_mix").ok_or("missing secret_mix")?;
    let c_rep = eliminate_dead_args(&mut cm)?;
    assert!(!c_rep.changed());
    assert!(c_rep.cryptosafe_skipped >= 1);
    assert_eq!(
        cm.regions
            .get(cm.funcs.get(c_fid).expect("func").body)
            .expect("reg")
            .params
            .len(),
        2
    );
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_aot_elf() -> TestRes {
    for (tag, src) in [
        ("multi_helper_dead_args", MULTI_HELPER_DEAD_ARGS),
        ("dead_heap_array_arg", DEAD_HEAP_ARRAY_ARG),
        ("cryptosafe_dead_arg", CRYPTOSAFE_DEAD_ARG),
    ] {
        let d = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(d.kernel_canonical, d.jit_pre_pe_canonical, "{tag}: pre-PE");
        assert_eq!(
            d.kernel_canonical, d.jit_post_pe_canonical,
            "{tag}: post-PE"
        );
        assert_eq!(d.kernel_canonical, d.aot_canonical, "{tag}: AOT");
        assert!(
            d.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "{tag}: AOT >= 1MB ({} B)",
            d.aot_size_bytes
        );
        eprintln!(
            "[4way:{tag}] canonical={} aot={} B",
            d.aot_canonical, d.aot_size_bytes
        );
    }

    let unit = compile_source(
        "dead_arg_elf",
        MULTI_HELPER_DEAD_ARGS,
        CompileConfig::default(),
    )?;
    let elf_path =
        std::env::temp_dir().join(format!("zed_dead_arg_elim_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_path);
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let _ = fs::remove_file(&elf_path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "stripped ELF must have 0 debug bytes");
    assert!(
        extract_elf_rpaths(&bytes)?.is_empty(),
        "stripped ELF must have 0 RPATH entries"
    );
    Ok(())
}

#[test]
fn pmu_scaling_multi_helper_dead_args_zero_alloc_before_vs_after() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let off = CompiledFn::build("dead_args", MULTI_HELPER_DEAD_ARGS, MiddleEndLevel::Off)?;
    let rel = CompiledFn::build("dead_args", MULTI_HELPER_DEAD_ARGS, MiddleEndLevel::Release)?;
    let sym_off = off.sym("bench_dead_args")?;
    let sym_rel = rel.sym("bench_dead_args")?;

    let r_off = off.call_i64_to_i64(&mut ctx, sym_off, 1_000);
    let r_rel = rel.call_i64_to_i64(&mut ctx, sym_rel, 1_000);
    assert_eq!(r_off, r_rel, "Off vs Release result mismatch");

    let before = check_scaling(
        "dead_args_before_off",
        1_000,
        5,
        |n| n,
        |&n| black_box(off.call_i64_to_i64(&mut ctx, sym_off, n)),
    )?;
    let after = check_scaling(
        "dead_args_after_release",
        1_000,
        5,
        |n| n,
        |&n| black_box(rel.call_i64_to_i64(&mut ctx, sym_rel, n)),
    )?;
    after.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    after.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        after.work_ratio <= LINEAR_WORK_CAP,
        "work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        after.work_ratio
    );
    assert!(
        after.work_large < before.work_large,
        "expected retired-insn reduction at n=8000 (before={}, after={})",
        before.work_large,
        after.work_large
    );
    assert_eq!(after.bytes_small, 0);
    assert_eq!(after.bytes_large, 0);
    assert_eq!(ctx.heap.live_objects(), 0, "live_objects must be 0");
    eprintln!(
        "[pmu:dead_args] metric={:?} n1=1000: {}->{} n2=8000: {}->{} ratio={:.2}x bytes=0B",
        after.metric,
        before.work_small,
        after.work_small,
        before.work_large,
        after.work_large,
        after.work_ratio
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_super_sub_and_hidden_alloc() -> TestRes {
    // 1. Super-linear quadratic work must fail closed with WorkLimitExceeded.
    let quad = check_scaling(
        "neg_super_quadratic",
        250,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail closed with WorkLimitExceeded, got {quad:?}"
    );

    // 2. Sub-linear O(1) LCG work must fail WorkExpectation::Linear.
    let sub = check_scaling(
        "neg_sub_lcg_const",
        1_000,
        3,
        |n| n,
        |&n| {
            let mut st = (n as u64)
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            for _ in 0..64 {
                st = st.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            black_box(st)
        },
    )?;
    assert!(
        sub.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err(),
        "O(1) LCG control must fail linear scaling assertion"
    );

    // 3. Hidden heap allocation must fail ExpectZero and pass MustAllocate.
    let alloc_rep = check_scaling(
        "neg_hidden_alloc",
        1_000,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "hidden heap allocation must fail BytesExpectation::ExpectZero"
    );
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(alloc_rep.bytes_large > alloc_rep.bytes_small);
    Ok(())
}
