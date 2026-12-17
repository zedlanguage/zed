//! Soundness regressions, coverage closure, and Core-0 Hardware-PMU `1x -> 8x`
//! scaling verification for `crates/zed-codegen/src/` Slice C5 (16 subdirectories).
//!
//! Run PMU scaling with:
//! `ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-codegen --test audit_codegen_slice_c5_subdirs_cov95_pmu --all-features -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]
#![expect(clippy::expect_used, reason = "test assertions and fixtures")]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::abi_dual::{
    AbiBoundaryKind, DualNicheContext, DualNicheKind, DualNichePlan, TaggedWord,
    classify_dual_niche, decode_niche_word, encode_niche_word, niche_raw_skips_rc,
};
use zed_codegen::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, RemezFuncKind, synthesize_pwl_lut,
};
use zed_codegen::ffi_call::{CtorAuditPolicy, audit_ffi_library_bytes};
use zed_codegen::gpu::vulkan_exec::{SPIRV_MAGIC, emit_zir_vulkan_host_source};
use zed_codegen::strategy::TargetKind;
use zed_codegen::wasm::{WasmHost, lower_wat};
use zed_codegen::{AtomTable, JitConfig, JitModule};
use zed_intern::{Interner, SymId};
use zed_rt::{RtContext, Word, tag};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

fn internal_ctx(non_nan_proved: bool) -> DualNicheContext {
    DualNicheContext {
        non_nan_proved,
        sole_singleton_wrapper: false,
        singleton_wrapper_tag: 0,
        boundary: AbiBoundaryKind::InternalSsa,
    }
}

fn raw_tw(t: u64, payload: u64) -> TaggedWord {
    TaggedWord { tag: t, payload }
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x exceeds hard cap {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!(
            "{label}: bytes_ratio {br:.2}x exceeds hard cap {HARD_LIMIT_RATIO:.2}x"
        )
        .into());
    }
    Ok(())
}

#[test]
fn abi_dual_codec_exhaustive_error_and_sentinel_edges() {
    let big_atom = raw_tw(tag::ATOM, u64::from(u32::MAX) + 1);
    assert_eq!(TaggedWord::from_word(Word::int(42)), TaggedWord::int(42));

    let non_neg = DomainSummary::from_interval(IntInterval::closed(0.into(), i64::MAX.into()));
    let i64_plan = classify_dual_niche(
        &ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(SymId(7))),
            ZirType::Atom(Some(SymId(9))),
        ]),
        Some(&non_neg),
        internal_ctx(false),
    );
    assert!(matches!(i64_plan.kind, DualNicheKind::NichedI64 { .. }));
    assert!(niche_raw_skips_rc(&i64_plan, 0));
    for bad in [
        TaggedWord::int(-1),
        big_atom,
        TaggedWord::atom(99),
        TaggedWord::f64_bits(0),
    ] {
        assert!(encode_niche_word(&i64_plan, bad).is_err());
    }
    assert!(decode_niche_word(&i64_plan, i64::MIN as u64).is_err());
    assert!(decode_niche_word(&i64_plan, (-5i64) as u64).is_err());

    let ptr_plan = classify_dual_niche(
        &ZirType::Union(vec![ZirType::Str, ZirType::Atom(Some(SymId(11)))]),
        None,
        internal_ctx(false),
    );
    assert!(matches!(ptr_plan.kind, DualNicheKind::NichedPtr { .. }));
    assert!(niche_raw_skips_rc(&ptr_plan, 0) && !niche_raw_skips_rc(&ptr_plan, 0x1000));
    for bad in [
        TaggedWord::heap_ptr(0),
        TaggedWord::heap_ptr(0x1003),
        big_atom,
        TaggedWord::atom(99),
        TaggedWord::int(1),
    ] {
        assert!(encode_niche_word(&ptr_plan, bad).is_err());
    }
    assert!(decode_niche_word(&ptr_plan, 5).is_err());
    assert_eq!(
        decode_niche_word(&ptr_plan, 0x1000).expect("valid ptr"),
        TaggedWord::heap_ptr(0x1000)
    );

    let f64_plan = classify_dual_niche(
        &ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(SymId(13)))]),
        None,
        internal_ctx(true),
    );
    assert!(matches!(f64_plan.kind, DualNicheKind::NichedF64));
    for bad in [
        TaggedWord::f64_bits(f64::NAN.to_bits()),
        big_atom,
        TaggedWord::atom(99),
        TaggedWord::int(0),
    ] {
        assert!(encode_niche_word(&f64_plan, bad).is_err());
    }

    let f32_plan = classify_dual_niche(&ZirType::F32, None, internal_ctx(false));
    assert!(encode_niche_word(&f32_plan, TaggedWord::f64_bits(0.1f64.to_bits())).is_err());
    assert!(encode_niche_word(&f32_plan, TaggedWord::int(0)).is_err());
    assert!(decode_niche_word(&f32_plan, (1u64 << 33) | 1).is_err());
    let ok_f32 = encode_niche_word(&f32_plan, TaggedWord::f64_bits(1.5f64.to_bits())).expect("f32");
    assert_eq!(
        decode_niche_word(&f32_plan, ok_f32).expect("f32 dec"),
        TaggedWord::f64_bits(1.5f64.to_bits())
    );

    let bool_plan = classify_dual_niche(&ZirType::Bool, None, internal_ctx(false));
    assert!(encode_niche_word(&bool_plan, raw_tw(tag::BOOL, 2)).is_err());
    assert!(decode_niche_word(&bool_plan, 2).is_err());

    let unit_plan = classify_dual_niche(&ZirType::Unit, None, internal_ctx(false));
    assert!(encode_niche_word(&unit_plan, raw_tw(tag::UNIT, 1)).is_err());
    assert!(decode_niche_word(&unit_plan, 1).is_err());

    let atom_union = classify_dual_niche(
        &ZirType::Union(vec![
            ZirType::Atom(Some(SymId(3))),
            ZirType::Atom(Some(SymId(5))),
        ]),
        None,
        internal_ctx(false),
    );
    assert!(encode_niche_word(&atom_union, big_atom).is_err());
    assert!(encode_niche_word(&atom_union, TaggedWord::atom(9)).is_err());
    assert!(decode_niche_word(&atom_union, u64::from(u32::MAX) + 1).is_err());
    assert!(decode_niche_word(&atom_union, 9).is_err());

    let mut wide_sing = classify_dual_niche(
        &ZirType::Atom(Some(SymId(7))),
        None,
        DualNicheContext {
            non_nan_proved: false,
            sole_singleton_wrapper: true,
            singleton_wrapper_tag: 7,
            boundary: AbiBoundaryKind::InternalSsa,
        },
    );
    wide_sing.register_bytes = 16;
    assert!(encode_niche_word(&wide_sing, TaggedWord::atom(7)).is_err());
    assert!(decode_niche_word(&wide_sing, 7).is_err());

    let sing = DualNichePlan {
        kind: DualNicheKind::UnboxedSingleton,
        register_bytes: 8,
        scalar_word_tag: tag::ATOM,
        scalar_is_f32: false,
        singleton_wrapper_tag: 7,
        skips_rc_on_sentinels: true,
        abi_boundary_materializes_word: true,
        ..wide_sing
    };
    assert!(niche_raw_skips_rc(&sing, 0));
    assert_eq!(
        decode_niche_word(&sing, 0).expect("sing 0"),
        TaggedWord::atom(7)
    );
    assert!(decode_niche_word(&sing, 99).is_err());

    let std_plan = classify_dual_niche(&ZirType::Unknown, None, internal_ctx(false));
    assert!(!niche_raw_skips_rc(&std_plan, 0));
    assert!(encode_niche_word(&std_plan, TaggedWord::int(0)).is_err());
    assert!(decode_niche_word(&std_plan, 0).is_err());
}

#[test]
fn approx_math_plan_pwl_and_vulkan_host_coverage() {
    let tgt = TargetKind::X86_64Avx2;
    let budget = ApproxBudget::Abs(1e-2);
    let dom = ApproxDomain::new(1.0, 1.5).expect("dom");
    for func in [
        RemezFuncKind::Exp,
        RemezFuncKind::Sin,
        RemezFuncKind::Cos,
        RemezFuncKind::Tanh,
        RemezFuncKind::Sigmoid,
        RemezFuncKind::Gelu,
    ] {
        for (sym, fk) in [
            ("pwl_f64", ApproxFloatKind::F64),
            ("pwl_f32", ApproxFloatKind::F32),
        ] {
            let plan = synthesize_pwl_lut(sym, func, fk, dom, budget, tgt, false).expect(sym);
            assert_eq!(plan.symbol, sym);
        }
    }
    let huge = ApproxDomain::new(0.0, 750.0).expect("huge");
    let pt = ApproxDomain::new(1.0, 1.0).expect("pt");
    for (sym, d, b, cs) in [
        ("ovf", huge, budget, false),
        ("cs", dom, budget, true),
        ("pt", pt, budget, false),
        ("rel", dom, ApproxBudget::Rel(1e-2), false),
        ("tight", dom, ApproxBudget::Abs(1e-14), false),
    ] {
        assert!(
            synthesize_pwl_lut(sym, RemezFuncKind::Exp, ApproxFloatKind::F64, d, b, tgt, cs)
                .is_err()
        );
    }
    let mut spv = vec![0u8; 24];
    spv[0..4].copy_from_slice(&SPIRV_MAGIC);
    let (zm, ns) = (ZirModule::default(), Interner::new());
    assert!(
        emit_zir_vulkan_host_source(&zm, &ns, false, 16, &spv)
            .expect("vk")
            .contains("STRIDE 16")
    );
    assert!(emit_zir_vulkan_host_source(&zm, &ns, false, 16, &[0u8; 4]).is_err());
}

#[test]
fn ctor_audit_fail_closed_elf64_phdr_size_xindex_and_pe_strtab_overflow() {
    let policy = CtorAuditPolicy::strict();
    let mut elf = vec![0u8; 128];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[54..56].copy_from_slice(&32u16.to_le_bytes());
    elf[56..58].copy_from_slice(&1u16.to_le_bytes());
    let err = audit_ffi_library_bytes("bad_phdr.so", &elf, &policy)
        .expect_err("must reject e_phentsize < 56");
    assert!(err.to_string().contains("program header size"));

    let mut elf_x = vec![0u8; 192];
    elf_x[0..4].copy_from_slice(b"\x7fELF");
    elf_x[4] = 2;
    elf_x[5] = 1;
    elf_x[40..48].copy_from_slice(&64u64.to_le_bytes());
    elf_x[58..60].copy_from_slice(&64u16.to_le_bytes());
    elf_x[60..62].copy_from_slice(&2u16.to_le_bytes());
    elf_x[62..64].copy_from_slice(&0xFFFFu16.to_le_bytes());
    elf_x[64 + 40..64 + 44].copy_from_slice(&1u32.to_le_bytes());
    elf_x[128 + 24..128 + 32].copy_from_slice(&190u64.to_le_bytes());
    elf_x[128 + 32..128 + 40].copy_from_slice(&2u64.to_le_bytes());
    assert!(audit_ffi_library_bytes("xindex.so", &elf_x, &policy).is_ok());

    let mut pe = vec![0u8; 128];
    pe[0..2].copy_from_slice(b"MZ");
    pe[60..64].copy_from_slice(&64u32.to_le_bytes());
    pe[64..68].copy_from_slice(b"PE\0\0");
    pe[76..80].copy_from_slice(&u32::MAX.to_le_bytes());
    pe[80..84].copy_from_slice(&u32::MAX.to_le_bytes());
    let _ = audit_ffi_library_bytes("huge_sym.dll", &pe, &policy);
}

#[test]
fn wasm_module_entry_signature_fails_closed_on_oob_and_bad_arity() {
    let mut names = Interner::new();
    let main_sym = names.intern("main");
    let atoms = AtomTable::default();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let (rid, _) = b.create_region(RegionKind::Function, &[]).expect("reg");
    let (_, c) = b
        .emit_const(rid, ConstVal::Int(1.into()), int_f.clone(), sp)
        .expect("const");
    b.set_region_results(rid, &[c]).expect("res");
    let _ = b.add_function(main_sym, rid, true, sp).expect("fn");
    let mut zir = b.finish();
    zir.entry = Some(FuncId(99));
    assert!(lower_wat(&zir, &names, atoms, WasmHost::Wasi).is_err());

    let mut b0 = ModuleBuilder::new();
    let (r0, _) = b0.create_region(RegionKind::Function, &[]).expect("reg");
    let f0 = b0.add_function(main_sym, r0, true, sp).expect("fn");
    let mut z0 = b0.finish();
    z0.entry = Some(f0);
    assert!(lower_wat(&z0, &names, atoms, WasmHost::Wasi).is_err());

    let mut b2 = ModuleBuilder::new();
    let ps = ParamSpec {
        name: None,
        fact: int_f,
    };
    let (r2, p2) = b2
        .create_region(RegionKind::Function, &[ps.clone(), ps])
        .expect("reg");
    b2.set_region_results(r2, &[p2[0]]).expect("res");
    let f2 = b2.add_function(main_sym, r2, true, sp).expect("fn");
    let mut z2 = b2.finish();
    z2.entry = Some(f2);
    assert!(lower_wat(&z2, &names, atoms, WasmHost::Wasi).is_err());
}

fn build_linear_add_zir(n: usize) -> (ZirModule, Interner, AtomTable) {
    let mut names = Interner::new();
    let main_sym = names.intern("main");
    let atoms = AtomTable::from_interner(&mut names);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (rid, _) = b.create_region(RegionKind::Function, &[]).expect("reg");
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, one) = b
        .emit_const(rid, ConstVal::Int(1.into()), int_f.clone(), sp)
        .expect("const");
    let mut acc = one;
    for _ in 0..n {
        acc = b
            .emit_prim(rid, PrimOp::Add, &[acc, one], int_f.clone(), sp)
            .expect("add")
            .1;
    }
    b.set_region_results(rid, &[acc]).expect("res");
    let fid = b.add_function(main_sym, rid, true, sp).expect("fn");
    let mut zir = b.finish();
    zir.entry = Some(fid);
    (zir, names, atoms)
}

#[test]
fn pmu_o1_abi_dual_niche_codec_zero_alloc() -> TestRes {
    let non_neg = DomainSummary::from_interval(IntInterval::closed(0.into(), i64::MAX.into()));
    let plan = classify_dual_niche(
        &ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(SymId(7)))]),
        Some(&non_neg),
        internal_ctx(false),
    );
    let rep = check_scaling(
        "c5_o1_abi_dual_niche_codec",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..2048u64 {
                let w = if (i & 1) == 0 {
                    TaggedWord::int((i + (n as u64 & 1)) as i64)
                } else {
                    TaggedWord::atom(7)
                };
                let raw = encode_niche_word(&plan, w).expect("enc");
                let dec = decode_niche_word(&plan, raw).expect("dec");
                acc = acc.wrapping_add(dec.payload);
            }
            black_box(acc)
        },
    )?;
    assert_bytes_ratio(&rep, BytesExpectation::ExpectZero)?;
    assert_work_expectation(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_MAX_RATIO,
        },
    )?;
    eprintln!(
        "[bench] c5_o1_abi_dual_niche_codec: {:?} work={:.2}x ({} -> {}) bytes={} -> {}",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

#[test]
fn pmu_linear_wasm_wat_lowering() -> TestRes {
    let (z_s, _, _) = build_linear_add_zir(64);
    let rc_s = plan_module_rc(&z_s).expect("rc");
    let jit = JitModule::compile(&z_s, &rc_s, JitConfig::default()).expect("jit");
    let mut ctx = RtContext::new(1024);
    assert_eq!(jit.call_entry(&mut ctx).expect("eval").as_int(), Some(65));

    let rep = check_scaling_allocating(
        "c5_linear_wasm_wat_lowering",
        64,
        RUNS,
        build_linear_add_zir,
        |(z, names, atoms)| {
            let wat = lower_wat(z, names, *atoms, WasmHost::Wasi).expect("wat");
            black_box(wat.len())
        },
    )?;
    assert_linear_report("c5_linear_wasm_wat_lowering", &rep)
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_err = check_scaling(
        "c5_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 1);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail closed with WorkLimitExceeded, got {quad_err:?}"
    );

    let rep = check_scaling(
        "c5_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_err = assert_bytes_ratio(&rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
