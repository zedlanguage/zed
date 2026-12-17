//! Hardware-PMU `1x -> 8x` scaling & negative-control suite for `zed-codegen` Slice A
//! (`c_abi`, `gpu::dlpack`, `mlir`, `strategy::spec_policy`, `wasm`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::AtomTable;
use zed_codegen::c_abi::{AbiStandard, CPrim, CTypeArena, CTypeId, emit_c_declarator};
use zed_codegen::gpu::dlpack::{
    DlDataType, DlDataTypeCode, DlDevice, DlDeviceType, build_dlpack_managed, encode_dlpack_words,
    verify_dlpack_words,
};
use zed_codegen::mlir::lower_mlir;
use zed_codegen::strategy::{
    ALL_TARGETS, SpeculativeSelectCandidate, evaluate_speculative_select,
    supports_speculative_select, target_profile,
};
use zed_codegen::wasm::{WasmHost, lower_wat};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, FuncId, ModuleBuilder, PrimOp, ZirModule, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[audit_codegen_slice_a_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn build_arith_zir(
    n: usize,
) -> Result<(ZirModule, Interner, AtomTable, FuncId), Box<dyn std::error::Error>> {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let sp = Span::synthetic();
    let ty = EdgeFact::typed(ZirType::Int);
    let (fid, root, _) = b.begin_function(names.intern("entry"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, mut acc) = b.emit_const(root, ConstVal::Int(Int::from(1)), ty.clone(), sp)?;
    let (_, one) = b.emit_const(root, ConstVal::Int(Int::from(1)), ty.clone(), sp)?;
    for _ in 0..n {
        acc = b
            .emit_prim(root, PrimOp::Add, &[acc, one], ty.clone(), sp)?
            .1;
    }
    b.set_region_results(root, &[acc])?;
    Ok((b.finish(), names, atoms, fid))
}

#[test]
fn c_abi_emit_declarator_linear() -> BenchRes {
    let mut arena = CTypeArena::new();
    let u64_ty = arena.prim(CPrim::U64);
    let ptr_ty = arena.ptr(u64_ty, true, false);
    let arr_ty = arena.array(ptr_ty, 4);
    let fn_ty = arena.fn_ptr(vec![u64_ty, ptr_ty], u64_ty, false);
    let ids: [CTypeId; 4] = [u64_ty, ptr_ty, arr_ty, fn_ty];
    let rep = check_scaling(
        "c_abi_emit_declarator_linear",
        256,
        15,
        |n| n,
        |&n| {
            let mut total = 0usize;
            for i in 0..n {
                let decl = emit_c_declarator(&arena, ids[i & 3], "sym", AbiStandard::C11);
                total = total.wrapping_add(decl.len());
            }
            black_box(total)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn dlpack_codec_encode_verify_linear() -> BenchRes {
    let dev = DlDevice {
        device_type: DlDeviceType::Cuda,
        device_id: 0,
    };
    let dtype = DlDataType {
        code: DlDataTypeCode::Float,
        bits: 32,
        lanes: 1,
    };
    let shape = [4i64, 8, 16];
    let backing = (4 * 8 * 16 * 4) as u64;
    let rep = check_scaling(
        "dlpack_codec_encode_verify_linear",
        512,
        15,
        |n| n,
        |&n| {
            let mut total = 0u64;
            for _ in 0..n {
                let mt = build_dlpack_managed(dev, dtype, &shape, &[], 0, backing, 0)
                    .expect("build_dlpack");
                let words = encode_dlpack_words(&mt);
                let elems = verify_dlpack_words(&words, backing).expect("verify_dlpack");
                total = total.wrapping_add(elems);
            }
            black_box(total)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn wasm_lower_linear() -> BenchRes {
    let rep = check_scaling(
        "wasm_lower_linear",
        64,
        15,
        |n| build_arith_zir(n).expect("build_arith_zir"),
        |(m, names, atoms, _entry)| {
            let wat = lower_wat(m, names, *atoms, WasmHost::Standalone).expect("lower_wat");
            black_box(wat.len())
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn mlir_lower_linear() -> BenchRes {
    let rep = check_scaling(
        "mlir_lower_linear",
        64,
        15,
        |n| build_arith_zir(n).expect("build_arith_zir").0,
        |m| {
            let mlir = lower_mlir(m, false).expect("lower_mlir");
            black_box(mlir.len())
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn strategy_spec_policy_o1_zero_alloc() -> BenchRes {
    let cand = SpeculativeSelectCandidate {
        is_cryptosafe_or_secret: false,
        has_external_side_effect: false,
        guard_independent_trap_free: true,
        disabled_by_flag: false,
        cond_est_us: 60,
        arm_est_us: 60,
        arm_count: 2,
        mem_headroom_pct_needed: 15,
    };
    let rep = check_scaling(
        "strategy_spec_policy_o1_zero_alloc",
        1_024,
        15,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..1_024usize {
                let kind = ALL_TARGETS[(n + i) % ALL_TARGETS.len()];
                let prof = target_profile(kind);
                let ok = evaluate_speculative_select(&prof, cand).is_ok();
                let sup = supports_speculative_select(kind, 60, 60);
                acc = acc.wrapping_add(u64::from(ok) + u64::from(sup));
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[audit_codegen_slice_a_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn neg_ctrl_quadratic() -> BenchRes {
    let err = check_scaling(
        "neg_ctrl_quadratic",
        64,
        11,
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
    )
    .expect_err("quadratic workload must fail Linear work check");
    assert!(
        matches!(err, BenchError::WorkLimitExceeded { .. }),
        "expected WorkLimitExceeded, got {err:?}"
    );
    Ok(())
}

#[test]
fn neg_ctrl_unexpected_alloc() -> BenchRes {
    let rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        512,
        11,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let err = rep
        .assert_bytes(BytesExpectation::ExpectZero)
        .expect_err("allocating workload must fail ExpectZero check");
    assert!(
        matches!(err, BenchError::UnexpectedAllocation { .. }),
        "expected UnexpectedAllocation, got {err:?}"
    );
    Ok(())
}
