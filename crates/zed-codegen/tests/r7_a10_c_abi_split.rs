//! Regression tests for RV32ILP32 register/stack splitting, Cortex-M AAPCS32
//! rule C.5 splitting, Wasm32 single-element struct flattening, and AAPCS64
//! `long double` (`HfaBase::F128`) HFA classification.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::c_abi::{
    AbiRegClass, AbiStandard, CAbiTarget, CFieldDef, CFnPtrSig, CPrim, CTypeArena, HfaBase,
    HfaSummary, LayoutAttr, LayoutCache, ParamPassing, ReturnPassing, classify_call_abi,
    compute_call_abi_digest,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn rv32_named_args_skip_even_pairing_and_split_a7_with_stack() -> TestRes {
    let mut arena = CTypeArena::new();
    let i32_ty = arena.prim(CPrim::I32);
    let i64_ty = arena.prim(CPrim::I64);
    let void_ty = arena.prim(CPrim::Void);

    let mut rv32 = LayoutCache::new(CAbiTarget::Rv32Im, AbiStandard::C11);
    let sig_split = CFnPtrSig {
        ret: void_ty,
        params: vec![
            i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i64_ty,
        ],
        variadic: false,
    };
    let plan_split = classify_call_abi(&arena, &mut rv32, &sig_split)?;
    assert_eq!(
        plan_split.params[7].passing,
        ParamPassing::SplitRegStack {
            classes: vec![AbiRegClass::Integer],
            reg_indices: vec![7],
            stack_offset: 0,
            stack_bytes: 4,
        }
    );
    assert_eq!(plan_split.stack_arg_bytes, 16);
    let d1 = compute_call_abi_digest(&arena, &rv32, void_ty, &plan_split)?;

    let sig_stack = CFnPtrSig {
        ret: void_ty,
        params: vec![
            i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i64_ty,
        ],
        variadic: false,
    };
    let plan_stack = classify_call_abi(&arena, &mut rv32, &sig_stack)?;
    assert_eq!(
        plan_stack.params[8].passing,
        ParamPassing::StackMemory {
            offset: 0,
            size: 8,
            align: 8,
        }
    );
    let d2 = compute_call_abi_digest(&arena, &rv32, void_ty, &plan_stack)?;
    assert_ne!(d1, d2);
    Ok(())
}

#[test]
fn cortex_m_aapcs32_c5_splits_across_remaining_regs_and_stack() -> TestRes {
    let mut arena = CTypeArena::new();
    let i32_ty = arena.prim(CPrim::I32);
    let void_ty = arena.prim(CPrim::Void);
    let arr4 = arena.array(i32_ty, 4);
    let s16 = arena.c_struct("S16", vec![CFieldDef::new("v", arr4)], LayoutAttr::DEFAULT);
    let arr10 = arena.array(i32_ty, 10);
    let s40 = arena.c_struct("S40", vec![CFieldDef::new("v", arr10)], LayoutAttr::DEFAULT);

    let mut cm = LayoutCache::new(CAbiTarget::CortexM, AbiStandard::C11);
    let p1 = classify_call_abi(
        &arena,
        &mut cm,
        &CFnPtrSig {
            ret: void_ty,
            params: vec![i32_ty, s16],
            variadic: false,
        },
    )?;
    assert_eq!(
        p1.params[1].passing,
        ParamPassing::SplitRegStack {
            classes: vec![AbiRegClass::Integer; 3],
            reg_indices: vec![1, 2, 3],
            stack_offset: 0,
            stack_bytes: 4,
        }
    );
    assert_eq!(p1.stack_arg_bytes, 8);

    let p2 = classify_call_abi(
        &arena,
        &mut cm,
        &CFnPtrSig {
            ret: void_ty,
            params: vec![s40],
            variadic: false,
        },
    )?;
    assert_eq!(
        p2.params[0].passing,
        ParamPassing::SplitRegStack {
            classes: vec![AbiRegClass::Integer; 4],
            reg_indices: vec![0, 1, 2, 3],
            stack_offset: 0,
            stack_bytes: 24,
        }
    );

    let p3 = classify_call_abi(
        &arena,
        &mut cm,
        &CFnPtrSig {
            ret: void_ty,
            params: vec![i32_ty, i32_ty, i32_ty, i32_ty, s16],
            variadic: false,
        },
    )?;
    assert_eq!(
        p3.params[4].passing,
        ParamPassing::StackMemory {
            offset: 0,
            size: 16,
            align: 4,
        }
    );
    Ok(())
}

#[test]
fn wasm32_single_scalar_struct_unwraps_and_rejects_multi_or_union() -> TestRes {
    let mut arena = CTypeArena::new();
    let f64_ty = arena.prim(CPrim::F64);
    let i32_ty = arena.prim(CPrim::I32);
    let empty = arena.c_struct("Empty", Vec::new(), LayoutAttr::DEFAULT);
    let wrap_f64 = arena.c_struct(
        "WrapF64",
        vec![CFieldDef::new("z", empty), CFieldDef::new("d", f64_ty)],
        LayoutAttr::DEFAULT,
    );
    let arr1_wrap = arena.array(wrap_f64, 1);
    let pair = arena.c_struct(
        "Pair",
        vec![CFieldDef::new("a", i32_ty), CFieldDef::new("b", i32_ty)],
        LayoutAttr::DEFAULT,
    );
    let bitfield = arena.c_struct(
        "Bf",
        vec![CFieldDef::new("bits", i32_ty).with_bits(3)],
        LayoutAttr::DEFAULT,
    );
    let uni = arena.c_union(
        "Uni",
        vec![CFieldDef::new("d", f64_ty)],
        LayoutAttr::DEFAULT,
    );

    let mut wasm = LayoutCache::new(CAbiTarget::Wasm32, AbiStandard::C11);
    let p_single = classify_call_abi(
        &arena,
        &mut wasm,
        &CFnPtrSig {
            ret: wrap_f64,
            params: vec![wrap_f64, arr1_wrap, pair, bitfield, uni],
            variadic: false,
        },
    )?;
    assert_eq!(p_single.ret, ReturnPassing::WasmScalar);
    assert_eq!(p_single.params[0].passing, ParamPassing::WasmScalar);
    assert_eq!(p_single.params[1].passing, ParamPassing::WasmScalar);
    assert_eq!(
        p_single.params[2].passing,
        ParamPassing::IndirectByPtr { reg_index: None }
    );
    assert_eq!(
        p_single.params[3].passing,
        ParamPassing::IndirectByPtr { reg_index: None }
    );
    assert_eq!(
        p_single.params[4].passing,
        ParamPassing::IndirectByPtr { reg_index: None }
    );
    Ok(())
}

#[test]
fn aapcs64_long_double_pair_is_f128_hfa_in_direct_fp_regs() -> TestRes {
    let mut arena = CTypeArena::new();
    let ld = arena.prim(CPrim::LongDouble);
    let ld_pair = arena.c_struct(
        "LdPair",
        vec![CFieldDef::new("a", ld), CFieldDef::new("b", ld)],
        LayoutAttr::DEFAULT,
    );

    let mut arm = LayoutCache::new(CAbiTarget::Aarch64Aapcs64, AbiStandard::C11);
    let lay = arm.solve_type(&arena, ld_pair)?.clone();
    assert_eq!(
        lay.hfa,
        Some(HfaSummary {
            base: HfaBase::F128,
            count: 2,
        })
    );
    assert_eq!(HfaBase::F128.tag(), 3);

    let plan = classify_call_abi(
        &arena,
        &mut arm,
        &CFnPtrSig {
            ret: ld_pair,
            params: vec![ld_pair],
            variadic: false,
        },
    )?;
    assert_eq!(
        plan.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse; 2],
            reg_indices: vec![0, 1],
        }
    );
    assert_eq!(
        plan.ret,
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse; 2],
        }
    );
    Ok(())
}

#[test]
fn sysv_and_wasm_zero_sized_field_zero_bitfield_and_x87_array_edges() -> TestRes {
    let mut arena = CTypeArena::new();
    let u32_ty = arena.prim(CPrim::U32);
    let f64_ty = arena.prim(CPrim::F64);
    let ld_ty = arena.prim(CPrim::LongDouble);
    let zst = arena.c_struct("EmptyZst", vec![], LayoutAttr::DEFAULT);
    let zst_arr = arena.array(zst, 2);
    let ld_arr1 = arena.array(ld_ty, 1);

    let wasm_zst_wrap = arena.c_struct(
        "WasmZstWrap",
        vec![CFieldDef::new("z", zst_arr), CFieldDef::new("x", f64_ty)],
        LayoutAttr::DEFAULT,
    );
    let sysv_zero_bf = arena.c_struct(
        "SysvZeroBf",
        vec![
            CFieldDef::new("a", u32_ty).with_bits(4),
            CFieldDef::new("b", u32_ty),
        ],
        LayoutAttr::DEFAULT,
    );
    let sysv_ld_wrap = arena.c_struct(
        "SysvLdWrap",
        vec![CFieldDef::new("z", zst_arr), CFieldDef::new("v", ld_arr1)],
        LayoutAttr::DEFAULT,
    );

    let mut wasm = LayoutCache::new(CAbiTarget::Wasm32, AbiStandard::C11);
    let wp = classify_call_abi(
        &arena,
        &mut wasm,
        &CFnPtrSig {
            ret: wasm_zst_wrap,
            params: vec![wasm_zst_wrap],
            variadic: false,
        },
    )?;
    assert_eq!(wp.ret, ReturnPassing::WasmScalar);

    let mut sysv = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let sp = classify_call_abi(
        &arena,
        &mut sysv,
        &CFnPtrSig {
            ret: sysv_ld_wrap,
            params: vec![wasm_zst_wrap, sysv_zero_bf],
            variadic: false,
        },
    )?;
    assert_eq!(sp.ret, ReturnPassing::X87St0);
    assert_eq!(
        sp.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse],
            reg_indices: vec![0],
        }
    );
    Ok(())
}

#[test]
fn sysv_and_cortex_m_stack_area_overflow_rejected() -> TestRes {
    let mut arena = CTypeArena::new();
    let u8_ty = arena.prim(CPrim::U8);
    let u32_ty = arena.prim(CPrim::U32);
    let ld_ty = arena.prim(CPrim::LongDouble);
    let void_ty = arena.prim(CPrim::Void);
    let near_max_8 = arena.array(u8_ty, u64::MAX - 7);
    let near_max_2 = arena.array(u8_ty, u64::MAX - 2);
    let aligned16 = arena.c_struct(
        "Aligned16",
        vec![CFieldDef::new("x", ld_ty)],
        LayoutAttr::DEFAULT,
    );
    let mut sysv = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    assert!(
        classify_call_abi(
            &arena,
            &mut sysv,
            &CFnPtrSig {
                ret: void_ty,
                params: vec![near_max_8, aligned16],
                variadic: false,
            },
        )
        .is_err()
    );
    let mut cm = LayoutCache::new(CAbiTarget::CortexM, AbiStandard::C11);
    assert!(
        classify_call_abi(
            &arena,
            &mut cm,
            &CFnPtrSig {
                ret: void_ty,
                params: vec![u32_ty, u32_ty, u32_ty, u32_ty, near_max_2],
                variadic: false,
            },
        )
        .is_err()
    );
    Ok(())
}
