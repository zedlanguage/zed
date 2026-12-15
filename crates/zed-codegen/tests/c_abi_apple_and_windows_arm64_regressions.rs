//! Regression tests for Apple ARM64 (`CAbiTarget::Aarch64Apple`) and Windows
//! ARM64 (`CAbiTarget::Aarch64Windows`) C ABI layout and parameter passing:
//! - `long double` is `(8, 8)` with `HfaBase::F64` on both Apple ARM64 and
//!   Windows ARM64 (unlike `(16, 16)` IEEE quad on Linux AAPCS64).
//! - Windows ARM64 uses LLP64 (`sizeof(long) == 4`), MSVC bit-field packing,
//!   rejects `__int128`, and passes variadic floating-point parameters in GP
//!   registers / stack rather than FP/SIMD registers.
//! - Apple ARM64 packs spilled non-variadic stack parameters at their natural
//!   alignment (`1`, `2`, `4` bytes) rather than 8-byte minimum slots.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::c_abi::{
    AbiRegClass, AbiStandard, CAbiTarget, CFieldDef, CFnPtrSig, CLayoutError, CPrim, CTypeArena,
    HfaBase, HfaSummary, LayoutAttr, LayoutCache, ParamPassing, ReturnPassing, classify_call_abi,
    solve_type_layout, target_abi_spec,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn apple_arm64_and_windows_arm64_long_double_llp64_int128_and_bitfields() -> TestRes {
    let linux = target_abi_spec(CAbiTarget::Aarch64Aapcs64);
    let apple = target_abi_spec(CAbiTarget::Aarch64Apple);
    let win = target_abi_spec(CAbiTarget::Aarch64Windows);

    assert_eq!(CAbiTarget::Aarch64Apple.tag(), 7);
    assert_eq!(CAbiTarget::Aarch64Apple.name(), "aarch64-apple");
    assert_eq!(CAbiTarget::Aarch64Windows.tag(), 8);
    assert_eq!(CAbiTarget::Aarch64Windows.name(), "aarch64-windows");

    // 1. `long double` size/alignment: 16B on Linux AAPCS64 vs 8B on Apple/Windows ARM64.
    assert_eq!(linux.prim_layout(CPrim::LongDouble), Some((16, 16)));
    assert_eq!(apple.prim_layout(CPrim::LongDouble), Some((8, 8)));
    assert_eq!(win.prim_layout(CPrim::LongDouble), Some((8, 8)));

    // 2. LP64 vs LLP64 `long` and `__int128`.
    assert_eq!(apple.prim_layout(CPrim::CLong), Some((8, 8)));
    assert_eq!(win.prim_layout(CPrim::CLong), Some((4, 4)));
    assert_eq!(apple.prim_layout(CPrim::I128), Some((16, 16)));
    assert_eq!(win.prim_layout(CPrim::I128), None);

    let mut arena = CTypeArena::new();
    let t_ld = arena.prim(CPrim::LongDouble);
    let t_i128 = arena.prim(CPrim::I128);
    let t_u8 = arena.prim(CPrim::U8);
    let t_u32 = arena.prim(CPrim::U32);
    let ld_pair = arena.c_struct(
        "LdPair",
        vec![CFieldDef::new("x", t_ld), CFieldDef::new("y", t_ld)],
        LayoutAttr::DEFAULT,
    );

    // `struct { long double x, y; }` is 32B (2 x F128 HFA) on Linux vs 16B (2 x F64 HFA) on Apple & Windows.
    let lay_lin = solve_type_layout(
        &arena,
        ld_pair,
        CAbiTarget::Aarch64Aapcs64,
        AbiStandard::C11,
    )?;
    let lay_app = solve_type_layout(&arena, ld_pair, CAbiTarget::Aarch64Apple, AbiStandard::C11)?;
    let lay_win = solve_type_layout(
        &arena,
        ld_pair,
        CAbiTarget::Aarch64Windows,
        AbiStandard::C11,
    )?;
    assert_eq!(
        (lay_lin.size, lay_lin.hfa),
        (
            32,
            Some(HfaSummary {
                base: HfaBase::F128,
                count: 2
            })
        )
    );
    for lay in [&lay_app, &lay_win] {
        assert_eq!(
            (lay.size, lay.align, lay.hfa),
            (
                16,
                8,
                Some(HfaSummary {
                    base: HfaBase::F64,
                    count: 2
                })
            )
        );
    }

    // `__int128` fails closed on Windows ARM64 and succeeds on Apple ARM64.
    assert!(solve_type_layout(&arena, t_i128, CAbiTarget::Aarch64Apple, AbiStandard::C11).is_ok());
    assert!(matches!(
        solve_type_layout(&arena, t_i128, CAbiTarget::Aarch64Windows, AbiStandard::C11),
        Err(CLayoutError::UnsupportedPrimitive {
            target: CAbiTarget::Aarch64Windows,
            prim: CPrim::I128,
        })
    ));

    // MSVC bit-field rules on Windows ARM64 separate `u8 : 3` and `u32 : 5` into 8B total (vs 4B on Apple).
    let bf = arena.c_struct(
        "MixedBf",
        vec![
            CFieldDef::new("a", t_u8).with_bits(3),
            CFieldDef::new("b", t_u32).with_bits(5),
        ],
        LayoutAttr::DEFAULT,
    );
    let bf_app = solve_type_layout(&arena, bf, CAbiTarget::Aarch64Apple, AbiStandard::C11)?;
    let bf_win = solve_type_layout(&arena, bf, CAbiTarget::Aarch64Windows, AbiStandard::C11)?;
    assert_eq!(bf_app.size, 4);
    assert_eq!(bf_win.size, 8);
    Ok(())
}

#[test]
fn apple_arm64_natural_stack_packing_and_windows_arm64_variadic_gp_passing() -> TestRes {
    let mut arena = CTypeArena::new();
    let t_i64 = arena.prim(CPrim::I64);
    let t_u8 = arena.prim(CPrim::U8);
    let t_u16 = arena.prim(CPrim::U16);
    let t_u32 = arena.prim(CPrim::U32);
    let t_ld = arena.prim(CPrim::LongDouble);
    let ld_pair = arena.c_struct(
        "LdPair",
        vec![CFieldDef::new("x", t_ld), CFieldDef::new("y", t_ld)],
        LayoutAttr::DEFAULT,
    );

    // 8 x i64 fill x0..x7, then u8, u16, u32 spill to stack:
    // - Linux AAPCS64 / Windows ARM64: offsets 0, 8, 16 (8-byte slots).
    // - Apple ARM64: tightly packed at natural alignments -> offsets 0, 2, 4 (`stack_arg_bytes == 16`).
    let mut params = vec![t_i64; 8];
    params.extend_from_slice(&[t_u8, t_u16, t_u32]);
    let sig = CFnPtrSig {
        params,
        ret: ld_pair,
        variadic: false,
    };

    let mut app_cache = LayoutCache::new(CAbiTarget::Aarch64Apple, AbiStandard::C11);
    let app_plan = classify_call_abi(&arena, &mut app_cache, &sig)?;
    assert_eq!(
        app_plan.ret,
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse, AbiRegClass::Sse],
        }
    );
    assert_eq!(
        app_plan.params[8].passing,
        ParamPassing::StackMemory {
            offset: 0,
            size: 1,
            align: 1,
        }
    );
    assert_eq!(
        app_plan.params[9].passing,
        ParamPassing::StackMemory {
            offset: 2,
            size: 2,
            align: 2,
        }
    );
    assert_eq!(
        app_plan.params[10].passing,
        ParamPassing::StackMemory {
            offset: 4,
            size: 4,
            align: 4,
        }
    );
    assert_eq!(app_plan.stack_arg_bytes, 16);

    let mut win_cache = LayoutCache::new(CAbiTarget::Aarch64Windows, AbiStandard::C11);
    let win_plan = classify_call_abi(&arena, &mut win_cache, &sig)?;
    assert_eq!(
        win_plan.params[8].passing,
        ParamPassing::StackMemory {
            offset: 0,
            size: 1,
            align: 8,
        }
    );
    assert_eq!(
        win_plan.params[9].passing,
        ParamPassing::StackMemory {
            offset: 8,
            size: 2,
            align: 8,
        }
    );
    assert_eq!(win_plan.stack_arg_bytes, 32);

    // Non-variadic vs variadic float/HFA passing on Windows ARM64:
    let nonvar_fp = CFnPtrSig {
        params: vec![t_ld, ld_pair],
        ret: t_ld,
        variadic: false,
    };
    let p_nv = classify_call_abi(&arena, &mut win_cache, &nonvar_fp)?;
    assert_eq!(
        p_nv.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse],
            reg_indices: vec![0],
        }
    );
    assert_eq!(
        p_nv.params[1].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse, AbiRegClass::Sse],
            reg_indices: vec![1, 2],
        }
    );

    let var_fp = CFnPtrSig {
        params: vec![t_ld, ld_pair],
        ret: t_ld,
        variadic: true,
    };
    let p_var = classify_call_abi(&arena, &mut win_cache, &var_fp)?;
    assert_eq!(
        p_var.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer],
            reg_indices: vec![0],
        }
    );
    assert_eq!(
        p_var.params[1].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer, AbiRegClass::Integer],
            reg_indices: vec![1, 2],
        }
    );

    // Exhausted FP registers on `long double` spill path (both Apple slot_min=1 and Windows slot_min=8).
    let nine_ld = CFnPtrSig {
        params: vec![t_ld; 9],
        ret: t_ld,
        variadic: false,
    };
    let app_ld9 = classify_call_abi(&arena, &mut app_cache, &nine_ld)?;
    assert_eq!(
        app_ld9.params[8].passing,
        ParamPassing::StackMemory {
            offset: 0,
            size: 8,
            align: 8,
        }
    );
    Ok(())
}
