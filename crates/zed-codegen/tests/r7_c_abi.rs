//! Comprehensive C11/C++11 ABI layout solver, parameter/return classification,
//! `_Static_assert` emitter, and BLAKE3 digest test suite (`R7-03a/c-layout`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::c_abi::{
    ALL_C_ABI_TARGETS, AbiRegClass, AbiStandard, CAbiTarget, CEnumVariant, CFieldDef, CFnPtrSig,
    CLayoutError, CPrim, CTaggedVariant, CTypeArena, CTypeId, CallAbiPlan, Endianness, FieldEndian,
    HfaBase, HfaSummary, LayoutAttr, LayoutCache, PaddingGap, ParamPassing, ReturnPassing,
    TypeLayout, align_up_checked, check_pointer_alignment, classify_call_abi,
    compute_call_abi_digest, compute_type_abi_digest, emit_abi_hash_define, emit_c_type_decl,
    emit_static_asserts, is_valid_alignment, solve_all_layouts, solve_type_layout, target_abi_spec,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sv(a: &CTypeArena, id: CTypeId) -> Result<TypeLayout, CLayoutError> {
    solve_type_layout(a, id, CAbiTarget::SysVAmd64, AbiStandard::C11)
}

fn fd(name: &str, ty: CTypeId) -> CFieldDef {
    CFieldDef::new(name, ty)
}

fn dreg(classes: &[AbiRegClass], reg_indices: &[u8]) -> ParamPassing {
    ParamPassing::DirectRegs {
        classes: classes.to_vec(),
        reg_indices: reg_indices.to_vec(),
    }
}

fn dret(classes: &[AbiRegClass]) -> ReturnPassing {
    ReturnPassing::DirectRegs {
        classes: classes.to_vec(),
    }
}

fn ev(name: &str, value: i128) -> CEnumVariant {
    CEnumVariant {
        name: name.to_owned(),
        value,
    }
}

fn tv(name: &str, tag: i128, payload: Option<CTypeId>) -> CTaggedVariant {
    CTaggedVariant {
        name: name.to_owned(),
        tag,
        payload,
    }
}

fn call(
    a: &CTypeArena,
    c: &mut LayoutCache,
    params: &[CTypeId],
    ret: CTypeId,
) -> Result<CallAbiPlan, CLayoutError> {
    classify_call_abi(
        a,
        c,
        &CFnPtrSig {
            params: params.to_vec(),
            ret,
            variadic: false,
        },
    )
}

#[test]
fn target_specs_primitives_and_alignment_helpers() {
    assert_eq!(ALL_C_ABI_TARGETS.len(), 6);
    assert!(is_valid_alignment(1));
    assert!(is_valid_alignment(16));
    assert!(!is_valid_alignment(0));
    assert!(!is_valid_alignment(6));
    assert!(check_pointer_alignment(0x1000, 16));
    assert!(!check_pointer_alignment(0x1004, 8));
    assert!(!check_pointer_alignment(0x1000, 0));
    assert!(!check_pointer_alignment(0x1000, 3));
    assert_eq!(align_up_checked(0, 8), Some(0));
    assert_eq!(align_up_checked(9, 8), Some(16));
    assert_eq!(align_up_checked(u64::MAX - 2, 8), None);
    assert_eq!(align_up_checked(8, 0), None);
    assert_eq!(align_up_checked(8, 3), None);

    assert!(!FieldEndian::Native.needs_byte_swap(Endianness::Little));
    assert!(!FieldEndian::Little.needs_byte_swap(Endianness::Little));
    assert!(FieldEndian::Big.needs_byte_swap(Endianness::Little));
    assert!(FieldEndian::Little.needs_byte_swap(Endianness::Big));
    assert!(!FieldEndian::Big.needs_byte_swap(Endianness::Big));
    assert_eq!(Endianness::Little.tag(), 1);
    assert_eq!(Endianness::Big.tag(), 2);
    assert_eq!(AbiStandard::C11.name(), "c11");
    assert_eq!(AbiStandard::Cpp11.name(), "c++11");
    assert_eq!(format!("{}", CTypeId(7)), "ct7");

    let sysv = target_abi_spec(CAbiTarget::SysVAmd64);
    let aapcs = target_abi_spec(CAbiTarget::Aarch64Aapcs64);
    let win64 = target_abi_spec(CAbiTarget::Win64);
    let wasm = target_abi_spec(CAbiTarget::Wasm32);
    let rv32 = target_abi_spec(CAbiTarget::Rv32Im);
    let cm = target_abi_spec(CAbiTarget::CortexM);

    for t in ALL_C_ABI_TARGETS {
        let s = target_abi_spec(t);
        assert!(t.tag() >= 1 && !t.name().is_empty() && s.pointer_size >= 4);
    }
    let all_prims = [
        CPrim::Void,
        CPrim::Bool,
        CPrim::I8,
        CPrim::U8,
        CPrim::I16,
        CPrim::U16,
        CPrim::I32,
        CPrim::U32,
        CPrim::I64,
        CPrim::U64,
        CPrim::I128,
        CPrim::U128,
        CPrim::CLong,
        CPrim::CULong,
        CPrim::SizeT,
        CPrim::SSizeT,
        CPrim::PtrDiffT,
        CPrim::F32,
        CPrim::F64,
        CPrim::LongDouble,
    ];
    for (idx, p) in all_prims.iter().enumerate() {
        assert_eq!(usize::from(p.tag()), idx);
        assert!(!p.c_name().is_empty());
        let _ = (p.is_integer(), p.is_signed_int(), p.is_float());
        let _ = (
            sysv.prim_layout(*p),
            win64.prim_layout(*p),
            wasm.prim_layout(*p),
        );
    }
    assert_eq!(
        (
            sysv.prim_layout(CPrim::CLong),
            aapcs.prim_layout(CPrim::CLong),
            win64.prim_layout(CPrim::CLong),
            win64.prim_layout(CPrim::SizeT),
        ),
        (Some((8, 8)), Some((8, 8)), Some((4, 4)), Some((8, 8)))
    );
    assert_eq!(
        (
            wasm.prim_layout(CPrim::SizeT),
            rv32.prim_layout(CPrim::PtrDiffT),
            cm.prim_layout(CPrim::LongDouble),
            sysv.prim_layout(CPrim::LongDouble),
        ),
        (Some((4, 4)), Some((4, 4)), Some((8, 8)), Some((16, 16)))
    );
    assert_eq!(
        (
            sysv.prim_layout(CPrim::I128),
            win64.prim_layout(CPrim::I128),
            wasm.prim_layout(CPrim::U128),
            sysv.prim_layout(CPrim::Void),
        ),
        (Some((16, 16)), None, None, None)
    );
    assert_eq!(
        (
            sysv.int_prim_bits(CPrim::F64),
            sysv.int_prim_bits(CPrim::I32)
        ),
        (None, Some(32))
    );
    assert_eq!(AbiRegClass::NoClass.tag(), 0);
    assert_eq!(
        AbiRegClass::Memory.merge_sysv(AbiRegClass::Sse),
        AbiRegClass::Memory
    );
    assert_eq!(AbiRegClass::Memory.tag(), 3);
}

#[test]
fn struct_padding_nested_packed_aligned_and_explicit_offsets() -> TestRes {
    let mut arena = CTypeArena::new();
    assert!(arena.is_empty());
    let u8_ty = arena.prim(CPrim::U8);
    let u16_ty = arena.prim(CPrim::U16);
    let u32_ty = arena.prim(CPrim::U32);
    let u64_ty = arena.prim(CPrim::U64);
    let f64_ty = arena.prim(CPrim::F64);
    let clong_ty = arena.prim(CPrim::CLong);

    let mixed = arena.c_struct(
        "Mixed",
        vec![
            fd("a", u8_ty),
            fd("b", u64_ty).with_endian(FieldEndian::Big),
            fd("c", u16_ty),
        ],
        LayoutAttr::DEFAULT,
    );
    let lay = sv(&arena, mixed)?;
    assert_eq!((lay.size, lay.align, lay.trailing_padding), (24, 8, 6));
    assert_eq!(
        (
            lay.fields[0].offset,
            lay.fields[1].offset,
            lay.fields[2].offset
        ),
        (0, 8, 16)
    );
    assert_eq!(lay.padding_gaps, vec![PaddingGap { offset: 1, size: 7 }]);
    assert!(!lay.has_unaligned_field);

    let packed = arena.c_struct(
        "PackedMixed",
        vec![fd("a", u8_ty), fd("b", u64_ty), fd("c", u16_ty)],
        LayoutAttr::packed(1),
    );
    let play = sv(&arena, packed)?;
    assert_eq!(
        (
            play.size,
            play.align,
            play.fields[1].offset,
            play.fields[2].offset
        ),
        (11, 1, 1, 9)
    );
    assert!(play.has_unaligned_field);

    let explicit = arena.c_struct(
        "WireHeader",
        vec![
            fd("tag", u8_ty),
            fd("magic", u32_ty).with_offset(16),
            fd("val", u32_ty).with_align(8),
        ],
        LayoutAttr::aligned(32),
    );
    let elay = sv(&arena, explicit)?;
    assert_eq!(
        (
            elay.fields[0].offset,
            elay.fields[1].offset,
            elay.fields[2].offset
        ),
        (0, 16, 24)
    );
    assert_eq!(elay.align, 32);
    assert_eq!(elay.size, 32);
    assert_eq!(
        elay.padding_gaps,
        vec![
            PaddingGap {
                offset: 1,
                size: 15
            },
            PaddingGap {
                offset: 20,
                size: 4
            },
        ]
    );

    let host_long = arena.c_struct(
        "LongPair",
        vec![CFieldDef::new("x", clong_ty), CFieldDef::new("y", f64_ty)],
        LayoutAttr::packed_and_aligned(8, 8),
    );
    let sysv_l = solve_type_layout(&arena, host_long, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    let win64_l = solve_type_layout(&arena, host_long, CAbiTarget::Win64, AbiStandard::C11)?;
    assert_eq!((sysv_l.size, sysv_l.fields[1].offset), (16, 8));
    assert_eq!((win64_l.size, win64_l.fields[1].offset), (16, 8));
    assert_eq!(sysv_l.fields[0].size, 8);
    assert_eq!(win64_l.fields[0].size, 4);
    assert_eq!(
        win64_l.padding_gaps,
        vec![PaddingGap { offset: 4, size: 4 }]
    );
    Ok(())
}

#[test]
fn c11_vs_cpp11_empty_structs_and_bitfields_sysv_vs_win64() -> TestRes {
    let mut arena = CTypeArena::new();
    let empty = arena.c_struct("Empty", Vec::new(), LayoutAttr::DEFAULT);
    let empty_aligned = arena.c_struct("EmptyAligned", Vec::new(), LayoutAttr::aligned(8));

    let c11_e = sv(&arena, empty)?;
    let cpp_e = solve_type_layout(&arena, empty, CAbiTarget::SysVAmd64, AbiStandard::Cpp11)?;
    assert_eq!((c11_e.size, c11_e.align, c11_e.is_zero_sized), (0, 1, true));
    assert_eq!(
        (cpp_e.size, cpp_e.align, cpp_e.is_zero_sized),
        (1, 1, false)
    );

    let c11_ea = sv(&arena, empty_aligned)?;
    let cpp_ea = solve_type_layout(
        &arena,
        empty_aligned,
        CAbiTarget::SysVAmd64,
        AbiStandard::Cpp11,
    )?;
    assert_eq!((c11_ea.size, c11_ea.align), (0, 8));
    assert_eq!((cpp_ea.size, cpp_ea.align), (8, 8));

    let u32_ty = arena.prim(CPrim::U32);
    let u16_ty = arena.prim(CPrim::U16);
    let bf = arena.c_struct(
        "Flags",
        vec![
            fd("a", u32_ty).with_bits(5),
            fd("b", u16_ty).with_bits(7),
            fd("c", u32_ty).with_bits(25),
        ],
        LayoutAttr::DEFAULT,
    );
    let bf_sysv = sv(&arena, bf)?;
    let bf_win = solve_type_layout(&arena, bf, CAbiTarget::Win64, AbiStandard::C11)?;
    assert_eq!(
        (
            bf_sysv.fields[0].offset,
            bf_sysv.fields[1].offset,
            bf_sysv.fields[2].offset,
            bf_sysv.size
        ),
        (0, 0, 4, 8)
    );
    assert_eq!(bf_sysv.fields[1].bit_field.map(|b| b.bit_offset), Some(5));
    assert_eq!(
        (
            bf_win.fields[0].offset,
            bf_win.fields[1].offset,
            bf_win.fields[2].offset,
            bf_win.size
        ),
        (0, 4, 8, 12)
    );
    Ok(())
}

#[test]
fn unions_tagged_unions_enums_arrays_pointers_and_opaque() -> TestRes {
    let mut arena = CTypeArena::new();
    let u8_ty = arena.prim(CPrim::U8);
    let f32_ty = arena.prim(CPrim::F32);
    let f64_ty = arena.prim(CPrim::F64);
    let i32_ty = arena.prim(CPrim::I32);
    let void_ty = arena.prim(CPrim::Void);
    let ring = arena.opaque("Ring");
    let ring_ptr = arena.ptr(ring, false, true);
    let const_ptr = arena.ptr(u8_ty, true, false);
    let fn_ptr = arena.fn_ptr(vec![ring_ptr, i32_ty], void_ty, false);

    for target in ALL_C_ABI_TARGETS {
        let expect_ptr = target_abi_spec(target).pointer_size;
        for pid in [ring_ptr, const_ptr, fn_ptr] {
            let l = solve_type_layout(&arena, pid, target, AbiStandard::C11)?;
            assert_eq!((l.size, l.align), (expect_ptr, expect_ptr));
        }
    }

    let arr4 = arena.array(f32_ty, 4);
    let arr5 = arena.array(f32_ty, 5);
    let l4 = solve_type_layout(&arena, arr4, CAbiTarget::Aarch64Aapcs64, AbiStandard::C11)?;
    let l5 = solve_type_layout(&arena, arr5, CAbiTarget::Aarch64Aapcs64, AbiStandard::C11)?;
    assert_eq!(l4.size, 16);
    assert_eq!(
        l4.hfa,
        Some(HfaSummary {
            base: HfaBase::F32,
            count: 4
        })
    );
    assert_eq!((l5.size, l5.hfa), (20, None));

    let en = arena.c_enum("Status", CPrim::I32, vec![ev("Ok", 0), ev("Err", -1)]);
    let en_l = sv(&arena, en)?;
    assert_eq!((en_l.size, en_l.align), (4, 4));

    let arr2 = arena.array(f32_ty, 2);
    let hfa_u = arena.c_union(
        "FloatUnion",
        vec![fd("s", f32_ty), fd("v", arr2)],
        LayoutAttr::DEFAULT,
    );
    let hu_l = solve_type_layout(&arena, hfa_u, CAbiTarget::Aarch64Aapcs64, AbiStandard::C11)?;
    assert_eq!((hu_l.size, hu_l.align), (8, 4));
    assert_eq!(
        hu_l.hfa,
        Some(HfaSummary {
            base: HfaBase::F32,
            count: 2
        })
    );

    let mix_u = arena.c_union(
        "MixUnion",
        vec![fd("f", f32_ty), fd("d", f64_ty)],
        LayoutAttr::aligned(16),
    );
    let mu_l = sv(&arena, mix_u)?;
    assert_eq!(
        (mu_l.size, mu_l.align, mu_l.trailing_padding, mu_l.hfa),
        (16, 16, 8, None)
    );

    let tu = arena.tagged_union(
        "ResultVal",
        CPrim::U8,
        vec![tv("none", 0, None), tv("num", 1, Some(f64_ty))],
        LayoutAttr::DEFAULT,
    );
    let tu_l = sv(&arena, tu)?;
    assert_eq!(
        (tu_l.size, tu_l.align, tu_l.tag_size, tu_l.payload_offset),
        (16, 8, Some(1), Some(8))
    );
    assert_eq!(tu_l.padding_gaps, vec![PaddingGap { offset: 1, size: 7 }]);

    let tag_only = arena.tagged_union(
        "UnitEnum",
        CPrim::U16,
        vec![tv("a", 10, None)],
        LayoutAttr::DEFAULT,
    );
    let to_l = sv(&arena, tag_only)?;
    assert_eq!((to_l.size, to_l.align, to_l.payload_offset), (2, 2, None));
    Ok(())
}

#[test]
fn layout_errors_overflow_cycles_and_invalid_defs() {
    let mut arena = CTypeArena::new();
    let i32_ty = arena.prim(CPrim::I32);
    let f64_ty = arena.prim(CPrim::F64);
    let void_ty = arena.prim(CPrim::Void);
    let i128_ty = arena.prim(CPrim::I128);
    let ring = arena.opaque("Ring");

    assert!(matches!(
        sv(&arena, CTypeId(999)),
        Err(CLayoutError::UnknownTypeId(CTypeId(999)))
    ));
    assert!(matches!(
        sv(&arena, void_ty),
        Err(CLayoutError::VoidValue { .. })
    ));
    assert!(matches!(
        sv(&arena, ring),
        Err(CLayoutError::OpaqueByValue { .. })
    ));
    assert!(matches!(
        solve_type_layout(&arena, i128_ty, CAbiTarget::Win64, AbiStandard::C11),
        Err(CLayoutError::UnsupportedPrimitive { .. })
    ));

    let zarr = arena.array(i32_ty, 0);
    let big_arr = arena.array(f64_ty, u64::MAX / 4);
    assert!(matches!(
        sv(&arena, zarr),
        Err(CLayoutError::ZeroLengthArray { .. })
    ));
    assert!(matches!(
        sv(&arena, big_arr),
        Err(CLayoutError::SizeOverflow { .. })
    ));

    let bad_pack = arena.c_struct("BP", vec![fd("a", i32_ty)], LayoutAttr::packed(3));
    let bad_align = arena.c_struct("BA", vec![fd("a", i32_ty)], LayoutAttr::aligned(0));
    let bad_fa = arena.c_struct(
        "BFA",
        vec![fd("a", i32_ty).with_align(5)],
        LayoutAttr::DEFAULT,
    );
    let dup = arena.c_struct(
        "Dup",
        vec![fd("a", i32_ty), fd("a", i32_ty)],
        LayoutAttr::DEFAULT,
    );
    let ovl = arena.c_struct(
        "Ovl",
        vec![fd("a", f64_ty), fd("b", i32_ty).with_offset(4)],
        LayoutAttr::DEFAULT,
    );
    let mis = arena.c_struct(
        "Mis",
        vec![fd("a", i32_ty).with_offset(2)],
        LayoutAttr::DEFAULT,
    );
    let off_ovf = arena.c_struct(
        "OffOvf",
        vec![fd("a", f64_ty).with_offset(u64::MAX - 7)],
        LayoutAttr::DEFAULT,
    );
    assert!(matches!(
        sv(&arena, bad_pack),
        Err(CLayoutError::InvalidPack { .. })
    ));
    assert!(matches!(
        sv(&arena, bad_align),
        Err(CLayoutError::InvalidAlignment { .. })
    ));
    assert!(matches!(
        sv(&arena, bad_fa),
        Err(CLayoutError::InvalidAlignment { .. })
    ));
    assert!(matches!(
        sv(&arena, dup),
        Err(CLayoutError::DuplicateMember { .. })
    ));
    assert!(matches!(
        sv(&arena, ovl),
        Err(CLayoutError::ExplicitOffsetOverlap { .. })
    ));
    assert!(matches!(
        sv(&arena, mis),
        Err(CLayoutError::ExplicitOffsetMisaligned { .. })
    ));
    assert!(matches!(
        sv(&arena, off_ovf),
        Err(CLayoutError::OffsetOverflow { .. })
    ));

    let bf_float = arena.c_struct(
        "BFF",
        vec![fd("f", f64_ty).with_bits(4)],
        LayoutAttr::DEFAULT,
    );
    let bf_zero = arena.c_struct(
        "BFZ",
        vec![fd("x", i32_ty).with_bits(0)],
        LayoutAttr::DEFAULT,
    );
    let bf_wide = arena.c_struct(
        "BFW",
        vec![fd("x", i32_ty).with_bits(33)],
        LayoutAttr::DEFAULT,
    );
    let bf_at = arena.c_struct(
        "BFA",
        vec![fd("x", i32_ty).with_bits(4).with_offset(0)],
        LayoutAttr::DEFAULT,
    );
    let bf_u = arena.c_union(
        "BFU",
        vec![fd("x", i32_ty).with_bits(4)],
        LayoutAttr::DEFAULT,
    );
    for tid in [bf_float, bf_zero, bf_wide, bf_at, bf_u] {
        assert!(matches!(
            sv(&arena, tid),
            Err(CLayoutError::InvalidBitField { .. })
        ));
    }

    let empty_u = arena.c_union("EU", Vec::new(), LayoutAttr::DEFAULT);
    let bad_en_repr = arena.c_enum("BER", CPrim::F64, Vec::new());
    let bad_en_val = arena.c_enum("BEV", CPrim::U8, vec![ev("TooBig", 256)]);
    let dup_en = arena.c_enum("DE", CPrim::I32, vec![ev("A", 1), ev("A", 2)]);
    let dup_tag = arena.tagged_union(
        "DT",
        CPrim::U8,
        vec![tv("a", 1, None), tv("b", 1, None)],
        LayoutAttr::DEFAULT,
    );
    let bad_fp = arena.fn_ptr(vec![void_ty], void_ty, false);
    assert!(matches!(
        sv(&arena, empty_u),
        Err(CLayoutError::EmptyUnion { .. })
    ));
    assert!(matches!(
        sv(&arena, bad_en_repr),
        Err(CLayoutError::InvalidEnumRepr { .. })
    ));
    assert!(matches!(
        sv(&arena, bad_en_val),
        Err(CLayoutError::EnumValueOutOfRange { .. })
    ));
    assert!(matches!(
        sv(&arena, dup_en),
        Err(CLayoutError::DuplicateMember { .. })
    ));
    assert!(matches!(
        sv(&arena, dup_tag),
        Err(CLayoutError::DuplicateDiscriminant { .. })
    ));
    assert!(matches!(
        sv(&arena, bad_fp),
        Err(CLayoutError::VoidValue { .. })
    ));

    let mut cyc = CTypeArena::new();
    let self_id = CTypeId(0);
    let allocated = cyc.c_struct("Cyclic", vec![fd("self_val", self_id)], LayoutAttr::DEFAULT);
    assert_eq!(allocated, self_id);
    assert!(matches!(
        sv(&cyc, self_id),
        Err(CLayoutError::CycleDetected { .. })
    ));
}

#[test]
fn abi_classification_across_all_six_targets() -> TestRes {
    let mut arena = CTypeArena::new();
    let void_ty = arena.prim(CPrim::Void);
    let i32_ty = arena.prim(CPrim::I32);
    let i64_ty = arena.prim(CPrim::I64);
    let f32_ty = arena.prim(CPrim::F32);
    let f64_ty = arena.prim(CPrim::F64);
    let u8_ty = arena.prim(CPrim::U8);

    let pair = arena.c_struct(
        "Pair",
        vec![fd("k", i64_ty), fd("v", f64_ty)],
        LayoutAttr::DEFAULT,
    );
    let vec3 = arena.c_struct(
        "Vec3",
        vec![fd("x", f32_ty), fd("y", f32_ty), fd("z", f32_ty)],
        LayoutAttr::DEFAULT,
    );
    let big = arena.c_struct(
        "Big",
        vec![fd("a", i64_ty), fd("b", i64_ty), fd("c", i64_ty)],
        LayoutAttr::DEFAULT,
    );
    let tri = arena.c_struct(
        "Tri",
        vec![fd("a", u8_ty), fd("b", u8_ty), fd("c", u8_ty)],
        LayoutAttr::DEFAULT,
    );
    let empty_c11 = arena.c_struct("Zero", Vec::new(), LayoutAttr::DEFAULT);

    let mut sysv = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let sysv_plan = call(
        &arena,
        &mut sysv,
        &[
            pair, vec3, big, empty_c11, i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i32_ty,
        ],
        pair,
    )?;
    assert_eq!(
        sysv_plan.ret,
        dret(&[AbiRegClass::Integer, AbiRegClass::Sse])
    );
    assert_eq!(
        sysv_plan.params[0].passing,
        dreg(&[AbiRegClass::Integer, AbiRegClass::Sse], &[0, 0])
    );
    assert_eq!(
        sysv_plan.params[1].passing,
        dreg(&[AbiRegClass::Sse, AbiRegClass::Sse], &[1, 2])
    );
    assert!(matches!(
        sysv_plan.params[2].passing,
        ParamPassing::StackMemory { size: 24, .. }
    ));
    assert_eq!(sysv_plan.params[3].passing, ParamPassing::ZeroSized);
    assert!(matches!(
        sysv_plan.params[9].passing,
        ParamPassing::StackMemory { .. }
    ));

    let sysv_sret = call(&arena, &mut sysv, &[i64_ty], big)?;
    assert_eq!(
        sysv_sret.ret,
        ReturnPassing::IndirectSret {
            consumes_int_arg_reg: true
        }
    );
    assert_eq!(
        sysv_sret.params[0].passing,
        dreg(&[AbiRegClass::Integer], &[1])
    );

    let mut aapcs = LayoutCache::new(CAbiTarget::Aarch64Aapcs64, AbiStandard::C11);
    let aapcs_hfa = call(&arena, &mut aapcs, &[vec3, pair, big], vec3)?;
    assert_eq!(aapcs_hfa.ret, dret(&[AbiRegClass::Sse; 3]));
    assert_eq!(
        aapcs_hfa.params[0].passing,
        dreg(&[AbiRegClass::Sse; 3], &[0, 1, 2])
    );
    assert_eq!(
        aapcs_hfa.params[1].passing,
        dreg(&[AbiRegClass::Integer; 2], &[0, 1])
    );
    assert_eq!(
        aapcs_hfa.params[2].passing,
        ParamPassing::IndirectByPtr { reg_index: Some(2) }
    );
    let aapcs_big_ret = call(&arena, &mut aapcs, &[i64_ty], big)?;
    assert_eq!(
        aapcs_big_ret.ret,
        ReturnPassing::IndirectSret {
            consumes_int_arg_reg: false
        }
    );
    assert_eq!(
        aapcs_big_ret.params[0].passing,
        dreg(&[AbiRegClass::Integer], &[0])
    );

    let mut win64 = LayoutCache::new(CAbiTarget::Win64, AbiStandard::C11);
    let win_plan = call(
        &arena,
        &mut win64,
        &[f64_ty, tri, i32_ty, pair, i64_ty],
        f64_ty,
    )?;
    assert_eq!(win_plan.shadow_space_bytes, 32);
    assert_eq!(win_plan.ret, dret(&[AbiRegClass::Sse]));
    assert_eq!(win_plan.params[0].passing, dreg(&[AbiRegClass::Sse], &[0]));
    assert_eq!(
        win_plan.params[1].passing,
        ParamPassing::IndirectByPtr { reg_index: Some(1) }
    );
    assert_eq!(
        win_plan.params[3].passing,
        ParamPassing::IndirectByPtr { reg_index: Some(3) }
    );
    assert!(matches!(
        win_plan.params[4].passing,
        ParamPassing::StackMemory { .. }
    ));

    let mut wasm = LayoutCache::new(CAbiTarget::Wasm32, AbiStandard::C11);
    let wasm_plan = call(&arena, &mut wasm, &[i32_ty, pair], pair)?;
    assert_eq!(
        wasm_plan.ret,
        ReturnPassing::IndirectSret {
            consumes_int_arg_reg: false
        }
    );
    assert_eq!(wasm_plan.params[0].passing, ParamPassing::WasmScalar);
    assert_eq!(
        wasm_plan.params[1].passing,
        ParamPassing::IndirectByPtr { reg_index: None }
    );

    let mut rv32 = LayoutCache::new(CAbiTarget::Rv32Im, AbiStandard::C11);
    let rv_plan = call(&arena, &mut rv32, &[i32_ty, i64_ty, pair], i64_ty)?;
    assert_eq!(rv_plan.ret, dret(&[AbiRegClass::Integer; 2]));
    assert_eq!(
        rv_plan.params[1].passing,
        dreg(&[AbiRegClass::Integer; 2], &[2, 3])
    );
    assert_eq!(
        rv_plan.params[2].passing,
        ParamPassing::IndirectByPtr { reg_index: Some(4) }
    );

    let mut cm = LayoutCache::new(CAbiTarget::CortexM, AbiStandard::C11);
    assert!(matches!(
        call(&arena, &mut cm, &[i32_ty, i64_ty, void_ty], vec3),
        Err(CLayoutError::VoidValue { .. })
    ));
    let cm_ok = call(&arena, &mut cm, &[i32_ty, i64_ty, i32_ty, i32_ty], vec3)?;
    assert_eq!(
        cm_ok.ret,
        ReturnPassing::IndirectSret {
            consumes_int_arg_reg: true
        }
    );
    assert!(matches!(
        cm_ok.params[3].passing,
        ParamPassing::StackMemory { .. }
    ));

    let ld = arena.prim(CPrim::LongDouble);
    let i128_ty = arena.prim(CPrim::I128);
    let arr2f = arena.array(f32_ty, 2);
    let sysv_extra = call(&arena, &mut sysv, &[ld, arr2f], void_ty)?;
    assert_eq!(sysv_extra.ret, ReturnPassing::Void);
    assert!(matches!(
        sysv_extra.params[0].passing,
        ParamPassing::StackMemory { .. }
    ));

    let aapcs_spill = call(
        &arena,
        &mut aapcs,
        &[
            vec3, vec3, vec3, i64_ty, i128_ty, i64_ty, i64_ty, i64_ty, i64_ty, i64_ty, big, i64_ty,
        ],
        i64_ty,
    )?;
    assert!(matches!(
        aapcs_spill.params[2].passing,
        ParamPassing::StackMemory { .. }
    ));
    assert_eq!(
        aapcs_spill.params[10].passing,
        ParamPassing::IndirectByPtr { reg_index: None }
    );

    let win_sret = call(&arena, &mut win64, &[i32_ty, i32_ty, i32_ty, big], big)?;
    assert!(matches!(
        win_sret.ret,
        ReturnPassing::IndirectSret {
            consumes_int_arg_reg: true
        }
    ));
    assert_eq!(
        win_sret.params[3].passing,
        ParamPassing::IndirectByPtr { reg_index: None }
    );
    assert_eq!(
        call(&arena, &mut wasm, &[i32_ty], i32_ty)?.ret,
        ReturnPassing::WasmScalar
    );
    let rv_spill = call(
        &arena,
        &mut rv32,
        &[
            i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, i32_ty, pair, i32_ty,
        ],
        pair,
    )?;
    assert!(matches!(rv_spill.ret, ReturnPassing::IndirectSret { .. }));
    assert_eq!(
        rv_spill.params[8].passing,
        ParamPassing::IndirectByPtr { reg_index: None }
    );
    Ok(())
}

#[test]
fn static_asserts_c_decl_emission_and_blake3_digests() -> TestRes {
    let mut arena = CTypeArena::new();
    let u8_ty = arena.prim(CPrim::U8);
    let u32_ty = arena.prim(CPrim::U32);
    let f64_ty = arena.prim(CPrim::F64);
    let bool_ty = arena.prim(CPrim::Bool);
    let ring = arena.opaque("Ring");
    let ring_ptr = arena.ptr(ring, false, true);

    let hdr = arena.c_struct(
        "PacketHdr",
        vec![
            fd("kind", u8_ty),
            fd("len", u32_ty),
            fd("ok", bool_ty),
            fd("ring", ring_ptr),
            fd("flags", u32_ty).with_bits(5),
        ],
        LayoutAttr::DEFAULT,
    );
    let tu = arena.tagged_union(
        "Msg",
        CPrim::U8,
        vec![tv("empty", 0, None), tv("val", 1, Some(f64_ty))],
        LayoutAttr::DEFAULT,
    );

    let cache_c11 = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    let cache_cpp = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::Cpp11)?;
    let cache_wasm = solve_all_layouts(&arena, CAbiTarget::Wasm32, AbiStandard::C11)?;

    assert_eq!(
        (
            cache_c11.field_offset(hdr, 1),
            cache_c11.check_addr_aligned(hdr, 0x1008),
            cache_c11.check_addr_aligned(hdr, 0x1004)
        ),
        (Some(4), Some(true), Some(false))
    );

    let c11_asserts = emit_static_asserts(&arena, &cache_c11, hdr)?;
    for needle in [
        "_Static_assert(sizeof(struct PacketHdr) == 32",
        "_Static_assert(_Alignof(struct PacketHdr) == 8",
        "_Static_assert(offsetof(struct PacketHdr, len) == 4",
        "/* bit-field PacketHdr.flags:",
    ] {
        assert!(c11_asserts.contains(needle), "{needle}");
    }

    let cpp_asserts = emit_static_asserts(&arena, &cache_cpp, hdr)?;
    assert!(
        cpp_asserts.contains("static_assert(sizeof(PacketHdr) == 32")
            && cpp_asserts.contains("static_assert(alignof(PacketHdr) == 8")
    );

    let decl_c11 = emit_c_type_decl(&arena, &cache_c11, hdr)?;
    for needle in [
        "struct PacketHdr {",
        "uint8_t _pad0[3];",
        "struct Ring * ring;",
        "uint32_t flags : 5;",
    ] {
        assert!(decl_c11.contains(needle), "{needle}");
    }

    let tu_asserts = emit_static_asserts(&arena, &cache_c11, tu)?;
    assert!(
        tu_asserts.contains("offsetof(struct Msg, tag) == 0")
            && tu_asserts.contains("offsetof(struct Msg, payload) == 8")
    );
    let tu_decl = emit_c_type_decl(&arena, &cache_c11, tu)?;
    assert!(tu_decl.contains("uint8_t _pad0[7];") && tu_decl.contains("} payload;"));

    let (d_sysv_1, d_sysv_2) = (
        compute_type_abi_digest(&arena, &cache_c11, hdr)?,
        compute_type_abi_digest(&arena, &cache_c11, hdr)?,
    );
    let (d_cpp, d_wasm) = (
        compute_type_abi_digest(&arena, &cache_cpp, hdr)?,
        compute_type_abi_digest(&arena, &cache_wasm, hdr)?,
    );
    assert!(
        d_sysv_1 == d_sysv_2
            && d_sysv_1 != d_cpp
            && d_sysv_1 != d_wasm
            && d_sysv_1.to_hex().len() == 64
    );
    assert!(emit_abi_hash_define("ZED_DEMO", d_sysv_1).starts_with("#define ZED_DEMO_ABI_HASH \""));

    let mut call_cache = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let plan = call(&arena, &mut call_cache, &[hdr, tu], u32_ty)?;
    let call_d1 = compute_call_abi_digest(&arena, &call_cache, u32_ty, &plan)?;
    assert!(
        call_d1 == compute_call_abi_digest(&arena, &call_cache, u32_ty, &plan)?
            && call_d1 != d_sysv_1
    );

    let c_ptr = arena.ptr(u8_ty, true, false);
    let fn_ptr = arena.fn_ptr(vec![u32_ty], u32_ty, false);
    let arr2 = arena.array(u32_ty, 2);
    let en = arena.c_enum(
        "Mode",
        CPrim::I32,
        vec![CEnumVariant {
            name: "Fast".to_owned(),
            value: 1,
        }],
    );
    let un = arena.c_union(
        "NumU",
        vec![fd("u", u32_ty), fd("d", f64_ty)],
        LayoutAttr::DEFAULT,
    );
    let c_full = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    for tid in [en, un, arr2, c_ptr, fn_ptr] {
        assert!(!emit_static_asserts(&arena, &c_full, tid)?.is_empty());
        assert!(!emit_c_type_decl(&arena, &c_full, tid)?.is_empty());
        assert_eq!(
            compute_type_abi_digest(&arena, &c_full, tid)?
                .to_hex()
                .len(),
            64
        );
    }

    assert!(emit_c_type_decl(&arena, &cache_c11, f64_ty)?.contains("double"));
    assert!(matches!(
        compute_type_abi_digest(&arena, &cache_c11, ring),
        Err(CLayoutError::UnknownTypeId(_))
    ));
    Ok(())
}
