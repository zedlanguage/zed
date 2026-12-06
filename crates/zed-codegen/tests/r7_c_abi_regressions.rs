//! Regression suite covering BLAKE3 pointee/fn-ptr digest uniqueness
//! (`P0-1`), ISO C11/C++11 declarator & `#pragma pack`/`_Alignas`/`alignas`
//! header emission (`P0-2`), and OOM-safe zero-sized arrays, Win64/AAPCS64
//! `LongDouble`, `_Bool` 1-bit width, union offsets, and opaque fn-ptr params
//! (`P0-3`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::c_abi::{
    AbiRegClass, AbiStandard, CAbiTarget, CEnumVariant, CFieldDef, CFnPtrSig, CLayoutError, CPrim,
    CTaggedVariant, CTypeArena, CTypeId, LayoutAttr, LayoutCache, ParamPassing, ReturnPassing,
    classify_call_abi, compute_call_abi_digest, compute_type_abi_digest, emit_c_declarator,
    emit_c_type_decl, solve_all_layouts, solve_type_layout, target_abi_spec,
};

type TestRes = Result<(), Box<dyn Error>>;

fn fd(name: &str, ty: CTypeId) -> CFieldDef {
    CFieldDef::new(name, ty)
}

#[test]
fn p0_1_blake3_digests_distinguish_pointees_fn_ptrs_cycles_and_opaque_names() -> TestRes {
    let mut arena = CTypeArena::new();
    let i32_ty = arena.prim(CPrim::I32);
    let u8_ty = arena.prim(CPrim::U8);
    let f64_ty = arena.prim(CPrim::F64);
    let void_ty = arena.prim(CPrim::Void);

    let p_i32 = arena.ptr(i32_ty, false, true);
    let p_f64 = arena.ptr(f64_ty, false, true);
    let p_u8 = arena.ptr(u8_ty, false, true);
    let p_void = arena.ptr(void_ty, false, true);

    let s_i32 = arena.c_struct("Wrap", vec![fd("p", p_i32)], LayoutAttr::DEFAULT);
    let s_f64 = arena.c_struct("Wrap", vec![fd("p", p_f64)], LayoutAttr::DEFAULT);
    let cache = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    assert_ne!(
        compute_type_abi_digest(&arena, &cache, s_i32)?,
        compute_type_abi_digest(&arena, &cache, s_f64)?
    );

    let fn_a = arena.fn_ptr(vec![i32_ty], void_ty, false);
    let fn_b = arena.fn_ptr(vec![p_u8], f64_ty, false);
    let cache2 = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    assert_ne!(
        compute_type_abi_digest(&arena, &cache2, fn_a)?,
        compute_type_abi_digest(&arena, &cache2, fn_b)?
    );

    // Changing fields of `struct Foo` behind `void f(struct Foo *p)` MUST change call digest
    // even when only the outer pointer parameter was solved in `call_cache`.
    let foo_v1 = arena.c_struct("Foo", vec![fd("x", i32_ty)], LayoutAttr::DEFAULT);
    let foo_v2 = arena.c_struct("Foo", vec![fd("x", f64_ty)], LayoutAttr::DEFAULT);
    let p_foo_v1 = arena.ptr(foo_v1, false, true);
    let p_foo_v2 = arena.ptr(foo_v2, false, true);
    let mut call_cache = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let sig1 = CFnPtrSig {
        params: vec![p_foo_v1],
        ret: void_ty,
        variadic: false,
    };
    let sig2 = CFnPtrSig {
        params: vec![p_foo_v2],
        ret: void_ty,
        variadic: false,
    };
    let plan1 = classify_call_abi(&arena, &mut call_cache, &sig1)?;
    let plan2 = classify_call_abi(&arena, &mut call_cache, &sig2)?;
    assert_ne!(
        compute_call_abi_digest(&arena, &call_cache, void_ty, &plan1)?,
        compute_call_abi_digest(&arena, &call_cache, void_ty, &plan2)?
    );

    // Distinct opaque pointee names produce distinct digests.
    let ring = arena.opaque("Ring");
    let queue = arena.opaque("Queue");
    let p_ring = arena.ptr(ring, false, true);
    let p_queue = arena.ptr(queue, false, true);
    let cache3 = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    assert_ne!(
        compute_type_abi_digest(&arena, &cache3, p_ring)?,
        compute_type_abi_digest(&arena, &cache3, p_queue)?
    );

    // Self-referential pointer cycle terminates in O(V+E) and differs from `void *`.
    let mut cyc = CTypeArena::new();
    let cyc_i32 = cyc.prim(CPrim::I32);
    let cyc_void = cyc.prim(CPrim::Void);
    let node_id = CTypeId(3);
    let p_node = cyc.ptr(node_id, false, true);
    let allocated = cyc.c_struct(
        "Node",
        vec![fd("val", cyc_i32), fd("next", p_node)],
        LayoutAttr::DEFAULT,
    );
    assert_eq!(allocated, node_id);
    let p_v = cyc.ptr(cyc_void, false, true);
    let non_cyc = cyc.c_struct(
        "Node",
        vec![fd("val", cyc_i32), fd("next", p_v)],
        LayoutAttr::DEFAULT,
    );
    let cyc_cache = solve_all_layouts(&cyc, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    let d_cyc = compute_type_abi_digest(&cyc, &cyc_cache, node_id)?;
    let d_non = compute_type_abi_digest(&cyc, &cyc_cache, non_cyc)?;
    assert_ne!(d_cyc, d_non);
    let _ = p_void;
    Ok(())
}

#[test]
fn p0_2_valid_c11_cpp11_declarators_pack_pragmas_and_alignas() -> TestRes {
    let mut arena = CTypeArena::new();
    let u8_ty = arena.prim(CPrim::U8);
    let u32_ty = arena.prim(CPrim::U32);
    let i32_ty = arena.prim(CPrim::I32);
    let f64_ty = arena.prim(CPrim::F64);
    let void_ty = arena.prim(CPrim::Void);

    let arr4096 = arena.array(u8_ty, 4096);
    let arr4 = arena.array(u8_ty, 4);
    let ptr_to_arr4 = arena.ptr(arr4, false, true);
    let const_ptr_u8 = arena.ptr(u8_ty, true, false);
    let ptr_to_i32 = arena.ptr(i32_ty, false, true);
    let arr_of_ptrs = arena.array(ptr_to_i32, 4);
    let cb_ty = arena.fn_ptr(vec![i32_ty, const_ptr_u8], f64_ty, false);
    let var_cb = arena.fn_ptr(vec![const_ptr_u8], i32_ty, true);
    let tick_cb = arena.fn_ptr(vec![], void_ty, false);
    let cb_elem = arena.fn_ptr(vec![i32_ty], void_ty, false);
    let arr_of_cbs = arena.array(cb_elem, 3);
    let p_u8 = arena.ptr(u8_ty, false, true);
    let ptr_to_const_ptr = arena.ptr(p_u8, true, true);

    assert_eq!(
        emit_c_declarator(&arena, arr4096, "bytes", AbiStandard::C11),
        "uint8_t bytes[4096]"
    );
    assert_eq!(
        emit_c_declarator(&arena, ptr_to_arr4, "p", AbiStandard::C11),
        "uint8_t (*p)[4]"
    );
    assert_eq!(
        emit_c_declarator(&arena, ptr_to_arr4, "", AbiStandard::C11),
        "uint8_t (*)[4]"
    );
    assert_eq!(
        emit_c_declarator(&arena, arr_of_ptrs, "arr", AbiStandard::C11),
        "int32_t * arr[4]"
    );
    assert_eq!(
        emit_c_declarator(&arena, cb_ty, "cb", AbiStandard::C11),
        "double (*cb)(int32_t, const uint8_t *)"
    );
    assert_eq!(
        emit_c_declarator(&arena, var_cb, "log_fn", AbiStandard::C11),
        "int32_t (*log_fn)(const uint8_t *, ...)"
    );
    assert_eq!(
        emit_c_declarator(&arena, tick_cb, "tick", AbiStandard::C11),
        "void (*tick)(void)"
    );
    assert_eq!(
        emit_c_declarator(&arena, arr_of_cbs, "cbs", AbiStandard::C11),
        "void (*cbs[3])(int32_t)"
    );
    assert_eq!(
        emit_c_declarator(&arena, ptr_to_const_ptr, "pp", AbiStandard::C11),
        "uint8_t * const * pp"
    );

    let complex = arena.c_struct(
        "ComplexWire",
        vec![
            fd("bytes", arr4096),
            fd("cb", cb_ty),
            fd("row", ptr_to_arr4).with_align(16),
        ],
        LayoutAttr::packed_and_aligned(1, 32),
    );
    let empty_aligned = arena.c_struct("EmptyAlign8", Vec::new(), LayoutAttr::aligned(8));
    let packed_union = arena.c_union(
        "PackedU",
        vec![fd("raw", arr4), fd("cb", cb_ty).with_align(16)],
        LayoutAttr::packed_and_aligned(2, 16),
    );
    let tagged = arena.tagged_union(
        "TaggedArr",
        CPrim::U8,
        vec![
            CTaggedVariant {
                name: "empty".to_owned(),
                tag: 0,
                payload: None,
            },
            CTaggedVariant {
                name: "buf".to_owned(),
                tag: 1,
                payload: Some(arr4),
            },
        ],
        LayoutAttr::packed_and_aligned(1, 8),
    );

    let c11 = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    let cpp = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::Cpp11)?;

    let c11_decl = emit_c_type_decl(&arena, &c11, complex)?;
    assert!(c11_decl.contains("#pragma pack(push, 1)"));
    assert!(c11_decl.contains("#pragma pack(pop)"));
    assert!(c11_decl.contains("uint8_t bytes[4096];"));
    assert!(c11_decl.contains("_Alignas(32) uint8_t _align_storage[4128];"));
    assert!(c11_decl.contains("double (*cb)(int32_t, const uint8_t *);"));
    assert!(c11_decl.contains("_Alignas(16) uint8_t (*row)[4];"));

    let cpp_decl = emit_c_type_decl(&arena, &cpp, complex)?;
    assert!(cpp_decl.contains("#pragma pack(push, 1)"));
    assert!(cpp_decl.contains("struct alignas(32) ComplexWire {"));
    assert!(cpp_decl.contains("alignas(16) uint8_t (*row)[4];"));

    let c11_empty = emit_c_type_decl(&arena, &c11, empty_aligned)?;
    assert!(c11_empty.contains("_Alignas(8) uint8_t _align_anchor[0];"));
    let cpp_empty = emit_c_type_decl(&arena, &cpp, empty_aligned)?;
    assert!(cpp_empty.contains("struct alignas(8) EmptyAlign8 {"));

    let c11_u = emit_c_type_decl(&arena, &c11, packed_union)?;
    assert!(c11_u.contains("#pragma pack(push, 2)"));
    assert!(c11_u.contains("uint8_t raw[4];"));
    assert!(c11_u.contains("_Alignas(16) double (*cb)(int32_t, const uint8_t *);"));
    assert!(c11_u.contains("_Alignas(16) uint8_t _align_storage[16];"));

    let cpp_u = emit_c_type_decl(&arena, &cpp, packed_union)?;
    assert!(cpp_u.contains("union alignas(16) PackedU {"));

    let c11_tu = emit_c_type_decl(&arena, &c11, tagged)?;
    assert!(c11_tu.contains("#pragma pack(push, 1)"));
    assert!(c11_tu.contains("uint8_t tag;"));
    assert!(c11_tu.contains("uint8_t buf[4];"));
    assert!(c11_tu.contains("_Alignas(8) uint8_t _align_storage[8];"));

    let cpp_tu = emit_c_type_decl(&arena, &cpp, tagged)?;
    assert!(cpp_tu.contains("struct alignas(8) TaggedArr {"));
    let _ = u32_ty;
    Ok(())
}

#[test]
fn p0_3_zst_array_dos_long_double_bool_bits_union_offset_and_opaque_fn_ptr() -> TestRes {
    let mut arena = CTypeArena::new();
    let f32_ty = arena.prim(CPrim::F32);
    let ld_ty = arena.prim(CPrim::LongDouble);
    let bool_ty = arena.prim(CPrim::Bool);
    let i32_ty = arena.prim(CPrim::I32);
    let void_ty = arena.prim(CPrim::Void);
    let ring = arena.opaque("Ring");

    // 1. OOM/hang DoS regression: C11 `struct S { Empty a[u64::MAX]; float x; }`.
    let empty = arena.c_struct("Empty", Vec::new(), LayoutAttr::DEFAULT);
    let huge_zst_arr = arena.array(empty, u64::MAX);
    let zst_wrap = arena.c_struct(
        "ZstWrap",
        vec![fd("a", huge_zst_arr), fd("x", f32_ty)],
        LayoutAttr::DEFAULT,
    );
    let mut sysv = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let plan_zst = classify_call_abi(
        &arena,
        &mut sysv,
        &CFnPtrSig {
            params: vec![zst_wrap],
            ret: zst_wrap,
            variadic: false,
        },
    )?;
    assert_eq!(plan_zst.params[0].size, 4);
    assert_eq!(
        plan_zst.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse],
            reg_indices: vec![0],
        }
    );

    // 2. Win64 LongDouble passes & returns in XMM (`Sse`), NOT GPR (`Integer`).
    let mut win64 = LayoutCache::new(CAbiTarget::Win64, AbiStandard::C11);
    let win_ld = classify_call_abi(
        &arena,
        &mut win64,
        &CFnPtrSig {
            params: vec![ld_ty],
            ret: ld_ty,
            variadic: false,
        },
    )?;
    assert_eq!(
        win_ld.ret,
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse]
        }
    );
    assert_eq!(
        win_ld.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse],
            reg_indices: vec![0],
        }
    );

    // 3. AAPCS64 LongDouble passes & returns in 1 Q/FP reg (`Sse`), spilling after 8 FP regs.
    let mut aapcs = LayoutCache::new(CAbiTarget::Aarch64Aapcs64, AbiStandard::C11);
    let aapcs_ld = classify_call_abi(
        &arena,
        &mut aapcs,
        &CFnPtrSig {
            params: vec![ld_ty; 9],
            ret: ld_ty,
            variadic: false,
        },
    )?;
    assert_eq!(
        aapcs_ld.ret,
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse]
        }
    );
    assert_eq!(
        aapcs_ld.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse],
            reg_indices: vec![0],
        }
    );
    assert!(matches!(
        aapcs_ld.params[8].passing,
        ParamPassing::StackMemory {
            size: 16,
            align: 16,
            ..
        }
    ));

    // 4. `_Bool` bit-width == 1 (rejects `_Bool : 2` and `_Bool` enum value `2`).
    assert_eq!(
        target_abi_spec(CAbiTarget::SysVAmd64).int_prim_bits(CPrim::Bool),
        Some(1)
    );
    let bool_ok = arena.c_struct(
        "BoolOk",
        vec![fd("flag", bool_ty).with_bits(1)],
        LayoutAttr::DEFAULT,
    );
    let bool_bad = arena.c_struct(
        "BoolBad",
        vec![fd("flag", bool_ty).with_bits(2)],
        LayoutAttr::DEFAULT,
    );
    assert!(solve_type_layout(&arena, bool_ok, CAbiTarget::SysVAmd64, AbiStandard::C11).is_ok());
    assert!(matches!(
        solve_type_layout(&arena, bool_bad, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::InvalidBitField { .. })
    ));
    let bool_enum_ok = arena.c_enum(
        "BoolEnumOk",
        CPrim::Bool,
        vec![
            CEnumVariant {
                name: "No".to_owned(),
                value: 0,
            },
            CEnumVariant {
                name: "Yes".to_owned(),
                value: 1,
            },
        ],
    );
    let bool_enum_bad = arena.c_enum(
        "BoolEnumBad",
        CPrim::Bool,
        vec![CEnumVariant {
            name: "Two".to_owned(),
            value: 2,
        }],
    );
    assert!(
        solve_type_layout(
            &arena,
            bool_enum_ok,
            CAbiTarget::SysVAmd64,
            AbiStandard::C11
        )
        .is_ok()
    );
    assert!(matches!(
        solve_type_layout(
            &arena,
            bool_enum_bad,
            CAbiTarget::SysVAmd64,
            AbiStandard::C11
        ),
        Err(CLayoutError::EnumValueOutOfRange { .. })
    ));

    // 5. Untagged union rejects non-zero `explicit_offset` (accepts `Some(0)`).
    let u_off_ok = arena.c_union(
        "UOffOk",
        vec![fd("a", i32_ty).with_offset(0)],
        LayoutAttr::DEFAULT,
    );
    let u_off_bad = arena.c_union(
        "UOffBad",
        vec![fd("a", i32_ty).with_offset(4)],
        LayoutAttr::DEFAULT,
    );
    assert!(solve_type_layout(&arena, u_off_ok, CAbiTarget::SysVAmd64, AbiStandard::C11).is_ok());
    assert!(matches!(
        solve_type_layout(&arena, u_off_bad, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::ExplicitOffsetOverlap { .. })
    ));

    // 6. `FnPtr` rejects `Opaque` by value in params or return.
    let fp_opaque_param = arena.fn_ptr(vec![ring], void_ty, false);
    let fp_opaque_ret = arena.fn_ptr(vec![i32_ty], ring, false);
    assert!(matches!(
        solve_type_layout(
            &arena,
            fp_opaque_param,
            CAbiTarget::SysVAmd64,
            AbiStandard::C11
        ),
        Err(CLayoutError::OpaqueByValue { .. })
    ));
    assert!(matches!(
        solve_type_layout(
            &arena,
            fp_opaque_ret,
            CAbiTarget::SysVAmd64,
            AbiStandard::C11
        ),
        Err(CLayoutError::OpaqueByValue { .. })
    ));
    Ok(())
}

#[test]
fn c_abi_edge_paths_unions_tagged_overflows_digests_and_c11_anchor() -> TestRes {
    let mut arena = CTypeArena::new();
    let u8_ty = arena.prim(CPrim::U8);
    let u32_ty = arena.prim(CPrim::U32);
    let i32_ty = arena.prim(CPrim::I32);
    let i64_ty = arena.prim(CPrim::I64);
    let f32_ty = arena.prim(CPrim::F32);
    let f64_ty = arena.prim(CPrim::F64);
    let void_ty = arena.prim(CPrim::Void);

    // 1. C11 `_Alignas` offset-0 anchor when first field has `at(8)` or is a bit-field.
    let at_first = arena.c_struct(
        "AtFirst",
        vec![fd("val", u32_ty).with_offset(8)],
        LayoutAttr::aligned(16),
    );
    let bf_first = arena.c_struct(
        "BfFirst",
        vec![fd("bits", u32_ty).with_bits(5), fd("v", u32_ty)],
        LayoutAttr::aligned(16),
    );
    let c11_a = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    let d_at = emit_c_type_decl(&arena, &c11_a, at_first)?;
    assert!(d_at.contains("_Alignas(16) uint8_t _pad0[8];"));
    let d_bf = emit_c_type_decl(&arena, &c11_a, bf_first)?;
    assert!(d_bf.contains("_Alignas(16) uint8_t _align_storage[16];"));
    assert_eq!(c11_a.field_offset(at_first, 0), Some(8));
    assert_eq!(c11_a.check_addr_aligned(at_first, 0x1010), Some(true));

    // 2. Digest coverage: pack/min_align/explicit_offset/explicit_align + uncached tagged union behind ptr + all CallAbiPlan return/param passing variants.
    let packed_al = arena.c_struct(
        "PackAl",
        vec![fd("a", u8_ty), fd("b", u32_ty).with_offset(4).with_align(4)],
        LayoutAttr::packed_and_aligned(2, 8),
    );
    let tu_small = arena.tagged_union(
        "SmallTu",
        CPrim::U8,
        vec![
            CTaggedVariant {
                name: "none".to_owned(),
                tag: 0,
                payload: None,
            },
            CTaggedVariant {
                name: "x".to_owned(),
                tag: 1,
                payload: Some(f32_ty),
            },
        ],
        LayoutAttr::packed(1),
    );
    let ptr_tu = arena.ptr(tu_small, false, true);
    let un_small = arena.c_union(
        "SmallU",
        vec![fd("a", i32_ty), fd("b", f32_ty)],
        LayoutAttr::packed(1),
    );
    let empty_zst = arena.c_struct("ZstEmpty", Vec::new(), LayoutAttr::DEFAULT);
    let pair16 = arena.c_struct(
        "Pair16",
        vec![fd("a", i64_ty), fd("b", i64_ty)],
        LayoutAttr::DEFAULT,
    );
    let big24 = arena.c_struct(
        "Big24",
        vec![fd("a", i64_ty), fd("b", i64_ty), fd("c", i64_ty)],
        LayoutAttr::DEFAULT,
    );
    let mix_hfa = arena.c_struct(
        "MixHfa",
        vec![fd("a", f32_ty), fd("b", f64_ty)],
        LayoutAttr::DEFAULT,
    );

    let full_c = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    assert_eq!(
        compute_type_abi_digest(&arena, &full_c, packed_al)?
            .to_hex()
            .len(),
        64
    );
    assert_eq!(full_c.get(mix_hfa).and_then(|l| l.hfa), None);
    let mut partial_c = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    partial_c.solve_type(&arena, ptr_tu)?;
    assert_eq!(
        compute_type_abi_digest(&arena, &partial_c, ptr_tu)?
            .to_hex()
            .len(),
        64
    );

    // Exercise SysV `TaggedUnion`/`Union` eightbyte classification + `Integer.merge_sysv(Sse)` + zero-sized return + all call-digest passing arms.
    assert_eq!(
        AbiRegClass::Integer.merge_sysv(AbiRegClass::Sse),
        AbiRegClass::Integer
    );
    let mut sysv = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let p_zst_ret = classify_call_abi(
        &arena,
        &mut sysv,
        &CFnPtrSig {
            params: vec![tu_small, un_small, empty_zst, big24],
            ret: empty_zst,
            variadic: false,
        },
    )?;
    assert_eq!(p_zst_ret.ret, ReturnPassing::Void);
    assert_eq!(
        compute_call_abi_digest(&arena, &sysv, empty_zst, &p_zst_ret)?
            .to_hex()
            .len(),
        64
    );

    let mut aapcs = LayoutCache::new(CAbiTarget::Aarch64Aapcs64, AbiStandard::C11);
    let p_aapcs = classify_call_abi(
        &arena,
        &mut aapcs,
        &CFnPtrSig {
            params: vec![big24],
            ret: pair16,
            variadic: false,
        },
    )?;
    assert_eq!(
        p_aapcs.ret,
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer; 2]
        }
    );
    assert_eq!(
        compute_call_abi_digest(&arena, &aapcs, pair16, &p_aapcs)?
            .to_hex()
            .len(),
        64
    );

    let mut wasm = LayoutCache::new(CAbiTarget::Wasm32, AbiStandard::C11);
    let p_wasm = classify_call_abi(
        &arena,
        &mut wasm,
        &CFnPtrSig {
            params: vec![i32_ty, pair16],
            ret: i32_ty,
            variadic: false,
        },
    )?;
    assert_eq!(
        compute_call_abi_digest(&arena, &wasm, i32_ty, &p_wasm)?
            .to_hex()
            .len(),
        64
    );
    let p_wasm_sret = classify_call_abi(
        &arena,
        &mut wasm,
        &CFnPtrSig {
            params: vec![i32_ty],
            ret: pair16,
            variadic: false,
        },
    )?;
    assert_eq!(
        compute_call_abi_digest(&arena, &wasm, pair16, &p_wasm_sret)?
            .to_hex()
            .len(),
        64
    );

    let mut win64 = LayoutCache::new(CAbiTarget::Win64, AbiStandard::C11);
    let p_win_i32 = classify_call_abi(
        &arena,
        &mut win64,
        &CFnPtrSig {
            params: vec![i32_ty],
            ret: i32_ty,
            variadic: false,
        },
    )?;
    assert_eq!(
        p_win_i32.ret,
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer]
        }
    );
    let mut cm = LayoutCache::new(CAbiTarget::CortexM, AbiStandard::C11);
    let p_cm_i32 = classify_call_abi(
        &arena,
        &mut cm,
        &CFnPtrSig {
            params: vec![i32_ty],
            ret: i32_ty,
            variadic: false,
        },
    )?;
    assert_eq!(
        p_cm_i32.ret,
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer]
        }
    );

    // 3. Layout/union/tagged/enum error paths & overflows.
    let bad_ptr = arena.ptr(CTypeId(999), false, true);
    let bad_fp_ret = arena.fn_ptr(vec![i32_ty], CTypeId(999), false);
    let bad_fp_par = arena.fn_ptr(vec![CTypeId(999)], void_ty, false);
    let i128_enum = arena.c_enum(
        "BigEnum",
        CPrim::I128,
        vec![CEnumVariant {
            name: "One".to_owned(),
            value: 1,
        }],
    );
    assert!(matches!(
        solve_type_layout(&arena, bad_ptr, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::UnknownTypeId(_))
    ));
    assert!(matches!(
        solve_type_layout(&arena, bad_fp_ret, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::UnknownTypeId(_))
    ));
    assert!(matches!(
        solve_type_layout(&arena, bad_fp_par, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::UnknownTypeId(_))
    ));
    assert!(solve_type_layout(&arena, i128_enum, CAbiTarget::SysVAmd64, AbiStandard::C11).is_ok());

    let u_dup = arena.c_union(
        "UDup",
        vec![fd("a", i32_ty), fd("a", f32_ty)],
        LayoutAttr::DEFAULT,
    );
    let u_bad_al = arena.c_union(
        "UBadAl",
        vec![fd("a", i32_ty).with_align(3)],
        LayoutAttr::DEFAULT,
    );
    let tu_empty = arena.tagged_union("TuEmpty", CPrim::U8, Vec::new(), LayoutAttr::DEFAULT);
    let tu_bad_repr = arena.tagged_union(
        "TuBadRepr",
        CPrim::F32,
        vec![CTaggedVariant {
            name: "a".to_owned(),
            tag: 0,
            payload: None,
        }],
        LayoutAttr::DEFAULT,
    );
    let tu_dup_name = arena.tagged_union(
        "TuDupName",
        CPrim::U8,
        vec![
            CTaggedVariant {
                name: "a".to_owned(),
                tag: 0,
                payload: None,
            },
            CTaggedVariant {
                name: "a".to_owned(),
                tag: 1,
                payload: None,
            },
        ],
        LayoutAttr::DEFAULT,
    );
    let tu_oob_tag = arena.tagged_union(
        "TuOobTag",
        CPrim::U8,
        vec![CTaggedVariant {
            name: "a".to_owned(),
            tag: 999,
            payload: None,
        }],
        LayoutAttr::DEFAULT,
    );
    assert!(matches!(
        solve_type_layout(&arena, u_dup, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::DuplicateMember { .. })
    ));
    assert!(matches!(
        solve_type_layout(&arena, u_bad_al, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::InvalidAlignment { .. })
    ));
    assert!(matches!(
        solve_type_layout(&arena, tu_empty, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::EmptyUnion { .. })
    ));
    assert!(matches!(
        solve_type_layout(&arena, tu_bad_repr, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::InvalidEnumRepr { .. })
    ));
    assert!(matches!(
        solve_type_layout(&arena, tu_dup_name, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::DuplicateMember { .. })
    ));
    assert!(matches!(
        solve_type_layout(&arena, tu_oob_tag, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::EnumValueOutOfRange { .. })
    ));

    // Struct total-size overflow & bitfield offset overflow & cyclic union/tagged union.
    let s_tot_ovf = arena.c_struct(
        "STotOvf",
        vec![fd("a", u8_ty).with_offset(u64::MAX - 2)],
        LayoutAttr::aligned(16),
    );
    let s_bf_ovf = arena.c_struct(
        "SBfOvf",
        vec![
            fd("a", u8_ty).with_offset(u64::MAX - 2),
            fd("b", u32_ty).with_bits(4),
        ],
        LayoutAttr::DEFAULT,
    );
    let s_norm_ovf = arena.c_struct(
        "SNormOvf",
        vec![fd("a", u8_ty).with_offset(u64::MAX - 2), fd("b", u32_ty)],
        LayoutAttr::DEFAULT,
    );
    assert!(matches!(
        solve_type_layout(&arena, s_tot_ovf, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::SizeOverflow { .. })
    ));
    assert!(matches!(
        solve_type_layout(&arena, s_bf_ovf, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::OffsetOverflow { .. })
    ));
    assert!(matches!(
        solve_type_layout(&arena, s_norm_ovf, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::OffsetOverflow { .. })
    ));

    let mut cyc_u = CTypeArena::new();
    let cu_id = cyc_u.c_union("CycU", vec![fd("self_u", CTypeId(0))], LayoutAttr::DEFAULT);
    assert!(matches!(
        solve_type_layout(&cyc_u, cu_id, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::CycleDetected { .. })
    ));
    let mut cyc_tu = CTypeArena::new();
    let ctu_id = cyc_tu.tagged_union(
        "CycTu",
        CPrim::U8,
        vec![CTaggedVariant {
            name: "rec".to_owned(),
            tag: 0,
            payload: Some(CTypeId(0)),
        }],
        LayoutAttr::DEFAULT,
    );
    assert!(matches!(
        solve_type_layout(&cyc_tu, ctu_id, CAbiTarget::SysVAmd64, AbiStandard::C11),
        Err(CLayoutError::CycleDetected { .. })
    ));

    // 4. `classify.rs` & `classify_targets.rs`: invalid ret, CortexM 8B scalar ret & odd-reg align,
    //    SysV stack-arg overflow (`padded_size` & `next`), and zero-sized field inside SysV struct.
    assert!(matches!(
        classify_call_abi(
            &arena,
            &mut sysv,
            &CFnPtrSig {
                params: vec![],
                ret: CTypeId(999),
                variadic: false,
            },
        ),
        Err(CLayoutError::UnknownTypeId(CTypeId(999)))
    ));
    let p_cm_i64 = classify_call_abi(
        &arena,
        &mut cm,
        &CFnPtrSig {
            params: vec![i32_ty, i64_ty],
            ret: i64_ty,
            variadic: false,
        },
    )?;
    assert_eq!(
        p_cm_i64.ret,
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer; 2]
        }
    );
    assert_eq!(
        p_cm_i64.params[1].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer; 2],
            reg_indices: vec![2, 3],
        }
    );
    let zst_plus_i32 = arena.c_struct(
        "ZstPlusI32",
        vec![fd("z", empty_zst), fd("x", i32_ty)],
        LayoutAttr::DEFAULT,
    );
    let p_zst_f = classify_call_abi(
        &arena,
        &mut sysv,
        &CFnPtrSig {
            params: vec![zst_plus_i32],
            ret: void_ty,
            variadic: false,
        },
    )?;
    assert_eq!(
        p_zst_f.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer],
            reg_indices: vec![0],
        }
    );
    let huge_half = arena.array(u8_ty, (u64::MAX / 2) + 16);
    let huge_near_max = arena.array(u8_ty, u64::MAX - 2);
    let huge_stack_align_ovf = arena.array(u8_ty, u64::MAX - 7);
    for bad_params in [
        vec![huge_half, huge_half],
        vec![huge_near_max],
        vec![huge_stack_align_ovf],
    ] {
        assert!(matches!(
            classify_call_abi(
                &arena,
                &mut sysv,
                &CFnPtrSig {
                    params: bad_params,
                    ret: void_ty,
                    variadic: false,
                },
            ),
            Err(CLayoutError::SizeOverflow { .. })
        ));
    }
    Ok(())
}
