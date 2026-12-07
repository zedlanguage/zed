//! Comprehensive `@foreign` & `@export("c")` FFI signature verifier, C-ABI
//! representability, `@erased` zero-byte ghost field stripping, linear
//! `mustConsume` handle + fallible C finalizer, `@cryptosafe` secret-leak, and
//! AST unit audit test suite (`R7-03a/c-layout`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::MustConsumeDecl;
use zed_check::ffi::{
    CReprKind, E_FFI_ALIGNMENT_MISMATCH, E_FFI_INVALID_ATTR, E_FFI_MISSING_LOST_ATOM,
    E_FFI_MUST_CONSUME_HANDLE, E_FFI_SECRET_LEAK, E_FFI_SIZE_OVERFLOW, E_FFI_UNREPRESENTABLE_TYPE,
    FfiDirection, FfiExportMode, FfiFieldSpec, FfiFinalizerSpec, FfiHandleContract,
    FfiOwnershipFacet, FfiParamSpec, FfiReturnSpec, FfiSigSpec, FfiStructSpec, FfiTargetAbi,
    HandleFlowOp, align_up_checked, check_type_c_representable, check_unit_ffi,
    classify_int_domain, is_c_abi_scalar_prim, verify_ffi_handle_contract, verify_ffi_signature,
    verify_ffi_struct, verify_handle_flow,
};
use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeId};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(10))
}

fn int_range(arena: &mut TypeArena, lo: i128, hi: i128) -> TypeId {
    let iv = Interval::closed(Bound::Finite(Int::from(lo)), Bound::Finite(Int::from(hi)));
    let dom = IntDomain::reduce(iv, Congruence::top(), None).unwrap_or_else(IntDomain::top);
    arena.int_domain(dom)
}

fn acq(handle_id: u32) -> HandleFlowOp {
    HandleFlowOp::Acquire {
        handle_id,
        contract_idx: 0,
        span: sp(),
    }
}

fn con(
    handle_id: u32,
    finalizer: zed_intern::SymId,
    handled_atoms: Vec<zed_intern::SymId>,
) -> HandleFlowOp {
    HandleFlowOp::Consume {
        handle_id,
        finalizer,
        handled_atoms,
        span: sp(),
    }
}

#[test]
fn target_metrics_and_integer_width_classification() -> TestRes {
    for target in [
        FfiTargetAbi::SysVAmd64,
        FfiTargetAbi::Aarch64Aapcs64,
        FfiTargetAbi::Win64,
        FfiTargetAbi::Wasm32,
        FfiTargetAbi::Rv32Im,
        FfiTargetAbi::CortexM,
    ] {
        assert!(target.ptr_size() == target.ptr_align());
        assert!(target.c_long_size() >= 4 && target.max_align() >= 8);
        assert!(target.tag() >= 1 && !target.name().is_empty());
    }
    assert_eq!(FfiTargetAbi::SysVAmd64.c_long_size(), 8);
    assert_eq!(FfiTargetAbi::Win64.c_long_size(), 4);
    assert_eq!(FfiTargetAbi::Wasm32.ptr_size(), 4);
    assert_eq!(FfiTargetAbi::CortexM.max_align(), 8);
    assert_eq!(align_up_checked(13, 8), Some(16));
    assert_eq!(align_up_checked(u64::MAX - 1, 8), None);
    assert_eq!(align_up_checked(8, 3), None);

    let mut arena = TypeArena::new();
    let u8_t = int_range(&mut arena, 0, 255);
    let i8_t = int_range(&mut arena, -128, 127);
    let u16_t = int_range(&mut arena, 0, 65_535);
    let i16_t = int_range(&mut arena, -32_768, 32_767);
    let u32_t = int_range(&mut arena, 0, i128::from(u32::MAX));
    let i32_t = int_range(&mut arena, i128::from(i32::MIN), i128::from(i32::MAX));
    let u64_t = int_range(&mut arena, 0, i128::from(u64::MAX));
    let i64_t = int_range(&mut arena, i128::from(i64::MIN), i128::from(i64::MAX));
    let huge_t = int_range(&mut arena, -1_000, i128::from(u64::MAX) + 1);

    assert!(is_c_abi_scalar_prim(&arena, arena.bool_ty));
    assert!(is_c_abi_scalar_prim(&arena, arena.f32_ty));
    assert!(is_c_abi_scalar_prim(&arena, arena.f64_ty));
    assert!(is_c_abi_scalar_prim(&arena, i32_t));
    assert!(!is_c_abi_scalar_prim(&arena, arena.int_ty));
    assert!(!is_c_abi_scalar_prim(&arena, arena.rat_ty));
    assert!(!is_c_abi_scalar_prim(&arena, arena.f16_ty));
    assert!(!is_c_abi_scalar_prim(&arena, huge_t));

    for (tid, exp_bytes, exp_signed) in [
        (u8_t, 1, false),
        (i8_t, 1, true),
        (u16_t, 2, false),
        (i16_t, 2, true),
        (u32_t, 4, false),
        (i32_t, 4, true),
        (u64_t, 8, false),
        (i64_t, 8, true),
    ] {
        let rep = check_type_c_representable(
            &arena,
            tid,
            FfiTargetAbi::SysVAmd64,
            FfiExportMode::RawCAbi,
            false,
            "param",
            sp(),
        )
        .map_err(|e| format!("{e:?}"))?;
        assert_eq!(
            rep.kind,
            CReprKind::Int {
                bytes: exp_bytes,
                signed: exp_signed
            }
        );
    }
    assert_eq!(classify_int_domain(&IntDomain::top()), None);
    Ok(())
}

#[test]
fn representability_accepts_rejections_and_verified_repairs() -> TestRes {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let i32_t = int_range(&mut arena, i128::from(i32::MIN), i128::from(i32::MAX));
    let u8_t = int_range(&mut arena, 0, 255);
    let x_sym = interner.intern("x");
    let y_sym = interner.intern("y");
    let ok_sym = interner.intern("ok");
    let err_sym = interner.intern("err");

    let closed_rec = arena.closed_record([(x_sym, u8_t), (y_sym, arena.f64_ty)]);
    let rec_rep = check_type_c_representable(
        &arena,
        closed_rec,
        FfiTargetAbi::SysVAmd64,
        FfiExportMode::RawCAbi,
        false,
        "rec",
        sp(),
    )
    .map_err(|e| format!("{e:?}"))?;
    assert_eq!(
        (rec_rep.kind, rec_rep.size, rec_rep.align),
        (CReprKind::ClosedStruct, 16, 8)
    );

    let tup = arena.tuple([u8_t, i32_t]);
    let tup_rep = check_type_c_representable(
        &arena,
        tup,
        FfiTargetAbi::SysVAmd64,
        FfiExportMode::RawCAbi,
        false,
        "tup",
        sp(),
    )
    .map_err(|e| format!("{e:?}"))?;
    assert_eq!((tup_rep.size, tup_rep.align), (8, 4));

    let fixed_arr = arena.array_len(i32_t, IntDomain::singleton(Int::from(4)));
    let arr_rep = check_type_c_representable(
        &arena,
        fixed_arr,
        FfiTargetAbi::SysVAmd64,
        FfiExportMode::RawCAbi,
        false,
        "arr",
        sp(),
    )
    .map_err(|e| format!("{e:?}"))?;
    assert_eq!(
        (arr_rep.kind, arr_rep.size, arr_rep.align),
        (CReprKind::FixedArray { len: 4 }, 16, 4)
    );

    let ok_atom = arena.atom(ok_sym);
    let err_atom = arena.atom(err_sym);
    let bare_enum = arena.union([ok_atom, err_atom]);
    let en_rep = check_type_c_representable(
        &arena,
        bare_enum,
        FfiTargetAbi::SysVAmd64,
        FfiExportMode::RawCAbi,
        false,
        "enum",
        sp(),
    )
    .map_err(|e| format!("{e:?}"))?;
    assert_eq!(
        (en_rep.kind, en_rep.size, en_rep.align),
        (CReprKind::CEnum, 4, 4)
    );

    let err_payload = arena.atom_payload(err_sym, arena.f64_ty);
    let tagged_u = arena.union([ok_atom, err_payload]);
    let tu_rep = check_type_c_representable(
        &arena,
        tagged_u,
        FfiTargetAbi::SysVAmd64,
        FfiExportMode::RawCAbi,
        false,
        "tagged",
        sp(),
    )
    .map_err(|e| format!("{e:?}"))?;
    assert_eq!(
        (tu_rep.kind, tu_rep.size, tu_rep.align),
        (CReprKind::TaggedUnion, 16, 8)
    );

    let void_ret = check_type_c_representable(
        &arena,
        arena.unit,
        FfiTargetAbi::SysVAmd64,
        FfiExportMode::RawCAbi,
        true,
        "ret",
        sp(),
    )
    .map_err(|e| format!("{e:?}"))?;
    assert_eq!(void_ret.kind, CReprKind::Void);

    let dyn_arr = arena.array(i32_t);
    let set_t = arena.set(i32_t);
    let map_t = arena.map(i32_t, arena.f64_ty);
    for tid in [arena.str_ty, arena.bytes_ty, dyn_arr, set_t, map_t] {
        assert!(
            check_type_c_representable(
                &arena,
                tid,
                FfiTargetAbi::SysVAmd64,
                FfiExportMode::RawCAbi,
                false,
                "raw",
                sp(),
            )
            .is_err()
        );
        let ok = check_type_c_representable(
            &arena,
            tid,
            FfiTargetAbi::SysVAmd64,
            FfiExportMode::CLibraryArena,
            false,
            "clib",
            sp(),
        )
        .map_err(|e| format!("{e:?}"))?;
        assert_eq!(ok.kind, CReprKind::CLibraryArenaValue);
    }

    let closure_t = arena.func([i32_t], i32_t);
    let open_rec = arena.record([(x_sym, i32_t)]);
    let range_t = arena.finite_range(i32_t);
    let untagged_u = arena.union([i32_t, arena.f64_ty]);
    let inf_morph = arena.morphism(arena.int_ty, i32_t, false);
    assert!(
        check_type_c_representable(
            &arena,
            inf_morph,
            FfiTargetAbi::SysVAmd64,
            FfiExportMode::CLibraryArena,
            false,
            "inf_clib",
            sp(),
        )
        .is_err()
    );
    for bad in [
        arena.int_ty,
        arena.rat_ty,
        arena.f16_ty,
        arena.bf16_ty,
        arena.unit,
        closure_t,
        open_rec,
        range_t,
        untagged_u,
        inf_morph,
        arena.any,
        arena.never,
    ] {
        let Err(err) = check_type_c_representable(
            &arena,
            bad,
            FfiTargetAbi::SysVAmd64,
            FfiExportMode::RawCAbi,
            false,
            "bad",
            sp(),
        ) else {
            return Err("expected unrepresentable type error".into());
        };
        assert_eq!(err.code(), E_FFI_UNREPRESENTABLE_TYPE);
        let doc = err.to_diag();
        assert_eq!(doc.code, E_FFI_UNREPRESENTABLE_TYPE);
    }
    let Err(int_err) = check_type_c_representable(
        &arena,
        arena.int_ty,
        FfiTargetAbi::SysVAmd64,
        FfiExportMode::RawCAbi,
        false,
        "p",
        sp(),
    ) else {
        return Err("expected int rejection".into());
    };
    assert!(!int_err.to_diag().repairs.is_empty());

    let huge_arr = arena.array_len(arena.f64_ty, IntDomain::singleton(Int::from(u64::MAX / 4)));
    let Err(ovf) = check_type_c_representable(
        &arena,
        huge_arr,
        FfiTargetAbi::SysVAmd64,
        FfiExportMode::RawCAbi,
        false,
        "huge",
        sp(),
    ) else {
        return Err("expected overflow".into());
    };
    assert_eq!(ovf.code(), E_FFI_SIZE_OVERFLOW);
    Ok(())
}

#[test]
fn erased_zero_byte_stripping_and_ffi_struct_layout_invariance() -> TestRes {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let u8_t = int_range(&mut arena, 0, 255);
    let u64_t = int_range(&mut arena, 0, i128::from(u64::MAX));
    let set_int = arena.set(arena.int_ty);

    let sname = interner.intern("Counter");
    let tag_sym = interner.intern("tag");
    let ghost_sym = interner.intern("ghost_model");
    let val_sym = interner.intern("val");

    let plain = FfiStructSpec {
        name: sname,
        fields: vec![
            FfiFieldSpec {
                name: tag_sym,
                ty: u8_t,
                is_erased: false,
                is_local: false,
                is_secret: false,
                explicit_offset: None,
                explicit_align: None,
                bit_width: Some(5),
                span: sp(),
            },
            FfiFieldSpec {
                name: val_sym,
                ty: u64_t,
                is_erased: false,
                is_local: false,
                is_secret: false,
                explicit_offset: Some(8),
                explicit_align: None,
                bit_width: None,
                span: sp(),
            },
        ],
        pack: None,
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: false,
        span: sp(),
    };

    let mut with_ghost = plain.clone();
    with_ghost.fields.insert(
        1,
        FfiFieldSpec {
            name: ghost_sym,
            ty: set_int,
            is_erased: true,
            is_local: true,
            is_secret: false,
            explicit_offset: None,
            explicit_align: None,
            bit_width: None,
            span: sp(),
        },
    );

    let r_plain = verify_ffi_struct(&plain, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let r_ghost = verify_ffi_struct(&with_ghost, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(r_plain.size, 16);
    assert_eq!(r_plain.align, 8);
    assert_eq!(r_ghost.size, 16);
    assert_eq!(r_ghost.align, 8);
    assert_eq!(r_ghost.erased_fields, vec![ghost_sym]);
    assert_eq!(r_ghost.erased_plan.erased_runtime_bytes, 0);
    assert_eq!(r_plain.ffi_layout_digest, r_ghost.ffi_layout_digest);
    assert_eq!(
        r_plain.erased_plan.runtime_layout_digest,
        r_ghost.erased_plan.runtime_layout_digest
    );

    let mut bad_hdr = plain.clone();
    bad_hdr.pack = Some(3);
    bad_hdr.min_align = Some(0);
    bad_hdr.has_layout_hint_without_wire = true;
    bad_hdr.is_opaque = true;
    let Err(errs) = verify_ffi_struct(&bad_hdr, &arena, FfiTargetAbi::SysVAmd64, &interner) else {
        return Err("expected header errors".into());
    };
    assert_eq!(errs.len(), 4);
    assert!(errs.iter().any(|e| e.code() == E_FFI_INVALID_ATTR));
    assert!(errs.iter().any(|e| e.code() == E_FFI_ALIGNMENT_MISMATCH));

    let mut bad_off = plain.clone();
    bad_off.fields[1].explicit_offset = Some(4);
    let Err(mis_errs) = verify_ffi_struct(&bad_off, &arena, FfiTargetAbi::SysVAmd64, &interner)
    else {
        return Err("expected misalignment error".into());
    };
    assert_eq!(mis_errs[0].code(), E_FFI_ALIGNMENT_MISMATCH);

    let mut bad_bits = plain.clone();
    bad_bits.fields[0].bit_width = Some(9);
    let Err(bit_errs) = verify_ffi_struct(&bad_bits, &arena, FfiTargetAbi::SysVAmd64, &interner)
    else {
        return Err("expected bit-field error".into());
    };
    assert_eq!(bit_errs[0].code(), E_FFI_INVALID_ATTR);

    let mut bad_fa = plain.clone();
    bad_fa.fields[0].explicit_align = Some(3);
    assert!(verify_ffi_struct(&bad_fa, &arena, FfiTargetAbi::SysVAmd64, &interner).is_err());
    let mut bad_ovl = plain.clone();
    bad_ovl.fields[1].explicit_offset = Some(0);
    assert!(verify_ffi_struct(&bad_ovl, &arena, FfiTargetAbi::SysVAmd64, &interner).is_err());
    let mut float_bf = plain.clone();
    float_bf.fields[0].ty = arena.f64_ty;
    float_bf.fields[0].bit_width = Some(4);
    assert!(verify_ffi_struct(&float_bf, &arena, FfiTargetAbi::SysVAmd64, &interner).is_err());
    let mut dup_field = plain.clone();
    dup_field.fields.push(plain.fields[0].clone());
    assert!(verify_ffi_struct(&dup_field, &arena, FfiTargetAbi::SysVAmd64, &interner).is_err());
    let mut secret_field = plain.clone();
    secret_field.fields[0].is_secret = true;
    let Err(sec_f_errs) =
        verify_ffi_struct(&secret_field, &arena, FfiTargetAbi::SysVAmd64, &interner)
    else {
        return Err("expected secret field error".into());
    };
    assert_eq!(sec_f_errs[0].code(), E_FFI_SECRET_LEAK);

    let mut packed_ok = plain;
    packed_ok.pack = Some(1);
    packed_ok.min_align = Some(16);
    packed_ok.fields[1].explicit_offset = None;
    let p_rep = verify_ffi_struct(&packed_ok, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!((p_rep.size, p_rep.align), (16, 16));
    Ok(())
}

#[test]
fn linear_must_consume_handles_and_fallible_c_finalizers() {
    let mut interner = Interner::new();
    let file_sym = interner.intern("CFile");
    let fclose_sym = interner.intern("fclose");
    let abort_sym = interner.intern("forceClose");
    let bogus_sym = interner.intern("noop");
    let io_err = interner.intern("ioError");

    let bad_silent = FfiHandleContract {
        handle_name: file_sym,
        must_consume: None,
        release_fn: Some(fclose_sym),
        finalizers: vec![FfiFinalizerSpec {
            name: fclose_sym,
            handle_param_consumes: false,
            consumes_unless: None,
            failure_atoms: vec![io_err],
            has_lost_atom: false,
            span: sp(),
        }],
        decl_span: sp(),
    };
    let errs = verify_ffi_handle_contract(&bad_silent, &interner);
    assert!(errs.iter().any(|e| e.code() == E_FFI_MUST_CONSUME_HANDLE));
    assert!(errs.iter().any(|e| e.code() == E_FFI_MISSING_LOST_ATOM));
    for e in &errs {
        assert!(!e.to_diag().headline.is_empty());
    }

    let try_close_sym = interner.intern("tryClose");
    let valid_contract = FfiHandleContract {
        handle_name: file_sym,
        must_consume: Some(MustConsumeDecl {
            resource_tag: file_sym,
            consumers: vec![fclose_sym, try_close_sym],
            else_msg: "call fclose(file) and handle #ioError".to_owned(),
            on_abort: Some(abort_sym),
            decl_span: sp(),
        }),
        release_fn: None,
        finalizers: vec![
            FfiFinalizerSpec {
                name: fclose_sym,
                handle_param_consumes: true,
                consumes_unless: None,
                failure_atoms: vec![io_err],
                has_lost_atom: true,
                span: sp(),
            },
            FfiFinalizerSpec {
                name: try_close_sym,
                handle_param_consumes: true,
                consumes_unless: Some(io_err),
                failure_atoms: vec![io_err],
                has_lost_atom: true,
                span: sp(),
            },
        ],
        decl_span: sp(),
    };
    assert!(verify_ffi_handle_contract(&valid_contract, &interner).is_empty());

    let mut empty_mc = valid_contract.clone();
    if let Some(mc) = empty_mc.must_consume.as_mut() {
        mc.consumers.clear();
    }
    assert!(!verify_ffi_handle_contract(&empty_mc, &interner).is_empty());

    let mut bad_mc = valid_contract.clone();
    bad_mc.release_fn = Some(fclose_sym);
    if let Some(mc) = bad_mc.must_consume.as_mut() {
        mc.consumers = vec![bogus_sym, abort_sym];
    }
    let mc_errs = verify_ffi_handle_contract(&bad_mc, &interner);
    assert!(mc_errs.len() >= 3);

    let ok_flow = vec![
        acq(1),
        HandleFlowOp::Use {
            handle_id: 1,
            span: sp(),
        },
        con(1, fclose_sym, vec![io_err]),
    ];
    assert!(
        verify_handle_flow(std::slice::from_ref(&valid_contract), &ok_flow, &interner).is_empty()
    );

    let bad_flow = vec![
        acq(1),
        con(1, abort_sym, vec![]),
        con(1, fclose_sym, vec![]),
        HandleFlowOp::Use {
            handle_id: 1,
            span: sp(),
        },
        con(1, fclose_sym, vec![io_err]),
        acq(2),
    ];
    let flow_errs = verify_handle_flow(std::slice::from_ref(&valid_contract), &bad_flow, &interner);
    assert_eq!(flow_errs.len(), 5);
    for e in &flow_errs {
        assert_eq!(e.code(), E_FFI_MUST_CONSUME_HANDLE);
        assert!(!e.to_diag().repairs.is_empty());
    }

    let unless_ok = vec![
        acq(1),
        HandleFlowOp::ConsumeUnless {
            handle_id: 1,
            finalizer: try_close_sym,
            handled_atoms: vec![io_err],
            on_retained: vec![con(1, fclose_sym, vec![io_err])],
            span: sp(),
        },
    ];
    assert!(
        verify_handle_flow(std::slice::from_ref(&valid_contract), &unless_ok, &interner).is_empty()
    );

    let unless_leak = vec![
        acq(1),
        HandleFlowOp::ConsumeUnless {
            handle_id: 1,
            finalizer: try_close_sym,
            handled_atoms: vec![io_err],
            on_retained: vec![],
            span: sp(),
        },
    ];
    assert_eq!(
        verify_handle_flow(
            std::slice::from_ref(&valid_contract),
            &unless_leak,
            &interner
        )
        .len(),
        1
    );

    let branch_bad = vec![
        acq(1),
        HandleFlowOp::Branch {
            then_ops: vec![con(1, fclose_sym, vec![io_err])],
            else_ops: vec![],
            span: sp(),
        },
    ];
    assert!(
        !verify_handle_flow(
            std::slice::from_ref(&valid_contract),
            &branch_bad,
            &interner
        )
        .is_empty()
    );
    let reacquire_and_nested_leak = vec![
        acq(1),
        acq(1),
        HandleFlowOp::ConsumeUnless {
            handle_id: 1,
            finalizer: try_close_sym,
            handled_atoms: vec![io_err],
            on_retained: vec![acq(9), con(1, fclose_sym, vec![io_err])],
            span: sp(),
        },
    ];
    assert_eq!(
        verify_handle_flow(&[valid_contract], &reacquire_and_nested_leak, &interner).len(),
        2
    );
}

#[test]
fn ffi_signature_verifier_secret_leak_lost_portability_and_held_checks() -> TestRes {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let i32_t = int_range(&mut arena, i128::from(i32::MIN), i128::from(i32::MAX));
    let u64_t = int_range(&mut arena, 0, i128::from(u64::MAX));
    let lost = interner.intern("lost");
    let lost_ty = arena.atom(lost);
    let i32_or_lost = arena.union([i32_t, lost_ty]);

    let ring_sym = interner.intern("ring");
    let page_sym = interner.intern("page");
    let fn_sym = interner.intern("submitRead");
    let key_sym = interner.intern("secretKey");

    let ok_sig = FfiSigSpec {
        name: fn_sym,
        direction: FfiDirection::ForeignImport {
            library: "uringshim".to_owned(),
            symbol: "submit_read".to_owned(),
            commutes_all: false,
            isolated: false,
        },
        target: FfiTargetAbi::SysVAmd64,
        params: vec![
            FfiParamSpec {
                name: ring_sym,
                ty: u64_t,
                ownership: FfiOwnershipFacet::Borrowed,
                is_secret: false,
                declassified: false,
                is_handle: true,
                is_callback: false,
                span: sp(),
            },
            FfiParamSpec {
                name: page_sym,
                ty: u64_t,
                ownership: FfiOwnershipFacet::HeldBy {
                    holder: ring_sym,
                    aligned: 4096,
                },
                is_secret: false,
                declassified: false,
                is_handle: true,
                is_callback: false,
                span: sp(),
            },
        ],
        ret: FfiReturnSpec {
            ty: i32_or_lost,
            ownership: FfiOwnershipFacet::None,
            is_secret: false,
            declassified: false,
            is_handle: false,
            span: sp(),
        },
        in_cryptosafe_scope: false,
        span: sp(),
    };
    let v1 =
        verify_ffi_signature(&ok_sig, &mut arena, &mut interner).map_err(|e| format!("{e:?}"))?;
    let v2 =
        verify_ffi_signature(&ok_sig, &mut arena, &mut interner).map_err(|e| format!("{e:?}"))?;
    assert_eq!(v1.sig_digest, v2.sig_digest);

    let unknown_holder = interner.intern("missing");
    let bad_sig = FfiSigSpec {
        name: fn_sym,
        direction: FfiDirection::ForeignImport {
            library: "".to_owned(),
            symbol: "submit_read".to_owned(),
            commutes_all: false,
            isolated: true,
        },
        target: FfiTargetAbi::SysVAmd64,
        params: vec![FfiParamSpec {
            name: key_sym,
            ty: u64_t,
            ownership: FfiOwnershipFacet::HeldBy {
                holder: unknown_holder,
                aligned: 3,
            },
            is_secret: true,
            declassified: false,
            is_handle: false,
            is_callback: true,
            span: sp(),
        }],
        ret: FfiReturnSpec {
            ty: i32_t,
            ownership: FfiOwnershipFacet::None,
            is_secret: false,
            declassified: false,
            is_handle: false,
            span: sp(),
        },
        in_cryptosafe_scope: true,
        span: sp(),
    };
    let Err(errs) = verify_ffi_signature(&bad_sig, &mut arena, &mut interner) else {
        return Err("expected bad_sig errors".into());
    };
    assert!(errs.iter().any(|e| e.code() == E_FFI_INVALID_ATTR));
    assert!(errs.iter().any(|e| e.code() == E_FFI_SECRET_LEAK));
    assert!(errs.iter().any(|e| e.code() == E_FFI_ALIGNMENT_MISMATCH));
    assert!(errs.iter().any(|e| e.code() == E_FFI_MISSING_LOST_ATOM));

    let exp_sym = interner.intern("exportMac");
    let mut exp_sig = FfiSigSpec {
        name: exp_sym,
        direction: FfiDirection::CExport {
            export_name: "zed_export_mac".to_owned(),
            mode: FfiExportMode::RawCAbi,
        },
        target: FfiTargetAbi::Aarch64Aapcs64,
        params: vec![],
        ret: FfiReturnSpec {
            ty: u64_t,
            ownership: FfiOwnershipFacet::None,
            is_secret: true,
            declassified: false,
            is_handle: false,
            span: sp(),
        },
        in_cryptosafe_scope: false,
        span: sp(),
    };
    let Err(sec_err) = verify_ffi_signature(&exp_sig, &mut arena, &mut interner) else {
        return Err("expected secret leak".into());
    };
    assert_eq!(sec_err[0].code(), E_FFI_SECRET_LEAK);
    assert!(!sec_err[0].to_diag().repairs.is_empty());

    exp_sig.ret.declassified = true;
    assert!(verify_ffi_signature(&exp_sig, &mut arena, &mut interner).is_ok());

    exp_sig.ret.ty = i32_or_lost;
    let Err(raw_fail) = verify_ffi_signature(&exp_sig, &mut arena, &mut interner) else {
        return Err("expected raw export failure atom rejection".into());
    };
    assert_eq!(raw_fail[0].code(), E_FFI_UNREPRESENTABLE_TYPE);

    exp_sig.direction = FfiDirection::CExport {
        export_name: String::new(),
        mode: FfiExportMode::RawCAbi,
    };
    exp_sig.ret.ty = arena.unit;
    assert!(verify_ffi_signature(&exp_sig, &mut arena, &mut interner).is_err());

    let mut handle_ret = ok_sig.clone();
    handle_ret.ret.is_handle = true;
    handle_ret.ret.ty = lost_ty;
    assert!(verify_ffi_signature(&handle_ret, &mut arena, &mut interner).is_ok());

    let mut lost_only = ok_sig;
    lost_only.ret.ty = lost_ty;
    let lo_rep = verify_ffi_signature(&lost_only, &mut arena, &mut interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(lo_rep.ret_repr.kind, CReprKind::CEnum);
    Ok(())
}

#[test]
fn ast_unit_ffi_audit_with_erased_invariance_and_rejections() {
    let src_plain = r#"
@foreign
struct Ring {}

@foreign
struct Packet {
    tag: u8 = 0,
    val: u64 = 0,
    data: [u32; 4] = [0, 0, 0, 0]
}

@foreign("uringshim", "ring_submit")
ringSubmit: (ring: Ptr(Ring), pkt: Packet) -> i32 | #lost;

@export("c")
addC(a: i32, b: i32) -> i32 = a + b;
"#;

    let src_with_erased = r#"
@foreign
struct Ring {}

@foreign
@erased(ghost)
struct Packet {
    tag: u8 = 0,
    local ghost: int = 0,
    val: u64 = 0,
    data: [u32; 4] = [0, 0, 0, 0]
}

@foreign("uringshim", "ring_submit")
ringSubmit: (ring: Ptr(Ring), pkt: Packet) -> i32 | #lost;

@export("c")
addC(a: i32, b: i32) -> i32 = a + b;
"#;

    let mut i1 = Interner::new();
    let p1 = parse_module(FileId(0), src_plain, &mut i1);
    assert!(p1.errors.is_empty(), "{:?}", p1.errors);
    let rep1 = check_unit_ffi(&p1.arena, &p1.top_decls, &i1, FfiTargetAbi::SysVAmd64);
    assert!(rep1.is_ok(), "{:?}", rep1.violations);

    let mut i2 = Interner::new();
    let p2 = parse_module(FileId(0), src_with_erased, &mut i2);
    assert!(p2.errors.is_empty(), "{:?}", p2.errors);
    let rep2 = check_unit_ffi(&p2.arena, &p2.top_decls, &i2, FfiTargetAbi::SysVAmd64);
    assert!(rep2.is_ok(), "{:?}", rep2.violations);

    let pkt1 = i1.intern("Packet");
    let pkt2 = i2.intern("Packet");
    let ghost2 = i2.intern("ghost");
    assert_eq!(rep1.struct_size_align(pkt1), Some((32, 8)));
    assert_eq!(rep2.struct_size_align(pkt2), Some((32, 8)));
    assert!(rep2.is_struct_field_erased(pkt2, ghost2));
    assert!(rep1.is_verified_import(i1.intern("ringSubmit")));
    assert!(rep1.is_verified_export(i1.intern("addC")));
    assert_eq!(
        rep1.verified_structs[1].layout_digest,
        rep2.verified_structs[1].layout_digest
    );

    let bad_src = r#"
@foreign
struct Handle {}

@foreign
@packed(3)
@align("bad")
struct BadPack { x: u32 = 0 }

@foreign
@align(16)
@wireLayout
@layout
struct WiredOk { b: bool = false, w: i16 = 0, f: f32 = 0.0, n: usize = 0 }

@foreign
@layout
struct BadHint { x: u32 = 0 }

@foreign()
emptyForeign: (x: i32) -> i32;

@foreign("lib", "not_arrow")
nonArrow: i32;

@foreign("lib", "cs_bad")
@cryptosafe
csBad: (x: i32) -> i32;

@foreign("lib", "bad_handle")
badHandle: (
    h: Handle,
    k: u64 with secret(),
    r: rat,
    s: Utf8String,
    m: Map(i32, i32),
    g: Foo(i32),
    d: [u8],
    cb: (i32) -> i32,
    u: i32 | f64,
    unk: Mystery
) -> i32;

@export("dlpack")
ignoredExport(x: i32) -> i32 = x;

@export("c")
missingTypes(a) = a;

@foreign
struct OuterFwd {
    inner: InnerFwd = InnerFwd(v: 0),
    tail: u8 = 0
}

@foreign
struct InnerFwd { v: u64 = 0 }

@foreign
struct SecretDup { k: u64 with secret() = 0, k: u64 = 0 }

@export("c")
rawFailAtom(x: i32) -> i32 | #ioError = x;

@export("c")
badExport(x: int) -> (u64 with taint("secret"), [u8; 2]) = (0, [0, 0]);
"#;
    let mut ib = Interner::new();
    let pb = parse_module(FileId(1), bad_src, &mut ib);
    assert!(pb.errors.is_empty(), "{:?}", pb.errors);
    let bad_rep = check_unit_ffi(&pb.arena, &pb.top_decls, &ib, FfiTargetAbi::SysVAmd64);
    assert!(!bad_rep.is_ok());
    assert_eq!(
        bad_rep.struct_size_align(ib.intern("WiredOk")),
        Some((16, 16))
    );
    assert_eq!(
        bad_rep.struct_size_align(ib.intern("OuterFwd")),
        Some((16, 8))
    );
    let codes: Vec<&str> = bad_rep.violations.iter().map(|v| v.code()).collect();
    assert!(codes.contains(&E_FFI_ALIGNMENT_MISMATCH));
    assert!(codes.contains(&E_FFI_INVALID_ATTR));
    assert!(codes.contains(&E_FFI_SECRET_LEAK));
    assert!(codes.contains(&E_FFI_MISSING_LOST_ATOM));
    assert!(codes.contains(&E_FFI_UNREPRESENTABLE_TYPE));
    assert_eq!(bad_rep.diagnostics().len(), bad_rep.violations.len());
}
