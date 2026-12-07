//! Regression suite for `zed-check::ffi` covering signedness / array-len
//! / ownership BLAKE3 digest uniqueness (`P0-1`) and untagged `T | #atom`
//! rejection, SysV vs Win64 bit-field packing & AST field facets, selective
//! `#lost`-only return stripping, and linear handle-flow branch / `ConsumeUnless`
//! / unknown-handle soundness (`P0-4`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::MustConsumeDecl;
use zed_check::ffi::{
    CReprKind, E_FFI_ALIGNMENT_MISMATCH, E_FFI_INVALID_ATTR, E_FFI_MUST_CONSUME_HANDLE,
    E_FFI_SIZE_OVERFLOW, E_FFI_UNREPRESENTABLE_TYPE, FfiDirection, FfiExportMode, FfiFieldSpec,
    FfiFinalizerSpec, FfiHandleContract, FfiOwnershipFacet, FfiParamSpec, FfiReturnSpec,
    FfiSigSpec, FfiStructSpec, FfiTargetAbi, FfiViolation, HandleFlowOp,
    check_type_c_representable, check_unit_ffi, classify_int_domain, is_c_abi_scalar_prim,
    verify_ffi_signature, verify_ffi_struct, verify_handle_flow,
};
use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_intern::{Interner, SymId};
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

fn plain_field(name: SymId, ty: TypeId) -> FfiFieldSpec {
    FfiFieldSpec {
        name,
        ty,
        is_erased: false,
        is_local: false,
        is_secret: false,
        explicit_offset: None,
        explicit_align: None,
        bit_width: None,
        span: sp(),
    }
}

#[test]
fn p0_1_ffi_digests_distinguish_signedness_array_len_handles_and_ownership() -> TestRes {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let i32_t = int_range(&mut arena, i128::from(i32::MIN), i128::from(i32::MAX));
    let u32_t = int_range(&mut arena, 0, i128::from(u32::MAX));
    let u8_t = int_range(&mut arena, 0, 255);
    let arr4 = arena.array_len(u8_t, IntDomain::singleton(Int::from(4)));
    let arr8 = arena.array_len(u8_t, IntDomain::singleton(Int::from(8)));

    let sname = interner.intern("S");
    let x_sym = interner.intern("x");
    let fn_sym = interner.intern("f");
    let close_sym = interner.intern("close");
    let err_sym = interner.intern("ioError");
    let lost_sym = interner.intern("lost");
    let lost_ty = arena.atom(lost_sym);
    let i32_or_lost = arena.union([i32_t, lost_ty]);

    let s_i32 = FfiStructSpec {
        name: sname,
        fields: vec![plain_field(x_sym, i32_t)],
        pack: None,
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: false,
        span: sp(),
    };
    let s_u32 = FfiStructSpec {
        fields: vec![plain_field(x_sym, u32_t)],
        ..s_i32.clone()
    };
    let s_a4 = FfiStructSpec {
        fields: vec![plain_field(x_sym, arr4)],
        ..s_i32.clone()
    };
    let s_a8 = FfiStructSpec {
        fields: vec![plain_field(x_sym, arr8)],
        ..s_i32.clone()
    };
    let r_i32 = verify_ffi_struct(&s_i32, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let r_u32 = verify_ffi_struct(&s_u32, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let r_a4 = verify_ffi_struct(&s_a4, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let r_a8 = verify_ffi_struct(&s_a8, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_ne!(r_i32.ffi_layout_digest, r_u32.ffi_layout_digest);
    assert_ne!(r_a4.ffi_layout_digest, r_a8.ffi_layout_digest);

    let mk_sig = |ty: TypeId, is_handle: bool, ownership: FfiOwnershipFacet| FfiSigSpec {
        name: fn_sym,
        direction: FfiDirection::ForeignImport {
            library: "lib".to_owned(),
            symbol: "sym".to_owned(),
            commutes_all: false,
            isolated: false,
        },
        target: FfiTargetAbi::SysVAmd64,
        params: vec![FfiParamSpec {
            name: x_sym,
            ty,
            ownership,
            is_secret: false,
            declassified: false,
            is_handle,
            is_callback: false,
            span: sp(),
        }],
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

    let d_i32 = verify_ffi_signature(
        &mk_sig(i32_t, false, FfiOwnershipFacet::None),
        &mut arena,
        &mut interner,
    )
    .map_err(|e| format!("{e:?}"))?
    .sig_digest;
    let d_u32 = verify_ffi_signature(
        &mk_sig(u32_t, false, FfiOwnershipFacet::None),
        &mut arena,
        &mut interner,
    )
    .map_err(|e| format!("{e:?}"))?
    .sig_digest;
    let d_borrowed = verify_ffi_signature(
        &mk_sig(u32_t, true, FfiOwnershipFacet::Borrowed),
        &mut arena,
        &mut interner,
    )
    .map_err(|e| format!("{e:?}"))?
    .sig_digest;
    let d_consumes = verify_ffi_signature(
        &mk_sig(u32_t, true, FfiOwnershipFacet::Consumes),
        &mut arena,
        &mut interner,
    )
    .map_err(|e| format!("{e:?}"))?
    .sig_digest;
    let d_unless = verify_ffi_signature(
        &mk_sig(u32_t, true, FfiOwnershipFacet::ConsumesUnless(err_sym)),
        &mut arena,
        &mut interner,
    )
    .map_err(|e| format!("{e:?}"))?
    .sig_digest;
    let d_transfer = verify_ffi_signature(
        &mk_sig(u32_t, true, FfiOwnershipFacet::Transfer(close_sym)),
        &mut arena,
        &mut interner,
    )
    .map_err(|e| format!("{e:?}"))?
    .sig_digest;
    let d_release = verify_ffi_signature(
        &mk_sig(u32_t, true, FfiOwnershipFacet::Release(close_sym)),
        &mut arena,
        &mut interner,
    )
    .map_err(|e| format!("{e:?}"))?
    .sig_digest;
    let d_keeps = verify_ffi_signature(
        &mk_sig(u32_t, true, FfiOwnershipFacet::Keeps(vec![x_sym])),
        &mut arena,
        &mut interner,
    )
    .map_err(|e| format!("{e:?}"))?
    .sig_digest;
    let d_handed = verify_ffi_signature(
        &mk_sig(u32_t, true, FfiOwnershipFacet::HandedBack),
        &mut arena,
        &mut interner,
    )
    .map_err(|e| format!("{e:?}"))?
    .sig_digest;
    let d_drops = verify_ffi_signature(
        &mk_sig(u32_t, true, FfiOwnershipFacet::DropsHeld),
        &mut arena,
        &mut interner,
    )
    .map_err(|e| format!("{e:?}"))?
    .sig_digest;

    let all = [
        d_i32, d_u32, d_borrowed, d_consumes, d_unless, d_transfer, d_release, d_keeps, d_handed,
        d_drops,
    ];
    for i in 0..all.len() {
        for j in (i + 1)..all.len() {
            assert_ne!(all[i], all[j], "digest collision between {i} and {j}");
        }
    }
    Ok(())
}

#[test]
fn p0_4_bitfield_packing_bool_bits_and_ast_field_facets() -> TestRes {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let u32_t = int_range(&mut arena, 0, i128::from(u32::MAX));
    let u16_t = int_range(&mut arena, 0, 65_535);
    let sname = interner.intern("Flags");
    let a = interner.intern("a");
    let b = interner.intern("b");
    let flag = interner.intern("flag");

    // 2x `u32 with bits(5)` packs into 4 bytes (not 8!).
    let mut f1 = plain_field(a, u32_t);
    f1.bit_width = Some(5);
    let mut f2 = plain_field(b, u32_t);
    f2.bit_width = Some(5);
    let spec2 = FfiStructSpec {
        name: sname,
        fields: vec![f1.clone(), f2],
        pack: None,
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: false,
        span: sp(),
    };
    let rep2 = verify_ffi_struct(&spec2, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!((rep2.size, rep2.align), (4, 4));
    assert_eq!(rep2.runtime_fields[0].offset, 0);
    assert_eq!(rep2.runtime_fields[1].offset, 0);

    // SysV packs `u32:5` + `u16:7` into 4 bytes; Win64 splits them across 8 bytes!
    let mut f_u16 = plain_field(b, u16_t);
    f_u16.bit_width = Some(7);
    let spec_mix = FfiStructSpec {
        fields: vec![f1.clone(), f_u16],
        ..spec2.clone()
    };
    let rep_sysv = verify_ffi_struct(&spec_mix, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let rep_win = verify_ffi_struct(&spec_mix, &arena, FfiTargetAbi::Win64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!((rep_sysv.size, rep_sysv.runtime_fields[1].offset), (4, 0));
    assert_eq!((rep_win.size, rep_win.runtime_fields[1].offset), (8, 4));

    // `bool with bits(1)` accepted; `bool with bits(2)` & `bits(5) + at(0)` rejected.
    let mut bf_bool_ok = plain_field(flag, arena.bool_ty);
    bf_bool_ok.bit_width = Some(1);
    let ok_spec = FfiStructSpec {
        fields: vec![bf_bool_ok.clone()],
        ..spec2.clone()
    };
    assert!(verify_ffi_struct(&ok_spec, &arena, FfiTargetAbi::SysVAmd64, &interner).is_ok());

    let mut bf_bool_bad = bf_bool_ok;
    bf_bool_bad.bit_width = Some(2);
    assert!(
        verify_ffi_struct(
            &FfiStructSpec {
                fields: vec![bf_bool_bad],
                ..spec2.clone()
            },
            &arena,
            FfiTargetAbi::SysVAmd64,
            &interner
        )
        .is_err()
    );

    let mut bf_at = f1;
    bf_at.explicit_offset = Some(0);
    let Err(bf_at_errs) = verify_ffi_struct(
        &FfiStructSpec {
            fields: vec![bf_at],
            ..spec2
        },
        &arena,
        FfiTargetAbi::SysVAmd64,
        &interner,
    ) else {
        return Err("expected bits+at rejection".into());
    };
    assert_eq!(bf_at_errs[0].code(), E_FFI_INVALID_ATTR);

    // AST field-level facets `with bits(k)`, `with at(N)`, `with align(n)`.
    let ok_ast = r#"
@foreign
struct Wire {
    a: u32 with bits(5) = 0,
    b: u16 with bits(7) = 0,
    flag: bool with bits(1) = false,
    magic: u32 with at(16) = 0,
    val: u32 with align(8) = 0
}
"#;
    let mut i_sysv = Interner::new();
    let p_sysv = parse_module(FileId(0), ok_ast, &mut i_sysv);
    assert!(p_sysv.errors.is_empty(), "{:?}", p_sysv.errors);
    let rep_ast_sysv = check_unit_ffi(
        &p_sysv.arena,
        &p_sysv.top_decls,
        &i_sysv,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(rep_ast_sysv.is_ok(), "{:?}", rep_ast_sysv.violations);
    let wire_s = &rep_ast_sysv.verified_structs[0];
    assert_eq!((wire_s.size, wire_s.align), (32, 8));
    assert_eq!(wire_s.runtime_fields[0].1, 0);
    assert_eq!(wire_s.runtime_fields[1].1, 0);
    assert_eq!(wire_s.runtime_fields[2].1, 1); // bit 12 -> byte 1, bit 4
    assert_eq!(wire_s.runtime_fields[3].1, 16);
    assert_eq!(wire_s.runtime_fields[4].1, 24);

    let rep_ast_win = check_unit_ffi(
        &p_sysv.arena,
        &p_sysv.top_decls,
        &i_sysv,
        FfiTargetAbi::Win64,
    );
    assert!(rep_ast_win.is_ok(), "{:?}", rep_ast_win.violations);
    let wire_w = &rep_ast_win.verified_structs[0];
    assert_eq!(wire_w.runtime_fields[1].1, 4);
    assert_eq!(wire_w.runtime_fields[2].1, 6);

    let bad_ast = r#"
@foreign
struct BadFacets {
    head: u64 = 0,
    ovl: u32 with at(4) = 0,
    a: bool with bits(2) = false,
    b: u32 with bits(4) with at(0) = 0,
    c: u32 with at(10) = 0,
    d: u32 with align(3) = 0,
    e: f64 with bits(4) = 0.0,
    f: u32 with at("bad") = 0,
    g: u32 with bits("bad") = 0
}
"#;
    let mut i_bad = Interner::new();
    let p_bad = parse_module(FileId(1), bad_ast, &mut i_bad);
    assert!(p_bad.errors.is_empty(), "{:?}", p_bad.errors);
    let rep_bad = check_unit_ffi(
        &p_bad.arena,
        &p_bad.top_decls,
        &i_bad,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(!rep_bad.is_ok());
    let codes: Vec<&str> = rep_bad.violations.iter().map(|v| v.code()).collect();
    assert!(codes.contains(&E_FFI_INVALID_ATTR));
    assert!(codes.contains(&E_FFI_ALIGNMENT_MISMATCH));
    Ok(())
}

#[test]
fn p0_4_untagged_unions_and_selective_lost_stripping() -> TestRes {
    // 1. AST `check_unit_ffi`: untagged `T | #atom` rejected everywhere except
    // `Ptr(T) | #none` (nullable pointer) and top-level `@foreign` return `#lost`.
    let src_ok = r#"
@foreign
struct Ring {}

@foreign
struct WithNullable {
    next: Ptr(Ring) | #none = #none,
    status: #ok | #err = #ok
}

@foreign("lib", "open_ring")
openRing: (hint: Ptr(Ring) | #none) -> Ptr(Ring) | #none | #lost;

@export("c")
takeOptPtr(p: Ptr(Ring) | #none) -> i32 = 0;
"#;
    let mut i_ok = Interner::new();
    let p_ok = parse_module(FileId(0), src_ok, &mut i_ok);
    assert!(p_ok.errors.is_empty(), "{:?}", p_ok.errors);
    let rep_ok = check_unit_ffi(&p_ok.arena, &p_ok.top_decls, &i_ok, FfiTargetAbi::SysVAmd64);
    assert!(rep_ok.is_ok(), "{:?}", rep_ok.violations);

    let src_bad = r#"
@foreign
struct BadUnionField {
    x: u32 | #ioError = 0,
    y: u32 | #none = 0
}

@foreign("lib", "bad_param")
badParam: (x: i32 | #ioError) -> i32 | #ioError | #lost;

@export("c")
badExportParam(x: i32 | #ioError) -> i32 = 0;
"#;
    let mut i_bad = Interner::new();
    let p_bad = parse_module(FileId(1), src_bad, &mut i_bad);
    assert!(p_bad.errors.is_empty(), "{:?}", p_bad.errors);
    let rep_bad = check_unit_ffi(
        &p_bad.arena,
        &p_bad.top_decls,
        &i_bad,
        FfiTargetAbi::SysVAmd64,
    );
    assert_eq!(rep_bad.violations.len(), 5, "{:?}", rep_bad.violations);
    assert!(
        rep_bad
            .violations
            .iter()
            .all(|v| v.code() == E_FFI_UNREPRESENTABLE_TYPE)
    );

    // 2. Typed `verify_ffi_signature`: strips ONLY `#lost` (preserving `#ioError`!).
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let i32_t = int_range(&mut arena, i128::from(i32::MIN), i128::from(i32::MAX));
    let lost_sym = interner.intern("lost");
    let io_sym = interner.intern("ioError");
    let ok_sym = interner.intern("ok");
    let fn_sym = interner.intern("readFd");
    let lost_ty = arena.atom(lost_sym);
    let io_ty = arena.atom(io_sym);
    let ok_ty = arena.atom(ok_sym);
    let io_payload = arena.atom_payload(io_sym, i32_t);

    let bad_ret = arena.union([i32_t, io_ty, lost_ty]);
    let bad_sig = FfiSigSpec {
        name: fn_sym,
        direction: FfiDirection::ForeignImport {
            library: "libc".to_owned(),
            symbol: "read".to_owned(),
            commutes_all: false,
            isolated: true,
        },
        target: FfiTargetAbi::SysVAmd64,
        params: vec![],
        ret: FfiReturnSpec {
            ty: bad_ret,
            ownership: FfiOwnershipFacet::None,
            is_secret: false,
            declassified: false,
            is_handle: false,
            span: sp(),
        },
        in_cryptosafe_scope: false,
        span: sp(),
    };
    let Err(errs) = verify_ffi_signature(&bad_sig, &mut arena, &mut interner) else {
        return Err("expected i32 | #ioError | #lost rejection".into());
    };
    assert_eq!(errs[0].code(), E_FFI_UNREPRESENTABLE_TYPE);

    let mut tagged_sig = bad_sig;
    tagged_sig.ret.ty = arena.union([ok_ty, io_payload, lost_ty]);
    let ok_res = verify_ffi_signature(&tagged_sig, &mut arena, &mut interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(ok_res.ret_repr.kind, CReprKind::TaggedUnion);
    Ok(())
}

#[test]
fn p0_4_handle_flow_one_sided_branch_outer_unless_and_unknown_handle() {
    let mut interner = Interner::new();
    let file_sym = interner.intern("CFile");
    let fclose_sym = interner.intern("fclose");
    let try_close_sym = interner.intern("tryClose");
    let io_err = interner.intern("ioError");

    let contract = FfiHandleContract {
        handle_name: file_sym,
        must_consume: Some(MustConsumeDecl {
            resource_tag: file_sym,
            consumers: vec![fclose_sym, try_close_sym],
            else_msg: "close CFile".to_owned(),
            on_abort: None,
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
    let acq = |id| HandleFlowOp::Acquire {
        handle_id: id,
        contract_idx: 0,
        span: sp(),
    };
    let con = |id| HandleFlowOp::Consume {
        handle_id: id,
        finalizer: fclose_sym,
        handled_atoms: vec![io_err],
        span: sp(),
    };

    // 1. One-sided branch acquisition (`then` acquires `1`, `else` does not) MUST fail.
    let one_sided_then = vec![
        HandleFlowOp::Branch {
            then_ops: vec![acq(1)],
            else_ops: vec![],
            span: sp(),
        },
        con(1),
    ];
    let e1 = verify_handle_flow(std::slice::from_ref(&contract), &one_sided_then, &interner);
    assert!(!e1.is_empty());
    assert!(e1.iter().all(|e| e.code() == E_FFI_MUST_CONSUME_HANDLE));

    let one_sided_else = vec![HandleFlowOp::Branch {
        then_ops: vec![],
        else_ops: vec![acq(1)],
        span: sp(),
    }];
    assert!(
        !verify_handle_flow(std::slice::from_ref(&contract), &one_sided_else, &interner).is_empty()
    );

    // Local acquire+consume completely contained in `then` is valid.
    let local_then = vec![HandleFlowOp::Branch {
        then_ops: vec![acq(7), con(7)],
        else_ops: vec![],
        span: sp(),
    }];
    assert!(verify_handle_flow(std::slice::from_ref(&contract), &local_then, &interner).is_empty());

    // 2. `ConsumeUnless` mutating an outer live handle `2 != 1` MUST fail.
    let outer_diverge = vec![
        acq(1),
        acq(2),
        HandleFlowOp::ConsumeUnless {
            handle_id: 1,
            finalizer: try_close_sym,
            handled_atoms: vec![io_err],
            on_retained: vec![con(2), con(1)],
            span: sp(),
        },
        con(2),
    ];
    let e2 = verify_handle_flow(std::slice::from_ref(&contract), &outer_diverge, &interner);
    assert_eq!(e2.len(), 1);
    assert_eq!(e2[0].code(), E_FFI_MUST_CONSUME_HANDLE);

    // 3. `Use` and `Consume` on unknown/unacquired handles MUST fail.
    let unknown_ops = vec![
        HandleFlowOp::Use {
            handle_id: 99,
            span: sp(),
        },
        con(77),
    ];
    let e3 = verify_handle_flow(std::slice::from_ref(&contract), &unknown_ops, &interner);
    assert_eq!(e3.len(), 2);
    assert!(e3.iter().all(|e| e.code() == E_FFI_MUST_CONSUME_HANDLE));

    // 4. Multi-handle deterministic sorting paths (2 leaks, 2 branch mismatches, 2 outer/nested divergences).
    let multi_ops = vec![
        acq(10),
        acq(2),
        acq(3),
        acq(4),
        HandleFlowOp::Branch {
            then_ops: vec![con(10), con(2)],
            else_ops: vec![],
            span: sp(),
        },
        HandleFlowOp::ConsumeUnless {
            handle_id: 3,
            finalizer: try_close_sym,
            handled_atoms: vec![io_err],
            on_retained: vec![acq(21), acq(20), con(4), con(10), con(3)],
            span: sp(),
        },
    ];
    let e4 = verify_handle_flow(&[contract], &multi_ops, &interner);
    assert!(e4.len() >= 6);
}

#[test]
fn ffi_overflow_diag_and_ast_edge_coverage() -> TestRes {
    // 1. `diag.rs`: `SizeOverflow` + `UnrepresentableType` with `repair_label: None`.
    let ovf_diag = FfiViolation::SizeOverflow {
        span: sp(),
        detail: "overflow".to_owned(),
    }
    .to_diag();
    assert_eq!(ovf_diag.code, E_FFI_SIZE_OVERFLOW);
    let rep_diag = FfiViolation::UnrepresentableType {
        span: sp(),
        context: "param".to_owned(),
        reason: "bad".to_owned(),
        repair_snippet: Some("i32".to_owned()),
        repair_label: None,
    }
    .to_diag();
    assert_eq!(rep_diag.code, E_FFI_UNREPRESENTABLE_TYPE);
    assert!(!rep_diag.repairs.is_empty());

    // 2. `represent.rs` & `represent_agg.rs`: tuple/tagged-union `u64` overflow, `f32`, unknown id, half-bounded int, all `CReprKind::tag`.
    for (idx, k) in [
        CReprKind::Void,
        CReprKind::Bool,
        CReprKind::Int {
            bytes: 4,
            signed: true,
        },
        CReprKind::F32,
        CReprKind::F64,
        CReprKind::FixedArray { len: 2 },
        CReprKind::ClosedStruct,
        CReprKind::CEnum,
        CReprKind::TaggedUnion,
        CReprKind::CLibraryArenaValue,
    ]
    .iter()
    .enumerate()
    {
        assert_eq!(usize::from(k.tag()), idx + 1);
    }
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    assert!(is_c_abi_scalar_prim(&arena, arena.f32_ty));
    let f32_rep = check_type_c_representable(
        &arena,
        arena.f32_ty,
        FfiTargetAbi::SysVAmd64,
        FfiExportMode::RawCAbi,
        false,
        "f32",
        sp(),
    )
    .map_err(|e| format!("{e:?}"))?;
    assert_eq!(
        (f32_rep.kind, f32_rep.size, f32_rep.align),
        (CReprKind::F32, 4, 4)
    );
    assert!(
        check_type_c_representable(
            &arena,
            TypeId(99_999),
            FfiTargetAbi::SysVAmd64,
            FfiExportMode::RawCAbi,
            false,
            "unk",
            sp(),
        )
        .is_err()
    );
    let half_iv = Interval::closed(Bound::Finite(Int::from(0)), Bound::PosInf);
    let half_dom =
        IntDomain::reduce(half_iv, Congruence::top(), None).unwrap_or_else(IntDomain::top);
    assert_eq!(classify_int_domain(&half_dom), None);
    let u8_t = int_range(&mut arena, 0, 255);
    let u32_t = int_range(&mut arena, 0, i128::from(u32::MAX));
    let half_arr = arena.array_len(arena.f64_ty, IntDomain::singleton(Int::from(u64::MAX / 12)));
    let ovf_tup = arena.tuple([half_arr, half_arr]);
    let Err(tup_err) = check_type_c_representable(
        &arena,
        ovf_tup,
        FfiTargetAbi::SysVAmd64,
        FfiExportMode::RawCAbi,
        false,
        "ovf_tup",
        sp(),
    ) else {
        return Err("expected tuple size overflow".into());
    };
    assert_eq!(tup_err.code(), E_FFI_SIZE_OVERFLOW);

    let near_max_arr = arena.array_len(u8_t, IntDomain::singleton(Int::from(u64::MAX - 2)));
    let ovf_align_tup = arena.tuple([near_max_arr, arena.f64_ty]);
    assert!(
        check_type_c_representable(
            &arena,
            ovf_align_tup,
            FfiTargetAbi::SysVAmd64,
            FfiExportMode::RawCAbi,
            false,
            "ovf_align_tup",
            sp(),
        )
        .is_err()
    );
    let near_tot_arr = arena.array_len(u8_t, IntDomain::singleton(Int::from(u64::MAX - 10)));
    let ovf_tot_tup = arena.tuple([arena.f64_ty, near_tot_arr]);
    assert!(
        check_type_c_representable(
            &arena,
            ovf_tot_tup,
            FfiTargetAbi::SysVAmd64,
            FfiExportMode::RawCAbi,
            false,
            "ovf_tot_tup",
            sp(),
        )
        .is_err()
    );
    let tag_sym = interner.intern("big");
    let tag_ovf = arena.atom_payload(tag_sym, near_max_arr);
    assert!(
        check_type_c_representable(
            &arena,
            tag_ovf,
            FfiTargetAbi::SysVAmd64,
            FfiExportMode::RawCAbi,
            false,
            "tag_ovf",
            sp(),
        )
        .is_err()
    );
    let near_tag_tot = arena.array_len(u8_t, IntDomain::singleton(Int::from(u64::MAX - 5)));
    let tag_tot_ovf = arena.atom_payload(tag_sym, near_tag_tot);
    assert!(
        check_type_c_representable(
            &arena,
            tag_tot_ovf,
            FfiTargetAbi::SysVAmd64,
            FfiExportMode::RawCAbi,
            false,
            "tag_tot_ovf",
            sp(),
        )
        .is_err()
    );

    // 3. `struct_layout.rs`: field end overflow, total size overflow, bitfield offset & end overflow.
    let sname = interner.intern("OvfS");
    let a = interner.intern("a");
    let b = interner.intern("b");
    let mut f_end = plain_field(a, u32_t);
    f_end.explicit_offset = Some(u64::MAX - 3);
    let s_end = FfiStructSpec {
        name: sname,
        fields: vec![f_end],
        pack: None,
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: false,
        span: sp(),
    };
    assert!(verify_ffi_struct(&s_end, &arena, FfiTargetAbi::SysVAmd64, &interner).is_err());

    let mut f_u8 = plain_field(a, u8_t);
    f_u8.explicit_offset = Some(u64::MAX - 2);
    let s_tot = FfiStructSpec {
        fields: vec![f_u8.clone()],
        min_align: Some(16),
        ..s_end.clone()
    };
    assert!(verify_ffi_struct(&s_tot, &arena, FfiTargetAbi::SysVAmd64, &interner).is_err());

    let mut f_bf = plain_field(b, u32_t);
    f_bf.bit_width = Some(4);
    let s_bf_ovf = FfiStructSpec {
        fields: vec![f_u8.clone(), f_bf],
        ..s_end.clone()
    };
    assert!(verify_ffi_struct(&s_bf_ovf, &arena, FfiTargetAbi::SysVAmd64, &interner).is_err());
    let s_norm_ovf = FfiStructSpec {
        fields: vec![f_u8, plain_field(b, u32_t)],
        ..s_end
    };
    assert!(verify_ffi_struct(&s_norm_ovf, &arena, FfiTargetAbi::SysVAmd64, &interner).is_err());

    // 4. `unit_decls.rs` unnamed param + `unit_fields.rs` all int bit-field widths, packed, & overflows + `unit_helpers.rs` array/secret/union edges.
    let src = r#"
@foreign
struct Ring {}

@foreign
@packed(1)
@customTag
struct AllBfWidths {
    a: i8 with bits(3) with customFacet(1) = 0,
    b: i16 with bits(5) = 0,
    c: i64 with bits(7) = 0,
    d: usize with bits(9) = 0,
    e: f64 = 0.0,
    t: #ok = #ok
}

@foreign
@erased(123)
struct AstOvf {
    big: [u64; 3000000000000000000] = [0],
    mat: [u32; 2, 2] = [0],
    wild: [u32; _] = [0],
    zero: [u32; 0] = [0],
    huge_lit: [u32; 9999999999999999999999999999] = [0],
    dyn_n: [u32; n] = [0],
    hi: u64 with at(18446744073709551608) = 0,
    nxt: u32 = 0
}

@foreign
struct AstEndOvf {
    hi: u64 with at(18446744073709551612) = 0
}

@foreign
struct AstBfOvf {
    hi: u8 with at(18446744073709551614) = 0,
    bf: u32 with bits(4) = 0
}

@foreign
struct AstBfEndOvf {
    hi: u8 with at(18446744073709551611) = 0,
    bf: u32 with bits(4) = 0
}

@foreign(123, "bad_lib")
badLibArg: (x: i32) -> i32;

@foreign("only_one")
oneArgForeign: (x: i32) -> i32;

@foreign("lib", "nested_or")
nestedOr: (p: Ptr(Ring) | #none) -> (Ptr(Ring) | #none) | #lost;

@foreign("lib", "anon")
anonFn: (
    i32,
    { k: u64 with taint(#secret) },
    u64 with taint(123),
    int \ 0
) -> ();
"#;
    let mut ib = Interner::new();
    let pb = parse_module(FileId(2), src, &mut ib);
    assert!(pb.errors.is_empty(), "{:?}", pb.errors);
    let rep = check_unit_ffi(&pb.arena, &pb.top_decls, &ib, FfiTargetAbi::SysVAmd64);
    assert!(rep.struct_size_align(ib.intern("AllBfWidths")).is_some());
    assert!(rep.is_verified_import(ib.intern("nestedOr")));
    assert!(!rep.is_ok());
    assert!(
        rep.violations
            .iter()
            .any(|v| v.code() == E_FFI_SIZE_OVERFLOW)
    );
    Ok(())
}
