//! `#1077` regressions for Ring-R7 Cross-Review Round-1 findings `U-13(a)` and `U-14(a)`
//! covering `zed-check`'s shared C11/Win64 bit-field layout verifier (`verify_ffi_struct`
//! and `check_unit_ffi`) and `handle_flow` `consumes_unless` / `contract_idx` enforcement.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::MustConsumeDecl;
use zed_check::ffi::{
    E_FFI_MUST_CONSUME_HANDLE, FfiFieldSpec, FfiFinalizerSpec, FfiHandleContract, FfiStructSpec,
    FfiTargetAbi, HandleFlowOp, check_unit_ffi, verify_ffi_struct, verify_handle_flow,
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

fn bf_field(name: SymId, ty: TypeId, bits: u8) -> FfiFieldSpec {
    FfiFieldSpec {
        name,
        ty,
        is_erased: false,
        is_local: false,
        is_secret: false,
        explicit_offset: None,
        explicit_align: None,
        bit_width: Some(bits),
        span: sp(),
    }
}

#[test]
fn u13a_zed_check_bitfield_layout_matches_c11_sysv_and_win64_msvc() -> TestRes {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let u8_t = int_range(&mut arena, 0, 255);
    let u16_t = int_range(&mut arena, 0, 65_535);
    let u32_t = int_range(&mut arena, 0, i128::from(u32::MAX));
    let a = interner.intern("a");
    let b = interner.intern("b");
    let c = interner.intern("c");

    // S1: `u32 a:1; u8 b:7;` -> SysV size 4, align 4, b at byte 0; Win64 MSVC size 8, b at byte 4.
    let s1 = FfiStructSpec {
        name: interner.intern("S1"),
        fields: vec![bf_field(a, u32_t, 1), bf_field(b, u8_t, 7)],
        pack: None,
        min_align: None,
        is_opaque: false,
        has_layout_hint_without_wire: false,
        span: sp(),
    };
    let s1_sysv = verify_ffi_struct(&s1, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!((s1_sysv.size, s1_sysv.align), (4, 4));
    assert_eq!(s1_sysv.runtime_fields[1].offset, 0);
    let s1_win = verify_ffi_struct(&s1, &arena, FfiTargetAbi::Win64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!((s1_win.size, s1_win.align), (8, 4));
    assert_eq!(s1_win.runtime_fields[1].offset, 4);

    // S2: `u8 a:5; u32 b:5;` -> SysV packs b continuously at byte 0 (bit 5), size 4, align 4.
    let s2 = FfiStructSpec {
        name: interner.intern("S2"),
        fields: vec![bf_field(a, u8_t, 5), bf_field(b, u32_t, 5)],
        ..s1.clone()
    };
    let s2_sysv = verify_ffi_struct(&s2, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!((s2_sysv.size, s2_sysv.align), (4, 4));
    assert_eq!(s2_sysv.runtime_fields[1].offset, 0);

    // S4: `u32 a:20; u16 b:12; u8 c:1;` -> SysV size 8, align 4; b starts at bit 20 (byte 2), c at byte 4.
    let s4 = FfiStructSpec {
        name: interner.intern("S4"),
        fields: vec![
            bf_field(a, u32_t, 20),
            bf_field(b, u16_t, 12),
            bf_field(c, u8_t, 1),
        ],
        ..s1.clone()
    };
    let s4_sysv = verify_ffi_struct(&s4, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!((s4_sysv.size, s4_sysv.align), (8, 4));
    assert_eq!(s4_sysv.runtime_fields[1].offset, 2);
    assert_eq!(s4_sysv.runtime_fields[2].offset, 4);

    // P1: `@packed(1)` `u8 a:5; u8 b:5;` -> strictly bit-adjacent (bits 0..5, 5..10; size 2, align 1).
    let p1 = FfiStructSpec {
        name: interner.intern("P1"),
        fields: vec![bf_field(a, u8_t, 5), bf_field(b, u8_t, 5)],
        pack: Some(1),
        ..s1
    };
    let p1_sysv = verify_ffi_struct(&p1, &arena, FfiTargetAbi::SysVAmd64, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!((p1_sysv.size, p1_sysv.align), (2, 1));
    assert_eq!(p1_sysv.runtime_fields[1].offset, 0);

    // Unit-level `@foreign struct` AST audit matches `verify_ffi_struct` on both SysV and Win64!
    let src = r#"
@foreign
struct MixedBf {
    a: u32 with bits(1) = 0,
    b: u8 with bits(7) = 0
}
@foreign
@packed(1)
struct PackedBf {
    a: u8 with bits(5) = 0,
    b: u8 with bits(5) = 0
}
"#;
    let mut i_unit = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut i_unit);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let rep_sysv = check_unit_ffi(
        &parsed.arena,
        &parsed.top_decls,
        &i_unit,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(rep_sysv.violations.is_empty(), "{:?}", rep_sysv.violations);
    assert_eq!(rep_sysv.verified_structs.len(), 2);
    assert_eq!(
        (
            rep_sysv.verified_structs[0].size,
            rep_sysv.verified_structs[0].align
        ),
        (4, 4)
    );
    assert_eq!(
        (
            rep_sysv.verified_structs[1].size,
            rep_sysv.verified_structs[1].align
        ),
        (2, 1)
    );

    let rep_win = check_unit_ffi(
        &parsed.arena,
        &parsed.top_decls,
        &i_unit,
        FfiTargetAbi::Win64,
    );
    assert!(rep_win.violations.is_empty(), "{:?}", rep_win.violations);
    assert_eq!(
        (
            rep_win.verified_structs[0].size,
            rep_win.verified_structs[0].align
        ),
        (8, 4)
    );
    Ok(())
}

#[test]
fn u14a_handle_flow_enforces_consumes_unless_and_contract_idx_soundness() -> TestRes {
    let mut interner = Interner::new();
    let file_sym = interner.intern("CFile");
    let sock_sym = interner.intern("CSock");
    let fclose_sym = interner.intern("fclose");
    let try_close_sym = interner.intern("tryClose");
    let close_sock_sym = interner.intern("closeSock");
    let ebusy = interner.intern("ebusy");
    let io_err = interner.intern("ioError");

    let file_contract = FfiHandleContract {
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
                consumes_unless: Some(ebusy),
                failure_atoms: vec![ebusy],
                has_lost_atom: true,
                span: sp(),
            },
        ],
        decl_span: sp(),
    };
    let sock_contract = FfiHandleContract {
        handle_name: sock_sym,
        must_consume: Some(MustConsumeDecl {
            resource_tag: sock_sym,
            consumers: vec![close_sock_sym],
            else_msg: "close CSock".to_owned(),
            on_abort: None,
            decl_span: sp(),
        }),
        release_fn: None,
        finalizers: vec![FfiFinalizerSpec {
            name: close_sock_sym,
            handle_param_consumes: true,
            consumes_unless: None,
            failure_atoms: vec![io_err],
            has_lost_atom: true,
            span: sp(),
        }],
        decl_span: sp(),
    };
    let contracts = [file_contract, sock_contract];

    // 1. Plain `Consume` calling a `consumes_unless: Some(ebusy)` finalizer MUST fail!
    let plain_on_unless = vec![
        HandleFlowOp::Acquire {
            handle_id: 1,
            contract_idx: 0,
            span: sp(),
        },
        HandleFlowOp::Consume {
            handle_id: 1,
            finalizer: try_close_sym,
            handled_atoms: vec![ebusy],
            span: sp(),
        },
    ];
    let errs1 = verify_handle_flow(&contracts, &plain_on_unless, &interner);
    assert!(!errs1.is_empty());
    assert!(errs1.iter().all(|e| e.code() == E_FFI_MUST_CONSUME_HANDLE));

    // 2. `ConsumeUnless` NOT handling `ebusy` MUST fail!
    let missing_unless_atom = vec![
        HandleFlowOp::Acquire {
            handle_id: 1,
            contract_idx: 0,
            span: sp(),
        },
        HandleFlowOp::ConsumeUnless {
            handle_id: 1,
            finalizer: try_close_sym,
            handled_atoms: vec![],
            on_retained: vec![HandleFlowOp::Consume {
                handle_id: 1,
                finalizer: fclose_sym,
                handled_atoms: vec![io_err],
                span: sp(),
            }],
            span: sp(),
        },
    ];
    let errs2 = verify_handle_flow(&contracts, &missing_unless_atom, &interner);
    assert!(!errs2.is_empty());
    assert!(errs2.iter().all(|e| e.code() == E_FFI_MUST_CONSUME_HANDLE));

    // 3. Valid `ConsumeUnless` handling `ebusy` and consuming retained handle via unconditional `fclose` passes.
    let valid_unless = vec![
        HandleFlowOp::Acquire {
            handle_id: 1,
            contract_idx: 0,
            span: sp(),
        },
        HandleFlowOp::ConsumeUnless {
            handle_id: 1,
            finalizer: try_close_sym,
            handled_atoms: vec![ebusy],
            on_retained: vec![HandleFlowOp::Consume {
                handle_id: 1,
                finalizer: fclose_sym,
                handled_atoms: vec![io_err],
                span: sp(),
            }],
            span: sp(),
        },
    ];
    assert!(verify_handle_flow(&contracts, &valid_unless, &interner).is_empty());

    // 4. Out-of-bounds `contract_idx` MUST fail closed (NOT silently treat as unconstrained).
    let oob_contract = vec![HandleFlowOp::Acquire {
        handle_id: 1,
        contract_idx: 99,
        span: sp(),
    }];
    let errs4 = verify_handle_flow(&contracts, &oob_contract, &interner);
    assert_eq!(errs4.len(), 1);
    assert_eq!(errs4[0].code(), E_FFI_MUST_CONSUME_HANDLE);

    // 5. Branch acquiring the SAME `handle_id` with DIFFERENT `contract_idx` MUST fail closed!
    let branch_mismatch = vec![
        HandleFlowOp::Branch {
            then_ops: vec![HandleFlowOp::Acquire {
                handle_id: 5,
                contract_idx: 0,
                span: sp(),
            }],
            else_ops: vec![HandleFlowOp::Acquire {
                handle_id: 5,
                contract_idx: 1,
                span: sp(),
            }],
            span: sp(),
        },
        HandleFlowOp::Consume {
            handle_id: 5,
            finalizer: fclose_sym,
            handled_atoms: vec![io_err],
            span: sp(),
        },
    ];
    let errs5 = verify_handle_flow(&contracts, &branch_mismatch, &interner);
    assert!(!errs5.is_empty());
    assert!(errs5.iter().all(|e| e.code() == E_FFI_MUST_CONSUME_HANDLE));

    // 6. `ConsumeUnless` `on_retained` mutating an outer handle's `contract_idx` MUST fail closed!
    let retained_contract_swap = vec![
        HandleFlowOp::Acquire {
            handle_id: 1,
            contract_idx: 0,
            span: sp(),
        },
        HandleFlowOp::Acquire {
            handle_id: 2,
            contract_idx: 0,
            span: sp(),
        },
        HandleFlowOp::ConsumeUnless {
            handle_id: 1,
            finalizer: try_close_sym,
            handled_atoms: vec![ebusy],
            on_retained: vec![
                HandleFlowOp::Consume {
                    handle_id: 2,
                    finalizer: fclose_sym,
                    handled_atoms: vec![io_err],
                    span: sp(),
                },
                HandleFlowOp::Acquire {
                    handle_id: 2,
                    contract_idx: 1,
                    span: sp(),
                },
                HandleFlowOp::Consume {
                    handle_id: 1,
                    finalizer: fclose_sym,
                    handled_atoms: vec![io_err],
                    span: sp(),
                },
            ],
            span: sp(),
        },
        HandleFlowOp::Consume {
            handle_id: 2,
            finalizer: fclose_sym,
            handled_atoms: vec![io_err],
            span: sp(),
        },
    ];
    let errs6 = verify_handle_flow(&contracts, &retained_contract_swap, &interner);
    assert!(!errs6.is_empty());
    assert!(errs6.iter().all(|e| e.code() == E_FFI_MUST_CONSUME_HANDLE));
    Ok(())
}
