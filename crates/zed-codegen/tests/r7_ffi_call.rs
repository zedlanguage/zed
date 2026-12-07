//! Functional and validation suite for [`zed_codegen::ffi_call::plan`] and
//! [`zed_codegen::ffi_call::variants`] (`R7-03a/foreign-call`,
//! `design/05-06 §§1, 3, 8, 10.2`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::c_abi::{
    ALL_C_ABI_TARGETS, AbiStandard, CAbiTarget, CFnPtrSig, CPrim, CTypeArena, LayoutCache,
};
use zed_codegen::ffi_call::{
    CallDispatchKind, CallEpilogueOp, CallPrologueOp, FfiCallError, ForeignCallPlanCache,
    ForeignExecutionModel, ForeignImportDecl, ForeignParamMarshaling, ForeignReturnMarshaling,
    FpControlReg, VariantExportSig, compute_variant_manifest_digest, format_variants_spec,
    lower_foreign_call, parse_variants_spec, resolve_variant_dir, verify_variant_interface_parity,
};
use zed_hash::{Digest, Domain, Hasher};

static TMP_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(prefix: &str) -> Result<Self, Box<dyn Error>> {
        let base = std::env::temp_dir();
        let pid = std::process::id();
        let seq = TMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = base.join(format!("zed_r7_ffi_call_{prefix}_{pid}_{seq}"));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn test_digest(label: &str) -> Digest {
    let mut h = Hasher::new(Domain::Type);
    h.write_str(label);
    h.finish()
}

#[test]
fn foreign_call_lowering_across_targets_marshaling_and_cache() -> Result<(), Box<dyn Error>> {
    let mut arena = CTypeArena::new();
    let i32_ty = arena.prim(CPrim::I32);
    let u64_ty = arena.prim(CPrim::U64);
    let opaque_ring = arena.opaque("Ring");
    let ptr_ring = arena.ptr(opaque_ring, false, false);
    let opaque_page = arena.opaque("Page");
    let ptr_page = arena.ptr(opaque_page, false, false);

    let open_decl = ForeignImportDecl {
        library: "sqlite3".to_owned(),
        symbol: "sqlite3_open_v2".to_owned(),
        sig: CFnPtrSig {
            params: vec![ptr_ring, ptr_page, u64_ty],
            ret: ptr_ring,
            variadic: false,
        },
        execution: ForeignExecutionModel::DedicatedThread {
            thread_tag: "db_worker".to_owned(),
        },
        commutes_all: false,
        param_marshaling: vec![
            ForeignParamMarshaling::BorrowedPtr {
                required_align: 8,
                nullable: false,
            },
            ForeignParamMarshaling::NotPassedDuringStop,
            ForeignParamMarshaling::ByValue,
        ],
        return_marshaling: ForeignReturnMarshaling::OwnedHandle {
            release_fn: Some("sqlite3_close_v2".to_owned()),
            must_consume_by: Vec::new(),
            on_abort: None,
            keeps_param_indices: vec![1, 0, 1],
            required_align: 8,
        },
        includes_lost_atom: true,
        requires_fp_isolation: true,
    };
    let mut open_decl_reordered = open_decl.clone();
    open_decl_reordered.return_marshaling = ForeignReturnMarshaling::OwnedHandle {
        release_fn: Some("sqlite3_close_v2".to_owned()),
        must_consume_by: Vec::new(),
        on_abort: None,
        keeps_param_indices: vec![0, 1],
        required_align: 8,
    };

    let mut plan_cache = ForeignCallPlanCache::new();
    assert!(plan_cache.is_empty());

    let mut digests = BTreeSet::new();
    for target in ALL_C_ABI_TARGETS {
        let mut cache = LayoutCache::new(target, AbiStandard::C11);
        let plan = lower_foreign_call(&arena, &mut cache, &open_decl)?;
        assert_eq!(plan.abi.target, target);
        assert_eq!(
            plan.dispatch,
            CallDispatchKind::DedicatedThreadDispatch {
                thread_tag: "db_worker".to_owned()
            }
        );
        let expected_fp = FpControlReg::for_target(target);
        if expected_fp == FpControlReg::CanonicalNone {
            assert_eq!(plan.fp_isolation_reg, None);
            assert_eq!(
                plan.epilogue.first(),
                Some(&CallEpilogueOp::PropagateLostAtom)
            );
        } else {
            assert_eq!(plan.fp_isolation_reg, Some(expected_fp));
            assert!(
                plan.prologue
                    .contains(&CallPrologueOp::SaveZedFpEnv(expected_fp))
            );
            assert_eq!(
                plan.epilogue.first(),
                Some(&CallEpilogueOp::RestoreZedFpEnv(expected_fp))
            );
            assert_eq!(
                plan.epilogue.get(1),
                Some(&CallEpilogueOp::PropagateLostAtom)
            );
        }
        let lost_pos = plan
            .epilogue
            .iter()
            .position(|op| matches!(op, CallEpilogueOp::PropagateLostAtom))
            .ok_or("missing PropagateLostAtom")?;
        let reg_pos = plan
            .epilogue
            .iter()
            .position(|op| {
                matches!(
                    op,
                    CallEpilogueOp::RegisterReturnedHandle {
                        keeps_param_indices,
                        ..
                    } if keeps_param_indices == &vec![0, 1]
                )
            })
            .ok_or("missing RegisterReturnedHandle")?;
        assert!(lost_pos < reg_pos);
        // Canonicalized `keeps_param_indices`: `[1, 0, 1]` and `[0, 1]` hash identically.
        let plan_reordered = lower_foreign_call(&arena, &mut cache, &open_decl_reordered)?;
        assert_eq!(plan.plan_digest, plan_reordered.plan_digest);
        digests.insert(plan.plan_digest);
        if target == CAbiTarget::SysVAmd64 {
            let idx = plan_cache.insert(plan.clone())?;
            assert_eq!(plan_cache.len(), 1);
            assert!(!plan_cache.is_empty());
            assert_eq!(plan_cache.get_by_index(idx), Some(&plan));
            assert_eq!(plan_cache.lookup("sqlite3", "sqlite3_open_v2"), Some(&plan));
            assert_eq!(plan_cache.lookup("sqlite3", "missing"), None);
            assert!(matches!(
                plan_cache.insert(plan.clone()),
                Err(FfiCallError::DuplicateForeignCallPlan { ref library, ref symbol })
                    if library == "sqlite3" && symbol == "sqlite3_open_v2"
            ));
        }
    }
    assert_eq!(digests.len(), ALL_C_ABI_TARGETS.len());

    // Valid linear `mustConsume(by: [...])` + `onAbort(...)` owned handle (mutually exclusive with `release`).
    let mut sysv = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let begin_tx_decl = ForeignImportDecl {
        library: "sqlite3".to_owned(),
        symbol: "sqlite3_begin_tx".to_owned(),
        sig: CFnPtrSig {
            params: vec![ptr_ring],
            ret: ptr_ring,
            variadic: false,
        },
        execution: ForeignExecutionModel::CallerThread,
        commutes_all: false,
        param_marshaling: vec![ForeignParamMarshaling::ByValue],
        return_marshaling: ForeignReturnMarshaling::OwnedHandle {
            release_fn: None,
            must_consume_by: vec!["commit".to_owned(), "rollback".to_owned()],
            on_abort: Some("rollback".to_owned()),
            keeps_param_indices: vec![0],
            required_align: 8,
        },
        includes_lost_atom: true,
        requires_fp_isolation: false,
    };
    let tx_plan = lower_foreign_call(&arena, &mut sysv, &begin_tx_decl)?;
    assert_eq!(
        tx_plan.epilogue.first(),
        Some(&CallEpilogueOp::RestoreZedFpEnv(FpControlReg::Mxcsr))
    );
    assert_eq!(
        tx_plan.epilogue.get(1),
        Some(&CallEpilogueOp::PropagateLostAtom)
    );
    let _ = plan_cache.insert(tx_plan)?;
    let submit_decl = ForeignImportDecl {
        library: "uringshim".to_owned(),
        symbol: "submit_read".to_owned(),
        sig: CFnPtrSig {
            params: vec![ptr_ring, ptr_page, ptr_page, ptr_ring],
            ret: i32_ty,
            variadic: false,
        },
        execution: ForeignExecutionModel::MainThread,
        commutes_all: false,
        param_marshaling: vec![
            ForeignParamMarshaling::DropsHeld,
            ForeignParamMarshaling::HeldByParam {
                holder_param_idx: 0,
                aligned: 4096,
            },
            ForeignParamMarshaling::TransferArena {
                arena_name: "uring_pool".to_owned(),
            },
            ForeignParamMarshaling::ConsumesHandle {
                unless_return_code: Some(-16),
                is_must_consume: true,
            },
        ],
        return_marshaling: ForeignReturnMarshaling::FallibleStatus {
            ok_codes: vec![0],
            failure_atom: "ioError".to_owned(),
        },
        includes_lost_atom: true,
        requires_fp_isolation: false,
    };
    let submit_plan = lower_foreign_call(&arena, &mut sysv, &submit_decl)?;
    assert_eq!(submit_plan.dispatch, CallDispatchKind::MainThreadDispatch);
    assert_eq!(submit_plan.fp_isolation_reg, Some(FpControlReg::Mxcsr));
    assert!(
        submit_plan
            .prologue
            .contains(&CallPrologueOp::PinHeldBuffer {
                param_idx: 1,
                holder_param_idx: 0,
                aligned: 4096,
            })
    );
    assert!(
        submit_plan
            .epilogue
            .contains(&CallEpilogueOp::DropHeldForHolder { param_idx: 0 })
    );
    assert_eq!(
        submit_plan.epilogue.first(),
        Some(&CallEpilogueOp::RestoreZedFpEnv(FpControlReg::Mxcsr))
    );
    assert_eq!(
        submit_plan.epilogue.get(1),
        Some(&CallEpilogueOp::PropagateLostAtom)
    );
    assert!(
        submit_plan
            .epilogue
            .contains(&CallEpilogueOp::CommitConsumeHandle {
                param_idx: 3,
                unless_return_code: Some(-16),
                is_must_consume: true,
            })
    );

    let wait_decl = ForeignImportDecl {
        library: "uringshim".to_owned(),
        symbol: "wait_read".to_owned(),
        sig: CFnPtrSig {
            params: vec![ptr_ring],
            ret: ptr_page,
            variadic: false,
        },
        execution: ForeignExecutionModel::IsolatedChild,
        commutes_all: false,
        param_marshaling: vec![ForeignParamMarshaling::ByValue],
        return_marshaling: ForeignReturnMarshaling::HandedBackFromArg { arg_index: 0 },
        includes_lost_atom: true,
        requires_fp_isolation: true,
    };
    let wait_plan = lower_foreign_call(&arena, &mut sysv, &wait_decl)?;
    assert_eq!(wait_plan.dispatch, CallDispatchKind::IsolatedChildRpc);
    assert!(
        wait_plan
            .epilogue
            .contains(&CallEpilogueOp::HandBackHeldBuffer { arg_index: 0 })
    );

    let pure_decl = ForeignImportDecl {
        library: "m".to_owned(),
        symbol: "sin".to_owned(),
        sig: CFnPtrSig {
            params: vec![arena.prim(CPrim::F64)],
            ret: arena.prim(CPrim::F64),
            variadic: false,
        },
        execution: ForeignExecutionModel::CallerThread,
        commutes_all: true,
        param_marshaling: vec![ForeignParamMarshaling::ByValue],
        return_marshaling: ForeignReturnMarshaling::PlainValue,
        includes_lost_atom: false,
        requires_fp_isolation: true,
    };
    let pure_plan = lower_foreign_call(&arena, &mut sysv, &pure_decl)?;
    assert_eq!(pure_plan.dispatch, CallDispatchKind::DirectNativeCall);
    assert!(pure_plan.commutes_all);
    assert!(!pure_plan.includes_lost_atom);
    let _ = plan_cache.insert(submit_plan)?;
    let _ = plan_cache.insert(wait_plan)?;
    let _ = plan_cache.insert(pure_plan)?;
    assert_eq!(plan_cache.len(), 5);
    assert!(plan_cache.lookup("m", "sin").is_some());
    assert!(plan_cache.lookup("uringshim", "wait_read").is_some());
    Ok(())
}

#[test]
fn foreign_call_validation_rejects_every_boundary_violation() -> Result<(), Box<dyn Error>> {
    let mut arena = CTypeArena::new();
    let i32_ty = arena.prim(CPrim::I32);
    let ptr_i32 = arena.ptr(i32_ty, false, false);
    let mut cache = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);

    let base = ForeignImportDecl {
        library: "c".to_owned(),
        symbol: "close".to_owned(),
        sig: CFnPtrSig {
            params: vec![i32_ty],
            ret: i32_ty,
            variadic: false,
        },
        execution: ForeignExecutionModel::CallerThread,
        commutes_all: false,
        param_marshaling: vec![ForeignParamMarshaling::ByValue],
        return_marshaling: ForeignReturnMarshaling::PlainValue,
        includes_lost_atom: false,
        requires_fp_isolation: true,
    };

    let mut d = base.clone();
    d.library = "123bad".to_owned();
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidIdentifier {
            field: "library",
            ..
        })
    ));
    let mut d = base.clone();
    d.symbol = "bad-sym".to_owned();
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidIdentifier {
            field: "symbol",
            ..
        })
    ));
    let mut d = base.clone();
    d.symbol = String::new();
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidIdentifier {
            field: "symbol",
            ..
        })
    ));
    let mut d = base.clone();
    d.execution = ForeignExecutionModel::DedicatedThread {
        thread_tag: String::new(),
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidIdentifier {
            field: "thread_tag",
            ..
        })
    ));
    let mut d = base.clone();
    d.param_marshaling = Vec::new();
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::ParamMarshalingArityMismatch {
            expected: 1,
            got: 0,
            ..
        })
    ));

    let mut d = base.clone();
    d.execution = ForeignExecutionModel::IsolatedChild;
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::MissingLostAtom { .. })
    ));
    let mut d = base.clone();
    d.param_marshaling = vec![ForeignParamMarshaling::ConsumesHandle {
        unless_return_code: None,
        is_must_consume: false,
    }];
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::MissingLostAtom { .. })
    ));

    let mut d = base.clone();
    d.param_marshaling = vec![ForeignParamMarshaling::BorrowedPtr {
        required_align: 3,
        nullable: true,
    }];
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidAlignment { align: 3, .. })
    ));
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.param_marshaling = vec![ForeignParamMarshaling::HeldByParam {
        holder_param_idx: 0,
        aligned: 16,
    }];
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidParamRef { index: 0, .. })
    ));
    let mut d = base.clone();
    d.sig.params = vec![ptr_i32, ptr_i32];
    d.includes_lost_atom = true;
    d.param_marshaling = vec![
        ForeignParamMarshaling::ByValue,
        ForeignParamMarshaling::HeldByParam {
            holder_param_idx: 0,
            aligned: 0,
        },
    ];
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidAlignment { align: 0, .. })
    ));
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.param_marshaling = vec![ForeignParamMarshaling::TransferArena {
        arena_name: "9bad".to_owned(),
    }];
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidIdentifier {
            field: "arena_name",
            ..
        })
    ));

    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.return_marshaling = ForeignReturnMarshaling::OwnedHandle {
        release_fn: None,
        must_consume_by: Vec::new(),
        on_abort: None,
        keeps_param_indices: Vec::new(),
        required_align: 6,
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidAlignment { align: 6, .. })
    ));
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.return_marshaling = ForeignReturnMarshaling::OwnedHandle {
        release_fn: Some("bad-fn".to_owned()),
        must_consume_by: Vec::new(),
        on_abort: None,
        keeps_param_indices: Vec::new(),
        required_align: 8,
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidIdentifier {
            field: "release_fn",
            ..
        })
    ));
    // Strict OwnedHandle mutual exclusion (P0-5): both set, neither set, and release+onAbort rejected.
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.return_marshaling = ForeignReturnMarshaling::OwnedHandle {
        release_fn: Some("free_h".to_owned()),
        must_consume_by: vec!["commit".to_owned()],
        on_abort: None,
        keeps_param_indices: Vec::new(),
        required_align: 8,
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidOwnedHandlePolicy { .. })
    ));
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.return_marshaling = ForeignReturnMarshaling::OwnedHandle {
        release_fn: None,
        must_consume_by: Vec::new(),
        on_abort: None,
        keeps_param_indices: Vec::new(),
        required_align: 8,
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidOwnedHandlePolicy { .. })
    ));
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.return_marshaling = ForeignReturnMarshaling::OwnedHandle {
        release_fn: Some("free_h".to_owned()),
        must_consume_by: Vec::new(),
        on_abort: Some("rollback".to_owned()),
        keeps_param_indices: Vec::new(),
        required_align: 8,
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidOwnedHandlePolicy { .. })
    ));
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.return_marshaling = ForeignReturnMarshaling::OwnedHandle {
        release_fn: None,
        must_consume_by: vec!["commit".to_owned()],
        on_abort: Some("1abort".to_owned()),
        keeps_param_indices: Vec::new(),
        required_align: 8,
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidIdentifier {
            field: "on_abort",
            ..
        })
    ));
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.return_marshaling = ForeignReturnMarshaling::OwnedHandle {
        release_fn: None,
        must_consume_by: vec!["bad-c".to_owned()],
        on_abort: None,
        keeps_param_indices: Vec::new(),
        required_align: 8,
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidIdentifier {
            field: "must_consume_by",
            ..
        })
    ));
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.return_marshaling = ForeignReturnMarshaling::OwnedHandle {
        release_fn: None,
        must_consume_by: vec!["commit".to_owned(), "commit".to_owned()],
        on_abort: None,
        keeps_param_indices: Vec::new(),
        required_align: 8,
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::DuplicateMustConsumeConsumer { .. })
    ));
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.return_marshaling = ForeignReturnMarshaling::OwnedHandle {
        release_fn: Some("free_h".to_owned()),
        must_consume_by: Vec::new(),
        on_abort: None,
        keeps_param_indices: vec![9],
        required_align: 8,
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidParamRef { index: 9, .. })
    ));
    let mut d = base.clone();
    d.return_marshaling = ForeignReturnMarshaling::FallibleStatus {
        ok_codes: vec![0],
        failure_atom: "bad-atom".to_owned(),
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidIdentifier {
            field: "failure_atom",
            ..
        })
    ));
    let mut d = base.clone();
    d.includes_lost_atom = true;
    d.return_marshaling = ForeignReturnMarshaling::HandedBackFromArg { arg_index: 5 };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &d),
        Err(FfiCallError::InvalidParamRef { index: 5, .. })
    ));
    Ok(())
}

#[test]
fn variants_target_directory_resolution_sandbox_and_interface_parity() -> Result<(), Box<dyn Error>>
{
    let raw = r#"variants = "x86_64-linux = os/linux, aarch64-linux = os/linux, aarch64-macos = macos, wasm32 = wasm;";"#;
    let table = parse_variants_spec(raw)?;
    assert_eq!(table.len(), 4);
    assert!(!table.is_empty());
    assert_eq!(table.lookup("x86_64-linux"), Some("os/linux"));
    assert_eq!(table.lookup("wasm32"), Some("wasm"));
    assert_eq!(table.lookup("riscv64-linux"), None);
    assert_eq!(table.entries().len(), 4);

    let canon = format_variants_spec(&table);
    assert_eq!(parse_variants_spec(&canon)?, table);
    assert_eq!(
        parse_variants_spec("x86_64-linux = linux;")?.lookup("x86_64-linux"),
        Some("linux")
    );

    let pkg = TempDirGuard::new("pkg")?;
    let outside = TempDirGuard::new("outside")?;
    fs::create_dir_all(pkg.path().join("os/linux"))?;
    fs::write(pkg.path().join("wasm"), b"not-a-dir")?;
    #[cfg(unix)]
    std::os::unix::fs::symlink(outside.path(), pkg.path().join("macos"))?;

    let resolved = resolve_variant_dir(pkg.path(), &table, "x86_64-linux")?;
    assert_eq!(resolved.target, "x86_64-linux");
    assert_eq!(resolved.rel_dir, "os/linux");
    assert!(resolved.canonical_dir.ends_with("os/linux"));

    assert!(matches!(
        resolve_variant_dir(pkg.path(), &table, "unknown-target"),
        Err(FfiCallError::UnknownTargetVariant { .. })
    ));
    assert!(matches!(
        resolve_variant_dir(pkg.path(), &table, "wasm32"),
        Err(FfiCallError::InvalidVariantDirectory { .. })
    ));
    #[cfg(unix)]
    assert!(matches!(
        resolve_variant_dir(pkg.path(), &table, "aarch64-macos"),
        Err(FfiCallError::SymlinkEscape { .. })
    ));
    assert!(matches!(
        resolve_variant_dir(&pkg.path().join("nonexistent_root"), &table, "x86_64-linux"),
        Err(FfiCallError::InvalidVariantDirectory { .. })
    ));
    assert!(matches!(
        resolve_variant_dir(&pkg.path().join("wasm"), &table, "x86_64-linux"),
        Err(FfiCallError::InvalidVariantDirectory { .. })
    ));
    let missing_tbl = parse_variants_spec("x86_64-linux = no_such_subdir;")?;
    assert!(matches!(
        resolve_variant_dir(pkg.path(), &missing_tbl, "x86_64-linux"),
        Err(FfiCallError::InvalidVariantDirectory { .. })
    ));
    assert!(matches!(
        parse_variants_spec(" = linux"),
        Err(FfiCallError::InvalidIdentifier {
            field: "variant_target",
            ..
        })
    ));

    for bad in [
        r#"variants "missing_eq""#,
        r#"variants = unquoted"#,
        r#"variants = "";"#,
        r#"variants = "x86_64-linux = linux, ";"#,
        r#"variants = "x86_64-linux";"#,
        r#"variants = "x86_64-linux = a = b";"#,
    ] {
        assert!(
            matches!(
                parse_variants_spec(bad),
                Err(FfiCallError::MalformedVariantsSpec(_))
            ),
            "expected MalformedVariantsSpec for {bad}"
        );
    }
    assert!(matches!(
        parse_variants_spec("UPPER = linux"),
        Err(FfiCallError::InvalidIdentifier {
            field: "variant_target",
            ..
        })
    ));
    assert!(matches!(
        parse_variants_spec("x86_64-linux = a, x86_64-linux = b"),
        Err(FfiCallError::DuplicateTargetVariant { .. })
    ));
    for trav in [
        "x86_64-linux = ",
        "x86_64-linux = ../escape",
        "x86_64-linux = ./dot",
        "x86_64-linux = /etc/passwd",
        "x86_64-linux = C:windows",
        "x86_64-linux = win\\dir",
        "x86_64-linux = bad\0nul",
    ] {
        assert!(
            matches!(
                parse_variants_spec(trav),
                Err(FfiCallError::PathTraversal { .. })
            ),
            "expected PathTraversal for {trav:?}"
        );
    }

    let req = vec![
        VariantExportSig {
            name: "open_socket".to_owned(),
            signature_hash: test_digest("open_socket:v1"),
        },
        VariantExportSig {
            name: "close_socket".to_owned(),
            signature_hash: test_digest("close_socket:v1"),
        },
    ];
    verify_variant_interface_parity("os/linux", &req, &req)?;
    assert!(matches!(
        verify_variant_interface_parity("os/linux", &req, &req[..1]),
        Err(FfiCallError::VariantInterfaceMismatch { ref symbol, .. }) if symbol == "close_socket"
    ));
    let mut drifted = req.clone();
    drifted[1].signature_hash = test_digest("close_socket:v2");
    assert!(matches!(
        verify_variant_interface_parity("os/linux", &req, &drifted),
        Err(FfiCallError::VariantInterfaceMismatch { ref symbol, .. }) if symbol == "close_socket"
    ));
    let mut extra = req.clone();
    extra.push(VariantExportSig {
        name: "linux_only_helper".to_owned(),
        signature_hash: test_digest("extra"),
    });
    assert!(matches!(
        verify_variant_interface_parity("os/linux", &req, &extra),
        Err(FfiCallError::VariantInterfaceMismatch { ref symbol, .. })
            if symbol == "linux_only_helper"
    ));
    let dup = vec![req[0].clone(), req[0].clone()];
    assert!(matches!(
        verify_variant_interface_parity("os/linux", &req, &dup),
        Err(FfiCallError::VariantInterfaceMismatch { ref symbol, .. }) if symbol == "open_socket"
    ));
    assert!(matches!(
        verify_variant_interface_parity("os/linux", &dup, &req),
        Err(FfiCallError::VariantInterfaceMismatch { ref symbol, .. }) if symbol == "open_socket"
    ));

    let m1 = compute_variant_manifest_digest("x86_64-linux", b"root-v1", b"linux-v1");
    let m2 = compute_variant_manifest_digest("x86_64-linux", b"root-v1", b"linux-v1");
    let m3 = compute_variant_manifest_digest("aarch64-linux", b"root-v1", b"linux-v1");
    let m4 = compute_variant_manifest_digest("x86_64-linux", b"root-v1", b"linux-v2");
    assert_eq!(m1, m2);
    assert_ne!(m1, m3);
    assert_ne!(m1, m4);
    Ok(())
}
