//! Whitebox unit tests covering facade errors, canonical signature hashing,
//! `LiveEvalError` & `VerifiedZirArtifact` invariants, W^X code page edges,
//! `LiveCodeTable` lifecycle errors, and `verify` fail-closed guards.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_codegen::OptLevel;
use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, Value};
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_stage::rt_compile::InputTaint;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParBoolOp, ParamSpec, PortOp, Purity, RegionId,
    RegionKind, ValueId, ZirModule, ZirType,
};

use super::cap::{
    EvalCap, ExecutionTier, FnSlotId, LivePatchCap, LiveTableConfig, ReactivityProfile, WxPageId,
};
use super::sig_hash::compute_entry_sig_hash;
use super::table::LiveCodeTable;
use super::types::{LiveEvalError, codegen_err};
use super::verify::{build_external_artifact, reverify_artifact_for_cap};
use super::wx_page::{WxCodePage, release_and_verify_zero_leaks};
use super::{
    compile_source_to_native, compile_source_to_native_named, compile_source_to_zir,
    compile_source_to_zir_named, compile_zir_to_native, interpret_source, interpret_source_named,
    interpret_zir, run_native_handle, run_native_handle_i64_zero_alloc, verify_external_zir,
    verify_zir_binary,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn facade_error_paths_and_error_atoms() -> TestRes {
    let eval_cap = EvalCap::pure(1, "unit-facade");
    let mut no_native = LivePatchCap::new(1, "unit-facade");
    no_native.allow_native_codegen = false;
    let mut no_mutate = LivePatchCap::new(1, "unit-facade");
    no_mutate.allow_table_mutation = false;
    let mut table = LiveCodeTable::new(LiveTableConfig::default());

    assert!(matches!(
        interpret_source(&eval_cap, "bad @@@ syntax", &[]),
        Err(LiveEvalError::CompileFailed { .. })
    ));
    assert!(matches!(
        interpret_source_named(&eval_cap, "main() -> int = 1;", "missing_fn", &[]),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    assert!(matches!(
        compile_source_to_native(&no_native, "main() -> int = 1;", &mut table),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        compile_source_to_native(&no_mutate, "main() -> int = 1;", &mut table),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        compile_source_to_native(&LivePatchCap::new(1, "ok"), "bad @@@", &mut table),
        Err(LiveEvalError::CompileFailed { .. })
    ));
    assert!(matches!(
        compile_source_to_native_named(&no_native, "main() -> int = 1;", "main", &mut table),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        compile_source_to_native_named(&no_mutate, "main() -> int = 1;", "main", &mut table),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        compile_source_to_native_named(
            &LivePatchCap::new(1, "ok"),
            "main() -> int = 1;",
            "missing_fn",
            &mut table
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));

    // Also exercise happy paths of all facade entrypoints in this crate test binary.
    let ok_patch = LivePatchCap::new(1, "unit-facade");
    assert_eq!(
        interpret_source(&eval_cap, "main() -> int = 11;", &[])?,
        Value::Int(Int::from(11))
    );
    assert_eq!(
        interpret_source_named(
            &eval_cap,
            "f(x: int) -> int = x + 2;",
            "f",
            &[Value::Int(Int::from(3))]
        )?,
        Value::Int(Int::from(5))
    );
    let h_ok = compile_source_to_native(&ok_patch, "main() -> int = 12;", &mut table)?;
    assert_eq!(
        run_native_handle(&table, &h_ok, &[])?,
        Value::Int(Int::from(12))
    );
    let h_named =
        compile_source_to_native_named(&ok_patch, "g(x: int) -> int = x + 4;", "g", &mut table)?;
    assert_eq!(
        run_native_handle(&table, &h_named, &[Value::Int(Int::from(6))])?,
        Value::Int(Int::from(10))
    );
    let mut rev_eval = eval_cap.clone();
    rev_eval.revoke();
    let ok_zir = compile_source_to_zir(&eval_cap, "main() -> int = 1;")?;
    assert!(matches!(
        interpret_zir(&rev_eval, &ok_zir, &[]),
        Err(LiveEvalError::CapDenied { .. })
    ));

    // Exercise all 10 LiveEvalError variants' failure_atom() and Display impls.
    let samples = [
        (
            LiveEvalError::CapDenied { reason: "a".into() },
            "#capDenied",
        ),
        (
            LiveEvalError::InvalidZir { reason: "b".into() },
            "#invalidZir",
        ),
        (
            LiveEvalError::CompileFailed {
                error_count: 1,
                rendered: "c".into(),
            },
            "#compileFailed",
        ),
        (LiveEvalError::FnRemoved { slot: FnSlotId(0) }, "#fnRemoved"),
        (
            LiveEvalError::SlotNotFound { slot: FnSlotId(9) },
            "#fnNotFound",
        ),
        (
            LiveEvalError::ArityMismatch {
                expected: 1,
                got: 2,
            },
            "#arityMismatch",
        ),
        (
            LiveEvalError::EvalLimitExceeded { reason: "d".into() },
            "#evalLimitExceeded",
        ),
        (codegen_err("e"), "#codegenFailed"),
        (
            LiveEvalError::RuntimeError { reason: "f".into() },
            "#runtimeError",
        ),
        (LiveEvalError::HeapLeak { live_objects: 3 }, "#heapLeak"),
    ];
    for (err, atom) in samples {
        assert_eq!(err.failure_atom(), atom);
        assert!(!err.to_string().is_empty());
    }
    Ok(())
}

#[test]
fn sig_hash_covers_all_zir_types_purities_and_missing_edge() -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("sig_all");
    let a_sym = interner.intern("myAtom");
    let s_sym = interner.intern("ioPort");
    let fld_sym = interner.intern("field_x");
    let sp = Span::synthetic();

    let all_types = [
        ZirType::Unknown,
        ZirType::Unit,
        ZirType::Bool,
        ZirType::Int,
        ZirType::Rat,
        ZirType::F64,
        ZirType::F32,
        ZirType::Str,
        ZirType::Bytes,
        ZirType::Atom(Some(a_sym)),
        ZirType::Atom(None),
        ZirType::State(s_sym),
        ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]),
        ZirType::Record(vec![(fld_sym, ZirType::Str)]),
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::F64)),
        ZirType::Set(Box::new(ZirType::Int)),
        ZirType::Range(Box::new(ZirType::Int)),
        ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        },
        ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(a_sym))]),
    ];

    let mut params = Vec::new();
    for (idx, ty) in all_types.into_iter().enumerate() {
        let mut fact = EdgeFact::typed(ty);
        fact.purity = match idx % 3 {
            0 => Purity::Pure,
            1 => Purity::ReadOnly,
            _ => Purity::Impure,
        };
        params.push(ParamSpec::new(fact));
    }

    let mut mb = ModuleBuilder::new();
    let (fid, rid, pvals) = mb.begin_function(f_sym, &params, true, sp)?;
    mb.set_region_results(rid, &[pvals[0]])?;
    let mut module = mb.finish();
    // Append an out-of-range ValueId to exercise the missing edge_fact path.
    if let Some(reg) = module.regions.get_mut(rid) {
        reg.results.push(ValueId(99_999));
    }

    let mut ports = BTreeSet::new();
    ports.insert("ioPort".to_owned());
    let h1 = compute_entry_sig_hash(&module, fid, &ports, true, &interner);
    let h2 = compute_entry_sig_hash(&module, fid, &BTreeSet::new(), false, &interner);
    assert_ne!(h1, h2);
    Ok(())
}

#[test]
fn wx_page_getters_zero_alloc_fast_path_and_leak_check() -> TestRes {
    let eval_cap = EvalCap::pure(2, "unit-wx");
    let patch_cap = LivePatchCap::new(2, "unit-wx");
    let src = "inc(x: int) -> int = x + 1;";
    let zir = compile_source_to_zir_named(&eval_cap, src, "inc")?;
    assert!(!zir.module().funcs.is_empty());
    assert!(!zir.rc_plan().outcomes.funcs.is_empty());
    assert_eq!(zir.entry_func(), FuncId(0));
    let _ = zir.atoms();
    // Exercise format_value_canonical happy path + error path and binary serialization.
    assert_eq!(
        zir.format_value_canonical(&Value::Int(Int::from(7)))?,
        "int:7"
    );
    assert!(!zir.to_binary_bytes()?.is_empty());
    assert!(matches!(
        zir.format_value_canonical(&Value::UnboundKey),
        Err(LiveEvalError::RuntimeError { .. })
    ));

    let page = WxCodePage::compile_from_artifact(
        WxPageId(42),
        &zir,
        OptLevel::Speed,
        true,
        DEFAULT_STACK_LIMIT,
        7,
    )?;
    assert_eq!(page.page_id(), WxPageId(42));
    assert_eq!(page.sig_hash(), zir.sig_hash());
    assert_eq!(page.alpha_hash(), zir.alpha_hash());
    assert_eq!(page.epoch(), 7);

    // invoke_values happy path + error paths (arity mismatch & unsupported Value).
    assert_eq!(
        page.invoke_values(&[Value::Int(Int::from(5))])?,
        Value::Int(Int::from(6))
    );
    assert!(matches!(
        page.invoke_values(&[]),
        Err(LiveEvalError::ArityMismatch {
            expected: 1,
            got: 0
        })
    ));
    assert!(matches!(
        page.invoke_values(&[Value::UnboundKey]),
        Err(LiveEvalError::RuntimeError { .. })
    ));

    // invoke_i64_zero_alloc happy path + run_native_handle_i64_zero_alloc + LiveFnHandle getters.
    let mut table = LiveCodeTable::new(LiveTableConfig::default());
    assert_eq!(table.config().profile, ReactivityProfile::Balanced);
    let handle = compile_zir_to_native(&patch_cap, &zir, &mut table)?;
    assert_eq!(handle.version(), 1);
    assert!(table.is_page_resident(handle.page_id()));
    assert_eq!(handle.sig_hash(), zir.sig_hash());
    assert_eq!(handle.alpha_hash(), zir.alpha_hash());
    assert_eq!(handle.tier(), ExecutionTier::NativeCodePage);
    assert_eq!(handle.epoch(), 0);
    assert_eq!(table.retired_code_pages(), 0);
    assert_eq!(table.reclaimed_code_pages(), 0);

    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let arg = OwnedWord::int(41);
    assert_eq!(page.invoke_i64_zero_alloc(&mut rt, &arg)?, 42);
    assert_eq!(
        run_native_handle_i64_zero_alloc(&table, &handle, &mut rt, &arg)?,
        42
    );

    // invoke_i64_zero_alloc ArityMismatch on 0-arg function and non-i64 return on bool fn.
    let zir_zero = compile_source_to_zir(&eval_cap, "main() -> int = 5;")?;
    let page_zero = WxCodePage::compile_from_artifact(
        WxPageId(43),
        &zir_zero,
        OptLevel::Fast,
        false,
        DEFAULT_STACK_LIMIT,
        0,
    )?;
    assert!(matches!(
        page_zero.invoke_i64_zero_alloc(&mut rt, &arg),
        Err(LiveEvalError::ArityMismatch {
            expected: 0,
            got: 1
        })
    ));
    let zir_bool = compile_source_to_zir_named(&eval_cap, "flag(x: int) -> bool = x > 0;", "flag")?;
    let page_bool = WxCodePage::compile_from_artifact(
        WxPageId(44),
        &zir_bool,
        OptLevel::Fast,
        false,
        DEFAULT_STACK_LIMIT,
        0,
    )?;
    assert!(matches!(
        page_bool.invoke_i64_zero_alloc(&mut rt, &arg),
        Err(LiveEvalError::RuntimeError { .. })
    ));

    // invoke_i64_zero_alloc CodegenFailed when given an OwnedWord from another RtContext,
    // plus invoke_values CodegenFailed when entry_func is unknown in JitModule.
    let mut other_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let foreign = other_rt
        .heap
        .alloc_rope_str_owned("foreign-heap-rope-payload")?;
    assert!(matches!(
        page.invoke_i64_zero_alloc(&mut rt, &foreign),
        Err(LiveEvalError::CodegenFailed { .. })
    ));
    other_rt.heap.release(foreign)?;
    let mut bad_entry_art = zir.clone();
    bad_entry_art.entry_func = FuncId(999);
    let page_bad_entry = WxCodePage::compile_from_artifact(
        WxPageId(45),
        &bad_entry_art,
        OptLevel::Fast,
        false,
        DEFAULT_STACK_LIMIT,
        0,
    )?;
    assert!(matches!(
        page_bad_entry.invoke_values(&[Value::Int(Int::from(1))]),
        Err(LiveEvalError::CodegenFailed { .. })
    ));

    // release_and_verify_zero_leaks succeeds cleanly on owned words and catches leaks.
    release_and_verify_zero_leaks(&mut rt, vec![OwnedWord::int(9)])?;
    let leaked = rt.heap.alloc_rope_str_owned("leaked-heap-rope-payload")?;
    assert!(matches!(
        release_and_verify_zero_leaks(&mut rt, Vec::new()),
        Err(LiveEvalError::HeapLeak { live_objects: 1 })
    ));
    rt.heap.release(leaked)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn table_error_paths_and_verify_edge_guards() -> TestRes {
    let eval_cap = EvalCap::pure(3, "unit-table");
    let patch_cap = LivePatchCap::new(3, "unit-table");
    let mut revoked = LivePatchCap::new(3, "unit-table");
    revoked.revoke();
    let mut no_native = LivePatchCap::new(3, "unit-table");
    no_native.allow_native_codegen = false;

    let zir = compile_source_to_zir_named(&eval_cap, "f(x: int) -> int = x + 2;", "f")?;
    let mut table = LiveCodeTable::new(LiveTableConfig::default());
    let slot_interp = table.live_add_fn(&patch_cap, zir.clone(), ExecutionTier::InterpretedZir)?;
    let handle_nat = compile_zir_to_native(&patch_cap, &zir, &mut table)?;

    // live_add_fn / live_replace_fn / live_remove_fn capability & slot errors.
    assert!(matches!(
        table.live_add_fn(&no_native, zir.clone(), ExecutionTier::NativeCodePage),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        table.live_replace_fn(&revoked, slot_interp, zir.clone(), None),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        table.live_replace_fn(
            &no_native,
            slot_interp,
            zir.clone(),
            Some(ExecutionTier::NativeCodePage)
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        table.live_replace_fn(&patch_cap, FnSlotId(99), zir.clone(), None),
        Err(LiveEvalError::SlotNotFound { .. })
    ));
    assert!(matches!(
        table.live_remove_fn(&revoked, slot_interp),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        table.live_remove_fn(&patch_cap, FnSlotId(99)),
        Err(LiveEvalError::SlotNotFound { .. })
    ));

    // live_invoke_i64_zero_alloc & invoke_handle on interpreted, missing, and removed slots.
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let arg = OwnedWord::int(5);
    assert!(matches!(
        table.live_invoke_i64_zero_alloc(slot_interp, &mut rt, &arg),
        Err(LiveEvalError::RuntimeError { .. })
    ));
    assert!(matches!(
        table.live_invoke_i64_zero_alloc(FnSlotId(99), &mut rt, &arg),
        Err(LiveEvalError::SlotNotFound { .. })
    ));
    table.live_remove_fn(&patch_cap, handle_nat.slot())?;
    assert!(matches!(
        run_native_handle(&table, &handle_nat, &[Value::Int(Int::from(1))]),
        Err(LiveEvalError::FnRemoved { .. })
    ));
    assert!(matches!(
        table.live_invoke_i64_zero_alloc(handle_nat.slot(), &mut rt, &arg),
        Err(LiveEvalError::FnRemoved { .. })
    ));
    assert!(table.drain_epochs() >= 1);
    assert_eq!(table.retired_code_pages(), 0);
    assert!(table.reclaimed_code_pages() >= 1);
    assert!(!table.is_page_resident(handle_nat.page_id()));

    // Full LiveCodeTable lifecycle in this binary: add, invoke, promote, replace (both tiers),
    // pin/unpin/drain, remove (native & interpreted), duplicate remove, and tampered artifacts.
    let cfg = LiveTableConfig {
        jit_threshold_override: Some(2),
        ..LiveTableConfig::default()
    };
    let mut life_table = LiveCodeTable::new(cfg);
    let zir_v2 = compile_source_to_zir_named(&eval_cap, "f(x: int) -> int = x + 20;", "f")?;
    let s_life = life_table.live_add_fn(&patch_cap, zir.clone(), ExecutionTier::InterpretedZir)?;
    assert!(matches!(
        life_table.live_add_fn(&revoked, zir.clone(), ExecutionTier::InterpretedZir),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        life_table.live_invoke(FnSlotId(77), &[Value::Int(Int::from(1))]),
        Err(LiveEvalError::SlotNotFound { .. })
    ));
    assert!(matches!(
        life_table.live_invoke(s_life, &[]),
        Err(LiveEvalError::ArityMismatch {
            expected: 1,
            got: 0
        })
    ));
    // Call 1 (interpreted), Call 2 (promotes to NativeCodePage), Call 3 (native).
    assert_eq!(
        life_table.live_invoke(s_life, &[Value::Int(Int::from(3))])?,
        Value::Int(Int::from(5))
    );
    assert_eq!(
        life_table.live_invoke(s_life, &[Value::Int(Int::from(3))])?,
        Value::Int(Int::from(5))
    );
    assert_eq!(
        life_table.live_invoke(s_life, &[Value::Int(Int::from(3))])?,
        Value::Int(Int::from(5))
    );
    let pin = life_table.pin_epoch();
    let v2 = life_table.live_replace_fn(
        &patch_cap,
        s_life,
        zir_v2.clone(),
        Some(ExecutionTier::NativeCodePage),
    )?;
    assert_eq!(v2, 2);
    assert_eq!(life_table.drain_epochs(), 0);
    assert!(life_table.unpin_epoch(pin));
    assert_eq!(life_table.drain_epochs(), 1);
    let v3 = life_table.live_replace_fn(
        &patch_cap,
        s_life,
        zir.clone(),
        Some(ExecutionTier::InterpretedZir),
    )?;
    assert_eq!(v3, 3);
    assert_eq!(life_table.drain_epochs(), 1);
    life_table.live_remove_fn(&patch_cap, s_life)?;
    assert!(matches!(
        life_table.live_remove_fn(&patch_cap, s_life),
        Err(LiveEvalError::FnRemoved { .. })
    ));
    assert!(matches!(
        life_table.live_replace_fn(&patch_cap, s_life, zir.clone(), None),
        Err(LiveEvalError::FnRemoved { .. })
    ));
    assert!(matches!(
        life_table.live_invoke(s_life, &[Value::Int(Int::from(1))]),
        Err(LiveEvalError::FnRemoved { .. })
    ));

    // Verify reverify_artifact_for_cap catches revoked cap, broken module, tampered RC plan,
    // tampered TraceOrderCert, tampered alpha_hash, and tampered used_ports.
    reverify_artifact_for_cap(&eval_cap, &zir)?;
    let mut rev_eval = eval_cap.clone();
    rev_eval.revoke();
    assert!(matches!(
        reverify_artifact_for_cap(&rev_eval, &zir),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let mut bad_mod = zir.clone();
    if let Some(f) = bad_mod.module.funcs.get_mut(FuncId(0)) {
        f.body = RegionId(999);
    }
    assert!(matches!(
        reverify_artifact_for_cap(&eval_cap, &bad_mod),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let mut bad_rc = zir.clone();
    bad_rc.rc_plan = zed_zir::ModuleRcPlan::default();
    assert!(matches!(
        reverify_artifact_for_cap(&eval_cap, &bad_rc),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let mut bad_cert = zir.clone();
    bad_cert.trace_order_cert = zed_verify::TraceOrderCert::new(
        Digest::from_bytes([0u8; 32]),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    assert!(matches!(
        reverify_artifact_for_cap(&eval_cap, &bad_cert),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    // Also exercise build_external_artifact with explicit Some(rc_plan) & Some(cert),
    // invalid module, and @cryptosafe source compilation inside `--lib`.
    let ext_ok = build_external_artifact(
        &eval_cap,
        zir.module().clone(),
        Some(zir.rc_plan().clone()),
        Some(zir.trace_order_cert().clone()),
        zir.interner().clone(),
        Some(zir.entry_func()),
        InputTaint::Clean,
    )?;
    assert_eq!(ext_ok.alpha_hash(), zir.alpha_hash());
    assert!(matches!(
        build_external_artifact(
            &eval_cap,
            bad_mod.module.clone(),
            None,
            None,
            zir.interner().clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let sec_cap = EvalCap::pure(5, "unit-sec").with_secret_access(true);
    let cs_art = compile_source_to_zir(
        &sec_cap,
        "@cryptosafe f(a: int, b: int) -> int = if a > b { a } else { b };",
    )?;
    assert!(cs_art.uses_secret_or_cryptosafe());
    let mut bad_alpha = zir.clone();
    bad_alpha.alpha_hash = Digest::from_bytes([0xAB; 32]);
    assert!(matches!(
        reverify_artifact_for_cap(&eval_cap, &bad_alpha),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    assert!(matches!(
        life_table.live_add_fn(&patch_cap, bad_alpha.clone(), ExecutionTier::InterpretedZir),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let mut bad_ports = zir.clone();
    bad_ports.used_ports.insert("phantom".to_owned());
    assert!(matches!(
        reverify_artifact_for_cap(&eval_cap, &bad_ports),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let s_live2 = life_table.live_add_fn(&patch_cap, zir.clone(), ExecutionTier::InterpretedZir)?;
    assert!(matches!(
        life_table.live_replace_fn(&patch_cap, s_live2, bad_alpha, None),
        Err(LiveEvalError::InvalidZir { .. })
    ));

    // Verify #untrusted taint inference in compile_source_to_zir.
    let untrusted_src = "@taint(#untrusted) tainted(x: int) -> int = x + 1;";
    let untrusted_zir = compile_source_to_zir_named(&eval_cap, untrusted_src, "tainted")?;
    assert_eq!(untrusted_zir.source_taint(), InputTaint::Untrusted);

    // Verify elaborated-ZIR selection when named helper is inlined out of residual ZIR.
    let helper_src = "helper(x: int) -> int = x + 3;\nmain() -> int = helper(4);";
    let helper_zir = compile_source_to_zir_named(&eval_cap, helper_src, "helper")?;
    assert_eq!(
        interpret_zir(&eval_cap, &helper_zir, &[Value::Int(Int::from(7))])?,
        Value::Int(Int::from(10))
    );

    // Verify build_external_artifact edge cases: empty module, oob entry_func, cryptosafe ParBool,
    // uninterned port SymId, invalid binary payload.
    let empty_mod = ZirModule::new();
    assert!(matches!(
        verify_external_zir(
            &eval_cap,
            empty_mod,
            None,
            None,
            Interner::new(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    assert!(matches!(
        verify_zir_binary(
            &eval_cap,
            b"not-valid-zir-bin",
            Interner::new(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));

    let mut interner = Interner::new();
    let f_name = interner.intern("crypto_pb");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(f_name, &[], false, sp)?;
    let (br0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt0) = b.emit_const(
        br0,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(br0, &[bt0])?;
    let (br1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt1) = b.emit_const(
        br1,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(br1, &[bt1])?;
    let (_, pb_out) = b.emit_par_bool(
        body,
        ParBoolOp::And,
        true,
        &[],
        &[br0, br1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(body, &[pb_out])?;
    let pb_mod = b.finish();
    assert!(matches!(
        build_external_artifact(
            &eval_cap,
            pb_mod.clone(),
            None,
            None,
            interner.clone(),
            Some(FuncId(99)),
            InputTaint::Clean
        ),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    assert!(matches!(
        build_external_artifact(
            &eval_cap,
            pb_mod.clone(),
            None,
            None,
            interner.clone(),
            Some(fid),
            InputTaint::Clean
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let mut secret_cap = eval_cap.clone();
    secret_cap.allow_secret_access = true;
    let pb_art = build_external_artifact(
        &secret_cap,
        pb_mod,
        None,
        None,
        interner.clone(),
        None,
        InputTaint::Clean,
    )?;
    assert!(pb_art.uses_secret_or_cryptosafe());
    assert!(matches!(
        interpret_zir(&secret_cap, &pb_art, &[]),
        Err(LiveEvalError::CapDenied { .. })
    ));

    // PortCall with an uninterned port SymId exercises `port#<id>` name resolution,
    // plus WxCodePage::compile_from_artifact CodegenFailed on a granted PortCall artifact.
    let mut pm = ModuleBuilder::new();
    let st_sym = SymId(777);
    let main_sym = interner.intern("main");
    let (_, pbody, pparams) = pm.begin_function(
        main_sym,
        &[ParamSpec::new(EdgeFact::typed(ZirType::State(st_sym)))],
        false,
        sp,
    )?;
    let (_, pouts) = pm.emit_port_call(
        pbody,
        st_sym,
        PortOp::Read,
        &[pparams[0]],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::State(st_sym)),
        ],
        sp,
    )?;
    pm.set_region_results(pbody, &[pouts[0]])?;
    let port_mod = pm.finish();
    assert!(matches!(
        verify_external_zir(
            &rev_eval,
            port_mod.clone(),
            None,
            None,
            interner.clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));
    assert!(matches!(
        verify_external_zir(
            &eval_cap,
            port_mod.clone(),
            None,
            None,
            interner.clone(),
            None,
            InputTaint::Clean
        ),
        Err(LiveEvalError::CapDenied { .. })
    ));
    let port_cap = EvalCap::pure(4, "port-grant").with_port("port#777");
    let port_art = verify_external_zir(
        &port_cap,
        port_mod,
        None,
        None,
        interner,
        None,
        InputTaint::Clean,
    )?;
    assert_eq!(port_art.entry_name(), "main");
    assert!(matches!(
        WxCodePage::compile_from_artifact(
            WxPageId(99),
            &port_art,
            OptLevel::Fast,
            false,
            DEFAULT_STACK_LIMIT,
            0
        ),
        Err(LiveEvalError::CodegenFailed { .. })
    ));

    let _ = BuiltinAtoms::from_interner(&mut Interner::new());
    Ok(())
}
