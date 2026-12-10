//! Unit tests covering real `live_eval::LiveCodeTable` W^X unification,
//! `wx_page`, `wx_bridge`, `wx_invoke`, `live_exec`, `live_resume`, rollback atomicity,
//! `@cryptosafe` isolation, and all error/edge branches (`design/05-08`, `05-09`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_intern::SymId;
use zed_kernel::{IntRange, Value};
use zed_num::{CanonF64, Int};
use zed_rt::{MemoryPortHost, OwnedWord, PortCaps, RtContext};
use zed_stage::rt_compile::InputTaint;
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

use crate::live_eval::verify::{
    build_artifact_from_compiled_unit, compile_verified_artifact_with_mode,
};
use crate::live_eval::{
    EvalCap, FnSlotId as EvalFnSlotId, LiveEvalError, LiveTableConfig, ReactivityProfile, WxPageId,
    compile_source_to_zir_named,
};
use crate::{CompileConfig, compile_source};

use super::live_exec::value_to_heap_word;
use super::wx_bridge::{EvalUndoOp, map_eval_err, rollback_eval_ops, to_eval_tier};
use super::{
    ChangeCheckpoint, CodeTier, CooperativeFrameState, Epoch, FieldTypeTag, FnPatchSpec, FnSlotId,
    HandleId, IrreversibleEffectPolicy, LiveCodeTable, LiveFrame, LivePatchCap, LivePatchEngine,
    LivePatchError, LiveRecordValue, LiveSourcePatchOptions, LiveStackSnapshot, LocalBinding,
    OsrLocalSpec, OsrTargetSpec, PortReplayEntry, PreservedIdempotentWrites, RecoveryTier,
    SandboxedReplayHost, SchemaFieldSpec, SchemaMigratePlan, ValId, WaveCheckpoint, WxCodePage,
    WxPageBacking, compute_body_alpha_hash, compute_sig_hash,
    extract_zed_module_fn_specs_with_mode,
};

type UnitRes = Result<(), Box<dyn Error>>;

static EMPTY_CAPS: BTreeMap<FnSlotId, zed_hash::Digest> = BTreeMap::new();
static EMPTY_HD: BTreeMap<HandleId, zed_hash::Digest> = BTreeMap::new();
static EMPTY_OSR: BTreeMap<FnSlotId, OsrTargetSpec> = BTreeMap::new();
static EMPTY_OSR_SRC: BTreeMap<(FnSlotId, String), String> = BTreeMap::new();
static EMPTY_IDEM: PreservedIdempotentWrites = BTreeMap::new();
static EMPTY_MEMO_ARGS: BTreeMap<zed_hash::Digest, Vec<Value>> = BTreeMap::new();

fn default_opts(mode: SyntaxMode) -> LiveSourcePatchOptions<'static> {
    LiveSourcePatchOptions {
        mode,
        removed_names: &[],
        schema_migrations: &[],
        new_capture_layouts: &EMPTY_CAPS,
        new_handle_descriptors: &EMPTY_HD,
        osr_targets: &EMPTY_OSR,
        osr_init_sources: &EMPTY_OSR_SRC,
        osr_resume_locals: &[],
        preserved_idempotent_writes: &EMPTY_IDEM,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &[],
        speculative_groups: &[],
        memo_eval_args: &EMPTY_MEMO_ARGS,
        resume_slot: None,
        resume_record_id: None,
        resume_args: &[],
    }
}

fn spec_for_art(art: &crate::live_eval::VerifiedZirArtifact, tier: CodeTier) -> FnPatchSpec {
    FnPatchSpec {
        name: art.entry_name().to_owned(),
        sig_hash: art.sig_hash(),
        alpha_hash: art.alpha_hash(),
        verified_zir_digest: art.alpha_hash(),
        tier,
        required_caps: PortCaps::deny_all(),
        reads_external: false,
        writes_external: false,
        code_bytes: 96,
        callees: Vec::new(),
    }
}

#[test]
fn wx_page_map_eval_err_and_abstract_accessors() -> UnitRes {
    let d = compute_body_alpha_hash(b"abs");
    let abs = WxCodePage::from_abstract_spec(FnSlotId(0), 1, Epoch(1), d, 8);
    assert!(!abs.is_executable());
    assert!(abs.eval_slot().is_none());
    assert!(abs.wx_page_id().is_none());
    assert!(abs.live_handle().is_none());
    assert_eq!(abs.code_bytes, 16);
    assert_eq!(abs.backing, WxPageBacking::AbstractSpec);

    assert_eq!(
        to_eval_tier(CodeTier::InterpretedZir),
        crate::live_eval::ExecutionTier::InterpretedZir
    );
    assert_eq!(
        to_eval_tier(CodeTier::NativeCodePage),
        crate::live_eval::ExecutionTier::NativeCodePage
    );

    let cases = [
        LiveEvalError::CapDenied {
            reason: "denied".to_owned(),
        },
        LiveEvalError::InvalidZir {
            reason: "bad".to_owned(),
        },
        LiveEvalError::CompileFailed {
            error_count: 1,
            rendered: "err".to_owned(),
        },
        LiveEvalError::FnRemoved {
            slot: EvalFnSlotId(2),
        },
        LiveEvalError::SlotNotFound {
            slot: EvalFnSlotId(3),
        },
        LiveEvalError::HeapLeak { live_objects: 2 },
        LiveEvalError::ArityMismatch {
            expected: 1,
            got: 2,
        },
        LiveEvalError::EvalLimitExceeded {
            reason: "lim".to_owned(),
        },
        LiveEvalError::CodegenFailed {
            reason: "cg".to_owned(),
        },
        LiveEvalError::RuntimeError {
            reason: "rt".to_owned(),
        },
        LiveEvalError::StaleHandle {
            slot: EvalFnSlotId(0),
            handle_version: 1,
            current_version: 2,
        },
    ];
    assert!(matches!(
        map_eval_err("f", cases[0].clone()),
        LivePatchError::CapabilityDenied { .. }
    ));
    assert!(matches!(
        map_eval_err("f", cases[1].clone()),
        LivePatchError::InvalidZir { .. }
    ));
    assert!(matches!(
        map_eval_err("f", cases[2].clone()),
        LivePatchError::CompileError(_)
    ));
    assert!(matches!(
        map_eval_err("f", cases[3].clone()),
        LivePatchError::FunctionRemoved(FnSlotId(2))
    ));
    assert!(matches!(
        map_eval_err("f", cases[4].clone()),
        LivePatchError::UnknownSlot(FnSlotId(3))
    ));
    assert!(matches!(
        map_eval_err("f", cases[5].clone()),
        LivePatchError::HeapError(_)
    ));
    for c in &cases[6..] {
        assert!(matches!(
            map_eval_err("f", c.clone()),
            LivePatchError::NativeExecution(_)
        ));
    }

    let tbl =
        LiveCodeTable::new_with_config(LiveTableConfig::for_profile(ReactivityProfile::Playground));
    let dbg = format!("{tbl:?}");
    assert!(dbg.contains("LiveCodeTable") && dbg.contains("eval_stats"));
    let _ = tbl.eval_table().stats();
    Ok(())
}

#[test]
fn wx_bridge_verified_zir_add_replace_remove_rollback_and_modes() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let eval_cap = EvalCap::pure(1, "unit");
    let a1 = compile_source_to_zir_named(&eval_cap, "f(x: int) -> int = x * 2 + 1;", "f")?;
    let a2 = compile_source_to_zir_named(&eval_cap, "f(x: int) -> int = x * 4 + 3;", "f")?;
    let a_sig = compile_source_to_zir_named(&eval_cap, "f(x: int) -> bool = x > 0;", "f")?;

    let mut tbl = LiveCodeTable::new();
    let s_interp = tbl.live_add_verified_fn(
        &cap,
        spec_for_art(&a1, CodeTier::InterpretedZir),
        a1.clone(),
    )?;
    assert!(tbl.slot_wx_page_id(s_interp).is_none());
    assert_eq!(
        tbl.invoke_slot(s_interp, &[Value::Int(Int::from(5))])?,
        Value::Int(Int::from(11))
    );
    // Duplicate slot fails closed.
    assert!(matches!(
        tbl.live_add_verified_fn(
            &cap,
            spec_for_art(&a1, CodeTier::NativeCodePage),
            a1.clone()
        ),
        Err(LivePatchError::DuplicateSlot { .. })
    ));

    // Apply verified ZIR edit: alpha cutoff -> body upgrade to native -> sig edit.
    let p_cut = tbl.apply_verified_zir_edit(
        &cap,
        s_interp,
        spec_for_art(&a1, CodeTier::InterpretedZir),
        a1.clone(),
    )?;
    assert_eq!(p_cut.checkpoint, ChangeCheckpoint::AlphaCutoff);
    let p_body = tbl.apply_verified_zir_edit(
        &cap,
        s_interp,
        spec_for_art(&a2, CodeTier::NativeCodePage),
        a2.clone(),
    )?;
    assert_eq!(p_body.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);
    let pid2 = tbl.slot_wx_page_id(s_interp).ok_or("missing pid2")?;
    assert!(tbl.is_wx_page_resident(pid2));
    assert!(
        tbl.get(s_interp)
            .and_then(|s| s.code_page.as_ref())
            .is_some_and(WxCodePage::is_executable)
    );
    assert_eq!(
        tbl.invoke_native_slot_ref(s_interp, &[Value::Int(Int::from(5))])?,
        Value::Int(Int::from(23))
    );
    // Active page can also be invoked via invoke_pinned_wx_page.
    assert_eq!(
        tbl.invoke_pinned_wx_page(pid2, &[Value::Int(Int::from(5))])?,
        Value::Int(Int::from(23))
    );
    let mut rt = RtContext::default();
    let arg5 = OwnedWord::int(5);
    assert_eq!(
        tbl.invoke_slot_i64_zero_alloc(s_interp, &mut rt, &arg5)?,
        23
    );
    let out_w = tbl.invoke_pinned_wx_page_owned(pid2, &mut rt, &[&arg5])?;
    assert_eq!(out_w.as_int(), Some(23));
    rt.heap.release(out_w)?;

    let p_sig = tbl.apply_verified_zir_edit(
        &cap,
        s_interp,
        spec_for_art(&a_sig, CodeTier::NativeCodePage),
        a_sig,
    )?;
    assert_eq!(p_sig.checkpoint, ChangeCheckpoint::InterfaceDirtyCone);
    // Unpinned retired page pid2 cannot be invoked before drain!
    assert!(matches!(
        tbl.invoke_pinned_wx_page(pid2, &[Value::Int(Int::from(5))]),
        Err(LivePatchError::NativeExecution(_))
    ));
    assert_eq!(tbl.drain_retired_pages(), 1);
    assert!(!tbl.is_wx_page_resident(pid2));
    assert!(matches!(
        tbl.invoke_pinned_wx_page(pid2, &[Value::Int(Int::from(5))]),
        Err(LivePatchError::NativeExecution(_))
    ));

    // live_add_source_fn under DotAssign & Legacy + compile error + extract_with_mode.
    let dot_src = "step(x: int) -> int { y = x + 3; y * 2 }";
    let s_dot = tbl.live_add_source_fn(&cap, dot_src, "step", SyntaxMode::DotAssign)?;
    assert_eq!(
        tbl.invoke_slot(s_dot, &[Value::Int(Int::from(4))])?,
        Value::Int(Int::from(14))
    );
    assert!(matches!(
        tbl.live_add_source_fn(&cap, "broken( -> ???", "broken", SyntaxMode::DotAssign),
        Err(LivePatchError::CompileError(_))
    ));
    assert_eq!(
        extract_zed_module_fn_specs_with_mode("dot.zed", dot_src, SyntaxMode::DotAssign)?.len(),
        1
    );
    assert!(matches!(
        extract_zed_module_fn_specs_with_mode("bad.zed", "bad(", SyntaxMode::DotAssign),
        Err(LivePatchError::CompileError(_))
    ));

    // Abstract slot fails closed on native invocation; upgrading abstract slot via apply_verified_zir_edit works!
    let abs_spec = FnPatchSpec {
        name: "abs_fn".to_owned(),
        sig_hash: a1.sig_hash(),
        alpha_hash: compute_body_alpha_hash(b"abs_v1"),
        verified_zir_digest: compute_body_alpha_hash(b"abs_v1"),
        tier: CodeTier::NativeCodePage,
        required_caps: PortCaps::deny_all(),
        reads_external: false,
        writes_external: false,
        code_bytes: 64,
        callees: Vec::new(),
    };
    let s_abs = tbl.live_add_fn(&cap, abs_spec)?;
    assert!(matches!(
        tbl.invoke_slot(s_abs, &[Value::Int(Int::from(1))]),
        Err(LivePatchError::NativeExecution(_))
    ));
    let mut up_spec = spec_for_art(&a1, CodeTier::NativeCodePage);
    up_spec.name = "abs_fn".to_owned();
    let _ = tbl.apply_verified_zir_edit(&cap, s_abs, up_spec, a1.clone())?;
    assert_eq!(
        tbl.invoke_slot(s_abs, &[Value::Int(Int::from(6))])?,
        Value::Int(Int::from(13))
    );
    // Arity mismatch on invoke_owned_words.
    assert!(matches!(
        tbl.invoke_native_slot_owned_ref(s_abs, &mut rt, &[]),
        Err(LivePatchError::NativeExecution(_))
    ));

    // Rollback LIFO helpers: AddedSlot, ReplacedSlot, RemovedSlot (had_page true & false).
    let mut rb_tbl = LiveCodeTable::new();
    let rs0 = rb_tbl.live_add_verified_fn(
        &cap,
        spec_for_art(&a1, CodeTier::NativeCodePage),
        a1.clone(),
    )?;
    let es0 = rb_tbl.get(rs0).and_then(|s| s.eval_slot).ok_or("es0")?;
    let pid_before = rb_tbl.slot_wx_page_id(rs0).ok_or("pid_before")?;
    let ep_before = rb_tbl.eval_table().stats().current_epoch;
    let ecap = cap.to_eval_patch_cap();
    let _ = rb_tbl.eval_table.live_replace_fn(
        &ecap,
        es0,
        a2,
        Some(crate::live_eval::ExecutionTier::NativeCodePage),
    )?;
    rollback_eval_ops(
        &mut rb_tbl.eval_table,
        vec![EvalUndoOp::ReplacedSlot {
            eval_slot: es0,
            prev_table_epoch: ep_before,
            prev_slot_epoch: ep_before,
        }],
    );
    assert_eq!(rb_tbl.eval_table().slot_page_id(es0), Some(pid_before));
    assert_eq!(rb_tbl.eval_retired_code_pages(), 0);
    rb_tbl.eval_table.live_remove_fn(&ecap, es0)?;
    rollback_eval_ops(
        &mut rb_tbl.eval_table,
        vec![EvalUndoOp::RemovedSlot {
            eval_slot: es0,
            prev_table_epoch: ep_before,
            prev_slot_epoch: ep_before,
            had_page: true,
        }],
    );
    assert_eq!(rb_tbl.eval_table().slot_page_id(es0), Some(pid_before));
    let es1 = rb_tbl.eval_table.live_add_fn(
        &ecap,
        a1,
        crate::live_eval::ExecutionTier::InterpretedZir,
    )?;
    let ep1 = rb_tbl.eval_table().stats().current_epoch;
    rb_tbl.eval_table.live_remove_fn(&ecap, es1)?;
    rollback_eval_ops(
        &mut rb_tbl.eval_table,
        vec![
            EvalUndoOp::AddedSlot { eval_slot: es1 },
            EvalUndoOp::RemovedSlot {
                eval_slot: es1,
                prev_table_epoch: ep1,
                prev_slot_epoch: ep1,
                had_page: false,
            },
        ],
    );
    assert_eq!(rb_tbl.eval_table().stats().active_slots, 1);

    // Direct verify.rs edge branches: build_artifact_from_compiled_unit error & OOB FuncId.
    let bad_u = compile_source("bad.zed", "broken(", CompileConfig::default())?;
    assert!(build_artifact_from_compiled_unit(&eval_cap, &bad_u, FuncId(0)).is_err());
    let ok_u = compile_source("ok.zed", "f(x: int) -> int = x;", CompileConfig::default())?;
    assert!(build_artifact_from_compiled_unit(&eval_cap, &ok_u, FuncId(99)).is_err());
    let dot_art = compile_verified_artifact_with_mode(
        &eval_cap,
        dot_src,
        Some("step"),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(dot_art.entry_name(), "step");
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn wx_record_pack_unpack_value_to_heap_word_and_waves_error_paths() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut eng = LivePatchEngine::new();
    let mut rt = RtContext::default();
    let src = "make_rec(x: int) -> { a: int, tag: Utf8String } = { a: x + 1, tag: \"ok\" };\n\
               read_rec(r: { a: int, tag: Utf8String }) -> int = r.a * 3;\n";
    let _ = eng.register_zed_source(&cap, "rec.zed", src)?;
    let s_mk = eng.code.slot_by_name("make_rec").ok_or("make_rec")?;
    let s_rd = eng.code.slot_by_name("read_rec").ok_or("read_rec")?;
    let x10 = OwnedWord::int(10);
    let rec_w = eng.invoke_native_slot_owned(s_mk, &mut rt, &[&x10])?;
    let ftys = BTreeMap::from([
        ("a".to_owned(), FieldTypeTag::Int),
        ("tag".to_owned(), FieldTypeTag::Str),
    ]);
    let live_rec = eng
        .code
        .unpack_record_word_for_slot(&mut rt, s_mk, &rec_w, 1, &ftys)?;
    rt.heap.release(rec_w)?;
    assert_eq!(live_rec.fields.len(), 2);
    let packed = eng
        .code
        .pack_live_record_for_slot(&mut rt.heap, s_rd, &live_rec)?;
    let out_w = eng.invoke_native_slot_owned(s_rd, &mut rt, &[&packed])?;
    assert_eq!(out_w.as_int(), Some(33));
    rt.heap.release(out_w)?;
    rt.heap.release(packed)?;
    for (_, (_, w)) in live_rec.fields {
        rt.heap.release(w)?;
    }

    // Error paths on pack/unpack: unknown slot, missing field name, non-record word.
    let bad_rec = LiveRecordValue {
        schema_id: 1,
        fields: BTreeMap::from([("nope".to_owned(), (FieldTypeTag::Int, OwnedWord::int(1)))]),
    };
    assert!(matches!(
        eng.code
            .pack_live_record_for_slot(&mut rt.heap, FnSlotId(99), &bad_rec),
        Err(LivePatchError::UnknownSlot(_))
    ));
    assert!(matches!(
        eng.code
            .pack_live_record_for_slot(&mut rt.heap, s_rd, &bad_rec),
        Err(LivePatchError::IncompatibleMigration { .. })
    ));
    let int_w = OwnedWord::int(7);
    assert!(matches!(
        eng.code
            .unpack_record_word_for_slot(&mut rt, s_rd, &int_w, 1, &ftys),
        Err(LivePatchError::NativeExecution(_))
    ));

    // value_to_heap_word: Unit, Bool, Int, F64, Str, Bytes, Atom, Tuple, Record, + error branches!
    let mut rec_v = BTreeMap::new();
    rec_v.insert(SymId(0), Value::Int(Int::from(9)));
    let vals = [
        Value::Unit,
        Value::Bool(true),
        Value::Int(Int::from(-42)),
        Value::F64(CanonF64::new(3.5)),
        Value::Str("hi".to_owned()),
        Value::Bytes(vec![1u8, 2, 3]),
        Value::Atom {
            name: SymId(1),
            payload: vec![],
        },
        Value::Tuple(vec![Value::Int(Int::from(1)), Value::Str("t".to_owned())]),
        Value::Record(rec_v),
    ];
    for v in &vals {
        let w = value_to_heap_word(&mut rt.heap, v)?;
        rt.heap.release(w)?;
    }
    let big_int = Value::Int(Int::from(i128::MAX));
    assert!(matches!(
        value_to_heap_word(&mut rt.heap, &big_int),
        Err(LivePatchError::NativeExecution(_))
    ));
    let bad_range = Value::Range(IntRange {
        start: Int::from(0),
        end: Some(Int::from(5)),
        inclusive: false,
    });
    assert!(matches!(
        value_to_heap_word(
            &mut rt.heap,
            &Value::Tuple(vec![Value::Str("drop".to_owned()), bad_range]),
        ),
        Err(LivePatchError::NativeExecution(_))
    ));

    // run_cooperative_waves error cleanup in both callback and native call!
    let rope_st = rt.heap.alloc_rope_str_owned("state_drop")?;
    assert!(
        eng.run_cooperative_waves(&mut rt, s_mk, rope_st, 2, |_, _, _, _| {
            Err(LivePatchError::IntegrityViolation {
                reason: "cb_abort".to_owned(),
            })
        })
        .is_err()
    );
    let rope_st2 = rt.heap.alloc_rope_str_owned("bad_slot_cleanup")?;
    assert!(
        eng.run_cooperative_waves(&mut rt, FnSlotId(999), rope_st2, 1, |_, _, _, _| Ok(()))
            .is_err()
    );
    let _frame_state = CooperativeFrameState {
        fn_slot: s_mk,
        pinned_page_id: eng.code.slot_wx_page_id(s_mk),
        wave_index: 1,
    };
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn wx_secret_isolation_and_live_resume_error_branches() -> UnitRes {
    let clean_cap = LivePatchCap::new(PortCaps::stdio(), true);
    let secret_cap = LivePatchCap::new(PortCaps::stdio(), true).with_secret_access(true);
    let untrusted_secret = LivePatchCap::new(PortCaps::stdio(), true)
        .with_secret_access(true)
        .with_source_taint(InputTaint::Untrusted);
    let cs_v1 = "@cryptosafe\nsecret_mix(a: int, b: int) -> int = bitXor(a, b) + 1;\n";
    let cs_v2 = "@cryptosafe\nsecret_mix(a: int, b: int) -> int = bitXor(a, b) + 9;\n";

    let mut eng = LivePatchEngine::new();
    // Non-secret and untrusted caps fail closed on @cryptosafe source!
    assert!(matches!(
        eng.register_zed_source(&clean_cap, "cs.zed", cs_v1),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    assert!(matches!(
        eng.register_zed_source(&untrusted_secret, "cs.zed", cs_v1),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    let _ = eng.register_zed_source(&secret_cap, "cs.zed", cs_v1)?;
    let s_sec = eng.code.slot_by_name("secret_mix").ok_or("secret_mix")?;
    assert!(
        eng.code
            .get(s_sec)
            .is_some_and(|s| s.uses_secret_or_cryptosafe)
    );
    // Removing a secret slot without secret cap fails closed!
    assert!(matches!(
        eng.code.live_remove_fn(&clean_cap, s_sec),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    // Secret + InterpretedZir tier fails closed!
    let eval_sec = EvalCap::pure(2, "sec").with_secret_access(true);
    let sec_art = compile_source_to_zir_named(&eval_sec, cs_v2, "secret_mix")?;
    assert!(matches!(
        eng.code.apply_verified_zir_edit(
            &secret_cap,
            s_sec,
            spec_for_art(&sec_art, CodeTier::InterpretedZir),
            sec_art,
        ),
        Err(LivePatchError::CapabilityDenied { .. })
    ));

    // Active @cryptosafe frame refuses untrusted/non-secret patch AND refuses M3 NewPure OSR!
    let mut rt = RtContext::default();
    let mut stack = LiveStackSnapshot::default();
    let ep = eng.code.get(s_sec).ok_or("s_sec")?.epoch;
    let al = eng.code.get(s_sec).ok_or("s_sec")?.alpha_hash;
    stack.frames.push(LiveFrame {
        fn_slot: s_sec,
        fn_alpha_hash: al,
        pinned_epoch: ep,
        zir_pc: 2,
        region_skeleton_hash: compute_body_alpha_hash(b"sk"),
        prefix_effects_hash: compute_body_alpha_hash(b"ef"),
        entry_args: vec![OwnedWord::int(5), OwnedWord::int(3)],
        live_locals: BTreeMap::new(),
        must_consume_handles: BTreeSet::new(),
        has_committed_external_write: false,
        committed_external_writes: Vec::new(),
        has_uncommitted_txn: false,
        port_log_cursor: 0,
        wave_epoch: 1,
        active_closures: BTreeSet::new(),
        incompatible_schemas: BTreeSet::new(),
    });
    let opts = default_opts(SyntaxMode::Legacy);
    assert!(matches!(
        eng.apply_source_patch_and_resume(&mut rt, &mut stack, &clean_cap, "cs.zed", cs_v2, &opts),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    // Clean secret cap with NewPure OSR target: osr_init is None on secret frame -> escalates to Tier 2 native!
    let osr_targets = BTreeMap::from([(
        s_sec,
        OsrTargetSpec {
            new_pc: 4,
            region_skeleton_hash: compute_body_alpha_hash(b"sk"),
            prefix_effects_hash: compute_body_alpha_hash(b"ef"),
            required_locals: BTreeMap::from([(
                "k".to_owned(),
                OsrLocalSpec::NewPure {
                    ty: FieldTypeTag::Int,
                    init_val: 1,
                    slice_hash: al,
                },
            )]),
            expected_handles: BTreeSet::new(),
        },
    )]);
    let mut sec_opts = default_opts(SyntaxMode::Legacy);
    sec_opts.osr_targets = &osr_targets;
    let out = eng.apply_source_patch_and_resume(
        &mut rt,
        &mut stack,
        &secret_cap,
        "cs.zed",
        cs_v2,
        &sec_opts,
    )?;
    assert_eq!(
        out.report.selected_tier,
        RecoveryTier::Tier2PureRewindReplay
    );
    assert_eq!(out.resumed_output, Some(Value::Int(Int::from((5 ^ 3) + 9))));

    // Error branches on removed_names conflict, unknown removed_names, missing OSR resume local, & Policy B rollback!
    let mut bad_rem = default_opts(SyntaxMode::Legacy);
    bad_rem.removed_names = &["secret_mix"];
    assert!(matches!(
        eng.apply_source_patch_and_resume(
            &mut rt,
            &mut stack,
            &secret_cap,
            "cs.zed",
            cs_v2,
            &bad_rem
        ),
        Err(LivePatchError::IntegrityViolation { .. })
    ));
    bad_rem.removed_names = &["no_such_fn"];
    assert!(matches!(
        eng.apply_source_patch_and_resume(
            &mut rt,
            &mut stack,
            &secret_cap,
            "cs.zed",
            cs_v2,
            &bad_rem
        ),
        Err(LivePatchError::IntegrityViolation { .. })
    ));

    // Unknown resume_record_id and Policy-B missing checkpoint rollback!
    let mut bad_rec_opts = default_opts(SyntaxMode::Legacy);
    bad_rec_opts.resume_record_id = Some(ValId(999));
    assert!(matches!(
        eng.apply_source_patch_and_resume(
            &mut rt,
            &mut stack,
            &secret_cap,
            "cs.zed",
            cs_v2,
            &bad_rec_opts
        ),
        Err(LivePatchError::IncompatibleMigration { .. })
    ));

    let mem_host = MemoryPortHost::new(PortCaps::deny_all());
    let sandbox = SandboxedReplayHost::from_memory_host(&mem_host);
    stack.frames[0].has_committed_external_write = true;
    let mut pb_opts = default_opts(SyntaxMode::Legacy);
    pb_opts.effect_policy = IrreversibleEffectPolicy::ReplayFromWaveCheckpoint;
    pb_opts.policy_b_sandbox = Some(&sandbox);
    let cs_v3 = "@cryptosafe\nsecret_mix(a: int, b: int) -> int = bitXor(a, b) + 99;\n";
    let pre_pid = eng.code.slot_wx_page_id(s_sec);
    assert!(matches!(
        eng.apply_source_patch_and_resume(
            &mut rt,
            &mut stack,
            &secret_cap,
            "cs.zed",
            cs_v3,
            &pb_opts
        ),
        Err(LivePatchError::NoWaveCheckpoint { wave_epoch: 1 })
    ));
    // Rollback restored original W^X page and zero retired pages!
    assert_eq!(eng.code.slot_wx_page_id(s_sec), pre_pid);
    assert_eq!(eng.code.eval_retired_code_pages(), 0);
    // Missing OSR resume local check on a plain function:
    let mut eng2 = LivePatchEngine::new();
    let _ = eng2.register_zed_source(&clean_cap, "p.zed", "p(x: int) -> int = x + 1;")?;
    let sp = eng2.code.slot_by_name("p").ok_or("p")?;
    let mut st2 = LiveStackSnapshot::default();
    let sk = compute_body_alpha_hash(b"skp");
    let ef = compute_body_alpha_hash(b"efp");
    st2.frames.push(LiveFrame {
        fn_slot: sp,
        fn_alpha_hash: eng2.code.get(sp).ok_or("sp")?.alpha_hash,
        pinned_epoch: eng2.code.get(sp).ok_or("sp")?.epoch,
        zir_pc: 1,
        region_skeleton_hash: sk,
        prefix_effects_hash: ef,
        entry_args: Vec::new(),
        live_locals: BTreeMap::from([(
            "x".to_owned(),
            LocalBinding {
                ty: FieldTypeTag::Int,
                slice_hash: sk,
                value: OwnedWord::int(4),
            },
        )]),
        must_consume_handles: BTreeSet::new(),
        has_committed_external_write: false,
        committed_external_writes: Vec::new(),
        has_uncommitted_txn: false,
        port_log_cursor: 0,
        wave_epoch: 1,
        active_closures: BTreeSet::new(),
        incompatible_schemas: BTreeSet::new(),
    });
    let osr_t2 = BTreeMap::from([(
        sp,
        OsrTargetSpec {
            new_pc: 2,
            region_skeleton_hash: sk,
            prefix_effects_hash: ef,
            required_locals: BTreeMap::from([(
                "x".to_owned(),
                OsrLocalSpec::Surviving {
                    ty: FieldTypeTag::Int,
                    slice_hash: sk,
                },
            )]),
            expected_handles: BTreeSet::new(),
        },
    )]);
    let mut bad_loc_opts = default_opts(SyntaxMode::Legacy);
    bad_loc_opts.osr_targets = &osr_t2;
    bad_loc_opts.osr_resume_locals = &["nonexistent"];
    assert!(matches!(
        eng2.apply_source_patch_and_resume(
            &mut rt,
            &mut st2,
            &clean_cap,
            "p.zed",
            "p(x: int) -> int = x + 2;",
            &bad_loc_opts,
        ),
        Err(LivePatchError::IntegrityViolation { .. })
    ));

    // Also cover WaveCheckpoint / SchemaMigratePlan / PortReplayEntry imports cleanly.
    let _cp = WaveCheckpoint {
        wave_epoch: 1,
        port_log_cursor: 0,
        prior_committed_outputs: 0,
    };
    let _pe = PortReplayEntry {
        port_key: "k".to_owned(),
        recorded_value: 1,
    };
    let _sm = SchemaMigratePlan {
        old_schema_id: 1,
        new_schema_id: 2,
        target_fields: vec![SchemaFieldSpec {
            name: "a".to_owned(),
            ty: FieldTypeTag::Int,
            default_int: Some(0),
        }],
    };
    let _ = compute_sig_hash("f", false, false, &PortCaps::deny_all());
    let _ = WxPageId(0);
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    eng2.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut st2)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
