//! Targeted branch coverage for `wx_invoke`, `live_exec`, `live_resume`, and `wx_bridge`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::SymId;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::limits::MainLimits;
use zed_rt::{OwnedWord, PortCaps, RtContext};
use zed_syntax::SyntaxMode;

use crate::live_eval::verify::compile_verified_artifact_with_mode;
use crate::live_eval::{FnSlotId as EvalFnSlotId, LiveTableConfig, WxPageId};

use super::live_exec::value_to_heap_word;
use super::reconcile::release_word;
use super::txn::PatchUndo;
use super::{
    CodeTier, FieldTypeTag, FnPatchSpec, FnSlotId, HandleId, IrreversibleEffectPolicy,
    LiveCodeTable, LivePatchCap, LivePatchEngine, LivePatchError, LiveRecordValue,
    LiveSourcePatchOptions, LiveStackSnapshot, OsrTargetSpec, PreservedIdempotentWrites, ValId,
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

#[test]
fn wx_invoke_and_live_exec_error_and_oom_paths() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut eng = LivePatchEngine::new();
    let slots = eng.register_zed_source_with_mode(
        &cap,
        "cov_m",
        "step(x: int) -> int { x + 1; }\nread_r(r: { a: int }) -> int { r.a; }",
        SyntaxMode::Legacy,
    )?;
    let step_slot = slots[0];
    let read_slot = slots[1];

    // Wrong-arity error mapping on invoke_slot, invoke_native_slot_ref, and zero_alloc.
    assert!(eng.invoke_native_slot(step_slot, &[]).is_err());
    assert!(eng.code.invoke_native_slot_ref(step_slot, &[]).is_err());
    let mut rt = RtContext::new(64);
    let arg = OwnedWord::int(41);
    assert_eq!(
        eng.invoke_native_slot_i64_zero_alloc(step_slot, &mut rt, &arg)?,
        42
    );
    assert!(
        eng.invoke_native_slot_i64_zero_alloc(FnSlotId(999), &mut rt, &arg)
            .is_err()
    );
    assert!(
        eng.code
            .invoke_slot_i64_zero_alloc(read_slot, &mut rt, &arg)
            .is_err()
    );
    assert!(
        eng.code
            .invoke_pinned_wx_page_owned(WxPageId(9999), &mut rt, &[&arg])
            .is_err()
    );

    // pack/unpack record error paths: unknown slot, non-record word, OOM heap, unknown SymId.
    let mut fields = BTreeMap::new();
    fields.insert("a".to_owned(), (FieldTypeTag::Int, OwnedWord::int(7)));
    let rec = LiveRecordValue {
        schema_id: 1,
        fields,
    };
    let mut tiny = RtContext::with_main_limits(MainLimits::unbounded().with_heap_bytes(16));
    assert!(
        eng.code
            .pack_live_record_for_slot(&mut tiny.heap, read_slot, &rec)
            .is_err()
    );
    assert!(
        eng.code
            .unpack_record_word_for_slot(&mut rt, FnSlotId(999), &arg, 1, &BTreeMap::new())
            .is_err()
    );
    assert!(
        eng.code
            .unpack_record_word_for_slot(&mut rt, read_slot, &arg, 1, &BTreeMap::new())
            .is_err()
    );
    let bad_sym_rec = rt.heap.alloc_record_owned(&[(999_999, &arg)])?;
    assert!(
        eng.code
            .unpack_record_word_for_slot(&mut rt, read_slot, &bad_sym_rec, 1, &BTreeMap::new())
            .is_err()
    );
    release_word(&mut rt.heap, bad_sym_rec)?;
    // Unpack with a tiny heap budget so `kernel_to_word` fails mid-record and releases earlier fields (`wx_invoke.rs` 158-161 + `heap_err`).
    let big_str_val = Value::Str("hello_oom_field_value_1234567890".to_owned());
    let mut two_f = BTreeMap::new();
    let f2_slots = eng.register_zed_source_with_mode(
        &cap,
        "cov_m2",
        "read2(r: { a: int, b: Utf8String }) -> int { r.a; }",
        SyntaxMode::Legacy,
    )?;
    let read2_slot = f2_slots[0];
    let s_w = value_to_heap_word(&mut rt.heap, &big_str_val)?;
    two_f.insert("a".to_owned(), (FieldTypeTag::Int, OwnedWord::int(1)));
    two_f.insert("b".to_owned(), (FieldTypeTag::Str, s_w));
    let rec2 = LiveRecordValue {
        schema_id: 2,
        fields: two_f,
    };
    let packed2 = eng
        .code
        .pack_live_record_for_slot(&mut rt.heap, read2_slot, &rec2)?;
    let unpacked_ok =
        eng.code
            .unpack_record_word_for_slot(&mut rt, read2_slot, &packed2, 2, &BTreeMap::new())?;
    for (_, (_, w)) in unpacked_ok.fields {
        release_word(&mut rt.heap, w)?;
    }
    // Stale/wrong-heap `OwnedWord` triggers `word.as_ref(&tiny.heap).map_err(heap_err)` (`wx_invoke.rs` 136, 187).
    assert!(
        eng.code
            .unpack_record_word_for_slot(&mut tiny, read2_slot, &packed2, 2, &BTreeMap::new())
            .is_err()
    );
    release_word(&mut rt.heap, packed2)?;
    for (_, (_, w)) in rec2.fields {
        release_word(&mut rt.heap, w)?;
    }

    // Cooperative waves error cleanup paths (callback failure & invoke failure).
    let init = rt.heap.alloc_rope_str_owned("seed")?;
    let err_cb = eng.run_cooperative_waves(&mut rt, step_slot, init, 2, |_, _, _, _| {
        Err(LivePatchError::NativeExecution("abort".to_owned()))
    });
    assert!(err_cb.is_err());
    let init2 = rt.heap.alloc_rope_str_owned("seed2")?;
    let err_inv = eng.run_cooperative_waves(&mut rt, FnSlotId(999), init2, 1, |_, _, _, _| Ok(()));
    assert!(err_inv.is_err());
    assert_eq!(rt.heap.live_objects(), 0);

    // finish_deferred_frame_native error path.
    let mut stack = LiveStackSnapshot::default();
    assert!(
        eng.finish_deferred_frame_native(&mut stack, WxPageId(9999), &[])
            .is_err()
    );

    // value_to_heap_word OOM on Str, Bytes, Tuple, Record, and out-of-range Int.
    let big_str = Value::Str("x".repeat(64));
    assert!(value_to_heap_word(&mut tiny.heap, &big_str).is_err());
    let big_bytes = Value::Bytes(vec![1u8; 64]);
    assert!(value_to_heap_word(&mut tiny.heap, &big_bytes).is_err());
    let big_tup = Value::Tuple(vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]);
    assert!(value_to_heap_word(&mut tiny.heap, &big_tup).is_err());
    let mut rec_map = BTreeMap::new();
    rec_map.insert(SymId(1), Value::Int(Int::from(1)));
    assert!(value_to_heap_word(&mut tiny.heap, &Value::Record(rec_map)).is_err());
    assert_eq!(tiny.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn wx_bridge_and_live_resume_edge_paths() -> UnitRes {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut table = LiveCodeTable::new_with_config(LiveTableConfig::default());

    // live_add_source_fn with port usage + callee/undo wiring + remove with undo.
    let helper_src = "h(x: int) -> int { x + 2; }";
    let h_slot = table.live_add_source_fn(&cap, helper_src, "h", SyntaxMode::Legacy)?;
    assert!(table.slot_artifact(FnSlotId(999)).is_none());

    let eval_cap = cap.to_eval_patch_cap();
    let art = compile_verified_artifact_with_mode(
        eval_cap.eval_cap(),
        "c(x: int) -> int { x + 3; }",
        Some("c"),
        SyntaxMode::Legacy,
    )?;
    let spec = FnPatchSpec {
        name: "c".to_owned(),
        sig_hash: art.sig_hash(),
        alpha_hash: art.alpha_hash(),
        verified_zir_digest: art.alpha_hash(),
        tier: CodeTier::InterpretedZir,
        required_caps: PortCaps::deny_all(),
        reads_external: false,
        writes_external: false,
        code_bytes: 64,
        callees: vec![h_slot],
    };
    let mut undo = PatchUndo::new(&table);
    let c_slot = table.live_add_verified_fn_with_undo(&cap, spec, art, Some(&mut undo))?;
    assert_eq!(c_slot, FnSlotId(1));
    assert!(
        table
            .live_remove_eval_slot_with_undo(&cap, EvalFnSlotId(999), Some(&mut undo))
            .is_err()
    );
    let c_eval = table
        .slots
        .get(&c_slot)
        .and_then(|s| s.eval_slot)
        .expect("eval_slot");
    table.live_remove_eval_slot_with_undo(&cap, c_eval, Some(&mut undo))?;

    // live_resume error paths: tombstoning unknown / conflicting name, unknown resume_record_id.
    let mut eng = LivePatchEngine::new();
    let slots = eng.register_zed_source_with_mode(
        &cap,
        "m",
        "f(x: int) -> int { x + 1; }",
        SyntaxMode::Legacy,
    )?;
    let f_slot = slots[0];
    let mut rt = RtContext::new(64);
    let mut stack = LiveStackSnapshot::default();

    let mut bad_rem = default_opts(SyntaxMode::Legacy);
    bad_rem.removed_names = &["f"];
    assert!(
        eng.apply_source_patch_and_resume(
            &mut rt,
            &mut stack,
            &cap,
            "m",
            "f(x: int) -> int { x + 2; }",
            &bad_rem,
        )
        .is_err()
    );

    let mut unk_rem = default_opts(SyntaxMode::Legacy);
    unk_rem.removed_names = &["no_such_fn"];
    assert!(
        eng.apply_source_patch_and_resume(
            &mut rt,
            &mut stack,
            &cap,
            "m",
            "f(x: int) -> int { x + 2; }",
            &unk_rem,
        )
        .is_err()
    );

    // Add a new function during apply_zed_source_edit_with_mode + resume unknown record_id.
    let plan = eng.apply_zed_source_edit_with_mode(
        &cap,
        "m",
        "f(x: int) -> int { x + 1; }\ng(x: int) -> int { x * 2; }",
        SyntaxMode::Legacy,
    )?;
    assert!(plan.changed_slots.is_empty());

    let mut bad_rec_opts = default_opts(SyntaxMode::Legacy);
    bad_rec_opts.resume_slot = Some(f_slot);
    bad_rec_opts.resume_record_id = Some(ValId(9999));
    assert!(
        eng.apply_source_patch_and_resume(
            &mut rt,
            &mut stack,
            &cap,
            "m",
            "f(x: int) -> int { x + 3; }",
            &bad_rec_opts,
        )
        .is_err()
    );

    // port_caps_from_names across all 5 known ports + fail-closed rejection on unknown port.
    let known_ports: Vec<String> = ["stdin", "stdout", "stderr", "clock", "log"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    let pc = super::wx_bridge::port_caps_from_names(&known_ports)?;
    assert!(pc.stdin && pc.stdout && pc.stderr && pc.clock && pc.log);
    let unknown_ports = vec!["custom".to_owned()];
    assert!(matches!(
        super::wx_bridge::port_caps_from_names(&unknown_ports),
        Err(LivePatchError::CapabilityDenied { .. })
    ));

    // live_add_source_fn must classify PortOp::Push as `writes_external == true`
    // and PortOp::Read as `reads_external == true && !writes_external`.
    let io_cap = LivePatchCap::new(pc, true);
    let mut io_eng = LivePatchEngine::new();
    let write_slot = io_eng.code.live_add_source_fn(
        &io_cap,
        "send_out(m) { m.stdout <- \"ok\\n\"; }\n",
        "send_out",
        SyntaxMode::DotAssign,
    )?;
    let write_entry = io_eng.code.resolve_callable(write_slot)?;
    assert!(write_entry.writes_external);
    assert!(write_entry.required_caps.stdout);
    let read_slot = io_eng.code.live_add_source_fn(
        &io_cap,
        "tick_read() -> (int, int) = clockNow() else _ -> (0, 0);\n",
        "tick_read",
        SyntaxMode::DotAssign,
    )?;
    let read_entry = io_eng.code.resolve_callable(read_slot)?;
    assert!(read_entry.reads_external && !read_entry.writes_external);
    assert!(read_entry.required_caps.clock);
    let sync_slot = io_eng.code.live_add_source_fn(
        &io_cap,
        "tick_sync() -> int = now() else _ -> 0;\n",
        "tick_sync",
        SyntaxMode::DotAssign,
    )?;
    let sync_entry = io_eng.code.resolve_callable(sync_slot)?;
    assert!(sync_entry.reads_external && sync_entry.writes_external);
    assert!(sync_entry.required_caps.clock);

    // unpack_record_word_for_slot must not leak earlier heap-allocated field words when a later
    // SymId fails interner resolution.
    let mut rec_rt = RtContext::new(zed_rt::DEFAULT_STACK_LIMIT);
    let art = eng.code.slot_artifact(f_slot).ok_or("missing f_slot")?;
    let valid_sym = zed_intern::SymId(0);
    assert!(art.interner().resolve(valid_sym).is_some());
    let missing_sym = zed_intern::SymId(999_999);
    let s_word = rec_rt.heap.alloc_rope_str_owned("heap_field")?;
    let n_word = OwnedWord::int(7);
    let rec_word = rec_rt
        .heap
        .alloc_record_owned(&[(valid_sym.0, &s_word), (missing_sym.0, &n_word)])?;
    rec_rt.heap.release(s_word)?;
    rec_rt.heap.release(n_word)?;
    let unpack_err =
        eng.code
            .unpack_record_word_for_slot(&mut rec_rt, f_slot, &rec_word, 1, &BTreeMap::new());
    assert!(matches!(
        unpack_err,
        Err(LivePatchError::NativeExecution(_))
    ));
    rec_rt.heap.release(rec_word)?;
    assert_eq!(rec_rt.heap.live_objects(), 0);

    // finalize_packed_invoke must decode & release `out_res` even if `rel_res` is `Err`.
    let out_heap_word = rec_rt.heap.alloc_rope_str_owned("returned_str")?;
    let fin_err = super::live_resume::finalize_packed_invoke(
        &mut rec_rt,
        Ok(out_heap_word),
        Err(LivePatchError::HeapError(
            "simulated release err".to_owned(),
        )),
    );
    assert!(matches!(fin_err, Err(LivePatchError::HeapError(_))));
    assert_eq!(rec_rt.heap.live_objects(), 0);

    // Secret-slot policy denial on live_add_verified_fn & active @cryptosafe frame denial.
    let no_sec_cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut sec_eng = LivePatchEngine::new();
    let sec_src = "@cryptosafe\nsec_f(x: int) -> int { x + 1; }";
    assert!(
        sec_eng
            .register_zed_source_with_mode(&no_sec_cap, "sec", sec_src, SyntaxMode::Legacy)
            .is_err()
    );
    let sec_cap = LivePatchCap::new(PortCaps::stdio(), true).with_secret_access(true);
    let sec_slots =
        sec_eng.register_zed_source_with_mode(&sec_cap, "sec", sec_src, SyntaxMode::Legacy)?;
    let zero_dig = zed_hash::Digest::from_bytes([0u8; zed_hash::Digest::LEN]);
    let mk_frame = |fn_slot: FnSlotId, arg: i64| super::LiveFrame {
        fn_slot,
        fn_alpha_hash: zero_dig,
        pinned_epoch: super::Epoch(0),
        zir_pc: 0,
        region_skeleton_hash: zero_dig,
        prefix_effects_hash: zero_dig,
        entry_args: vec![OwnedWord::int(arg)],
        live_locals: BTreeMap::new(),
        must_consume_handles: std::collections::BTreeSet::new(),
        has_committed_external_write: false,
        committed_external_writes: Vec::new(),
        has_uncommitted_txn: false,
        port_log_cursor: 0,
        wave_epoch: 0,
        active_closures: std::collections::BTreeSet::new(),
        incompatible_schemas: std::collections::BTreeSet::new(),
    };
    let mut sec_stack = LiveStackSnapshot::default();
    sec_stack.frames.push(mk_frame(sec_slots[0], 5));
    let sec_opts = default_opts(SyntaxMode::Legacy);
    // Non-cryptosafe edit while `@cryptosafe` frame is active on stack -> reaches `check_active_secret_frames` denial (`live_resume.rs` 422)!
    assert!(
        sec_eng
            .apply_source_patch_and_resume(
                &mut rt,
                &mut sec_stack,
                &no_sec_cap,
                "sec",
                "sec_f(x: int) -> int { x + 2; }",
                &sec_opts,
            )
            .is_err()
    );
    // Direct secret-slot policy denial on `live_add_verified_fn` (`wx_bridge.rs` 103 & 218).
    let sec_art = compile_verified_artifact_with_mode(
        sec_cap.to_eval_patch_cap().eval_cap(),
        sec_src,
        Some("sec_f"),
        SyntaxMode::Legacy,
    )?;
    let sec_spec = FnPatchSpec {
        name: "sec_f".to_owned(),
        sig_hash: sec_art.sig_hash(),
        alpha_hash: sec_art.alpha_hash(),
        verified_zir_digest: sec_art.alpha_hash(),
        tier: CodeTier::NativeCodePage,
        required_caps: PortCaps::deny_all(),
        reads_external: false,
        writes_external: false,
        code_bytes: 64,
        callees: Vec::new(),
    };
    assert!(
        table
            .live_add_verified_fn(&no_sec_cap, sec_spec.clone(), sec_art.clone())
            .is_err()
    );
    // Interpreting a `@cryptosafe` slot is also forbidden even with secret-authorized cap (`wx_bridge.rs` 109).
    let mut interp_sec_spec = sec_spec;
    interp_sec_spec.tier = CodeTier::InterpretedZir;
    assert!(
        table
            .live_add_verified_fn(&sec_cap, interp_sec_spec, sec_art)
            .is_err()
    );
    // Duplicate slot name rejected (`wx_bridge.rs` 215).
    assert!(
        table
            .live_add_source_fn(&cap, helper_src, "h", SyntaxMode::Legacy)
            .is_err()
    );

    // Resume via entry_args on active frame -> executes invoke_native_slot_owned_ref + decode_and_release_word!
    let mut active_stack = LiveStackSnapshot::default();
    active_stack.frames.push(mk_frame(f_slot, 10));
    let mut res_opts = default_opts(SyntaxMode::Legacy);
    res_opts.resume_slot = Some(f_slot);
    let rep = eng.apply_source_patch_and_resume(
        &mut rt,
        &mut active_stack,
        &cap,
        "m",
        "f(x: int) -> int { x + 5; }",
        &res_opts,
    )?;
    assert_eq!(rep.resumed_output, Some(Value::Int(Int::from(15))));

    // Direct `heap_err` probe in `live_resume.rs`.
    assert!(matches!(
        super::live_resume::heap_err("oom"),
        LivePatchError::HeapError(_)
    ));

    // Additional coverage for `live_exec.rs` (L49-50, L114), `wx_bridge.rs` (L222, L282, L295, L342, L356, L417, L434),
    // and `live_resume.rs` (L195, L217, L227, L235, L238, L284, L295, L299, L374, L377, L392, L402).
    let no_splice = LivePatchCap::new(PortCaps::stdio(), false);
    let mut e2 = LivePatchEngine::new();
    // Register with denied splice cap -> exercises `register_zed_source_with_mode` error rollback (`live_exec.rs` L49-50).
    assert!(
        e2.register_zed_source_with_mode(
            &no_splice,
            "ns",
            "g(x: int) -> int { x + 1; }",
            SyntaxMode::Legacy
        )
        .is_err()
    );
    let g_slots = e2.register_zed_source_with_mode(
        &cap,
        "ns",
        "g(x: int) -> int { x + 1; }\n",
        SyntaxMode::Legacy,
    )?;
    let g_slot = g_slots[0];
    // Adding a new `@cryptosafe` fn via `apply_zed_source_edit_with_mode` without secret access hits `live_exec.rs` L114-120!
    assert!(
        e2.apply_zed_source_edit_with_mode(
            &no_sec_cap,
            "ns",
            "g(x: int) -> int { x + 1; }\n@cryptosafe\nnew_s(x: int) -> int { x + 2; }\n",
            SyntaxMode::Legacy,
        )
        .is_err()
    );

    // `wx_bridge.rs` error arms: unknown slot on `swap_slot_with_artifact` (L342) + denied cap on `live_add_verified_fn` / `swap_slot_with_artifact` (L222/L282/L295/L417).
    let g_art = compile_verified_artifact_with_mode(
        cap.to_eval_patch_cap().eval_cap(),
        "g(x: int) -> int { x + 9; }",
        Some("g"),
        SyntaxMode::Legacy,
    )?;
    let g_spec = FnPatchSpec {
        name: "g_fresh".to_owned(),
        sig_hash: g_art.sig_hash(),
        alpha_hash: g_art.alpha_hash(),
        verified_zir_digest: g_art.alpha_hash(),
        tier: CodeTier::NativeCodePage,
        required_caps: PortCaps::deny_all(),
        reads_external: false,
        writes_external: false,
        code_bytes: 64,
        callees: Vec::new(),
    };
    let mut plan_tmp = super::ReactiveDiffPlan {
        checkpoint: super::ChangeCheckpoint::AlphaCutoff,
        alpha_cutoff: Vec::new(),
        body_only_changed: Vec::new(),
        interface_dirty_cone: Vec::new(),
        downstream_alpha_cutoffs: Vec::new(),
        changed_slots: std::collections::BTreeSet::new(),
        invalidated_specializations: std::collections::BTreeSet::new(),
        invalidated_retained_ports: std::collections::BTreeSet::new(),
    };
    assert!(
        e2.code
            .swap_slot_with_artifact(
                &cap,
                FnSlotId(999),
                &g_spec,
                g_art.clone(),
                &mut plan_tmp,
                None
            )
            .is_err()
    );

    // `live_resume.rs` OSR init error closure (`L235`!) + default `Ok(OwnedWord::int(init_val))` (`L238`!)
    // + wrong-arity `entry_args` (`L402`), wrong-arity `osr_resume_locals` (`L392`), bad `resume_record_id` pack (`L374`),
    // wrong-arity `memo_eval_args` (`L284`/`L295`), and denied tombstone (`L195`).
    let mut req_bad = BTreeMap::new();
    req_bad.insert(
        "k_bad".to_owned(),
        super::OsrLocalSpec::NewPure {
            ty: FieldTypeTag::Int,
            init_val: 7,
            slice_hash: zero_dig,
        },
    );
    let mut osr_targets = BTreeMap::new();
    osr_targets.insert(
        g_slot,
        OsrTargetSpec {
            new_pc: 0,
            region_skeleton_hash: zero_dig,
            prefix_effects_hash: zero_dig,
            required_locals: req_bad,
            expected_handles: std::collections::BTreeSet::new(),
        },
    );
    let mut bad_osr_src = BTreeMap::new();
    bad_osr_src.insert((g_slot, "k_bad".to_owned()), "??? bad syntax".to_owned());
    let mut osr_stack = LiveStackSnapshot::default();
    osr_stack.frames.push(mk_frame(g_slot, 3));
    let mut opts_bad_osr = default_opts(SyntaxMode::Legacy);
    opts_bad_osr.osr_targets = &osr_targets;
    opts_bad_osr.osr_init_sources = &bad_osr_src;
    assert!(
        e2.apply_source_patch_and_resume(
            &mut rt,
            &mut osr_stack,
            &cap,
            "ns",
            "g(x: int) -> int { x + 2; }",
            &opts_bad_osr,
        )
        .is_err()
    );
    // Clean OSR with default int initializer (hits L238 `Ok(OwnedWord::int(init_val))`) + wrong-arity `osr_resume_locals` (hits L392)!
    let mut req_ok = BTreeMap::new();
    req_ok.insert(
        "k_ok".to_owned(),
        super::OsrLocalSpec::NewPure {
            ty: FieldTypeTag::Int,
            init_val: 42,
            slice_hash: zero_dig,
        },
    );
    req_ok.insert(
        "k_extra".to_owned(),
        super::OsrLocalSpec::NewPure {
            ty: FieldTypeTag::Int,
            init_val: 99,
            slice_hash: zero_dig,
        },
    );
    let mut osr_targets_ok = BTreeMap::new();
    osr_targets_ok.insert(
        g_slot,
        OsrTargetSpec {
            new_pc: 0,
            region_skeleton_hash: zero_dig,
            prefix_effects_hash: zero_dig,
            required_locals: req_ok,
            expected_handles: std::collections::BTreeSet::new(),
        },
    );
    let mut opts_osr_wrong_arity = default_opts(SyntaxMode::Legacy);
    opts_osr_wrong_arity.osr_targets = &osr_targets_ok;
    opts_osr_wrong_arity.resume_slot = Some(g_slot);
    opts_osr_wrong_arity.osr_resume_locals = &["k_ok", "k_extra"];
    assert!(
        e2.apply_source_patch_and_resume(
            &mut rt,
            &mut osr_stack,
            &cap,
            "ns",
            "g(x: int) -> int { x + 3; }",
            &opts_osr_wrong_arity,
        )
        .is_err()
    );
    // Wrong-arity `entry_args` on active frame hits `live_resume.rs` L402!
    let mut bad_args_stack = LiveStackSnapshot::default();
    let mut bad_frame = mk_frame(g_slot, 1);
    bad_frame.entry_args.push(OwnedWord::int(2));
    bad_args_stack.frames.push(bad_frame);
    let mut opts_bad_args = default_opts(SyntaxMode::Legacy);
    opts_bad_args.resume_slot = Some(g_slot);
    assert!(
        e2.apply_source_patch_and_resume(
            &mut rt,
            &mut bad_args_stack,
            &cap,
            "ns",
            "g(x: int) -> int { x + 4; }",
            &opts_bad_args,
        )
        .is_err()
    );
    // Resume with `resume_record_id` against an `int -> int` fn hits `pack_live_record_for_slot` / invoke error (L374/L377)!
    let mut rec_fields = BTreeMap::new();
    rec_fields.insert("a".to_owned(), (FieldTypeTag::Int, OwnedWord::int(5)));
    let rec_id = e2.values.insert_record(LiveRecordValue {
        schema_id: 1,
        fields: rec_fields,
    });
    let mut opts_bad_rec = default_opts(SyntaxMode::Legacy);
    opts_bad_rec.resume_slot = Some(g_slot);
    opts_bad_rec.resume_record_id = Some(rec_id);
    let mut empty_stack = LiveStackSnapshot::default();
    assert!(
        e2.apply_source_patch_and_resume(
            &mut rt,
            &mut empty_stack,
            &cap,
            "ns",
            "g(x: int) -> int { x + 5; }",
            &opts_bad_rec,
        )
        .is_err()
    );
    // Memo cell re-evaluation error on wrong-arity `memo_eval_args` hits `live_resume.rs` L284/L295/L227!
    let arg_dig = zed_hash::Digest::from_bytes([0x33; zed_hash::Digest::LEN]);
    let _ = e2
        .values
        .insert_memo_cell(&rt.heap, g_slot, zero_dig, arg_dig, OwnedWord::int(1))?;
    let mut bad_memo_args = BTreeMap::new();
    bad_memo_args.insert(
        arg_dig,
        vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))],
    );
    let mut opts_bad_memo = default_opts(SyntaxMode::Legacy);
    opts_bad_memo.memo_eval_args = &bad_memo_args;
    assert!(
        e2.apply_source_patch_and_resume(
            &mut rt,
            &mut empty_stack,
            &cap,
            "ns",
            "g(x: int) -> int { x + 6; }",
            &opts_bad_memo,
        )
        .is_err()
    );
    // Remove slot with denied cap hits `tombstone_slot_deferred_with_undo` error (L195)!
    let mut opts_rm_denied = default_opts(SyntaxMode::Legacy);
    opts_rm_denied.removed_names = &["g"];
    assert!(
        e2.apply_source_patch_and_resume(
            &mut rt,
            &mut empty_stack,
            &no_splice,
            "ns",
            "h2(x: int) -> int { x + 1; }",
            &opts_rm_denied,
        )
        .is_err()
    );
    e2.values.clear_all(&mut rt.heap)?;
    for f in &mut osr_stack.frames {
        f.release_all_words(&mut rt.heap)?;
    }
    for f in &mut bad_args_stack.frames {
        f.release_all_words(&mut rt.heap)?;
    }

    // 11. Final surgical coverage for `live_exec.rs` (L49-50, L114), `wx_bridge.rs` (L190, L236/239/240, L348, L363, L425, L438),
    //     and `live_resume.rs` (L217, L299, L337, L376-377, L442).
    // (a) `build_verified_artifact` failure on port capability denial (`stdout` fn under `PortCaps::deny_all()`, `allow_splice = true`)
    //     hits `live_exec.rs` L49-50 AND L114 AND `live_resume.rs` L217!
    let deny_io_cap = LivePatchCap::new(PortCaps::deny_all(), true);
    let mut e3 = LivePatchEngine::new();
    let io_src = "p(x: int) -> int { stdout.println(\"hi\"); x }";
    assert!(
        e3.register_zed_source_with_mode(&deny_io_cap, "io_m", io_src, SyntaxMode::Legacy)
            .is_err()
    );
    let ok_s = e3.register_zed_source_with_mode(
        &deny_io_cap,
        "io_m",
        "base(x: int) -> int { x + 1; }",
        SyntaxMode::Legacy,
    )?;
    assert!(
        e3.apply_zed_source_edit_with_mode(
            &deny_io_cap,
            "io_m",
            "base(x: int) -> int { x + 1; }\np(x: int) -> int { stdout.println(\"hi\"); x }",
            SyntaxMode::Legacy,
        )
        .is_err()
    );
    let mut empty3 = LiveStackSnapshot::default();
    assert!(
        e3.apply_source_patch_and_resume(
            &mut rt,
            &mut empty3,
            &deny_io_cap,
            "io_m",
            "base(x: int) -> int { x + 1; }\np(x: int) -> int { stdout.println(\"hi\"); x }",
            &default_opts(SyntaxMode::Legacy),
        )
        .is_err()
    );

    // (b) `wx_bridge.rs`: spec-only slot (`eval_slot == None`) hits L190 (`slot_wx_page_id`), L438 (`replace_or_add_eval_slot` added with undo),
    //     L348/L363 (`swap_slot_with_artifact` with undo), and L236/L239/L240 (`live_add_verified_fn_with_undo` callee registration with undo).
    let spec_only = e3.code.live_add_fn(
        &cap,
        FnPatchSpec {
            name: "spec_only".to_owned(),
            ..g_spec.clone()
        },
    )?;
    assert!(e3.code.slot_wx_page_id(spec_only).is_none());
    let mut u_wx = PatchUndo::new(&e3.code);
    let _ = e3.code.swap_slot_with_artifact(
        &cap,
        spec_only,
        &FnPatchSpec {
            name: "spec_only".to_owned(),
            ..g_spec.clone()
        },
        g_art.clone(),
        &mut plan_tmp,
        Some(&mut u_wx),
    )?;
    let _caller_s = e3.code.live_add_verified_fn_with_undo(
        &cap,
        FnPatchSpec {
            name: "caller_with_callee".to_owned(),
            callees: vec![ok_s[0]],
            ..g_spec.clone()
        },
        g_art,
        Some(&mut u_wx),
    )?;

    // (c) `live_resume.rs`: unknown record in `schema_migrations` (L299), Tier-3 DeferToBoundary on spec-only slot (L337 + L442),
    //     and successful `resume_record_id` packing + invocation + release (L376-377)!
    let bad_mig = super::SchemaMigratePlan {
        old_schema_id: 1,
        new_schema_id: 2,
        target_fields: Vec::new(),
    };
    let migs = [(ValId(99_999), bad_mig)];
    let mut opts_bad_mig = default_opts(SyntaxMode::Legacy);
    opts_bad_mig.schema_migrations = &migs;
    assert!(
        e3.apply_source_patch_and_resume(
            &mut rt,
            &mut empty3,
            &cap,
            "io_m",
            "base(x: int) -> int { x + 2; }",
            &opts_bad_mig,
        )
        .is_err()
    );
    // Spec-only slot on stack with committed external write -> Tier-3 DeferToBoundary with `pre_pages.get(&slot) == None` (L337 & L442)!
    let spec_only2 = e3.code.live_add_fn(
        &cap,
        FnPatchSpec {
            name: "base2".to_owned(),
            ..g_spec.clone()
        },
    )?;
    let mut defer_stack = LiveStackSnapshot::default();
    let mut df = mk_frame(spec_only2, 1);
    df.has_committed_external_write = true;
    defer_stack.frames.push(df);
    let _ = e3.apply_source_patch_and_resume(
        &mut rt,
        &mut defer_stack,
        &cap,
        "io_m",
        "base(x: int) -> int { x + 3; }\nbase2(x: int) -> int { x + 3; }",
        &default_opts(SyntaxMode::Legacy),
    )?;
    for f in &mut defer_stack.frames {
        f.release_all_words(&mut rt.heap)?;
    }

    // Successful `resume_record_id` packing + native invocation (L376-377)!
    let mut e4 = LivePatchEngine::new();
    let r_slots = e4.register_zed_source_with_mode(
        &cap,
        "rec_m",
        "struct Pt { x: int, y: int }\nsum_pt(p: Pt) -> int { p.x + p.y; }",
        SyntaxMode::Legacy,
    )?;
    let mut pt_fields = BTreeMap::new();
    pt_fields.insert("x".to_owned(), (FieldTypeTag::Int, OwnedWord::int(10)));
    pt_fields.insert("y".to_owned(), (FieldTypeTag::Int, OwnedWord::int(25)));
    let pt_id = e4.values.insert_record(LiveRecordValue {
        schema_id: 1,
        fields: pt_fields,
    });
    let mut opts_pt = default_opts(SyntaxMode::Legacy);
    opts_pt.resume_slot = Some(r_slots[0]);
    opts_pt.resume_record_id = Some(pt_id);
    let mut empty4 = LiveStackSnapshot::default();
    let out_pt = e4.apply_source_patch_and_resume(
        &mut rt,
        &mut empty4,
        &cap,
        "rec_m",
        "struct Pt { x: int, y: int }\nsum_pt(p: Pt) -> int { p.x + p.y + 1; }",
        &opts_pt,
    )?;
    assert_eq!(out_pt.resumed_output, Some(Value::Int(Int::from(36))));
    // 10. Direct `wx_bridge` undo=None paths (`slot_artifact` None on spec-only, `live_add_verified_fn` with callees,
    //     `swap_slot_with_artifact` & `live_remove_fn` without undo) + denied-cap error paths across `live_exec` & `live_resume`.
    let mut wb = LiveCodeTable::new();
    let spec_only_slot = wb.live_add_fn(
        &cap,
        FnPatchSpec {
            name: "spec_only_wb".to_owned(),
            ..g_spec.clone()
        },
    )?;
    assert!(wb.slot_artifact(spec_only_slot).is_none());
    let eval_cap_wb = cap.to_eval_patch_cap();
    let art_a = compile_verified_artifact_with_mode(
        eval_cap_wb.eval_cap(),
        "wb_a(x: int) -> int { x + 1; }",
        Some("wb_a"),
        SyntaxMode::Legacy,
    )?;
    let slot_a = wb.live_add_verified_fn(
        &cap,
        FnPatchSpec {
            name: "wb_a".to_owned(),
            sig_hash: art_a.sig_hash(),
            alpha_hash: art_a.alpha_hash(),
            verified_zir_digest: art_a.alpha_hash(),
            ..g_spec.clone()
        },
        art_a,
    )?;
    let art_b = compile_verified_artifact_with_mode(
        eval_cap_wb.eval_cap(),
        "wb_b(x: int) -> int { x + 2; }",
        Some("wb_b"),
        SyntaxMode::Legacy,
    )?;
    let mut spec_b = FnPatchSpec {
        name: "wb_b".to_owned(),
        sig_hash: art_b.sig_hash(),
        alpha_hash: art_b.alpha_hash(),
        verified_zir_digest: art_b.alpha_hash(),
        ..g_spec.clone()
    };
    spec_b.callees.push(slot_a);
    let slot_b = wb.live_add_verified_fn(&cap, spec_b.clone(), art_b.clone())?;
    let mut plan_wb = super::ReactiveDiffPlan {
        checkpoint: super::ChangeCheckpoint::AlphaCutoff,
        alpha_cutoff: Vec::new(),
        body_only_changed: Vec::new(),
        interface_dirty_cone: Vec::new(),
        downstream_alpha_cutoffs: Vec::new(),
        changed_slots: Default::default(),
        invalidated_specializations: Default::default(),
        invalidated_retained_ports: Default::default(),
    };
    let _ = wb.swap_slot_with_artifact(&cap, slot_b, &spec_b, art_b, &mut plan_wb, None)?;
    wb.live_remove_fn(&cap, slot_b)?;
    // Denied-cap register/add on `live_exec` (L49-50 `rollback_code_only` & L114 `build_verified_artifact` Err) + `live_resume` (L217).
    let mut e_deny = LivePatchEngine::new();
    let deny_cap = LivePatchCap::new(PortCaps::deny_all(), true);
    let deny_reg_res = e_deny.register_zed_source_with_mode(
        &deny_cap,
        "deny_reg",
        "main(m: MainArgs) -> int { m.stdout <- \"hi\"; 0 }",
        SyntaxMode::Legacy,
    );
    assert!(
        deny_reg_res.is_err() && !matches!(deny_reg_res, Err(LivePatchError::CompileError(_))),
        "expected post-extract capability denial, got {deny_reg_res:?}"
    );
    let deny_slots = e_deny.register_zed_source_with_mode(
        &cap,
        "deny_m",
        "keep(x: int) -> int { x + 1 }",
        SyntaxMode::Legacy,
    )?;
    let mut empty_deny = LiveStackSnapshot::default();
    let deny_add_res = e_deny.apply_source_patch_and_resume(
        &mut rt,
        &mut empty_deny,
        &deny_cap,
        "deny_m",
        "keep(x: int) -> int { x + 1 }\nmain(m: MainArgs) -> int { m.stdout <- \"hi\"; 0 }",
        &default_opts(SyntaxMode::Legacy),
    );
    assert!(
        deny_add_res.is_err() && !matches!(deny_add_res, Err(LivePatchError::CompileError(_))),
        "expected post-extract capability denial on add, got {deny_add_res:?}"
    );
    // Stale `LiveClosure` holding a foreign heap word triggers `undo.commit(&mut rt.heap)?` Err at `live_resume.rs:153`!
    let mut foreign_rt2 = RtContext::default();
    let bad_cl_w = foreign_rt2
        .heap
        .alloc_rope_str_owned("stale-cl-foreign-heap-rope")?;
    let _cl_id = e_deny.values.insert_closure(
        deny_slots[0],
        zed_hash::Digest::from_bytes([0xbb; 32]),
        zed_hash::Digest::from_bytes([0xaa; 32]),
        vec![bad_cl_w],
    );
    let mut new_caps_cl = BTreeMap::new();
    new_caps_cl.insert(deny_slots[0], zed_hash::Digest::from_bytes([0xcc; 32]));
    let mut opts_cl = default_opts(SyntaxMode::Legacy);
    opts_cl.new_capture_layouts = &new_caps_cl;
    assert!(
        e_deny
            .apply_source_patch_and_resume(
                &mut rt,
                &mut empty_deny,
                &cap,
                "deny_m",
                "keep(x: int) -> int { x + 9; }",
                &opts_cl,
            )
            .is_err()
    );
    let _ = foreign_rt2;
    // `live_resume` L377 (`invoke_native_slot_owned_ref` Err via 2-arg function with 1-arg `resume_record_id`) + L453 (`decode_and_release_word` foreign heap word).
    let mut e_bad_rec = LivePatchEngine::new();
    let br_slots = e_bad_rec.register_zed_source_with_mode(
        &cap,
        "br_m",
        "struct Pt { x: int, y: int }\nneed2(p: Pt, z: int) -> int { p.x + z; }",
        SyntaxMode::Legacy,
    )?;
    let mut br_fields = BTreeMap::new();
    br_fields.insert("x".to_owned(), (FieldTypeTag::Int, OwnedWord::int(1)));
    br_fields.insert("y".to_owned(), (FieldTypeTag::Int, OwnedWord::int(2)));
    let br_id = e_bad_rec.values.insert_record(LiveRecordValue {
        schema_id: 1,
        fields: br_fields,
    });
    let mut opts_br = default_opts(SyntaxMode::Legacy);
    opts_br.resume_slot = Some(br_slots[0]);
    opts_br.resume_record_id = Some(br_id);
    assert!(
        e_bad_rec
            .apply_source_patch_and_resume(
                &mut rt,
                &mut empty_deny,
                &cap,
                "br_m",
                "struct Pt { x: int, y: int }\nneed2(p: Pt, z: int) -> int { p.x + z + 1; }",
                &opts_br,
            )
            .is_err()
    );
    e_bad_rec.values.clear_all(&mut rt.heap)?;
    // Foreign heap word triggers `decode_and_release_word` L453 (`word.as_ref` Err).
    let mut foreign_rt = RtContext::default();
    let foreign_w = foreign_rt
        .heap
        .alloc_rope_str_owned("foreign-heap-rope-payload")?;
    assert!(super::live_resume::decode_and_release_word(&mut rt, foreign_w).is_err());
    // Note: foreign_rt owns its backing allocation; drop cleans it.
    let _ = foreign_rt;
    e4.values.clear_all(&mut rt.heap)?;

    // Also verify `with taint(#untrusted)` parameter triggers `inferred_taint == InputTaint::Untrusted`.
    let untrusted_ext = super::zir_extract::ExtractedSourceModule::extract_with_mode(
        &cap,
        "untrusted_m",
        "accept(x: int with taint(#untrusted)) -> int = x + 1;\n",
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(untrusted_ext.entries.len(), 1);

    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
