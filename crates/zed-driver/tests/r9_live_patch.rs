//! Exhaustive verification suite for reactive live runtime evolution (`design/05-08`, `design/05-09`):
//! 3-checkpoint reactive diffing, provenance-coned Perceus RC value/schema/closure/handle
//! reconciliation, 4-tier safepoint stack recovery, fail-closed guards, and 4-way parity + ELF audit.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::live_patch::{
    ChangeCheckpoint, CodeTier, Epoch, FieldTypeTag, FnPatchSpec, FnSlotId, HandleId,
    IrreversibleEffectPolicy, LiveCodeTable, LiveFrame, LivePatchCap, LivePatchEngine,
    LivePatchError, LiveRecordValue, LiveStackSnapshot, LiveValueStore, LocalBinding,
    MigrateOutcome, OsrLocalSpec, OsrTargetSpec, PatchRequest, PortReplayEntry,
    PreservedIdempotentWrites, RecoveryTier, RetainedHandleEntry, SafepointBarrier,
    SandboxedReplayHost, SchemaFieldSpec, SchemaMigratePlan, ValuePartition, WaveCheckpoint,
    compute_body_alpha_hash, compute_sig_hash, compute_word_digest, extract_zed_module_fn_specs,
    find_outermost_overlap,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    inspect_elf64, verify_differential,
};
use zed_hash::Digest;
use zed_rt::{CancelGroup, OwnedWord, PortCaps, RtContext};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_live_patch_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn s_field(name: &str, ty: FieldTypeTag, default_int: Option<i64>) -> SchemaFieldSpec {
    SchemaFieldSpec {
        name: name.to_owned(),
        ty,
        default_int,
    }
}

fn s_plan(old: u64, new: u64, target_fields: Vec<SchemaFieldSpec>) -> SchemaMigratePlan {
    SchemaMigratePlan {
        old_schema_id: old,
        new_schema_id: new,
        target_fields,
    }
}

fn osr_spec(
    new_pc: u32,
    skel: &[u8],
    required_locals: BTreeMap<String, OsrLocalSpec>,
    expected_handles: BTreeSet<HandleId>,
) -> OsrTargetSpec {
    OsrTargetSpec {
        new_pc,
        region_skeleton_hash: compute_body_alpha_hash(skel),
        prefix_effects_hash: compute_body_alpha_hash(b"eff_v1"),
        required_locals,
        expected_handles,
    }
}

fn lbind(ty: FieldTypeTag, slice_hash: Digest, value: OwnedWord) -> LocalBinding {
    LocalBinding {
        ty,
        slice_hash,
        value,
    }
}

fn h_entry(id: u64, owner: FnSlotId, tag: &[u8], diffable: bool) -> RetainedHandleEntry {
    RetainedHandleEntry {
        handle_id: HandleId(id),
        owner_slot: owner,
        descriptor_digest: compute_body_alpha_hash(tag),
        diffable,
        active: true,
    }
}

fn full_cap() -> LivePatchCap {
    LivePatchCap::new(PortCaps::stdio().with_clock(true), true)
}

fn make_spec(name: &str, sig: &str, body: &[u8], callees: Vec<FnSlotId>) -> FnPatchSpec {
    let caps = PortCaps::deny_all();
    let sig_hash = compute_sig_hash(sig, false, false, &caps);
    let alpha_hash = compute_body_alpha_hash(body);
    FnPatchSpec {
        name: name.to_owned(),
        sig_hash,
        alpha_hash,
        verified_zir_digest: alpha_hash,
        tier: CodeTier::NativeCodePage,
        required_caps: caps,
        reads_external: false,
        writes_external: false,
        code_bytes: 128,
        callees,
    }
}

static EMPTY_CAPS_MAP: BTreeMap<FnSlotId, Digest> = BTreeMap::new();
static EMPTY_HANDLE_MAP: BTreeMap<HandleId, Digest> = BTreeMap::new();
static EMPTY_OSR_MAP: BTreeMap<FnSlotId, OsrTargetSpec> = BTreeMap::new();
static EMPTY_IDEMPOTENT_MAP: PreservedIdempotentWrites = BTreeMap::new();

fn base_req<'a>(
    cap: &'a LivePatchCap,
    edits: &'a [(FnSlotId, FnPatchSpec)],
    removed: &'a [FnSlotId],
) -> PatchRequest<'a> {
    PatchRequest {
        cap,
        edits,
        removed_slots: removed,
        schema_migrations: &[],
        new_capture_layouts: &EMPTY_CAPS_MAP,
        new_handle_descriptors: &EMPTY_HANDLE_MAP,
        osr_targets: &EMPTY_OSR_MAP,
        preserved_idempotent_writes: &EMPTY_IDEMPOTENT_MAP,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &[],
        wind_forward: None,
        osr_init: None,
        speculative_groups: &[],
    }
}

fn make_frame(slot: FnSlotId, alpha: Digest, epoch: Epoch, pc: u32) -> LiveFrame {
    LiveFrame {
        fn_slot: slot,
        fn_alpha_hash: alpha,
        pinned_epoch: epoch,
        zir_pc: pc,
        region_skeleton_hash: compute_body_alpha_hash(b"skel_v1"),
        prefix_effects_hash: compute_body_alpha_hash(b"eff_v1"),
        entry_args: Vec::new(),
        live_locals: BTreeMap::new(),
        must_consume_handles: BTreeSet::new(),
        has_committed_external_write: false,
        committed_external_writes: Vec::new(),
        has_uncommitted_txn: false,
        port_log_cursor: 0,
        wave_epoch: 1,
        active_closures: BTreeSet::new(),
        incompatible_schemas: BTreeSet::new(),
    }
}

#[test]
fn r9_live_patch_reactive_3_checkpoints_and_real_zed_source() -> TestRes {
    let cap = full_cap();
    let mut eng = LivePatchEngine::new();
    assert!(eng.code.is_empty());

    // 1. Real Zed source: formatting/comment/alpha-rename hits Checkpoint 1 (AlphaCutoff)!
    let src_v1 = "helper(x: int, y: int) -> int = x * 2 + y;\nmain() -> int = helper(20, 1);\n";
    let src_alpha = "// alpha-renamed & reformatted\nhelper(val_a: int, val_b: int) -> int =   val_a * 2 + val_b;\nmain() -> int = helper(20, 1);\n";
    let src_body =
        "helper(x: int, y: int) -> int = x * 3 + y + 1;\nmain() -> int = helper(20, 1);\n";
    let src_added = "helper(x: int, y: int) -> int = x * 3 + y + 1;\nextra(z: int) -> int = z + 9;\nmain() -> int = helper(20, 1) + extra(1);\n";

    let slots = eng.register_zed_source(&cap, "live.zed", src_v1)?;
    assert_eq!(slots.len(), 2);
    assert_eq!(eng.code.len(), 2);
    assert!(eng.code.current_epoch().0 >= 2);

    let p_alpha = eng.apply_zed_source_edit(&cap, "live.zed", src_alpha)?;
    assert_eq!(p_alpha.checkpoint, ChangeCheckpoint::AlphaCutoff);
    assert_eq!(p_alpha.alpha_cutoff.len(), 2);
    assert!(p_alpha.changed_slots.is_empty());

    let p_body = eng.apply_zed_source_edit(&cap, "live.zed", src_body)?;
    assert_eq!(p_body.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);
    assert_eq!(p_body.body_only_changed.len(), 1);
    assert_eq!(p_body.changed_slots.len(), 1);
    assert_eq!(eng.code.drain_retired_pages(), 1);
    assert_eq!(eng.code.retired_page_count(), 0);

    let p_add = eng.apply_zed_source_edit(&cap, "live.zed", src_added)?;
    assert!(eng.code.slot_by_name("extra").is_some());
    assert!(!p_add.changed_slots.is_empty());

    // Invalid Zed source fails closed with CompileError.
    assert!(matches!(
        extract_zed_module_fn_specs("bad.zed", "broken( -> ???"),
        Err(LivePatchError::CompileError(_))
    ));

    // 2. Call-graph Checkpoint 2 vs Checkpoint 3 with diamond callers, downstream α-cutoff, & ports.
    let mut g_eng = LivePatchEngine::new();
    let (_empty_tbl, _empty_val, b_new) = (
        LiveCodeTable::new(),
        LiveValueStore::new(),
        SafepointBarrier::new(),
    );
    assert!(!b_new.poll_safepoint_o1());
    let s_leaf = g_eng
        .code
        .live_add_fn(&cap, make_spec("leaf", "int->int", b"leaf_v1", vec![]))?;
    let s_mid = g_eng
        .code
        .live_add_fn(&cap, make_spec("mid", "int->int", b"mid_v1", vec![s_leaf]))?;
    let s_mid2 = g_eng.code.live_add_fn(
        &cap,
        make_spec("mid2", "int->int", b"mid2_v1", vec![s_leaf]),
    )?;
    let s_top = g_eng.code.live_add_fn(
        &cap,
        make_spec("top", "int->int", b"top_v1", vec![s_mid, s_mid2]),
    )?;
    let s_other = g_eng
        .code
        .live_add_fn(&cap, make_spec("other", "int->int", b"other_v1", vec![]))?;
    g_eng.code.add_specialization_dep(s_leaf, 101)?;
    g_eng.code.add_retained_port_dep(s_mid, HandleId(501))?;

    // Double-pin / unpin epoch & sig hash with fs paths.
    let ep1 = g_eng.code.current_epoch();
    g_eng.code.pin_epoch(ep1);
    g_eng.code.pin_epoch(ep1);
    assert_eq!(g_eng.code.unpin_epoch(ep1), 0);
    let _ = g_eng.code.unpin_epoch(ep1);
    let mut path_caps = PortCaps::deny_all();
    path_caps.read_paths.insert("work".to_owned());
    path_caps.write_paths.insert("out".to_owned());
    assert_ne!(
        compute_sig_hash("f", false, false, &path_caps),
        compute_sig_hash("f", false, false, &PortCaps::deny_all())
    );

    // Checkpoint 2: body-only edit on `leaf` swaps ONLY `s_leaf` (0 callers recompiled!).
    let mut leaf_v2 = make_spec("leaf", "int->int", b"leaf_v2", vec![]);
    leaf_v2.tier = CodeTier::InterpretedZir;
    let d2 = g_eng
        .code
        .apply_reactive_specs(&cap, &[(s_leaf, leaf_v2)], &|_, s| Some(s.alpha_hash))?;
    assert_eq!(d2.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);
    assert_eq!(d2.changed_slots.len(), 1);
    assert!(d2.invalidated_specializations.contains(&101));
    assert!(d2.invalidated_retained_ports.is_empty());
    assert_eq!(g_eng.code.drain_retired_pages(), 1);

    // Checkpoint 3: signature edit on `leaf` propagates to `mid` & `mid2` (diamond -> `top` visited once!), cuts off at `top`!
    let leaf_v3 = make_spec("leaf", "int->str", b"leaf_v3", vec![s_other]);
    let d3 = g_eng
        .code
        .apply_reactive_specs(&cap, &[(s_leaf, leaf_v3)], &|id, slot| {
            if id == s_mid || id == s_mid2 {
                Some(compute_body_alpha_hash(b"mid_v2_recompiled"))
            } else {
                Some(slot.alpha_hash)
            }
        })?;
    assert_eq!(d3.checkpoint, ChangeCheckpoint::InterfaceDirtyCone);
    assert!(d3.changed_slots.contains(&s_leaf) && d3.changed_slots.contains(&s_mid));
    assert!(!d3.changed_slots.contains(&s_top));
    assert_eq!(d3.downstream_alpha_cutoffs, vec![s_top]);
    assert!(d3.invalidated_retained_ports.contains(&HandleId(501)));
    assert_eq!(g_eng.code.drain_retired_pages(), 2);

    // Callee-list update removes old callee edge; dynamic remove unlinks callers -> `#fnRemoved`.
    let mid_v3 = make_spec("mid", "int->int", b"mid_v3_relink", vec![s_other]);
    let _ = g_eng
        .code
        .apply_reactive_specs(&cap, &[(s_mid, mid_v3)], &|_, s| Some(s.alpha_hash))?;
    let _ = g_eng.code.live_remove_fn(&cap, s_mid)?;
    let _ = g_eng.code.live_remove_fn(&cap, s_other)?;
    assert!(matches!(
        g_eng.code.resolve_callable(s_other),
        Err(LivePatchError::FunctionRemoved(s)) if s == s_other
    ));
    Ok(())
}

#[test]
fn r9_live_patch_reconcile_values_schemas_closures_handles_zero_leaks() -> TestRes {
    let cap = full_cap();
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    let mut stack = LiveStackSnapshot::default();

    let mut add = |n, b, cs| eng.code.live_add_fn(&cap, make_spec(n, "->str", b, cs));
    let (s_clean, s_cut, s_chg) = (
        add("clean", b"c1", vec![])?,
        add("cut", b"k1", vec![])?,
        add("chg", b"g1", vec![])?,
    );
    let (s_dep, s_rem) = (add("dep", b"d1", vec![s_chg])?, add("rem", b"r1", vec![])?);
    eng.code.add_retained_port_dep(s_chg, HandleId(1))?;
    eng.code.add_retained_port_dep(s_chg, HandleId(2))?;

    // Exercise word digest across immediate Int, cross-heap error, Rope, BytesSlice, Tuple, PVec, Record, and AtomPayload.
    assert_ne!(
        compute_word_digest(&rt.heap, &OwnedWord::int(42))?,
        compute_word_digest(&rt.heap, &OwnedWord::int(43))?
    );
    let w_rope = rt
        .heap
        .alloc_rope_str_owned("clean_val_heap_rope_payload")?;
    assert!(matches!(
        compute_word_digest(&RtContext::default().heap, &w_rope),
        Err(LivePatchError::HeapError(_))
    ));
    let w_bytes = rt.heap.alloc_bytes_owned(b"raw_bytes")?;
    let w_tup = rt.heap.alloc_tuple_owned(&[&w_rope, &w_bytes])?;
    let w_pvec = rt.heap.alloc_pvec_owned(&[&w_rope])?;
    let w_rec = rt.heap.alloc_record_owned(&[(1, &w_rope)])?;
    let w_atom = rt.heap.alloc_atom_payload_owned(7, &OwnedWord::int(9))?;
    assert_ne!(
        compute_word_digest(&rt.heap, &w_tup)?,
        compute_word_digest(&rt.heap, &w_pvec)?
    );
    assert_ne!(
        compute_word_digest(&rt.heap, &w_rec)?,
        compute_word_digest(&rt.heap, &w_atom)?
    );
    for w in [w_atom, w_rec, w_pvec, w_tup, w_bytes] {
        rt.heap.release(w)?;
    }

    let a_arg = compute_body_alpha_hash(b"arg0");
    let v_clean = eng.values.insert_memo_cell(
        &rt.heap,
        s_clean,
        compute_body_alpha_hash(b"c1"),
        a_arg,
        w_rope,
    )?;
    let add_cell = |eng: &mut LivePatchEngine,
                    heap: &mut zed_rt::RtHeap,
                    slot: FnSlotId,
                    tag: &[u8],
                    txt: &str| {
        let w = heap.alloc_rope_str_owned(txt)?;
        Ok::<_, Box<dyn Error>>(eng.values.insert_memo_cell(
            heap,
            slot,
            compute_body_alpha_hash(tag),
            a_arg,
            w,
        )?)
    };
    let v_cut = add_cell(&mut eng, &mut rt.heap, s_cut, b"k1", "same_out")?;
    let v_cut_dep = add_cell(&mut eng, &mut rt.heap, s_clean, b"c1", "stays_clean")?;
    assert!(eng.values.add_cell_dependency(v_cut, v_cut_dep));
    assert!(
        !eng.values
            .add_cell_dependency(zed_driver::live_patch::ValId(9999), v_cut_dep)
    );
    let v_chg = add_cell(&mut eng, &mut rt.heap, s_chg, b"g1", "old_v")?;
    let v_dep = add_cell(&mut eng, &mut rt.heap, s_dep, b"d1", "old_dep")?;
    assert!(eng.values.add_cell_dependency(v_chg, v_dep));
    assert!(
        eng.values
            .add_cell_dependency(v_chg, zed_driver::live_patch::ValId(8888))
    );
    let _v_rem = add_cell(&mut eng, &mut rt.heap, s_rem, b"r1", "orphan")?;

    // Structural record for add/drop/reorder migration + Perceus drop of removed field.
    let mut rec_fields = BTreeMap::new();
    rec_fields.insert(
        "keep".to_owned(),
        (FieldTypeTag::Str, rt.heap.alloc_rope_str_owned("survive")?),
    );
    rec_fields.insert(
        "drop_me".to_owned(),
        (FieldTypeTag::Str, rt.heap.alloc_rope_str_owned("freed")?),
    );
    rec_fields.insert(
        "tag".to_owned(),
        (
            FieldTypeTag::Union(BTreeSet::from(["a".to_owned()])),
            OwnedWord::int(1),
        ),
    );
    let rec_id = eng.values.insert_record(LiveRecordValue {
        schema_id: 10,
        fields: rec_fields,
    });

    // Live closures: one upgrades in place (body-only), one drops (capture changed), one drops (removed fn).
    let mut add_cl = |sl, tag, env: Option<&str>| -> Result<u64, Box<dyn Error>> {
        let sig = eng.code.get(sl).ok_or("missing slot")?.sig_hash;
        let ws = match env {
            Some(s) => vec![rt.heap.alloc_rope_str_owned(s)?],
            None => vec![],
        };
        Ok(eng
            .values
            .insert_closure(sl, sig, compute_body_alpha_hash(tag), ws))
    };
    let cl_ok = add_cl(s_cut, b"cap1", Some("env_keep"))?;
    let cl_cap = add_cl(s_chg, b"cap_old", Some("env_drop1"))?;
    let cl_rem = add_cl(s_rem, b"cap_r", Some("env_drop2"))?;
    let _cl_clean = add_cl(s_clean, b"cap_clean", None)?;
    // External retained handles: diffable (patched), non-diffable (released), owner removed (released), clean (untouched).
    for h in [
        h_entry(1, s_chg, b"h1", true),
        h_entry(2, s_chg, b"h2", false),
        h_entry(3, s_rem, b"h3", true),
        h_entry(4, s_clean, b"h4", true),
    ] {
        eng.values.insert_handle(h);
    }

    // Build patch request: edit `cut` (returns identical value -> early cutoff!), edit `chg`, remove `rem`, migrate record.
    let edits = vec![
        (s_cut, make_spec("cut", "->str", b"k2_same_out", vec![])),
        (s_chg, make_spec("chg", "->str", b"g2_new_out", vec![])),
    ];
    let union_ab = FieldTypeTag::Union(BTreeSet::from(["a".to_owned(), "b".to_owned()]));
    let mig_plan = s_plan(
        10,
        11,
        vec![
            s_field("added", FieldTypeTag::Int, Some(77)),
            s_field("keep", FieldTypeTag::Any, None),
            s_field("tag", union_ab, None),
        ],
    );
    let mut new_caps = BTreeMap::new();
    new_caps.insert(s_chg, compute_body_alpha_hash(b"cap_new"));
    let mut new_hdescs = BTreeMap::new();
    new_hdescs.insert(HandleId(1), compute_body_alpha_hash(b"h1_patched"));
    let migs = [(rec_id, mig_plan)];
    let rem_slots = [s_rem];
    let mut req = base_req(&cap, &edits, &rem_slots);
    req.schema_migrations = &migs;
    req.new_capture_layouts = &new_caps;
    req.new_handle_descriptors = &new_hdescs;

    let rep = eng.apply_patch_transaction(
        &mut rt.heap,
        &mut stack,
        &req,
        &|_, s| Some(s.alpha_hash),
        &|slot, _, heap| {
            if slot == s_cut {
                heap.alloc_rope_str_owned("same_out")
                    .map_err(|e| LivePatchError::HeapError(e.to_string()))
            } else {
                heap.alloc_rope_str_owned("updated_out")
                    .map_err(|e| LivePatchError::HeapError(e.to_string()))
            }
        },
    )?;

    assert_eq!(rep.selected_tier, RecoveryTier::Tier0ZeroRewind);
    assert_eq!(rep.values_reused_o1, 2); // `v_clean` + `v_cut_dep` (protected by early cutoff!)
    assert_eq!(rep.values_early_cutoff, 1);
    assert_eq!(rep.closures_upgraded_in_place, 1);
    assert_eq!(rep.closures_stale_dropped, 2);
    assert_eq!(rep.retained_handles_patched, 1);
    assert_eq!(rep.retained_handles_released, 2);
    assert_eq!(
        eng.values.get_cell(v_clean).ok_or("v_clean")?.partition,
        ValuePartition::Clean
    );
    assert_eq!(
        eng.values.get_cell(v_cut).ok_or("v_cut")?.partition,
        ValuePartition::Clean
    );
    assert_eq!(
        eng.values.get_cell(v_dep).ok_or("v_dep")?.partition,
        ValuePartition::Verify
    );
    assert!(eng.values.get_closure(cl_ok).ok_or("cl_ok")?.active);
    assert!(eng.values.get_closure(cl_cap).is_none());
    assert!(eng.values.get_closure(cl_rem).is_none());
    assert!(eng.values.get_handle(HandleId(1)).ok_or("h1")?.active);
    assert!(!eng.values.get_handle(HandleId(2)).ok_or("h2")?.active);
    let rec_after = eng.values.get_record(rec_id).ok_or("rec")?;
    assert_eq!(rec_after.schema_id, 11);
    assert!(rec_after.fields.contains_key("added") && !rec_after.fields.contains_key("drop_me"));

    // Fail-closed incompatible migrations: wrong schema, narrowing, missing/bad default, duplicate, unknown record.
    let mut drep = zed_driver::live_patch::LivePatchReport::new(
        ChangeCheckpoint::BodyOnlyCutoff,
        RecoveryTier::Tier0ZeroRewind,
    );
    let bad_schema = s_plan(99, 12, vec![]);
    let w2_edits = vec![(s_chg, make_spec("chg", "->str", b"g3_wave2", vec![]))];
    let w2_migs = [(rec_id, bad_schema.clone())];
    let mut w2_req = base_req(&cap, &w2_edits, &[]);
    w2_req.schema_migrations = &w2_migs;
    let _ = eng.apply_patch_transaction(
        &mut rt.heap,
        &mut stack,
        &w2_req,
        &|_, s| Some(s.alpha_hash),
        &|_, _, h| {
            h.alloc_rope_str_owned("updated_out")
                .map_err(|e| LivePatchError::HeapError(e.to_string()))
        },
    )?;
    let kf = s_field("keep", FieldTypeTag::Str, None);
    for plan in [
        bad_schema.clone(),
        s_plan(11, 12, vec![s_field("keep", FieldTypeTag::Int, None)]),
        s_plan(11, 12, vec![s_field("new_req", FieldTypeTag::Int, None)]),
        s_plan(11, 12, vec![kf.clone(), kf]),
        s_plan(11, 12, vec![s_field("bad_s", FieldTypeTag::Str, Some(1))]),
    ] {
        let out = eng
            .values
            .migrate_record(&mut rt.heap, rec_id, &plan, &mut drep)?;
        assert!(matches!(out, MigrateOutcome::Incompatible { .. }));
    }
    let bad_id = zed_driver::live_patch::ValId(777);
    let unk = eng
        .values
        .migrate_record(&mut rt.heap, bad_id, &bad_schema, &mut drep);
    assert!(matches!(
        unk,
        Err(LivePatchError::IncompatibleMigration { .. })
    ));

    // Teardown verifies exact zero leaks (`live_objects == 0`, `retired_pages == 0`, `active_handles == 0`).
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_live_patch_4tier_stack_recovery_safepoint_and_fail_closed_guards() -> TestRes {
    let cap = full_cap();
    let mut rt = RtContext::default();
    let mut eng = LivePatchEngine::new();
    assert!(!eng.barrier.poll_safepoint_o1());

    let s_outer = eng
        .code
        .live_add_fn(&cap, make_spec("outer", "->int", b"o1", vec![]))?;
    let s_loop = eng
        .code
        .live_add_fn(&cap, make_spec("loop_fn", "->int", b"l1", vec![]))?;
    let s_inner = eng
        .code
        .live_add_fn(&cap, make_spec("inner", "->int", b"i1", vec![]))?;
    let ep_o = eng.code.get(s_outer).ok_or("o")?.epoch;
    let ep_l = eng.code.get(s_loop).ok_or("l")?.epoch;
    let ep_i = eng.code.get(s_inner).ok_or("i")?.epoch;

    // --- Tier 1: Structural OSR Migration (surviving local kept, removed local Perceus-dropped, new pure added) ---
    let mut stack = LiveStackSnapshot::default();
    let f0 = make_frame(s_outer, compute_body_alpha_hash(b"o1"), ep_o, 3);
    let mut f1 = make_frame(s_loop, compute_body_alpha_hash(b"l1"), ep_l, 10);
    f1.must_consume_handles.insert(HandleId(9));
    let slice_x = compute_body_alpha_hash(b"slice_x");
    let w_x = rt.heap.alloc_rope_str_owned("iter_42_heap_rope_payload")?;
    let w_obs = rt
        .heap
        .alloc_rope_str_owned("drop_on_osr_heap_rope_payload")?;
    f1.live_locals
        .insert("x".into(), lbind(FieldTypeTag::Str, slice_x, w_x));
    f1.live_locals.insert(
        "obsolete".into(),
        lbind(FieldTypeTag::Str, compute_body_alpha_hash(b"obs"), w_obs),
    );
    stack.frames.extend([f0, f1]);

    let cg = CancelGroup::new(3);
    let req_locals = BTreeMap::from([
        (
            "x".into(),
            OsrLocalSpec::Surviving {
                ty: FieldTypeTag::Any,
                slice_hash: slice_x,
            },
        ),
        (
            "bonus".into(),
            OsrLocalSpec::NewPure {
                ty: FieldTypeTag::Int,
                init_val: 5,
                slice_hash: compute_body_alpha_hash(b"slice_bonus"),
            },
        ),
    ]);
    let osr_targets = BTreeMap::from([(
        s_loop,
        osr_spec(14, b"skel_v1", req_locals, BTreeSet::from([HandleId(9)])),
    )]);
    let run_txn = |eng: &mut LivePatchEngine,
                   heap: &mut zed_rt::RtHeap,
                   stack: &mut LiveStackSnapshot,
                   req: &PatchRequest<'_>| {
        eng.apply_patch_transaction(heap, stack, req, &|_, s| Some(s.alpha_hash), &|_, _, _| {
            Ok(OwnedWord::int(0))
        })
    };
    let edits1 = vec![(s_loop, make_spec("loop_fn", "->int", b"l2_osr", vec![]))];
    let groups1 = [&cg];
    let mut req1 = base_req(&cap, &edits1, &[]);
    req1.osr_targets = &osr_targets;
    req1.osr_init = Some(&|_, _, val, _| Ok(OwnedWord::int(val)));
    req1.speculative_groups = &groups1;
    let rep1 = run_txn(&mut eng, &mut rt.heap, &mut stack, &req1)?;
    assert!(
        rep1.selected_tier == RecoveryTier::Tier1StructuralOsr
            && rep1.osr_migrated_frames == 1
            && rep1.cancelled_speculative_lanes == 3
            && cg.root_token().is_cancelled()
            && stack.frames[1].zir_pc == 14
    );
    assert_eq!(stack.frames[1].zir_pc, 14);
    assert!(
        stack.frames[1].live_locals.contains_key("x")
            && stack.frames[1].live_locals.contains_key("bonus")
    );
    assert!(!stack.frames[1].live_locals.contains_key("obsolete"));
    assert_eq!(rt.heap.live_objects(), 1); // Only surviving `iter_42` rope remains live!

    // --- Tier 2: Pure/Transactional Entry Rewind & PortReplayLog Wind-Forward ---
    stack.frames[1].has_uncommitted_txn = true;
    stack.frames[1]
        .entry_args
        .push(rt.heap.alloc_rope_str_owned("entry_arg_kept_heap_rope")?);
    stack.frames[1].port_log_cursor = 1;
    let mut f2 = make_frame(s_inner, compute_body_alpha_hash(b"i1"), ep_i, 7);
    f2.has_uncommitted_txn = true;
    f2.live_locals.insert(
        "tmp".to_owned(),
        lbind(
            FieldTypeTag::Str,
            slice_x,
            rt.heap.alloc_rope_str_owned("unwound_tmp_heap_rope")?,
        ),
    );
    f2.must_consume_handles.insert(HandleId(12));
    stack.frames.push(f2);
    stack.port_log_cursor = 3;

    let replay_log: Vec<PortReplayEntry> = [("clock", 10), ("stdin", 20), ("stdin", 30)]
        .into_iter()
        .map(|(k, v)| PortReplayEntry {
            port_key: k.to_owned(),
            recorded_value: v,
        })
        .collect();
    let edits2 = vec![(s_loop, make_spec("loop_fn", "->int", b"l3_no_osr", vec![]))];
    let mut req2 = base_req(&cap, &edits2, &[]);
    req2.replay_log = &replay_log;
    req2.wind_forward = Some(&|_, entries| Ok(entries.len()));
    let rep2 = run_txn(&mut eng, &mut rt.heap, &mut stack, &req2)?;
    assert_eq!(rep2.selected_tier, RecoveryTier::Tier2PureRewindReplay);
    assert_eq!(rep2.frames_unwound, 2); // `inner` popped + `loop_fn` rewound to entry!
    assert_eq!(rep2.port_replays_served, 2);
    assert_eq!(stack.frames.len(), 2); // outer frame `0` untouched, `loop_fn` reset to PC 0
    assert_eq!(stack.frames[1].zir_pc, 0);
    assert_eq!(stack.frames[1].entry_args.len(), 1);
    assert_eq!(stack.rolled_back_txns, 2);
    assert_eq!(rt.heap.live_objects(), 1); // Only `entry_arg_kept` remains live!

    // Exercise all 4 Tier-1 OSR fail-closed guards (bad skeleton, missing local, wrong slice, stale closure) -> Tier 2 fallback!
    for (idx, bad_osr) in [
        osr_spec(1, b"wrong_skel", BTreeMap::new(), BTreeSet::new()),
        osr_spec(
            1,
            b"skel_v1",
            BTreeMap::from([(
                "missing".to_owned(),
                OsrLocalSpec::Surviving {
                    ty: FieldTypeTag::Int,
                    slice_hash: slice_x,
                },
            )]),
            BTreeSet::new(),
        ),
        osr_spec(
            1,
            b"skel_v1",
            BTreeMap::from([(
                "y".to_owned(),
                OsrLocalSpec::Surviving {
                    ty: FieldTypeTag::Str,
                    slice_hash: slice_x,
                },
            )]),
            BTreeSet::new(),
        ),
    ]
    .into_iter()
    .enumerate()
    {
        if idx == 2 {
            stack.frames[1].live_locals.insert(
                "y".to_owned(),
                lbind(
                    FieldTypeTag::Int,
                    compute_body_alpha_hash(b"bad"),
                    OwnedWord::int(7),
                ),
            );
        }
        let om = BTreeMap::from([(s_loop, bad_osr)]);
        let tag = format!("osr_rej_{idx}");
        let ed = vec![(
            s_loop,
            make_spec("loop_fn", "->int", tag.as_bytes(), vec![]),
        )];
        let mut rq = base_req(&cap, &ed, &[]);
        rq.osr_targets = &om;
        rq.replay_log = &replay_log;
        rq.wind_forward = Some(&|_, entries| Ok(entries.len()));
        assert_eq!(
            run_txn(&mut eng, &mut rt.heap, &mut stack, &rq)?.selected_tier,
            RecoveryTier::Tier2PureRewindReplay
        );
    }
    // Stale-closure / incompatible-schema overlap forces Tier-2 fallback even with matching OSR target!
    let mut f_sc = make_frame(s_inner, compute_body_alpha_hash(b"i1"), ep_i, 2);
    f_sc.active_closures.insert(42);
    f_sc.incompatible_schemas.insert(99);
    let tmp_stack = LiveStackSnapshot {
        frames: vec![f_sc],
        ..LiveStackSnapshot::default()
    };
    assert_eq!(
        find_outermost_overlap(
            &tmp_stack,
            &BTreeSet::new(),
            &BTreeSet::from([42]),
            &BTreeSet::new()
        ),
        Some(0)
    );
    assert_eq!(
        find_outermost_overlap(
            &tmp_stack,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::from([99])
        ),
        Some(0)
    );
    let mut tmp_stack = tmp_stack;
    let mut tmp_rep = zed_driver::live_patch::LivePatchReport::new(
        ChangeCheckpoint::BodyOnlyCutoff,
        RecoveryTier::Tier0ZeroRewind,
    );
    let rctx = zed_driver::live_patch::RecoveryContext {
        changed_slots: &BTreeSet::new(),
        stale_closures: &BTreeSet::from([42]),
        incompatible_schemas: &BTreeSet::new(),
        osr_targets: &osr_targets,
        preserved_idempotent_writes: &EMPTY_IDEMPOTENT_MAP,
        replay_log: &[],
        policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        wind_forward: None,
        osr_init: None,
    };
    assert_eq!(
        zed_driver::live_patch::recover_paused_stack(
            &mut rt.heap,
            &mut eng.code,
            &mut tmp_stack,
            &rctx,
            &mut tmp_rep
        )?,
        RecoveryTier::Tier2PureRewindReplay
    );

    // --- Tier 3 Policy A: Irreversible External Write -> DeferToSafepointBoundary (`0` duplicated I/O!) ---
    stack.frames[1].has_committed_external_write = true;
    let edits3 = vec![(s_loop, make_spec("loop_fn", "->int", b"l4_defer", vec![]))];
    let mut req3 = base_req(&cap, &edits3, &[]);
    req3.replay_log = &replay_log;
    let rep3 = run_txn(&mut eng, &mut rt.heap, &mut stack, &req3)?;
    assert_eq!(rep3.selected_tier, RecoveryTier::Tier3DeferToBoundary);
    assert_eq!(rep3.duplicated_external_writes, 0);
    assert_eq!(rep3.old_versions_retained, 1); // Pinned until deferred frame finishes!
    assert_eq!(rep3.leaked_code_pages, 0);
    assert_eq!(eng.complete_deferred_frames(&mut stack), 1);
    assert_eq!(eng.code.retired_page_count(), 0);

    // --- Tier 3 Policy B: Sandboxed ReplayFromWaveCheckpoint (+ fail-closed when checkpoint missing!) ---
    let mut f2_io = make_frame(s_inner, compute_body_alpha_hash(b"i1"), ep_i, 9);
    f2_io.live_locals.insert(
        "buf".to_owned(),
        LocalBinding {
            ty: FieldTypeTag::Str,
            slice_hash: slice_x,
            value: rt.heap.alloc_rope_str_owned("wave_buf")?,
        },
    );
    stack.frames.push(f2_io);
    stack.port_log_cursor = 3;
    let mem_host = zed_rt::MemoryPortHost::new(PortCaps::deny_all());
    let sandbox = SandboxedReplayHost::from_memory_host(&mem_host);
    let l4_hash = compute_body_alpha_hash(b"l4_defer");
    let edits4 = vec![(s_loop, make_spec("loop_fn", "->int", b"l5_cp_fail", vec![]))];
    let mut req4 = base_req(&cap, &edits4, &[]);
    req4.replay_log = &replay_log;
    req4.effect_policy = IrreversibleEffectPolicy::ReplayFromWaveCheckpoint;
    req4.policy_b_sandbox = Some(&sandbox);
    req4.wind_forward = Some(&|_, e| Ok(e.len()));
    assert!(matches!(
        run_txn(&mut eng, &mut rt.heap, &mut stack, &req4),
        Err(LivePatchError::NoWaveCheckpoint { wave_epoch: 1 })
    ));
    assert_eq!(eng.code.get(s_loop).ok_or("s_loop")?.alpha_hash, l4_hash);
    assert_eq!(eng.code.retired_page_count(), 0);
    let cp = WaveCheckpoint {
        wave_epoch: 1,
        port_log_cursor: 0,
        prior_committed_outputs: 1,
    };
    let edits5 = vec![(s_loop, make_spec("loop_fn", "->int", b"l6_cp_ok", vec![]))];
    let mut req5 = base_req(&cap, &edits5, &[]);
    (req5.replay_log, req5.effect_policy, req5.wave_checkpoint) = (
        &replay_log,
        IrreversibleEffectPolicy::ReplayFromWaveCheckpoint,
        Some(&cp),
    );
    req5.policy_b_sandbox = Some(&sandbox);
    req5.wind_forward = Some(&|_, e| Ok(e.len()));
    let rep5 = run_txn(&mut eng, &mut rt.heap, &mut stack, &req5)?;
    assert!(
        rep5.selected_tier == RecoveryTier::Tier3WaveCheckpoint
            && rep5.duplicated_external_writes == 0
            && rep5.frames_unwound == 2
            && rep5.port_replays_served == 3
    );

    // --- Fast-path Checkpoint 1 AlphaCutoff on apply_patch_transaction + capability/tamper denials ---
    let same_spec = make_spec("loop_fn", "->int", b"l6_cp_ok", vec![]);
    let edits_same = vec![(s_loop, same_spec.clone())];
    let rep_same = run_txn(
        &mut eng,
        &mut rt.heap,
        &mut stack,
        &base_req(&cap, &edits_same, &[]),
    )?;
    assert!(rep_same.checkpoint == ChangeCheckpoint::AlphaCutoff && rep_same.recompiled_count == 0);

    let no_splice = LivePatchCap::new(PortCaps::deny_all(), false);
    assert!(matches!(
        run_txn(
            &mut eng,
            &mut rt.heap,
            &mut stack,
            &base_req(&no_splice, &edits_same, &[])
        ),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    let mut escalated = same_spec.clone();
    escalated.required_caps = PortCaps::stdio().with_clock(true);
    let tiny_cap = LivePatchCap::new(PortCaps::deny_all(), true);
    assert!(matches!(
        eng.code.live_add_fn(&tiny_cap, escalated),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    let mut tampered = same_spec;
    tampered.verified_zir_digest = Digest::ZERO;
    assert!(matches!(
        eng.code.live_add_fn(&cap, tampered),
        Err(LivePatchError::InvalidZir { .. })
    ));
    assert!(matches!(
        eng.code
            .live_add_fn(&cap, make_spec("loop_fn", "->int", b"dup", vec![])),
        Err(LivePatchError::DuplicateSlot { .. })
    ));
    assert!(matches!(
        eng.code.live_remove_fn(&no_splice, s_loop),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    assert!(
        find_outermost_overlap(&stack, &BTreeSet::new(), &BTreeSet::new(), &BTreeSet::new())
            .is_none()
    );

    // Verify FieldTypeTag::Never and shutdown conservation check!
    assert!(
        FieldTypeTag::Never.is_subtype_of(&FieldTypeTag::Int)
            && !FieldTypeTag::Int.is_subtype_of(&FieldTypeTag::Str)
    );
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    // Leak detection check: an unreleased external word triggers IntegrityViolation on shutdown!
    let leaked = rt.heap.alloc_rope_str_owned("untracked_leak_heap_rope")?;
    assert!(matches!(
        eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack),
        Err(LivePatchError::IntegrityViolation { .. })
    ));
    rt.heap.release(leaked)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_live_patch_4way_differential_parity_and_stripped_elf_audit() -> TestRes {
    let cap = full_cap();
    let mut eng = LivePatchEngine::new();
    let v1_src = "scale(x: int) -> int = x * 2 + 1;\nmain() -> int = scale(20);\n";
    let v2_src = "scale(x: int) -> int = x * 3 + 5;\nmain() -> int = scale(20);\n";
    let _ = eng.register_zed_source(&cap, "evolve.zed", v1_src)?;
    let diff = eng.apply_zed_source_edit(&cap, "evolve.zed", v2_src)?;
    assert_eq!(diff.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);
    assert_eq!(diff.changed_slots.len(), 1);
    assert_eq!(eng.code.drain_retired_pages(), 1);
    for sp in extract_zed_module_fn_specs("evolve.zed", v2_src)? {
        let sl = eng.code.slot_by_name(&sp.name).ok_or("missing slot")?;
        let cur = eng.code.get(sl).ok_or("missing slot state")?;
        assert_eq!(cur.alpha_hash, sp.alpha_hash);
        assert_eq!(cur.sig_hash, sp.sig_hash);
    }

    let rep = verify_differential("r9_live_patch_evolved", v2_src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, "int:65");
    assert!(
        rep.kernel_canonical == rep.jit_pre_pe_canonical
            && rep.jit_pre_pe_canonical == rep.jit_post_pe_canonical
            && rep.jit_post_pe_canonical == rep.aot_canonical
            && rep.max_check_executions <= 1
            && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES
    );

    let unit = compile_source(
        "r9_live_patch_evolved.zed",
        v2_src,
        CompileConfig::default(),
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());
    let tmp = TempDirGuard::new("evolved")?;
    let exe = tmp.0.join("r9_live_patch_evolved");
    let mut lcfg = LinkConfig::new(&exe);
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    let sym_recs = extract_elf_symbol_records(&elf_bytes)?;
    assert!(info.debug_bytes == 0 && extract_elf_rpaths(&elf_bytes)?.is_empty());
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
        .chain(sym_recs.iter().map(|s| s.name.as_str()))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "leaked compiler symbol `{sym}`");
        }
    }
    assert!(Command::new(&linked.path).output()?.status.success());
    Ok(())
}
