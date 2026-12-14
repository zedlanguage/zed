//! End-to-end verification suite for `R9-00b/reactive-live-patch` W^X unification:
//! 1. Live native execution -> source edit -> single-function `live_eval::LiveCodeTable`
//!    W^X splice -> immediate native execution in BOTH `SyntaxMode::Legacy` and
//!    `SyntaxMode::DotAssign` (+ 4-way differential parity & stripped `< 1 MB` ELF audit);
//! 2. 24-wave continuous cooperative safepoint endurance hot-swap (`live_objects() == 0`,
//!    zero leaked slots or `JitModule` pages, unchanged sibling keeps exact `WxPageId`);
//! 3. Real 4-tier cooperative safepoint OSR (`Tier0ZeroRewind`, `Tier1StructuralOsr` +
//!    Perceus record/closure reconciliation + real `interpret_source` `NewPure`,
//!    `Tier2PureRewindReplay` + Ch. 5.9 `idempotentWrite` promotion, `Tier3DeferToBoundary`
//!    pinned-old-page completion + `Tier3WaveCheckpoint` sandboxed replay);
//! 4. Fail-closed negative controls (type-broken edit atomic rollback, non-idempotent &
//!    deleted-idempotent writes refusing Tier-2, `@cryptosafe` secret frame isolation,
//!    tombstoned `#fnRemoved` reclamation).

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
    ChangeCheckpoint, Epoch, ExternalWriteRecord, FieldTypeTag, FnSlotId, HandleId,
    IrreversibleEffectPolicy, LiveFrame, LivePatchCap, LivePatchEngine, LivePatchError,
    LiveRecordValue, LiveSourcePatchOptions, LiveStackSnapshot, LocalBinding, OsrLocalSpec,
    OsrTargetSpec, PortReplayEntry, PreservedIdempotentWrites, RecoveryTier, RetainedHandleEntry,
    SandboxedReplayHost, SchemaFieldSpec, SchemaMigratePlan, WaveCheckpoint,
    compute_body_alpha_hash, compute_word_digest,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, inspect_elf64, verify_differential, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{CancelGroup, MemoryPortHost, OwnedWord, PortCaps, RtContext};
use zed_stage::rt_compile::InputTaint;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
static EMPTY_CAPS: BTreeMap<FnSlotId, Digest> = BTreeMap::new();
static EMPTY_HD: BTreeMap<HandleId, Digest> = BTreeMap::new();
static EMPTY_OSR: BTreeMap<FnSlotId, OsrTargetSpec> = BTreeMap::new();
static EMPTY_OSR_SRC: BTreeMap<(FnSlotId, String), String> = BTreeMap::new();
static EMPTY_IDEM: PreservedIdempotentWrites = BTreeMap::new();
static EMPTY_MEMO_ARGS: BTreeMap<Digest, Vec<Value>> = BTreeMap::new();

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_lp_wx_{tag}_{}_{}",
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

fn full_cap() -> LivePatchCap {
    LivePatchCap::new(PortCaps::stdio().with_clock(true), true)
}

fn base_opts(mode: SyntaxMode) -> LiveSourcePatchOptions<'static> {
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

fn mk_frame(
    slot: FnSlotId,
    alpha: Digest,
    epoch: Epoch,
    pc: u32,
    sk: Digest,
    ef: Digest,
) -> LiveFrame {
    LiveFrame {
        fn_slot: slot,
        fn_alpha_hash: alpha,
        pinned_epoch: epoch,
        zir_pc: pc,
        region_skeleton_hash: sk,
        prefix_effects_hash: ef,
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

fn audit_stripped_elf(tag: &str, src: &str, mode: SyntaxMode) -> TestRes {
    let unit =
        compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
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
    let tmp = TempDirGuard::new(tag)?;
    let exe = tmp.0.join(tag);
    let mut lcfg = LinkConfig::new(&exe);
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&bytes)?;
    let recs = extract_elf_symbol_records(&bytes)?;
    assert!(info.debug_bytes == 0 && extract_elf_rpaths(&bytes)?.is_empty());
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
        .chain(recs.iter().map(|s| s.name.as_str()))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "leaked compiler symbol `{sym}`");
        }
    }
    assert!(Command::new(&linked.path).output()?.status.success());
    Ok(())
}

#[test]
fn t01_live_wx_splice_legacy_and_dot_assign_with_4way_parity() -> TestRes {
    let cap = full_cap();

    // --- Part A: SyntaxMode::Legacy ---
    let mut eng = LivePatchEngine::new();
    let leg_v1 = "hot(x: int) -> int = x * 2 + 1;\n\
                  cold(x: int) -> int = x + 100;\n\
                  main() -> int = hot(20) + cold(5);\n";
    let leg_alpha = "// alpha-renamed & spaced\n\
                     hot(val_n: int) -> int =   val_n * 2 + 1;\n\
                     cold(other_n: int) -> int = other_n + 100;\n\
                     main() -> int = hot(20) + cold(5);\n";
    let leg_v2 = "hot(x: int) -> int = x * 5 + 7;\n\
                  cold(x: int) -> int = x + 100;\n\
                  main() -> int = hot(20) + cold(5);\n";

    let slots = eng.register_zed_source_with_mode(&cap, "leg.zed", leg_v1, SyntaxMode::Legacy)?;
    assert_eq!(slots.len(), 3);
    let s_hot = eng.code.slot_by_name("hot").ok_or("hot")?;
    let s_cold = eng.code.slot_by_name("cold").ok_or("cold")?;
    let pid_hot_v1 = eng.code.slot_wx_page_id(s_hot).ok_or("pid_hot_v1")?;
    let pid_cold_v1 = eng.code.slot_wx_page_id(s_cold).ok_or("pid_cold_v1")?;
    assert!(eng.code.is_wx_page_resident(pid_hot_v1));
    assert_eq!(
        eng.invoke_native_slot(s_hot, &[Value::Int(Int::from(20))])?,
        Value::Int(Int::from(41))
    );
    assert_eq!(
        eng.invoke_native_slot(s_cold, &[Value::Int(Int::from(5))])?,
        Value::Int(Int::from(105))
    );

    // Checkpoint 1 (AlphaCutoff): 0 compiles, exact same WxPageIds & epochs!
    let p_alpha =
        eng.apply_zed_source_edit_with_mode(&cap, "leg.zed", leg_alpha, SyntaxMode::Legacy)?;
    assert_eq!(p_alpha.checkpoint, ChangeCheckpoint::AlphaCutoff);
    assert!(p_alpha.changed_slots.is_empty());
    assert_eq!(eng.code.slot_wx_page_id(s_hot), Some(pid_hot_v1));
    assert_eq!(eng.code.slot_wx_page_id(s_cold), Some(pid_cold_v1));
    assert_eq!(eng.code.eval_retired_code_pages(), 0);

    // Checkpoint 2 (BodyOnlyCutoff): ONLY `hot` gets a fresh W^X page; `cold` untouched!
    let p_body =
        eng.apply_zed_source_edit_with_mode(&cap, "leg.zed", leg_v2, SyntaxMode::Legacy)?;
    assert_eq!(p_body.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);
    assert_eq!(p_body.changed_slots.len(), 1);
    let pid_hot_v2 = eng.code.slot_wx_page_id(s_hot).ok_or("pid_hot_v2")?;
    assert_ne!(pid_hot_v2, pid_hot_v1);
    assert_eq!(eng.code.slot_wx_page_id(s_cold), Some(pid_cold_v1));
    assert_eq!(eng.code.get(s_cold).ok_or("cold")?.version, 1);
    assert_eq!(eng.code.eval_retired_code_pages(), 1);
    assert_eq!(eng.code.drain_retired_pages(), 1);
    assert!(!eng.code.is_wx_page_resident(pid_hot_v1));
    assert!(eng.code.is_wx_page_resident(pid_hot_v2));
    assert_eq!(eng.code.eval_retired_code_pages(), 0);
    // Immediate native execution runs newly spliced v2 machine code!
    assert_eq!(
        eng.invoke_native_slot(s_hot, &[Value::Int(Int::from(20))])?,
        Value::Int(Int::from(107))
    );

    let rep_leg = verify_differential("r9_lp_wx_leg", leg_v2, &OracleConfig::default())?;
    assert_eq!(rep_leg.kernel_canonical, "int:212");
    assert_eq!(rep_leg.jit_pre_pe_canonical, "int:212");
    assert_eq!(rep_leg.jit_post_pe_canonical, "int:212");
    assert_eq!(rep_leg.aot_canonical, "int:212");
    audit_stripped_elf("r9_lp_wx_leg", leg_v2, SyntaxMode::Legacy)?;

    // --- Part B: SyntaxMode::DotAssign ---
    let mut dot_eng = LivePatchEngine::new();
    let dot_v1 = "calc(x: int) -> int {\n    t = x * 3;\n    t + 2\n}\n\
                  stay(k: int) -> int {\n    b = k + 9;\n    b * 2\n}\n\
                  main() -> int {\n    a = calc(10);\n    b = stay(4);\n    a + b\n}\n";
    let dot_v2 = "calc(x: int) -> int {\n    t = x * 6;\n    t + 4\n}\n\
                  stay(k: int) -> int {\n    b = k + 9;\n    b * 2\n}\n\
                  main() -> int {\n    a = calc(10);\n    b = stay(4);\n    a + b\n}\n";
    let _ =
        dot_eng.register_zed_source_with_mode(&cap, "dot.zed", dot_v1, SyntaxMode::DotAssign)?;
    let s_calc = dot_eng.code.slot_by_name("calc").ok_or("calc")?;
    let s_stay = dot_eng.code.slot_by_name("stay").ok_or("stay")?;
    let pid_calc_v1 = dot_eng.code.slot_wx_page_id(s_calc).ok_or("calc_v1")?;
    let pid_stay_v1 = dot_eng.code.slot_wx_page_id(s_stay).ok_or("stay_v1")?;
    assert_eq!(
        dot_eng.invoke_native_slot(s_calc, &[Value::Int(Int::from(10))])?,
        Value::Int(Int::from(32))
    );
    let dp =
        dot_eng.apply_zed_source_edit_with_mode(&cap, "dot.zed", dot_v2, SyntaxMode::DotAssign)?;
    assert_eq!(dp.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);
    assert_eq!(dp.changed_slots.len(), 1);
    assert_eq!(dot_eng.code.slot_wx_page_id(s_stay), Some(pid_stay_v1));
    assert_eq!(dot_eng.code.drain_retired_pages(), 1);
    assert!(!dot_eng.code.is_wx_page_resident(pid_calc_v1));
    assert_eq!(
        dot_eng.invoke_native_slot(s_calc, &[Value::Int(Int::from(10))])?,
        Value::Int(Int::from(64))
    );

    let rep_dot = verify_differential_with_mode(
        "r9_lp_wx_dot",
        dot_v2,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep_dot.kernel_canonical, "int:90");
    assert_eq!(rep_dot.jit_pre_pe_canonical, "int:90");
    assert_eq!(rep_dot.jit_post_pe_canonical, "int:90");
    assert_eq!(rep_dot.aot_canonical, "int:90");
    audit_stripped_elf("r9_lp_wx_dot", dot_v2, SyntaxMode::DotAssign)?;
    Ok(())
}

#[test]
fn t02_24_wave_continuous_endurance_hot_swap_zero_leaks() -> TestRes {
    let cap = full_cap();
    let mut eng = LivePatchEngine::new();
    let mut rt = RtContext::default();
    let mut stack = LiveStackSnapshot::default();
    let init_src = "step(s: int) -> int = s + 1;\n\
                    keep(x: int) -> int = x * 7;\n";
    let _ = eng.register_zed_source(&cap, "waves.zed", init_src)?;
    let s_step = eng.code.slot_by_name("step").ok_or("step")?;
    let s_keep = eng.code.slot_by_name("keep").ok_or("keep")?;
    let keep_pid = eng.code.slot_wx_page_id(s_keep).ok_or("keep_pid")?;
    let mut retired_pids = Vec::new();
    let mut expected: i64 = 10;
    let mut delta: i64 = 1;

    let final_word = eng.run_cooperative_waves(
        &mut rt,
        s_step,
        OwnedWord::int(10),
        24,
        |wave, e, ctx, _st| {
            if wave > 0 && wave % 4 == 0 {
                let old_pid = e.code.slot_wx_page_id(s_step).ok_or_else(|| {
                    LivePatchError::IntegrityViolation {
                        reason: "missing step WxPageId".to_owned(),
                    }
                })?;
                delta = (wave as i64) + 2;
                let next_src = format!(
                    "step(s: int) -> int = s + {delta};\n\
                 keep(x: int) -> int = x * 7;\n"
                );
                let plan = e.apply_zed_source_edit(&cap, "waves.zed", &next_src)?;
                assert_eq!(plan.checkpoint, ChangeCheckpoint::BodyOnlyCutoff);
                assert_eq!(plan.changed_slots.len(), 1);
                assert_eq!(e.code.drain_retired_pages(), 1);
                assert!(!e.code.is_wx_page_resident(old_pid));
                assert_eq!(e.code.eval_retired_code_pages(), 0);
                retired_pids.push(old_pid);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            expected += delta;
            Ok(())
        },
    )?;
    assert_eq!(final_word.as_int(), Some(expected));
    rt.heap.release(final_word)?;
    // Unchanged `keep` kept its EXACT original W^X page and version == 1 across all 24 waves!
    assert_eq!(eng.code.slot_wx_page_id(s_keep), Some(keep_pid));
    assert_eq!(eng.code.get(s_keep).ok_or("keep")?.version, 1);
    assert_eq!(retired_pids.len(), 5);
    assert_eq!(eng.code.eval_reclaimed_code_pages(), 5);
    for pid in retired_pids {
        assert!(!eng.code.is_wx_page_resident(pid));
    }
    assert_eq!(
        eng.invoke_native_slot(s_keep, &[Value::Int(Int::from(6))])?,
        Value::Int(Int::from(42))
    );
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn t03_tier0_and_tier1_osr_perceus_reconcile_schema_and_closures() -> TestRes {
    let cap = full_cap();
    let mut eng = LivePatchEngine::new();
    let mut rt = RtContext::default();
    let mut stack = LiveStackSnapshot::default();

    // --- Tier 0: native ReconcileState (Clean O(1), Early-Cutoff, Dirty re-eval) ---
    let t0_v1 = "clean_fn(x: int) -> int = x + 10;\n\
                 equiv_fn(x: int) -> int = x + x;\n\
                 dirty_fn(x: int) -> int = x * 2;\n";
    let t0_v2 = "clean_fn(x: int) -> int = x + 10;\n\
                 equiv_fn(x: int) -> int = x * 2;\n\
                 dirty_fn(x: int) -> int = x * 5 + 1;\n";
    let _ = eng.register_zed_source(&cap, "t0.zed", t0_v1)?;
    let s_clean = eng.code.slot_by_name("clean_fn").ok_or("clean")?;
    let s_equiv = eng.code.slot_by_name("equiv_fn").ok_or("equiv")?;
    let s_dirty = eng.code.slot_by_name("dirty_fn").ok_or("dirty")?;
    let arg_d = compute_body_alpha_hash(b"arg_7");
    let memo_args = BTreeMap::from([(arg_d, vec![Value::Int(Int::from(7))])]);

    let w_clean = rt.heap.alloc_rope_str_owned("clean_stays_o1_heap")?;
    let _c_clean = eng.values.insert_memo_cell(
        &rt.heap,
        s_clean,
        eng.code.get(s_clean).ok_or("c")?.alpha_hash,
        arg_d,
        w_clean,
    )?;
    let _c_equiv = eng.values.insert_memo_cell(
        &rt.heap,
        s_equiv,
        eng.code.get(s_equiv).ok_or("e")?.alpha_hash,
        arg_d,
        OwnedWord::int(14),
    )?;
    let c_dirty = eng.values.insert_memo_cell(
        &rt.heap,
        s_dirty,
        eng.code.get(s_dirty).ok_or("d")?.alpha_hash,
        arg_d,
        OwnedWord::int(14),
    )?;
    let cancel_grp = CancelGroup::new(2);
    let mut t0_opts = base_opts(SyntaxMode::Legacy);
    t0_opts.memo_eval_args = &memo_args;
    let cancel_groups = [&cancel_grp];
    t0_opts.speculative_groups = &cancel_groups;
    t0_opts.resume_slot = Some(s_dirty);
    let r_args = [Value::Int(Int::from(7))];
    t0_opts.resume_args = &r_args;

    let out0 =
        eng.apply_source_patch_and_resume(&mut rt, &mut stack, &cap, "t0.zed", t0_v2, &t0_opts)?;
    assert_eq!(out0.report.selected_tier, RecoveryTier::Tier0ZeroRewind);
    assert_eq!(out0.report.values_reused_o1, 1);
    assert_eq!(out0.report.values_early_cutoff, 1);
    assert_eq!(out0.report.values_migrated, 1);
    assert_eq!(out0.report.cancelled_speculative_lanes, 2);
    assert_eq!(out0.resumed_output, Some(Value::Int(Int::from(36))));
    assert_eq!(
        eng.values
            .get_cell(c_dirty)
            .ok_or("c_dirty")?
            .value
            .as_int(),
        Some(36)
    );
    assert_eq!(eng.code.eval_retired_code_pages(), 0);

    // --- Tier 1 Structural OSR + Real Perceus Record Migration + Real `interpret_source` NewPure ---
    let mut osr_eng = LivePatchEngine::new();
    let osr_v1 = "cont(acc: int, bonus: int) -> int = acc + bonus;\n\
                  eval_rec(r: { x: int, legacy: Utf8String }) -> int = r.x * 2;\n";
    let osr_v2 = "cont(acc: int, bonus: int) -> int = acc * 3 + bonus;\n\
                  eval_rec(r: { x: int, scale: int }) -> int = r.x * r.scale + 5;\n";
    let _ = osr_eng.register_zed_source(&cap, "osr.zed", osr_v1)?;
    let s_cont = osr_eng.code.slot_by_name("cont").ok_or("cont")?;
    let s_rec = osr_eng.code.slot_by_name("eval_rec").ok_or("eval_rec")?;
    let sk = compute_body_alpha_hash(b"theta_loop_1");
    let ef = compute_body_alpha_hash(b"pure_prefix");
    let sl_acc = compute_body_alpha_hash(b"slice_acc");
    let sl_bonus = compute_body_alpha_hash(b"slice_bonus");

    // Live structural record owning a Perceus-counted Rope field `legacy` to be dropped!
    let legacy_rope = rt.heap.alloc_rope_str_owned("obsolete_field_drop")?;
    let rec_id = osr_eng.values.insert_record(LiveRecordValue {
        schema_id: 1,
        fields: BTreeMap::from([
            ("x".to_owned(), (FieldTypeTag::Int, OwnedWord::int(21))),
            ("legacy".to_owned(), (FieldTypeTag::Str, legacy_rope)),
        ]),
    });
    // Live closure on `cont` (body-only change -> upgrades in place with 0 capture RC churn!).
    let cap_rope = rt.heap.alloc_rope_str_owned("closure_env_kept")?;
    let cl_sig = osr_eng.code.get(s_cont).ok_or("cont")?.sig_hash;
    let cl_id = osr_eng
        .values
        .insert_closure(s_cont, cl_sig, sl_acc, vec![cap_rope]);
    // Retained handle bound to `eval_rec` (diffable -> patched in place!).
    let hid = HandleId(77);
    osr_eng.code.add_retained_port_dep(s_rec, hid)?;
    osr_eng.values.insert_handle(RetainedHandleEntry {
        handle_id: hid,
        owner_slot: s_rec,
        descriptor_digest: sl_acc,
        diffable: true,
        active: true,
    });

    // Active paused frame on `cont` holding surviving `acc = 40` + obsolete Rope local `dead_tmp`!
    let dead_tmp = rt.heap.alloc_rope_str_owned("drop_at_osr_heap_rope")?;
    let mut osr_stack = LiveStackSnapshot::default();
    let mut f_cont = mk_frame(
        s_cont,
        osr_eng.code.get(s_cont).ok_or("c")?.alpha_hash,
        osr_eng.code.get(s_cont).ok_or("c")?.epoch,
        10,
        sk,
        ef,
    );
    f_cont.live_locals.insert(
        "acc".to_owned(),
        LocalBinding {
            ty: FieldTypeTag::Int,
            slice_hash: sl_acc,
            value: OwnedWord::int(40),
        },
    );
    f_cont.live_locals.insert(
        "dead_tmp".to_owned(),
        LocalBinding {
            ty: FieldTypeTag::Str,
            slice_hash: ef,
            value: dead_tmp,
        },
    );
    osr_stack.frames.push(f_cont);

    let live_before_osr = rt.heap.live_objects(); // clean_stays_o1 + legacy_rope + cap_rope + dead_tmp = 4
    let mig_plan = SchemaMigratePlan {
        old_schema_id: 1,
        new_schema_id: 2,
        target_fields: vec![
            SchemaFieldSpec {
                name: "x".to_owned(),
                ty: FieldTypeTag::Int,
                default_int: None,
            },
            SchemaFieldSpec {
                name: "scale".to_owned(),
                ty: FieldTypeTag::Int,
                default_int: Some(4),
            },
        ],
    };
    let migs = [(rec_id, mig_plan)];
    let new_hds = BTreeMap::from([(hid, sl_bonus)]);
    let osr_targets = BTreeMap::from([(
        s_cont,
        OsrTargetSpec {
            new_pc: 12,
            region_skeleton_hash: sk,
            prefix_effects_hash: ef,
            required_locals: BTreeMap::from([
                (
                    "acc".to_owned(),
                    OsrLocalSpec::Surviving {
                        ty: FieldTypeTag::Int,
                        slice_hash: sl_acc,
                    },
                ),
                (
                    "bonus".to_owned(),
                    OsrLocalSpec::NewPure {
                        ty: FieldTypeTag::Int,
                        init_val: 0,
                        slice_hash: sl_bonus,
                    },
                ),
            ]),
            expected_handles: BTreeSet::new(),
        },
    )]);
    // Real Zed expression evaluated by `live_eval::interpret_source` for `NewPure` local `bonus`!
    let osr_srcs = BTreeMap::from([(
        (s_cont, "bonus".to_owned()),
        "main() -> int = 3 * 4 + 1;".to_owned(),
    )]);
    let mut t1_opts = base_opts(SyntaxMode::Legacy);
    t1_opts.schema_migrations = &migs;
    t1_opts.new_handle_descriptors = &new_hds;
    t1_opts.osr_targets = &osr_targets;
    t1_opts.osr_init_sources = &osr_srcs;
    t1_opts.osr_resume_locals = &["acc", "bonus"];

    let out1 = osr_eng.apply_source_patch_and_resume(
        &mut rt,
        &mut osr_stack,
        &cap,
        "osr.zed",
        osr_v2,
        &t1_opts,
    )?;
    assert_eq!(out1.report.selected_tier, RecoveryTier::Tier1StructuralOsr);
    assert_eq!(out1.report.osr_migrated_frames, 1);
    assert_eq!(out1.report.closures_upgraded_in_place, 1);
    assert_eq!(out1.report.retained_handles_patched, 1);
    assert_eq!(
        osr_eng.values.get_closure(cl_id).map(|c| c.active),
        Some(true)
    );
    // Resumed native `cont(40, 13) = 40 * 3 + 13 = 133`!
    assert_eq!(out1.resumed_output, Some(Value::Int(Int::from(133))));
    // Both `legacy_rope` AND `dead_tmp` were dropped via Perceus RC (`live_objects` decreased by 2)!
    assert_eq!(rt.heap.live_objects(), live_before_osr - 2);

    // Pack migrated `LiveRecordValue` (`{ x: 21, scale: 4 }`) and execute native `eval_rec` v2!
    let mut rec_opts = base_opts(SyntaxMode::Legacy);
    rec_opts.resume_slot = Some(s_rec);
    rec_opts.resume_record_id = Some(rec_id);
    let out_rec = osr_eng.apply_source_patch_and_resume(
        &mut rt,
        &mut osr_stack,
        &cap,
        "osr.zed",
        osr_v2,
        &rec_opts,
    )?;
    assert_eq!(
        out_rec.resumed_output,
        Some(Value::Int(Int::from(21 * 4 + 5)))
    );

    // Incompatible schema + stale closure escalate cleanly out of Tier 1 into Tier 2 rewind!
    osr_stack.frames[0].entry_args = vec![OwnedWord::int(5), OwnedWord::int(2)];
    osr_stack.frames[0].active_closures.insert(cl_id);
    let new_cap_layout = BTreeMap::from([(s_cont, compute_body_alpha_hash(b"new_cap_v2"))]);
    let bad_mig = [(
        rec_id,
        SchemaMigratePlan {
            old_schema_id: 2,
            new_schema_id: 3,
            target_fields: vec![SchemaFieldSpec {
                name: "x".to_owned(),
                ty: FieldTypeTag::Str,
                default_int: None,
            }],
        },
    )];
    let osr_v3 = "cont(acc: int, bonus: int) -> int = acc * 10 + bonus;\n\
                  eval_rec(r: { x: int, scale: int }) -> int = r.x * r.scale + 5;\n";
    let mut esc_opts = base_opts(SyntaxMode::Legacy);
    esc_opts.schema_migrations = &bad_mig;
    esc_opts.new_capture_layouts = &new_cap_layout;
    esc_opts.osr_targets = &osr_targets;
    let out_esc = osr_eng.apply_source_patch_and_resume(
        &mut rt,
        &mut osr_stack,
        &cap,
        "osr.zed",
        osr_v3,
        &esc_opts,
    )?;
    assert_eq!(
        out_esc.report.selected_tier,
        RecoveryTier::Tier2PureRewindReplay
    );
    assert_eq!(out_esc.report.closures_stale_dropped, 1);
    assert_eq!(out_esc.resumed_output, Some(Value::Int(Int::from(52))));

    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    osr_eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut osr_stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn t04_tier2_idempotent_promotion_and_tier3_policy_a_b_drain_resume() -> TestRes {
    let cap = full_cap();
    let mut eng = LivePatchEngine::new();
    let mut rt = RtContext::default();
    let v1 = "sync_op(x: int) -> int = x * 2 + 1;\n";
    let v2 = "sync_op(x: int) -> int = x * 4 + 3;\n";
    let v3 = "sync_op(x: int) -> int = x * 10 + 7;\n";
    let v4 = "sync_op(x: int) -> int = x * 100 + 9;\n";
    let _ = eng.register_zed_source(&cap, "io.zed", v1)?;
    let s_op = eng.code.slot_by_name("sync_op").ok_or("sync_op")?;
    let sk = compute_body_alpha_hash(b"io_sk");
    let ef = compute_body_alpha_hash(b"io_ef");
    let kv_arg = compute_body_alpha_hash(b"kv_key_1");

    // --- Part A: Ch. 5.9 `idempotentWrite` Tier-2 Promotion + Real Native Wind-Forward ---
    let mut st = LiveStackSnapshot::default();
    let mut f = mk_frame(
        s_op,
        eng.code.get(s_op).ok_or("s_op")?.alpha_hash,
        eng.code.get(s_op).ok_or("s_op")?.epoch,
        5,
        sk,
        ef,
    );
    f.entry_args = vec![OwnedWord::int(6)];
    f.has_uncommitted_txn = true;
    f.live_locals.insert(
        "scratch".to_owned(),
        LocalBinding {
            ty: FieldTypeTag::Str,
            slice_hash: ef,
            value: rt.heap.alloc_rope_str_owned("rewind_drop")?,
        },
    );
    f.committed_external_writes = vec![
        ExternalWriteRecord {
            port_op: "kv.put".to_owned(),
            arg_digest: kv_arg,
            idempotent_write: true,
        },
        ExternalWriteRecord {
            port_op: "ResourceSpec::close".to_owned(),
            arg_digest: ef,
            idempotent_write: true,
        },
    ];
    st.frames.push(f);
    st.port_log_cursor = 2;
    let replay = [
        PortReplayEntry {
            port_key: "clock".to_owned(),
            recorded_value: 100,
        },
        PortReplayEntry {
            port_key: "kv.get".to_owned(),
            recorded_value: 42,
        },
    ];
    let preserved: PreservedIdempotentWrites = BTreeMap::from([(
        s_op,
        BTreeSet::from([
            ("kv.put".to_owned(), kv_arg),
            ("ResourceSpec::close".to_owned(), ef),
        ]),
    )]);
    let mut idem_opts = base_opts(SyntaxMode::Legacy);
    idem_opts.preserved_idempotent_writes = &preserved;
    idem_opts.replay_log = &replay;

    let out_t2 =
        eng.apply_source_patch_and_resume(&mut rt, &mut st, &cap, "io.zed", v2, &idem_opts)?;
    assert_eq!(
        out_t2.report.selected_tier,
        RecoveryTier::Tier2PureRewindReplay
    );
    assert_eq!(out_t2.report.idempotent_tier2_promotions, 1);
    assert_eq!(out_t2.report.duplicated_external_writes, 0);
    assert_eq!(out_t2.report.port_replays_served, 2);
    assert_eq!(st.rolled_back_txns, 1);
    assert_eq!(
        out_t2.resumed_output,
        Some(Value::Int(Int::from(6 * 4 + 3)))
    );
    assert_eq!(rt.heap.live_objects(), 0);

    // --- Part B: Non-Idempotent Write Refuses Tier-2 -> Tier-3 Policy-A Pinned Drain & Resume ---
    let pid_v2 = eng.code.slot_wx_page_id(s_op).ok_or("pid_v2")?;
    st.frames[0].committed_external_writes = vec![ExternalWriteRecord {
        port_op: "log.append".to_owned(),
        arg_digest: kv_arg,
        idempotent_write: false,
    }];
    let out_t3a =
        eng.apply_source_patch_and_resume(&mut rt, &mut st, &cap, "io.zed", v3, &idem_opts)?;
    assert_eq!(
        out_t3a.report.selected_tier,
        RecoveryTier::Tier3DeferToBoundary
    );
    assert_eq!(out_t3a.report.idempotent_tier2_promotions, 0);
    assert_eq!(out_t3a.report.duplicated_external_writes, 0);
    assert_eq!(out_t3a.deferred_pinned_pages, vec![(s_op, pid_v2)]);
    assert_eq!(eng.code.eval_retired_code_pages(), 1);
    assert!(eng.code.is_wx_page_resident(pid_v2));

    // New callers IMMEDIATELY run v3 natively while deferred frame finishes pinned v2!
    assert_eq!(
        eng.invoke_native_slot(s_op, &[Value::Int(Int::from(6))])?,
        Value::Int(Int::from(6 * 10 + 7))
    );
    let (old_val, reclaimed) =
        eng.finish_deferred_frame_native(&mut st, pid_v2, &[Value::Int(Int::from(6))])?;
    assert_eq!(old_val, Value::Int(Int::from(6 * 4 + 3)));
    assert_eq!(reclaimed, 1);
    assert!(!eng.code.is_wx_page_resident(pid_v2));
    assert_eq!(eng.code.eval_retired_code_pages(), 0);
    // Calling reclaimed old WxPageId now fails closed!
    assert!(
        eng.code
            .invoke_pinned_wx_page(pid_v2, &[Value::Int(Int::from(6))])
            .is_err()
    );

    // Deleted idempotent write (1 -> 0 violation) ALSO refuses Tier-2!
    let pid_v3 = eng.code.slot_wx_page_id(s_op).ok_or("pid_v3")?;
    st.frames[0].pinned_epoch = eng.code.get(s_op).ok_or("s_op")?.epoch;
    st.frames[0].committed_external_writes = vec![ExternalWriteRecord {
        port_op: "kv.put".to_owned(),
        arg_digest: kv_arg,
        idempotent_write: true,
    }];
    let mut del_opts = base_opts(SyntaxMode::Legacy);
    del_opts.replay_log = &replay;
    let out_del =
        eng.apply_source_patch_and_resume(&mut rt, &mut st, &cap, "io.zed", v4, &del_opts)?;
    assert_eq!(
        out_del.report.selected_tier,
        RecoveryTier::Tier3DeferToBoundary
    );
    assert_eq!(out_del.report.idempotent_tier2_promotions, 0);
    let (v3_old, rec3) =
        eng.finish_deferred_frame_native(&mut st, pid_v3, &[Value::Int(Int::from(6))])?;
    assert_eq!(v3_old, Value::Int(Int::from(67)));
    assert_eq!(rec3, 1);

    // --- Part C: Tier-3 Policy-B Sandboxed Wave Checkpoint Replay ---
    let mem_host = MemoryPortHost::new(PortCaps::deny_all());
    let sandbox = SandboxedReplayHost::from_memory_host(&mem_host);
    let cp = WaveCheckpoint {
        wave_epoch: 1,
        port_log_cursor: 0,
        prior_committed_outputs: 1,
    };
    st.frames[0].pinned_epoch = eng.code.get(s_op).ok_or("s_op")?.epoch;
    st.frames[0].has_committed_external_write = true;
    st.port_log_cursor = 2;
    let v5 = "sync_op(x: int) -> int = x * 3 + 11;\n";
    let mut t3b_opts = base_opts(SyntaxMode::Legacy);
    t3b_opts.effect_policy = IrreversibleEffectPolicy::ReplayFromWaveCheckpoint;
    t3b_opts.wave_checkpoint = Some(&cp);
    t3b_opts.policy_b_sandbox = Some(&sandbox);
    t3b_opts.replay_log = &replay;
    let out_t3b =
        eng.apply_source_patch_and_resume(&mut rt, &mut st, &cap, "io.zed", v5, &t3b_opts)?;
    assert_eq!(
        out_t3b.report.selected_tier,
        RecoveryTier::Tier3WaveCheckpoint
    );
    assert_eq!(out_t3b.report.duplicated_external_writes, 0);
    assert_eq!(out_t3b.report.port_replays_served, 2);
    assert_eq!(
        out_t3b.resumed_output,
        Some(Value::Int(Int::from(6 * 3 + 11)))
    );

    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut st)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn t05_fail_closed_type_broken_edit_cryptosafe_isolation_and_removal() -> TestRes {
    let cap = full_cap();
    let mut eng = LivePatchEngine::new();
    let mut rt = RtContext::default();
    let mut stack = LiveStackSnapshot::default();
    let ok_v1 = "calc(x: int) -> int = x * 3 + 2;\n\
                 aux(y: int) -> int = y + 1;\n";
    let _ = eng.register_zed_source(&cap, "safe.zed", ok_v1)?;
    let s_calc = eng.code.slot_by_name("calc").ok_or("calc")?;
    let s_aux = eng.code.slot_by_name("aux").ok_or("aux")?;
    let pid_v1 = eng.code.slot_wx_page_id(s_calc).ok_or("pid_v1")?;

    // 1. Type-broken & syntax-broken edits leave live W^X code 100% atomic & intact!
    let type_broken = "calc(x: int) -> int = x + \"not_an_int\";\n\
                       aux(y: int) -> int = y + 1;\n";
    let opts = base_opts(SyntaxMode::Legacy);
    assert!(matches!(
        eng.apply_source_patch_and_resume(
            &mut rt,
            &mut stack,
            &cap,
            "safe.zed",
            type_broken,
            &opts
        ),
        Err(LivePatchError::CompileError(_))
    ));
    assert!(matches!(
        eng.apply_zed_source_edit(&cap, "safe.zed", "calc( -> ???"),
        Err(LivePatchError::CompileError(_))
    ));
    assert_eq!(eng.code.slot_wx_page_id(s_calc), Some(pid_v1));
    assert_eq!(eng.code.get(s_calc).ok_or("calc")?.version, 1);
    assert_eq!(eng.code.eval_retired_code_pages(), 0);
    assert_eq!(
        eng.invoke_native_slot(s_calc, &[Value::Int(Int::from(9))])?,
        Value::Int(Int::from(29))
    );

    // 2. Dynamic removal via `removed_names` tombstones `aux`, drops its memo cell, reclaims W^X page!
    let aux_pid = eng.code.slot_wx_page_id(s_aux).ok_or("aux_pid")?;
    let aux_w = rt.heap.alloc_rope_str_owned("drop_on_remove")?;
    let _ = eng.values.insert_memo_cell(
        &rt.heap,
        s_aux,
        eng.code.get(s_aux).ok_or("aux")?.alpha_hash,
        compute_word_digest(&rt.heap, &OwnedWord::int(1))?,
        aux_w,
    )?;
    let mut rem_opts = base_opts(SyntaxMode::Legacy);
    rem_opts.removed_names = &["aux"];
    let out_rem = eng.apply_source_patch_and_resume(
        &mut rt,
        &mut stack,
        &cap,
        "safe.zed",
        "calc(x: int) -> int = x * 3 + 2;\n",
        &rem_opts,
    )?;
    assert_eq!(out_rem.report.values_dropped_perceus, 1);
    assert!(!eng.code.is_wx_page_resident(aux_pid));
    assert!(matches!(
        eng.invoke_native_slot(s_aux, &[Value::Int(Int::from(1))]),
        Err(LivePatchError::FunctionRemoved(id)) if id == s_aux
    ));

    // 3. `@cryptosafe` / `#secret` isolation across register, active frame, and clean native splice!
    let secret_cap = full_cap().with_secret_access(true);
    let untrusted_cap = full_cap()
        .with_secret_access(true)
        .with_source_taint(InputTaint::Untrusted);
    let cs_v1 = "@cryptosafe\nkey_mix(a: int, b: int) -> int = bitXor(a, b) + 11;\n";
    let cs_v2 = "@cryptosafe\nkey_mix(a: int, b: int) -> int = bitXor(a, b) + 29;\n";
    let mut sec_eng = LivePatchEngine::new();
    assert!(matches!(
        sec_eng.register_zed_source(&cap, "sec.zed", cs_v1),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    assert!(matches!(
        sec_eng.register_zed_source(&untrusted_cap, "sec.zed", cs_v1),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    let _ = sec_eng.register_zed_source(&secret_cap, "sec.zed", cs_v1)?;
    let s_key = sec_eng.code.slot_by_name("key_mix").ok_or("key_mix")?;
    let pid_k1 = sec_eng.code.slot_wx_page_id(s_key).ok_or("pid_k1")?;
    assert_eq!(
        sec_eng.invoke_native_slot(
            s_key,
            &[Value::Int(Int::from(12)), Value::Int(Int::from(5))]
        )?,
        Value::Int(Int::from((12 ^ 5) + 11))
    );

    let mut sec_stack = LiveStackSnapshot::default();
    let sk = compute_body_alpha_hash(b"cs_sk");
    let mut sf = mk_frame(
        s_key,
        sec_eng.code.get(s_key).ok_or("k")?.alpha_hash,
        sec_eng.code.get(s_key).ok_or("k")?.epoch,
        3,
        sk,
        sk,
    );
    sf.entry_args = vec![OwnedWord::int(12), OwnedWord::int(5)];
    sec_stack.frames.push(sf);

    // Untrusted & non-secret caps are rejected on active secret frame leaving v1 intact!
    assert!(matches!(
        sec_eng.apply_source_patch_and_resume(
            &mut rt,
            &mut sec_stack,
            &untrusted_cap,
            "sec.zed",
            cs_v2,
            &opts
        ),
        Err(LivePatchError::CapabilityDenied { .. })
    ));
    assert_eq!(sec_eng.code.slot_wx_page_id(s_key), Some(pid_k1));

    // Clean secret cap splices v2 natively, reclaims v1 W^X page, resumes strictly natively!
    let out_cs = sec_eng.apply_source_patch_and_resume(
        &mut rt,
        &mut sec_stack,
        &secret_cap,
        "sec.zed",
        cs_v2,
        &opts,
    )?;
    assert_eq!(
        out_cs.report.selected_tier,
        RecoveryTier::Tier2PureRewindReplay
    );
    assert_eq!(
        out_cs.resumed_output,
        Some(Value::Int(Int::from((12 ^ 5) + 29)))
    );
    assert!(!sec_eng.code.is_wx_page_resident(pid_k1));
    assert_eq!(sec_eng.code.eval_retired_code_pages(), 0);

    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    sec_eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut sec_stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
