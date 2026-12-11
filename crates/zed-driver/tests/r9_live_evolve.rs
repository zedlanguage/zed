//! End-to-end verification suite for unified live binary evolution (`design/05-08`, `design/05-09`):
//! Bridges Rust `zed_driver::live_eval` + `zed_driver::live_patch` and pure-Zed
//! `zed/tooling/live_evolve.zed` + `zed/tooling/live_evolve/recovery.zed` across 4-way `< 1 MB`
//! stripped ELF parity, 6-way + `ZEDLIVE` envelope parity, 24-wave endurance, 4-tier + Ch. 5.9
//! `idempotentWrite`, security, P16 regressions, and strict RFC-8259 JSON.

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
    ChangeCheckpoint, CodeTier, Epoch, ExternalWriteRecord, FieldTypeTag, FnPatchSpec,
    FnSlotId as PatchSlotId, HandleId, IrreversibleEffectPolicy, LiveFrame,
    LivePatchCap as PatchCap, LivePatchEngine, LivePatchError, LivePatchReport, LiveStackSnapshot,
    LocalBinding, OsrLocalSpec, OsrTargetSpec, PatchRequest, PortReplayEntry,
    PreservedIdempotentWrites, RecoveryTier, RetainedHandleEntry, SandboxedReplayHost,
    WaveCheckpoint, compute_body_alpha_hash, compute_sig_hash,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, EvalCap, ExecutionTier, FnSlotId, LiveCodeTable,
    LiveEvalError, LivePatchCap, LiveTableConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    ReactivityProfile, RunConfig, compile_source_to_native, compile_source_to_zir,
    compile_source_with_mode, compile_zir_to_native, format_source_with_mode, inspect_elf64,
    interpret_source, interpret_zir, run_jit, run_native_handle, run_native_handle_i64_zero_alloc,
    values_bit_identical, verify_differential_with_mode, verify_zir_binary,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, PortCaps, RtContext};
use zed_span::FileId;
use zed_stage::rt_compile::InputTaint;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
static EMPTY_CAPS: BTreeMap<PatchSlotId, Digest> = BTreeMap::new();
static EMPTY_HD: BTreeMap<HandleId, Digest> = BTreeMap::new();
static EMPTY_OSR: BTreeMap<PatchSlotId, OsrTargetSpec> = BTreeMap::new();
static EMPTY_IDEM: PreservedIdempotentWrites = BTreeMap::new();

const COORD_BUNDLE: &[&str] = &[
    "zed/tooling/repl/futamura_zir.zed",
    "zed/tooling/repl/futamura_zir_wx.zed",
    "zed/tooling/live_evolve/recovery.zed",
    "zed/tooling/live_evolve/ops.zed",
    "zed/tooling/live_evolve/wave.zed",
    "zed/tooling/live_evolve.zed",
];

struct TempDirGuard(PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temp_dir(tag: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_r9_le_{tag}_{}_{id}", std::process::id()));
    fs::create_dir_all(&dir)?;
    Ok(TempDirGuard(fs::canonicalize(&dir)?))
}

fn read_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(format!(
        "{}/../../{rel}",
        env!("CARGO_MANIFEST_DIR")
    ))?)
}

fn assemble(paths: &[&str]) -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for &p in paths {
        out.push_str(&read_zed(p)?);
        out.push('\n');
    }
    Ok(out)
}

fn compile_checked_with_mode(
    name: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let u = compile_source_with_mode(name, src, CompileConfig::default(), mode)?;
    assert!(
        !u.has_errors(),
        "[{name}] {}",
        u.render_diagnostics(DiagFormat::Plain)
    );
    Ok(u)
}

fn run_jit_canonical(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let out = run_jit(
        &compile_checked_with_mode(&format!("{tag}.zed"), src, SyntaxMode::DotAssign)?,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.live_objects, 0, "[{tag}] leaked objects");
    Ok(out.canonical)
}

fn assert_4way_and_elf(
    tag: &str,
    src: &str,
    expected: &str,
    mode: SyntaxMode,
) -> Result<u64, Box<dyn Error>> {
    let unit = compile_checked_with_mode(&format!("{tag}.zed"), src, mode)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert!(
        jit_out.live_objects == 0 && jit_out.canonical == expected,
        "[{tag}] JIT fail"
    );
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert!(
        rep.kernel_canonical == expected
            && rep.jit_pre_pe_canonical == expected
            && rep.jit_post_pe_canonical == expected
            && rep.aot_canonical == expected
    );
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let cfg = AotConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        output_mode: AotOutputMode::PrintResult,
        emit_dwarf: false,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &cfg,
    )?;
    assert!(
        !extract_elf_symbol_records(&obj.bytes)?.is_empty()
            && extract_elf_rpaths(&obj.bytes)?.is_empty()
    );
    let tmp = temp_dir(tag)?;
    let mut lcfg = LinkConfig::new(tmp.0.join(tag));
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf)?;
    assert!(info.debug_bytes == 0 && extract_elf_rpaths(&elf)?.is_empty());
    let recs = extract_elf_symbol_records(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
        .chain(recs.iter().map(|s| s.name.as_str()))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] leaked compiler symbol `{sym}`");
        }
    }
    let out = Command::new(&linked.path).output()?;
    assert!(
        out.status.success() && String::from_utf8(out.stdout)?.trim_end_matches('\n') == expected
    );
    Ok(linked.size_bytes)
}

fn assert_six_way_and_zedlive_envelope(tag: &str, src: &str) -> Result<Value, Box<dyn Error>> {
    let (ec, pc) = (
        EvalCap::pure(100, "r9-six-way"),
        LivePatchCap::new(100, "r9-six-way"),
    );
    let mut table = LiveCodeTable::new(LiveTableConfig::default());
    let v_m1 = interpret_source(&ec, src, &[])?;
    let zir = compile_source_to_zir(&ec, src)?;
    let v_m3 = interpret_zir(&ec, &zir, &[])?;
    let h_m4 = compile_zir_to_native(&pc, &zir, &mut table)?;
    let v_m4 = run_native_handle(&table, &h_m4, &[])?;
    let h_m2 = compile_source_to_native(&pc, src, &mut table)?;
    let v_m2 = run_native_handle(&table, &h_m2, &[])?;
    assert!(
        values_bit_identical(&v_m1, &v_m3)
            && values_bit_identical(&v_m3, &v_m4)
            && values_bit_identical(&v_m4, &v_m2)
    );
    let bin = zir.to_binary_bytes()?;
    assert!(bin.starts_with(b"ZEDLIVE") && bin[7] == 1 && bin.len() > 44);
    let zrt = verify_zir_binary(
        &ec,
        &bin,
        zir.interner().clone(),
        Some(zir.trace_order_cert().clone()),
        InputTaint::Clean,
    )?;
    assert!(zrt.alpha_hash() == zir.alpha_hash() && zrt.sig_hash() == zir.sig_hash());
    let v_em3 = interpret_zir(&ec, &zrt, &[])?;
    let h_env = compile_zir_to_native(&pc, &zrt, &mut table)?;
    let v_em4 = run_native_handle(&table, &h_env, &[])?;
    assert!(values_bit_identical(&v_m1, &v_em3) && values_bit_identical(&v_m1, &v_em4));
    let _ = assert_4way_and_elf(
        tag,
        src,
        &zir.format_value_canonical(&v_m1)?,
        SyntaxMode::Legacy,
    )?;
    Ok(v_m1)
}

fn patch_spec(name: &str, sig: &str, body: &[u8], callees: Vec<PatchSlotId>) -> FnPatchSpec {
    let caps = PortCaps::deny_all();
    let alpha = compute_body_alpha_hash(body);
    FnPatchSpec {
        name: name.to_owned(),
        sig_hash: compute_sig_hash(sig, false, false, &caps),
        alpha_hash: alpha,
        verified_zir_digest: alpha,
        tier: CodeTier::NativeCodePage,
        required_caps: caps,
        reads_external: false,
        writes_external: false,
        code_bytes: 128,
        callees,
    }
}

fn base_req<'a>(cap: &'a PatchCap, edits: &'a [(PatchSlotId, FnPatchSpec)]) -> PatchRequest<'a> {
    PatchRequest {
        cap,
        edits,
        removed_slots: &[],
        schema_migrations: &[],
        new_capture_layouts: &EMPTY_CAPS,
        new_handle_descriptors: &EMPTY_HD,
        osr_targets: &EMPTY_OSR,
        preserved_idempotent_writes: &EMPTY_IDEM,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &[],
        wind_forward: None,
        osr_init: None,
        speculative_groups: &[],
    }
}

fn run_simple_txn(
    eng: &mut LivePatchEngine,
    rt: &mut RtContext,
    stack: &mut LiveStackSnapshot,
    req: &PatchRequest<'_>,
) -> Result<LivePatchReport, LivePatchError> {
    eng.apply_patch_transaction(
        &mut rt.heap,
        stack,
        req,
        &|_, s| Some(s.alpha_hash),
        &|_, _, _| Ok(OwnedWord::int(0)),
    )
}

fn mk_frame(slot: PatchSlotId, alpha: Digest, ep: Epoch, pc: u32) -> LiveFrame {
    LiveFrame {
        fn_slot: slot,
        fn_alpha_hash: alpha,
        pinned_epoch: ep,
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

const STANDALONE_DRIVER: &str = r#"
mk_r(a: int, s: int, m: int, d: int, dr: [int]) -> LevPatchReq = LevPatchReq(
    slot_id: 0, new_alpha: a, new_sig: s, new_mul: m, new_add: d, req_caps: lev_cap_live_patch(),
    zir: fzir_build_affine_fn(m, d, lev_cap_live_patch()),
    uses_secret: false, is_untrusted: false, writes_ext: false, force_native: true, dirty_roots: dr, new_root_hash: 5000, capture_changed: false,
);
main() -> (bool, int, int, int) = {
    caps = lev_cap_eval() + lev_cap_live_patch() + lev_cap_sandbox_replay();
    i1 = lev_invoke_slot(lev_build_coord(8, caps, 2), 0, 10); i2 = lev_invoke_slot(i1.coord, 0, 10);
    r_a = lev_patch_wave(i2.coord, mk_r(2000, 1000, 2, 1, []), lev_idle_stack());
    r_b = lev_patch_wave(r_a.coord, mk_r(7001, 1000, 3, 5, [0]), lev_idle_stack());
    i3 = lev_invoke_slot(r_b.coord, 0, 10);
    ok = i1.ok && i2.ok && i2.promoted && i1.value == 21 && i2.value == 21 && r_a.checkpoint == lev_cp_alpha_cutoff()
        && r_a.recompiled_count == 0 && r_b.checkpoint == lev_cp_body_cutoff() && r_b.recompiled_count == 1
        && r_b.values_early_cutoff == 1 && i3.value == 35 && lev_verify_conservation(i3.coord) == 0 && i3.coord.retired_code_pages == 0;
    (ok, i3.coord.waves_completed, i3.coord.promotions, i3.coord.reclaimed_code_pages)
};
"#;

const COMPOSED_DRIVER: &str = r#"
main() -> (bool, int, int, int) = {
    lsp_st = le_handle_live_status(le_build_session(8, lsp_cap_live_patch() + lsp_cap_eval(), true), 0);
    repl_val = match rfut_session_new(8, 1, 0, 768) {
        #invalidConfig -> -1,
        s0 -> match rfut_define_fn(s0, 0, 2000, 1000, 2, 1, 0) {
            #invalidSlot -> -2, #invalidConfig -> -2, #capDenied -> -2,
            s1 -> match rfut_call_slot(s1, 0, 10) {
                #invalidSlot -> -3, #fnRemoved -> -3, #capDenied -> -3, #invalidZir -> -3, #divByZero -> -3,
                o -> o.val,
            },
        },
    };
    lev_call = lev_invoke_slot(lev_build_coord(8, lev_cap_eval() + lev_cap_live_patch(), 2), 0, 10);
    ok = lsp_st.ok && repl_val == 21 && lev_call.ok && lev_call.value == 21 && lev_verify_conservation(lev_call.coord) == 0;
    (ok, lsp_st.active_slots, repl_val, lev_call.value)
};
"#;

#[test]
fn r9_live_evolve_module_standalone_composition_and_4way_elf() -> TestRes {
    for rel in [
        "zed/tooling/live_evolve.zed",
        "zed/tooling/live_evolve/recovery.zed",
        "zed/tooling/live_evolve/ops.zed",
        "zed/tooling/live_evolve/wave.zed",
    ] {
        let src = read_zed(rel)?;
        assert!(src.lines().count() <= 500, "{rel} > 500 LOC");
        let mut interner = Interner::new();
        assert!(
            parse_module_with_mode(FileId(1), &src, &mut interner, SyntaxMode::DotAssign)
                .errors
                .is_empty()
        );
        let fmt1 = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        let fmt2 = format_source_with_mode(rel, &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "formatter not idempotent on {rel}"
        );
    }
    let coord_src = assemble(COORD_BUNDLE)?;
    let _ = assert_4way_and_elf(
        "r9_live_evolve_standalone",
        &format!("{coord_src}\n{STANDALONE_DRIVER}"),
        "tuple:(bool:true,int:2,int:1,int:1)",
        SyntaxMode::DotAssign,
    )?;
    let deps = [
        "zed/tooling/repl/futamura_parse.zed",
        "zed/tooling/repl/futamura_parse_expr.zed",
        "zed/tooling/repl/futamura_zir.zed",
        "zed/tooling/repl/futamura_zir_wx.zed",
        "zed/tooling/repl/futamura_native.zed",
        "zed/tooling/repl/futamura.zed",
        "zed/tooling/repl/futamura_redef.zed",
        "zed/tooling/lsp_core/dag.zed",
        "zed/tooling/lsp_core/unit_image.zed",
        "zed/tooling/lsp_core.zed",
        "zed/tooling/lsp_handlers/hover_inlay.zed",
        "zed/tooling/lsp_core/live_evolve/root_index.zed",
        "zed/tooling/lsp_core/live_evolve/reconcile.zed",
        "zed/tooling/lsp_core/live_evolve/stack_patch.zed",
        "zed/tooling/lsp_core/live_evolve.zed",
        "zed/tooling/lsp_core/live_evolve/patch_commit.zed",
        "zed/tooling/lsp_core/live_evolve/slot_ops.zed",
        "zed/tooling/lsp_core/live_evolve/telemetry.zed",
        "zed/tooling/live_evolve/recovery.zed",
        "zed/tooling/live_evolve/ops.zed",
        "zed/tooling/live_evolve/wave.zed",
        "zed/tooling/live_evolve.zed",
    ];
    let out = run_jit_canonical(
        "r9_live_evolve_composed",
        &format!("{}\n{COMPOSED_DRIVER}", assemble(&deps)?),
    )?;
    assert_eq!(out, "tuple:(bool:true,int:8,int:21,int:21)");
    Ok(())
}

#[test]
fn r9_live_evolve_six_way_and_zedlive_envelope_parity() -> TestRes {
    let cases: [(&str, &str, Value); 5] = [
        (
            "sixway_arith_rec",
            "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) };\nmix_bits(a: int, b: int) -> int = bitXor(bitOr(shl(a, 2), b), bitAnd(a + b, 31));\nmain() -> int = fact(6) + mix_bits(11, 5);\n",
            Value::Int(Int::from(781)),
        ),
        (
            "sixway_if_match",
            "struct Pair { lo: int, hi: int }\nclassify(x: int) -> int = match x { 0 -> 10, 1 -> 20, _ -> if x > 5 { x * 3 } else { x + 7 } };\nmain() -> (int, int) = { local p = Pair(lo: classify(1), hi: classify(9)); (p.lo, p.hi) };\n",
            Value::Tuple(vec![Value::Int(Int::from(20)), Value::Int(Int::from(27))]),
        ),
        (
            "sixway_loops_vec",
            "main() -> (int, Utf8String) = { local st = loop i { while i < 6; initial sum = 0; initial v: [int] = []; sum' = sum + i * i; v' = v.push(i + 10); }; local v2 = st.v.set(2, 99) else #outOfBounds -> st.v; (st.sum + (v2[2] else #outOfBounds -> 0), \"wave\" ++ \"-\" ++ \"ok\") };\n",
            Value::Tuple(vec![
                Value::Int(Int::from(154)),
                Value::Str("wave-ok".to_owned()),
            ]),
        ),
        (
            "sixway_closures",
            "apply2(f: (int) -> int, x: int) -> int = f(f(x));\nmain() -> int = { local bias = 4; local step = (n: int) -> n * 2 + bias; apply2(step, 5) };\n",
            Value::Int(Int::from(32)),
        ),
        (
            "sixway_atoms_handled",
            "safe_div(a: int, b: int) -> int = (a div b) else #divByZero -> -99;\nmain() -> int = safe_div(12, 0) + ([10, 20][5] else #outOfBounds -> 19);\n",
            Value::Int(Int::from(-80)),
        ),
    ];
    for (tag, src, expected) in cases {
        assert_eq!(assert_six_way_and_zedlive_envelope(tag, src)?, expected);
    }
    let bare = "div_raw(a: int, b: int) -> int | #divByZero = a div b;\nmain() -> int | #divByZero = div_raw(7, 0);\n";
    assert!(assert_six_way_and_zedlive_envelope("sixway_atom_bare", bare)?.is_atom());
    let patch_cap = LivePatchCap::new(101, "zero-alloc-fast");
    let mut table = LiveCodeTable::new(LiveTableConfig::default());
    let h = compile_source_to_native(&patch_cap, "f(x: int) -> int = x * 4 + 3;", &mut table)?;
    let mut rt = RtContext::default();
    assert_eq!(
        run_native_handle_i64_zero_alloc(&table, &h, &mut rt, &OwnedWord::int(9))?,
        39
    );
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

type EnduranceSetup = (PatchCap, LivePatchEngine, RtContext, Vec<PatchSlotId>);

fn setup_endurance_engine() -> Result<EnduranceSetup, Box<dyn Error>> {
    let p_cap = PatchCap::new(PortCaps::stdio().with_clock(true), true);
    let (mut eng, mut rt, h) = (
        LivePatchEngine::new(),
        RtContext::default(),
        compute_body_alpha_hash,
    );
    let mut sls = Vec::new();
    for i in 0..4usize {
        let cs = if i == 0 { vec![] } else { vec![sls[i - 1]] };
        sls.push(eng.code.live_add_fn(
            &p_cap,
            patch_spec(
                &format!("f{i}"),
                "int->int",
                format!("f{i}_v1").as_bytes(),
                cs,
            ),
        )?);
    }
    for (sl, tag, txt) in [
        (sls[3], &b"f3_v1"[..], "clean_memo"),
        (sls[0], &b"f0_v1"[..], "leaf_v1"),
    ] {
        let w = rt.heap.alloc_rope_str_owned(txt)?;
        let _ = eng
            .values
            .insert_memo_cell(&rt.heap, sl, h(tag), h(b"arg0"), w)?;
    }
    let sig0 = eng.code.get(sls[0]).ok_or("s0")?.sig_hash;
    let _ = eng.values.insert_closure(
        sls[0],
        sig0,
        h(b"cap_v1"),
        vec![rt.heap.alloc_rope_str_owned("env0")?],
    );
    for (id, sl, tag, diff) in [
        (1, sls[0], &b"h1"[..], true),
        (2, sls[1], &b"h2"[..], false),
    ] {
        eng.values.insert_handle(RetainedHandleEntry {
            handle_id: HandleId(id),
            owner_slot: sl,
            descriptor_digest: h(tag),
            diffable: diff,
            active: true,
        });
    }
    Ok((p_cap, eng, rt, sls))
}

struct EnduranceEnv {
    eval_cap: EvalCap,
    eval_patch_cap: LivePatchCap,
    code_tbl: LiveCodeTable,
    p_cap: PatchCap,
    eng: LivePatchEngine,
    rt: RtContext,
    stack: LiveStackSnapshot,
    s0: PatchSlotId,
}

fn run_endurance_add_and_alpha(env: &mut EnduranceEnv) -> Result<Vec<FnSlotId>, Box<dyn Error>> {
    let mut eval_slots = Vec::new();
    for w in 1..=4usize {
        let src = format!("fn_w{w}(x: int) -> int = x * {} + {w};", w + 1);
        let eslot = env.code_tbl.live_add_fn(
            &env.eval_patch_cap,
            compile_source_to_zir(&env.eval_cap, &src)?,
            ExecutionTier::InterpretedZir,
        )?;
        let (x10, exp) = (
            [Value::Int(Int::from(10))],
            Value::Int(Int::from(10 * (w as i64 + 1) + w as i64)),
        );
        assert_eq!(env.code_tbl.live_invoke(eslot, &x10)?, exp);
        assert_eq!(
            env.code_tbl.slot_snapshot(eslot)?.tier,
            ExecutionTier::InterpretedZir
        );
        assert!(
            env.code_tbl.live_invoke(eslot, &x10)? == exp
                && env.code_tbl.live_invoke(eslot, &x10)? == exp
        );
        assert_eq!(
            env.code_tbl.slot_snapshot(eslot)?.tier,
            ExecutionTier::NativeCodePage
        );
        eval_slots.push(eslot);
    }
    assert_eq!(env.code_tbl.stats().promotions, 4);
    for _ in 5..=8 {
        let edits = [(env.s0, patch_spec("f0", "int->int", b"f0_v1", vec![]))];
        let rep = run_simple_txn(
            &mut env.eng,
            &mut env.rt,
            &mut env.stack,
            &base_req(&env.p_cap, &edits),
        )?;
        assert!(rep.checkpoint == ChangeCheckpoint::AlphaCutoff && rep.recompiled_count == 0);
    }
    Ok(eval_slots)
}

fn run_endurance_body_waves(env: &mut EnduranceEnv, eslot0: FnSlotId) -> TestRes {
    for w in 9..=14usize {
        let (pin, pid) = (
            env.code_tbl.pin_epoch(),
            env.code_tbl.slot_page_id(eslot0).ok_or("page id")?,
        );
        let nz = compile_source_to_zir(
            &env.eval_cap,
            &format!("fn_w1(x: int) -> int = x * 2 + {w};"),
        )?;
        let _ = env
            .code_tbl
            .live_replace_fn(&env.eval_patch_cap, eslot0, nz, None)?;
        assert!(
            env.code_tbl.retired_code_pages() == 1
                && env.code_tbl.drain_epochs() == 0
                && env.code_tbl.is_page_resident(pid)
                && env.code_tbl.unpin_epoch(pin)
        );
        assert!(
            env.code_tbl.drain_epochs() == 1
                && env.code_tbl.retired_code_pages() == 0
                && !env.code_tbl.is_page_resident(pid)
        );
        assert_eq!(
            env.code_tbl
                .live_invoke(eslot0, &[Value::Int(Int::from(5))])?,
            Value::Int(Int::from(10 + w as i64))
        );
        let edits = [(
            env.s0,
            patch_spec("f0", "int->int", format!("f0_body_w{w}").as_bytes(), vec![]),
        )];
        let rep = env.eng.apply_patch_transaction(
            &mut env.rt.heap,
            &mut env.stack,
            &base_req(&env.p_cap, &edits),
            &|_, s| Some(s.alpha_hash),
            &|_, _, h| {
                h.alloc_rope_str_owned(&format!("leaf_w{w}"))
                    .map_err(|e| LivePatchError::HeapError(e.to_string()))
            },
        )?;
        assert!(
            rep.checkpoint == ChangeCheckpoint::BodyOnlyCutoff
                && rep.recompiled_count == 1
                && rep.closures_upgraded_in_place == 1
                && rep.values_reused_o1 == 1
        );
    }
    Ok(())
}

#[test]
fn r9_live_evolve_24_wave_endurance_rust_zero_leaks() -> TestRes {
    let (p_cap, eng, rt, sls) = setup_endurance_engine()?;
    let mut env = EnduranceEnv {
        eval_cap: EvalCap::pure(200, "endurance-24w"),
        eval_patch_cap: LivePatchCap::new(200, "endurance-24w"),
        code_tbl: LiveCodeTable::new(
            LiveTableConfig::for_profile(ReactivityProfile::Playground).with_jit_threshold(3),
        ),
        p_cap,
        eng,
        rt,
        stack: LiveStackSnapshot::default(),
        s0: sls[0],
    };
    let eval_slots = run_endurance_add_and_alpha(&mut env)?;
    run_endurance_body_waves(&mut env, eval_slots[0])?;
    for w in 15..=20usize {
        let tag = format!("f0_iface_w{w}");
        let edits = [(
            env.s0,
            patch_spec("f0", &format!("int->sig_w{w}"), tag.as_bytes(), vec![]),
        )];
        let h_patch = BTreeMap::from([(HandleId(1), compute_body_alpha_hash(tag.as_bytes()))]);
        let mut req = base_req(&env.p_cap, &edits);
        req.new_handle_descriptors = &h_patch;
        let rep = env.eng.apply_patch_transaction(
            &mut env.rt.heap,
            &mut env.stack,
            &req,
            &|id, _| {
                Some(compute_body_alpha_hash(
                    format!("rc_{}_{w}", id.0).as_bytes(),
                ))
            },
            &|id, _, h| {
                h.alloc_rope_str_owned(&format!("v_{}_{w}", id.0))
                    .map_err(|e| LivePatchError::HeapError(e.to_string()))
            },
        )?;
        assert!(
            rep.checkpoint == ChangeCheckpoint::InterfaceDirtyCone && rep.recompiled_count == 4
        );
    }
    for eslot in eval_slots {
        env.code_tbl.live_remove_fn(&env.eval_patch_cap, eslot)?;
        assert!(matches!(
            env.code_tbl.live_invoke(eslot, &[Value::Int(Int::from(1))]),
            Err(LiveEvalError::FnRemoved { .. })
        ));
    }
    assert!(env.code_tbl.drain_epochs() == 4 && env.code_tbl.retired_code_pages() == 0);
    env.eng
        .shutdown_and_verify_zero_leaks(&mut env.rt.heap, &mut env.stack)?;
    assert!(env.rt.heap.live_objects() == 0 && env.eng.code.retired_page_count() == 0);
    Ok(())
}

const ENDURANCE_ZED_DRIVER: &str = r#"
mk_r(sid: int, a: int, s: int, m: int, d: int, dr: [int], rh: int) -> LevPatchReq = LevPatchReq(
    slot_id: sid, new_alpha: a, new_sig: s, new_mul: m, new_add: d, req_caps: lev_cap_live_patch(),
    zir: fzir_build_affine_fn(m, d, lev_cap_live_patch()),
    uses_secret: false, is_untrusted: false, writes_ext: false, force_native: true, dirty_roots: dr, new_root_hash: rh, capture_changed: false,
);
main() -> (bool, int, int, int, int, int) = {
    caps = lev_cap_eval() + lev_cap_live_patch() + lev_cap_sandbox_replay();
    add_st = loop i {
        while i < 4; initial .cur = lev_build_coord(4, caps, 3); initial .ok = true; a = 3000 + i; s = 1500 + i;
        ao = lev_add_fn(cur, a, s, i + 2, i + 1, lev_cap_live_patch(), fzir_build_affine_fn(i + 2, i + 1, lev_cap_live_patch()), false, false, false, false);
        sid = ao.coord.slot_count - 1;
        k1 = lev_invoke_slot(ao.coord, sid, 10); k2 = lev_invoke_slot(k1.coord, sid, 10); k3 = lev_invoke_slot(k2.coord, sid, 10);
        cur' = k3.coord; ok' = ok && ao.ok && k1.ok && k2.ok && k3.ok && k3.promoted && k1.value == k3.value;
    };
    alp_st = loop i {
        while i < 4; initial .cur = add_st.cur; initial .ok = add_st.ok;
        po = lev_patch_wave(cur, mk_r(0, 2000, 1000, 2, 1, [], 5000), lev_idle_stack());
        cur' = po.coord; ok' = ok && po.ok && po.checkpoint == lev_cp_alpha_cutoff() && po.recompiled_count == 0;
    };
    body_st = loop i {
        while i < 6; initial .cur = alp_st.cur; initial .ok = alp_st.ok;
        po = lev_patch_wave(lev_pin_epoch(cur), mk_r(4, 4100 + i, 1500, 2, 9 + i, [], 5000), lev_idle_stack());
        held = lev_drain_epochs(po.coord, po.coord.live_epoch);
        dr = lev_unpin_epoch(held);
        cur' = dr; ok' = ok && po.ok && po.checkpoint == lev_cp_body_cutoff() && held.retired_code_pages == 1 && held.reclaimed_code_pages == cur.reclaimed_code_pages && dr.retired_code_pages == 0 && dr.reclaimed_code_pages == cur.reclaimed_code_pages + 1;
    };
    iface_st = loop i {
        while i < 6; initial .cur = body_st.cur; initial .ok = body_st.ok;
        po = lev_patch_wave(cur, mk_r(0, 5100 + i, 6100 + i, 3, 2, [0, 1, 2, 3], 7100 + i), lev_idle_stack());
        cur' = po.coord; ok' = ok && po.ok && po.checkpoint == lev_cp_iface_cone() && po.recompiled_count == 2 && po.retired_code_pages == 0;
    };
    rem_st = loop i {
        while i < 4; initial .cur = iface_st.cur; initial .ok = iface_st.ok;
        ro = lev_remove_fn(cur, 4 + i, lev_idle_stack()); bad = lev_invoke_slot(ro.coord, 4 + i, 1);
        cur' = ro.coord; ok' = ok && ro.ok && !bad.ok && bad.err_code == lev_err_fn_removed() && ro.retired_code_pages == 0;
    };
    tampered = rem_st.cur with { live_objects_total = rem_st.cur.live_objects_total + 1 };
    fin_st = loop i {
        while i < 4; initial .cur = rem_st.cur; initial .ok = true;
        ro = lev_remove_fn(cur, i, lev_idle_stack()); cur' = ro.coord; ok' = ok && ro.ok && ro.retired_code_pages == 0;
    };
    all_ok = rem_st.ok && fin_st.ok && lev_verify_conservation(rem_st.cur) == 0 && lev_verify_conservation(tampered) > 0 && lev_verify_conservation(fin_st.cur) == 0 && fin_st.cur.live_objects_total == 0 && fin_st.cur.live_handles_total == 0 && fin_st.cur.retired_code_pages == 0;
    (all_ok, rem_st.cur.waves_completed, rem_st.cur.promotions, rem_st.cur.alpha_cutoffs, rem_st.cur.body_cutoffs, rem_st.cur.iface_cones)
};
"#;

#[test]
fn r9_live_evolve_24_wave_endurance_zed_lockstep() -> TestRes {
    let out = run_jit_canonical(
        "r9_live_evolve_24w",
        &format!("{}\n{ENDURANCE_ZED_DRIVER}", assemble(COORD_BUNDLE)?),
    )?;
    assert_eq!(out, "tuple:(bool:true,int:24,int:4,int:4,int:6,int:6)");
    Ok(())
}

fn verify_tier1_osr_migration(
    p_cap: &PatchCap,
    eng: &mut LivePatchEngine,
    rt: &mut RtContext,
    stack: &mut LiveStackSnapshot,
    s_mid: PatchSlotId,
) -> TestRes {
    let h = compute_body_alpha_hash;
    let (slice_x, ep_m) = (h(b"slice_x"), eng.code.get(s_mid).ok_or("m")?.epoch);
    let mut fm = mk_frame(s_mid, h(b"m2_t0"), ep_m, 8);
    let obs = rt.heap.alloc_rope_str_owned("drop_osr")?;
    for (k, ty, value) in [
        ("x", FieldTypeTag::Int, OwnedWord::int(11)),
        ("old", FieldTypeTag::Str, obs),
    ] {
        fm.live_locals.insert(
            k.to_owned(),
            LocalBinding {
                ty,
                slice_hash: slice_x,
                value,
            },
        );
    }
    stack.frames.push(fm);
    let osr_map = BTreeMap::from([(
        s_mid,
        OsrTargetSpec {
            new_pc: 12,
            region_skeleton_hash: h(b"skel_v1"),
            prefix_effects_hash: h(b"eff_v1"),
            required_locals: BTreeMap::from([(
                "x".to_owned(),
                OsrLocalSpec::Surviving {
                    ty: FieldTypeTag::Int,
                    slice_hash: slice_x,
                },
            )]),
            expected_handles: BTreeSet::new(),
        },
    )]);
    let e1 = [(s_mid, patch_spec("mid", "->int", b"m3_t1", vec![]))];
    let mut req1 = base_req(p_cap, &e1);
    req1.osr_targets = &osr_map;
    let r1 = run_simple_txn(eng, rt, stack, &req1)?;
    assert!(
        r1.selected_tier == RecoveryTier::Tier1StructuralOsr
            && r1.osr_migrated_frames == 1
            && rt.heap.live_objects() == 0
    );
    Ok(())
}

fn verify_tier2_tier3_idempotent_ladder(
    p_cap: &PatchCap,
    eng: &mut LivePatchEngine,
    rt: &mut RtContext,
    stack: &mut LiveStackSnapshot,
    s_mid: PatchSlotId,
    replay: &[PortReplayEntry],
) -> TestRes {
    let arg_h = compute_body_alpha_hash(b"kv_key_1=val_1");
    let preserved: PreservedIdempotentWrites =
        BTreeMap::from([(s_mid, BTreeSet::from([("kv.put".to_owned(), arg_h)]))]);
    let cp = WaveCheckpoint {
        wave_epoch: 1,
        port_log_cursor: 0,
        prior_committed_outputs: 1,
    };
    let mem_host = zed_rt::MemoryPortHost::new(PortCaps::deny_all());
    let sandbox = SandboxedReplayHost::from_memory_host(&mem_host);
    stack.port_log_cursor = 1;
    use RecoveryTier as Rt;
    for (body, flags, want) in [
        (&b"m4_t2"[..], 3u8, Rt::Tier2PureRewindReplay),
        (b"m5_drop", 1, Rt::Tier3DeferToBoundary),
        (b"m6_non", 2, Rt::Tier3DeferToBoundary),
        (b"m7_t3b", 4, Rt::Tier3WaveCheckpoint),
    ] {
        let (idemp, pres, use_cp) = (flags & 1 != 0, flags & 2 != 0, flags & 4 != 0);
        stack.frames[1].committed_external_writes = vec![ExternalWriteRecord {
            port_op: if idemp { "kv.put" } else { "net.send" }.to_owned(),
            arg_digest: arg_h,
            idempotent_write: idemp,
        }];
        let ed = [(s_mid, patch_spec("mid", "->int", body, vec![]))];
        let mut rq = base_req(p_cap, &ed);
        rq.replay_log = replay;
        rq.wind_forward = Some(&|_, entries| Ok(entries.len()));
        if pres {
            rq.preserved_idempotent_writes = &preserved;
        }
        if use_cp {
            rq.effect_policy = IrreversibleEffectPolicy::ReplayFromWaveCheckpoint;
            rq.wave_checkpoint = Some(&cp);
            rq.policy_b_sandbox = Some(&sandbox);
        }
        let rep = run_simple_txn(eng, rt, stack, &rq)?;
        assert!(
            rep.selected_tier == want
                && rep.idempotent_tier2_promotions
                    == usize::from(want == Rt::Tier2PureRewindReplay)
                && rep.duplicated_external_writes == 0
        );
        if want == Rt::Tier3DeferToBoundary {
            assert_eq!(eng.complete_deferred_frames(stack), 1);
        }
    }
    Ok(())
}

#[test]
fn r9_live_evolve_4tier_idempotent_rust() -> TestRes {
    let p_cap = PatchCap::new(PortCaps::stdio().with_clock(true), true);
    let (mut rt, mut eng, h) = (
        RtContext::default(),
        LivePatchEngine::new(),
        compute_body_alpha_hash,
    );
    let s_outer = eng
        .code
        .live_add_fn(&p_cap, patch_spec("outer", "->int", b"o1", vec![]))?;
    let s_mid = eng
        .code
        .live_add_fn(&p_cap, patch_spec("mid", "->int", b"m1", vec![]))?;
    let ep_o = eng.code.get(s_outer).ok_or("o")?.epoch;
    let replay = vec![PortReplayEntry {
        port_key: "clock".to_owned(),
        recorded_value: 42,
    }];
    let mut stack = LiveStackSnapshot {
        frames: vec![mk_frame(s_outer, h(b"o1"), ep_o, 2)],
        ..LiveStackSnapshot::default()
    };
    let e0 = [(s_mid, patch_spec("mid", "->int", b"m2_t0", vec![]))];
    assert_eq!(
        run_simple_txn(&mut eng, &mut rt, &mut stack, &base_req(&p_cap, &e0))?.selected_tier,
        RecoveryTier::Tier0ZeroRewind
    );
    verify_tier1_osr_migration(&p_cap, &mut eng, &mut rt, &mut stack, s_mid)?;
    verify_tier2_tier3_idempotent_ladder(&p_cap, &mut eng, &mut rt, &mut stack, s_mid, &replay)?;
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_live_evolve_security_and_forged_envelope_rust() -> TestRes {
    let cs_src = "@cryptosafe\nmix(a: int, b: int) -> int = bitXor(a, b);";
    let clean = EvalCap::pure(300, "sec");
    let unt = EvalCap::pure(301, "unt")
        .with_secret_access(true)
        .with_source_taint(InputTaint::Untrusted);
    assert!(
        matches!(
            compile_source_to_zir(&clean, cs_src),
            Err(LiveEvalError::CapDenied { .. })
        ) && matches!(
            compile_source_to_zir(&unt, cs_src),
            Err(LiveEvalError::CapDenied { .. })
        )
    );
    let trusted = EvalCap::pure(302, "trusted").with_secret_access(true);
    let cs_zir = compile_source_to_zir(&trusted, cs_src)?;
    let env = cs_zir.to_binary_bytes()?;
    let verify = |b: &[u8]| {
        verify_zir_binary(
            &trusted,
            b,
            cs_zir.interner().clone(),
            None,
            InputTaint::Clean,
        )
    };
    for (idx, val) in [(15usize, env[15] ^ 0xFF), (8, 0), (7, 9), (10, 1)] {
        let mut forged = env.clone();
        forged[idx] = val;
        assert!(matches!(
            verify(&forged),
            Err(LiveEvalError::InvalidZir { .. })
        ));
    }
    assert!(matches!(
        verify(&env[..20]),
        Err(LiveEvalError::InvalidZir { .. })
    ));
    let (mut rev_e, mut rev_p) = (EvalCap::pure(303, "rev-e"), LivePatchCap::new(304, "rev-p"));
    rev_e.revoke();
    rev_p.revoke();
    let mut rev_tbl = LiveCodeTable::new(LiveTableConfig::default());
    assert!(
        matches!(
            compile_source_to_zir(&rev_e, "main() -> int = 1;"),
            Err(LiveEvalError::CapDenied { .. })
        ) && matches!(
            compile_source_to_native(&rev_p, "main() -> int = 1;", &mut rev_tbl),
            Err(LiveEvalError::CapDenied { .. })
        )
    );
    Ok(())
}
