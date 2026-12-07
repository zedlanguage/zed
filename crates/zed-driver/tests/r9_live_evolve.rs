//! End-to-end verification suite for unified live binary evolution (`design/05-08`, `design/05-09`):
//! Bridges Rust `zed_driver::live_eval` + `zed_driver::live_patch` and pure-Zed
//! `zed/tooling/live_evolve.zed` (composed cleanly atop `lsp_core/live_evolve*` and
//! `repl/futamura*`) across standalone+composed 4-way `< 1 MB` stripped ELF parity, 6-way +
//! `ZEDLIVE` envelope parity, 24-wave endurance, 4-tier + Ch. 5.9 `idempotentWrite`, security,
//! and strict RFC-8259 JSON (`"schema":"zed.live_evolve.verify.v1"`).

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
    CompileConfig, CompiledUnit, DiagFormat, EvalCap, ExecutionTier, LiveCodeTable, LiveEvalError,
    LivePatchCap, LiveTableConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, ReactivityProfile,
    RunConfig, compile_source, compile_source_to_native, compile_source_to_zir,
    compile_zir_to_native, format_source, inspect_elf64, interpret_source, interpret_zir, run_jit,
    run_native_handle, run_native_handle_i64_zero_alloc, values_bit_identical, verify_differential,
    verify_zir_binary,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, PortCaps, RtContext};
use zed_span::FileId;
use zed_stage::rt_compile::InputTaint;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
static EMPTY_CAPS: BTreeMap<PatchSlotId, Digest> = BTreeMap::new();
static EMPTY_HD: BTreeMap<HandleId, Digest> = BTreeMap::new();
static EMPTY_OSR: BTreeMap<PatchSlotId, OsrTargetSpec> = BTreeMap::new();
static EMPTY_IDEM: PreservedIdempotentWrites = BTreeMap::new();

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

// --- Zero-dependency strict RFC-8259 JSON validator ---
fn skip_ws(b: &[u8], p: &mut usize) {
    while matches!(b.get(*p), Some(b' ' | b'\t' | b'\r' | b'\n')) {
        *p += 1;
    }
}

fn json_str(b: &[u8], p: &mut usize) -> Result<(), String> {
    if b.get(*p) != Some(&b'"') {
        return Err(format!("expected quote at {}", *p));
    }
    *p += 1;
    while let Some(&c) = b.get(*p) {
        *p += 1;
        if c == b'"' {
            return Ok(());
        }
        if c == b'\\' {
            let e = *b.get(*p).ok_or("dangling escape")?;
            *p += 1;
            if e == b'u' {
                let sl = b.get(*p..*p + 4).ok_or("short \\u")?;
                if !sl.iter().all(u8::is_ascii_hexdigit) {
                    return Err("bad \\u hex".to_owned());
                }
                *p += 4;
            } else if !matches!(e, b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't') {
                return Err(format!("bad escape {e}"));
            }
        } else if c < 0x20 {
            return Err(format!("control byte {c}"));
        }
    }
    Err("unterminated string".to_owned())
}

fn json_val(b: &[u8], p: &mut usize, d: usize) -> Result<(), String> {
    if d > 64 {
        return Err("depth exceeded".to_owned());
    }
    skip_ws(b, p);
    for kw in [&b"true"[..], b"false", b"null"] {
        if b[*p..].starts_with(kw) {
            *p += kw.len();
            return Ok(());
        }
    }
    let ch = *b.get(*p).ok_or("eof")?;
    if ch == b'"' {
        return json_str(b, p);
    }
    if ch == b'{' || ch == b'[' {
        let (obj, close) = (ch == b'{', if ch == b'{' { b'}' } else { b']' });
        *p += 1;
        skip_ws(b, p);
        if b.get(*p) == Some(&close) {
            *p += 1;
            return Ok(());
        }
        loop {
            if obj {
                skip_ws(b, p);
                json_str(b, p)?;
                skip_ws(b, p);
                if b.get(*p) != Some(&b':') {
                    return Err("expected ':'".to_owned());
                }
                *p += 1;
            }
            json_val(b, p, d + 1)?;
            skip_ws(b, p);
            match b.get(*p) {
                Some(&b',') => *p += 1,
                Some(&c) if c == close => {
                    *p += 1;
                    return Ok(());
                }
                _ => return Err("bad delimiter".to_owned()),
            }
        }
    }
    if ch == b'-' {
        *p += 1;
    }
    match b.get(*p) {
        Some(&b'0') => *p += 1,
        Some(b'1'..=b'9') => {
            *p += 1;
            while matches!(b.get(*p), Some(b'0'..=b'9')) {
                *p += 1;
            }
        }
        _ => return Err(format!("bad token at {}", *p)),
    }
    Ok(())
}

fn validate_rfc8259_json(s: &str) -> Result<(), String> {
    let mut p = 0;
    json_val(s.as_bytes(), &mut p, 0)?;
    skip_ws(s.as_bytes(), &mut p);
    if p == s.len() {
        Ok(())
    } else {
        Err(format!("trailing bytes at {p}"))
    }
}

fn unescape_surface_string(surf: &str) -> Result<String, String> {
    let inner = surf
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or("unquoted")?;
    let (mut out, mut it) = (String::with_capacity(inner.len()), inner.chars());
    while let Some(c) = it.next() {
        if c == '\\' {
            let e = it.next().ok_or("dangling escape")?;
            out.push(match e {
                '"' => '"',
                '\\' => '\\',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                o => o,
            });
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

fn read_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(format!(
        "{}/../../{rel}",
        env!("CARGO_MANIFEST_DIR")
    ))?)
}

fn compile_checked(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let u = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !u.has_errors(),
        "[{name}] {}",
        u.render_diagnostics(DiagFormat::Plain)
    );
    Ok(u)
}

fn assert_4way_and_elf(tag: &str, src: &str, expected: &str) -> Result<u64, Box<dyn Error>> {
    let unit = compile_checked(&format!("{tag}.zed"), src)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert!(
        jit_out.live_objects == 0 && jit_out.canonical == expected,
        "[{tag}] JIT fail"
    );
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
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
    let (rm, rc, int) = (
        &res.residual_module,
        &res.residual_rc_plan,
        Some(&unit.interner),
    );
    let obj = emit_module_object(rm, rc, None, int, &cfg)?;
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
    eprintln!(
        "[r9_live_evolve] {tag}: 4-way + ELF PASS ({} B < 1 MB)",
        linked.size_bytes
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
    let cert = Some(zir.trace_order_cert().clone());
    let zrt = verify_zir_binary(&ec, &bin, zir.interner().clone(), cert, InputTaint::Clean)?;
    assert!(zrt.alpha_hash() == zir.alpha_hash() && zrt.sig_hash() == zir.sig_hash());
    let v_em3 = interpret_zir(&ec, &zrt, &[])?;
    let h_env = compile_zir_to_native(&pc, &zrt, &mut table)?;
    let v_em4 = run_native_handle(&table, &h_env, &[])?;
    assert!(values_bit_identical(&v_m1, &v_em3) && values_bit_identical(&v_m1, &v_em4));
    let _ = assert_4way_and_elf(tag, src, &zir.format_value_canonical(&v_m1)?)?;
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

#[test]
fn r9_live_evolve_module_standalone_composition_and_4way_elf() -> TestRes {
    let lev_src = read_zed("zed/tooling/live_evolve.zed")?;
    assert!(lev_src.lines().count() <= 500, "live_evolve.zed > 500 LOC");

    let mut interner = Interner::new();
    assert!(
        parse_module(FileId(1), &lev_src, &mut interner)
            .errors
            .is_empty()
    );
    let fmt1 = format_source("zed/tooling/live_evolve.zed", &lev_src)?;
    let fmt2 = format_source("zed/tooling/live_evolve.zed", &fmt1.formatted)?;
    assert_eq!(fmt1.formatted, fmt2.formatted, "formatter not idempotent");

    let standalone_driver = r#"
mk_r(a: int, s: int, m: int, d: int, dr: [int]) -> LevPatchReq = LevPatchReq(
    slot_id: 0, new_alpha: a, new_sig: s, new_mul: m, new_add: d, req_caps: lev_cap_live_patch(),
    zir_hash: lev_expected_zir_hash(a, s, lev_cap_live_patch(), false, false), rc_ok: true, trace_ok: true,
    uses_secret: false, is_untrusted: false, writes_ext: false, force_native: true, dirty_roots: dr, new_root_hash: 5000, capture_changed: false,
);
main() -> (bool, int, int, int) = {
    local caps = lev_cap_eval() + lev_cap_live_patch() + lev_cap_sandbox_replay();
    local i1 = lev_invoke_slot(lev_build_coord(8, caps, 2), 0, 10); local i2 = lev_invoke_slot(i1.coord, 0, 10);
    local r_a = lev_patch_wave(i2.coord, mk_r(2000, 1000, 2, 1, []), lev_idle_stack());
    local r_b = lev_patch_wave(r_a.coord, mk_r(7001, 1000, 3, 5, [0]), lev_idle_stack());
    local i3 = lev_invoke_slot(r_b.coord, 0, 10);
    local ok = i1.ok && i2.ok && i2.promoted && i1.value == 21 && i2.value == 21 && r_a.checkpoint == lev_cp_alpha_cutoff()
        && r_a.recompiled_count == 0 && r_b.checkpoint == lev_cp_body_cutoff() && r_b.recompiled_count == 1
        && r_b.values_early_cutoff == 1 && i3.value == 35 && lev_verify_conservation(i3.coord) == 0 && i3.coord.retired_code_pages == 0;
    (ok, i3.coord.waves_completed, i3.coord.promotions, i3.coord.reclaimed_code_pages)
};
"#;
    let _ = assert_4way_and_elf(
        "r9_live_evolve_standalone",
        &format!("{lev_src}\n{standalone_driver}"),
        "tuple:(bool:true,int:2,int:1,int:1)",
    )?;

    let deps = "lsp_core/dag lsp_core/unit_image lsp_core lsp_handlers/hover_inlay \
        lsp_core/live_evolve/reconcile lsp_core/live_evolve/stack_patch lsp_core/live_evolve \
        lsp_core/live_evolve/slot_ops lsp_core/live_evolve/telemetry \
        repl/futamura_parse repl/futamura_zir repl/futamura";
    let mut composed = String::new();
    for rel in deps.split_whitespace() {
        composed.push_str(&read_zed(&format!("zed/tooling/{rel}.zed"))?);
        composed.push('\n');
    }
    composed.push_str(&lev_src);
    composed.push_str(
        r#"
main() -> (bool, int, int, int) = {
    local lsp_st = le_handle_live_status(le_build_session(8, lsp_cap_live_patch() + lsp_cap_eval(), true), 0);
    local repl_val = match rfut_session_new(8, 1, 0, 768) {
        #invalidConfig -> -1,
        s0 -> match rfut_define_fn(s0, 0, 2000, 1000, 2, 1, 0, 2) {
            #invalidSlot -> -2, #invalidConfig -> -2, #capDenied -> -2,
            s1 -> match rfut_call_slot(s1, 0, 10) { #invalidSlot -> -3, #fnRemoved -> -3, #capDenied -> -3, o -> o.val },
        },
    };
    local lev_call = lev_invoke_slot(lev_build_coord(8, lev_cap_eval() + lev_cap_live_patch(), 2), 0, 10);
    local ok = lsp_st.ok && repl_val == 21 && lev_call.ok && lev_call.value == 21 && lev_verify_conservation(lev_call.coord) == 0;
    (ok, lsp_st.active_slots, repl_val, lev_call.value)
};
"#,
    );
    let comp_out = run_jit(
        &compile_checked("r9_live_evolve_composed.zed", &composed)?,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(comp_out.live_objects, 0);
    assert_eq!(comp_out.canonical, "tuple:(bool:true,int:8,int:21,int:21)");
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

#[test]
fn r9_live_evolve_24_wave_endurance_lockstep_zero_leaks() -> TestRes {
    let eval_cap = EvalCap::pure(200, "endurance-24w");
    let eval_patch_cap = LivePatchCap::new(200, "endurance-24w");
    let cfg = LiveTableConfig::for_profile(ReactivityProfile::Playground).with_jit_threshold(3);
    let mut code_tbl = LiveCodeTable::new(cfg);
    let p_cap = PatchCap::new(PortCaps::stdio().with_clock(true), true);
    let mut eng = LivePatchEngine::new();
    let mut rt = RtContext::default();
    let mut stack = LiveStackSnapshot::default();
    let h = compute_body_alpha_hash;
    let arg_d = h(b"arg0");

    let mut sls = Vec::new();
    for i in 0..4usize {
        let cs = if i == 0 { vec![] } else { vec![sls[i - 1]] };
        let sp = patch_spec(
            &format!("f{i}"),
            "int->int",
            format!("f{i}_v1").as_bytes(),
            cs,
        );
        sls.push(eng.code.live_add_fn(&p_cap, sp)?);
    }
    let (s0, s1, s3) = (sls[0], sls[1], sls[3]);
    for (sl, tag, txt) in [
        (s3, &b"f3_v1"[..], "clean_memo"),
        (s0, &b"f0_v1"[..], "leaf_v1"),
    ] {
        let w = rt.heap.alloc_rope_str_owned(txt)?;
        let _ = eng
            .values
            .insert_memo_cell(&rt.heap, sl, h(tag), arg_d, w)?;
    }
    let sig0 = eng.code.get(s0).ok_or("s0")?.sig_hash;
    let env0 = vec![rt.heap.alloc_rope_str_owned("env0")?];
    let _ = eng.values.insert_closure(s0, sig0, h(b"cap_v1"), env0);
    for (id, sl, tag, diff) in [(1, s0, &b"h1"[..], true), (2, s1, &b"h2"[..], false)] {
        eng.values.insert_handle(RetainedHandleEntry {
            handle_id: HandleId(id),
            owner_slot: sl,
            descriptor_digest: h(tag),
            diffable: diff,
            active: true,
        });
    }

    // Waves 1..=4: LiveAddFn + adaptive InterpretedZir -> NativeCodePage promotion.
    let mut eval_slots = Vec::new();
    for w in 1..=4usize {
        let src = format!("fn_w{w}(x: int) -> int = x * {} + {w};", w + 1);
        let eslot = code_tbl.live_add_fn(
            &eval_patch_cap,
            compile_source_to_zir(&eval_cap, &src)?,
            ExecutionTier::InterpretedZir,
        )?;
        let (x10, exp) = (
            [Value::Int(Int::from(10))],
            Value::Int(Int::from(10 * (w as i64 + 1) + w as i64)),
        );
        assert_eq!(code_tbl.live_invoke(eslot, &x10)?, exp);
        assert_eq!(
            code_tbl.slot_snapshot(eslot)?.tier,
            ExecutionTier::InterpretedZir
        );
        assert_eq!(code_tbl.live_invoke(eslot, &x10)?, exp);
        assert_eq!(code_tbl.live_invoke(eslot, &x10)?, exp);
        assert_eq!(
            code_tbl.slot_snapshot(eslot)?.tier,
            ExecutionTier::NativeCodePage
        );
        eval_slots.push(eslot);
    }
    assert_eq!(code_tbl.stats().promotions, 4);

    // Waves 5..=8: Checkpoint 1 AlphaCutoff.
    for _ in 5..=8 {
        let edits = [(s0, patch_spec("f0", "int->int", b"f0_v1", vec![]))];
        let rep = run_simple_txn(&mut eng, &mut rt, &mut stack, &base_req(&p_cap, &edits))?;
        assert!(rep.checkpoint == ChangeCheckpoint::AlphaCutoff && rep.recompiled_count == 0);
    }

    // Waves 9..=14: Checkpoint 2 BodyOnlyCutoff + QSBR pin -> replace -> unpin/drain.
    for w in 9..=14usize {
        let pin = code_tbl.pin_epoch();
        let pid = code_tbl.slot_page_id(eval_slots[0]).ok_or("page id")?;
        let nz = compile_source_to_zir(&eval_cap, &format!("fn_w1(x: int) -> int = x * 2 + {w};"))?;
        let _ = code_tbl.live_replace_fn(&eval_patch_cap, eval_slots[0], nz, None)?;
        assert!(
            code_tbl.retired_code_pages() == 1
                && code_tbl.drain_epochs() == 0
                && code_tbl.retired_code_pages() == 1
                && code_tbl.is_page_resident(pid)
                && code_tbl.unpin_epoch(pin)
        );
        assert!(
            code_tbl.drain_epochs() == 1
                && code_tbl.retired_code_pages() == 0
                && !code_tbl.is_page_resident(pid)
        );
        assert_eq!(
            code_tbl.live_invoke(eval_slots[0], &[Value::Int(Int::from(5))])?,
            Value::Int(Int::from(10 + w as i64))
        );

        let edits = [(
            s0,
            patch_spec("f0", "int->int", format!("f0_body_w{w}").as_bytes(), vec![]),
        )];
        let rep = eng.apply_patch_transaction(
            &mut rt.heap,
            &mut stack,
            &base_req(&p_cap, &edits),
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

    // Waves 15..=20: Checkpoint 3 InterfaceDirtyCone across 4-slot caller chain.
    for w in 15..=20usize {
        let tag = format!("f0_iface_w{w}");
        let edits = [(
            s0,
            patch_spec("f0", &format!("int->sig_w{w}"), tag.as_bytes(), vec![]),
        )];
        let h_patch = BTreeMap::from([(HandleId(1), compute_body_alpha_hash(tag.as_bytes()))]);
        let mut req = base_req(&p_cap, &edits);
        req.new_handle_descriptors = &h_patch;
        let rep = eng.apply_patch_transaction(
            &mut rt.heap,
            &mut stack,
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

    // Waves 21..=24: LiveRemoveFn -> `#fnRemoved` fail-closed + zero-leak teardown.
    for eslot in eval_slots {
        code_tbl.live_remove_fn(&eval_patch_cap, eslot)?;
        assert!(matches!(
            code_tbl.live_invoke(eslot, &[Value::Int(Int::from(1))]),
            Err(LiveEvalError::FnRemoved { .. })
        ));
    }
    assert!(code_tbl.drain_epochs() == 4 && code_tbl.retired_code_pages() == 0);
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert!(rt.heap.live_objects() == 0 && eng.code.retired_page_count() == 0);

    // Pure-Zed lockstep 24-wave endurance + non-tautological conservation tamper test.
    let lev_src = read_zed("zed/tooling/live_evolve.zed")?;
    let endurance_zed = format!(
        "{lev_src}\n{}",
        r#"
mk_r(sid: int, a: int, s: int, m: int, d: int, dr: [int], rh: int) -> LevPatchReq = LevPatchReq(
    slot_id: sid, new_alpha: a, new_sig: s, new_mul: m, new_add: d, req_caps: lev_cap_live_patch(),
    zir_hash: lev_expected_zir_hash(a, s, lev_cap_live_patch(), false, false), rc_ok: true, trace_ok: true,
    uses_secret: false, is_untrusted: false, writes_ext: false, force_native: true, dirty_roots: dr, new_root_hash: rh, capture_changed: false,
);
main() -> (bool, int, int, int, int, int) = {
    local caps = lev_cap_eval() + lev_cap_live_patch() + lev_cap_sandbox_replay();
    local add_st = loop i {
        while i < 4; initial cur = lev_build_coord(4, caps, 3); initial ok = true; local a = 3000 + i; local s = 1500 + i;
        local ao = lev_add_fn(cur, a, s, i + 2, i + 1, lev_cap_live_patch(), lev_expected_zir_hash(a, s, lev_cap_live_patch(), false, false), true, true, false, false, false);
        local sid = ao.coord.slot_count - 1;
        local k1 = lev_invoke_slot(ao.coord, sid, 10); local k2 = lev_invoke_slot(k1.coord, sid, 10); local k3 = lev_invoke_slot(k2.coord, sid, 10);
        cur' = k3.coord; ok' = ok && ao.ok && k1.ok && k2.ok && k3.ok && k3.promoted && k1.value == k3.value;
    };
    local alp_st = loop i {
        while i < 4; initial cur = add_st.cur; initial ok = add_st.ok;
        local po = lev_patch_wave(cur, mk_r(0, 2000, 1000, 2, 1, [], 5000), lev_idle_stack());
        cur' = po.coord; ok' = ok && po.ok && po.checkpoint == lev_cp_alpha_cutoff() && po.recompiled_count == 0;
    };
    local body_st = loop i {
        while i < 6; initial cur = alp_st.cur; initial ok = alp_st.ok;
        local po = lev_patch_wave(lev_pin_epoch(cur), mk_r(4, 4100 + i, 1500, 2, 9 + i, [], 5000), lev_idle_stack());
        local held = lev_drain_epochs(po.coord, po.coord.live_epoch);
        local dr = lev_unpin_epoch(held);
        cur' = dr; ok' = ok && po.ok && po.checkpoint == lev_cp_body_cutoff() && held.retired_code_pages == 1 && held.reclaimed_code_pages == cur.reclaimed_code_pages && dr.retired_code_pages == 0 && dr.reclaimed_code_pages == cur.reclaimed_code_pages + 1;
    };
    local iface_st = loop i {
        while i < 6; initial cur = body_st.cur; initial ok = body_st.ok;
        local po = lev_patch_wave(cur, mk_r(0, 5100 + i, 6100 + i, 3, 2, [0, 1, 2, 3], 7100 + i), lev_idle_stack());
        cur' = po.coord; ok' = ok && po.ok && po.checkpoint == lev_cp_iface_cone() && po.recompiled_count == 4 && po.retired_code_pages == 0;
    };
    local rem_st = loop i {
        while i < 4; initial cur = iface_st.cur; initial ok = iface_st.ok;
        local ro = lev_remove_fn(cur, 4 + i); local bad = lev_invoke_slot(ro.coord, 4 + i, 1);
        cur' = ro.coord; ok' = ok && ro.ok && !bad.ok && bad.err_code == lev_err_fn_removed() && ro.retired_code_pages == 0;
    };
    local tampered = rem_st.cur with { live_objects_total = rem_st.cur.live_objects_total + 1 };
    local fin_st = loop i {
        while i < 4; initial cur = rem_st.cur; initial ok = true;
        local ro = lev_remove_fn(cur, i); cur' = ro.coord; ok' = ok && ro.ok && ro.retired_code_pages == 0;
    };
    local all_ok = rem_st.ok && fin_st.ok && lev_verify_conservation(rem_st.cur) == 0 && lev_verify_conservation(tampered) > 0 && lev_verify_conservation(fin_st.cur) == 0 && fin_st.cur.live_objects_total == 0 && fin_st.cur.live_handles_total == 0 && fin_st.cur.retired_code_pages == 0;
    (all_ok, rem_st.cur.waves_completed, rem_st.cur.promotions, rem_st.cur.alpha_cutoffs, rem_st.cur.body_cutoffs, rem_st.cur.iface_cones)
};
"#
    );
    let out = run_jit(
        &compile_checked("r9_live_evolve_24w.zed", &endurance_zed)?,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.live_objects, 0);
    assert_eq!(
        out.canonical,
        "tuple:(bool:true,int:24,int:4,int:4,int:6,int:6)"
    );
    Ok(())
}

#[test]
fn r9_live_evolve_4tier_idempotent_security_and_rfc8259_json() -> TestRes {
    let p_cap = PatchCap::new(PortCaps::stdio().with_clock(true), true);
    let (mut rt, mut eng) = (RtContext::default(), LivePatchEngine::new());
    let h = compute_body_alpha_hash;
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

    let slice_x = h(b"slice_x");
    let ep_m = eng.code.get(s_mid).ok_or("m")?.epoch;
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
    let surv_x = OsrLocalSpec::Surviving {
        ty: FieldTypeTag::Int,
        slice_hash: slice_x,
    };
    let osr_spec = OsrTargetSpec {
        new_pc: 12,
        region_skeleton_hash: h(b"skel_v1"),
        prefix_effects_hash: h(b"eff_v1"),
        required_locals: BTreeMap::from([("x".to_owned(), surv_x)]),
        expected_handles: BTreeSet::new(),
    };
    let osr_map = BTreeMap::from([(s_mid, osr_spec)]);
    let e1 = [(s_mid, patch_spec("mid", "->int", b"m3_t1", vec![]))];
    let mut req1 = base_req(&p_cap, &e1);
    req1.osr_targets = &osr_map;
    let r1 = run_simple_txn(&mut eng, &mut rt, &mut stack, &req1)?;
    assert!(
        r1.selected_tier == RecoveryTier::Tier1StructuralOsr
            && r1.osr_migrated_frames == 1
            && rt.heap.live_objects() == 0
    );

    let arg_h = h(b"kv_key_1=val_1");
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
    let mut check_tier = |body: &[u8], flags: u8, want: Rt| -> TestRes {
        let (idemp, pres, use_cp) = (flags & 1 != 0, flags & 2 != 0, flags & 4 != 0);
        stack.frames[1].committed_external_writes = vec![ExternalWriteRecord {
            port_op: if idemp { "kv.put" } else { "net.send" }.to_owned(),
            arg_digest: arg_h,
            idempotent_write: idemp,
        }];
        let ed = [(s_mid, patch_spec("mid", "->int", body, vec![]))];
        let mut rq = base_req(&p_cap, &ed);
        rq.replay_log = &replay;
        rq.wind_forward = Some(&|_, entries| Ok(entries.len()));
        if pres {
            rq.preserved_idempotent_writes = &preserved;
        }
        if use_cp {
            rq.effect_policy = IrreversibleEffectPolicy::ReplayFromWaveCheckpoint;
            rq.wave_checkpoint = Some(&cp);
            rq.policy_b_sandbox = Some(&sandbox);
        }
        let rep = run_simple_txn(&mut eng, &mut rt, &mut stack, &rq)?;
        let prom = usize::from(want == Rt::Tier2PureRewindReplay);
        assert!(
            rep.selected_tier == want
                && rep.idempotent_tier2_promotions == prom
                && rep.duplicated_external_writes == 0
        );
        if want == Rt::Tier3DeferToBoundary {
            assert_eq!(eng.complete_deferred_frames(&mut stack), 1);
        }
        Ok(())
    };
    check_tier(b"m4_t2", 3, Rt::Tier2PureRewindReplay)?;
    check_tier(b"m5_drop", 1, Rt::Tier3DeferToBoundary)?;
    check_tier(b"m6_non", 2, Rt::Tier3DeferToBoundary)?;
    check_tier(b"m7_t3b", 4, Rt::Tier3WaveCheckpoint)?;
    eng.shutdown_and_verify_zero_leaks(&mut rt.heap, &mut stack)?;
    assert_eq!(rt.heap.live_objects(), 0);

    // Security, capability & forged `ZEDLIVE` envelope fail-closed matrix (Rust).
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

    // Pure-Zed lockstep 4-tier + Ch. 5.9 + security/envelope + RFC-8259 JSON report.
    let lev_src = read_zed("zed/tooling/live_evolve.zed")?;
    let zed_driver = format!(
        "{lev_src}\n{}",
        r#"
mk_snap(sb: bool, osr: int, wc: int, idemp: int, pres: int) -> LevStackSnap = LevStackSnap(
    depth: 2, sandbox_mode: sb, wave_checkpoint_depth: 0, frame_slot: [0, 1], frame_local_rcs: [1, 2],
    frame_must_consume: [0, 1], frame_uncommitted_txn: [0, 1], frame_port_log_cursor: [0, 1],
    frame_osr_ready: [1, osr], frame_schema_compat: [0, 0], frame_stale_closure: [0, 0],
    frame_port_reads_logged: [1, 1], frame_ext_write_count: [0, wc], frame_ext_write_idemp: [0, idemp], frame_ext_write_preserved: [0, pres],
);
main() -> Utf8String = {
    local caps = lev_cap_eval() + lev_cap_live_patch() + lev_cap_sandbox_replay();
    local dep = [0, 2, 0, 0]; local tomb = [0, 0, 0, 0];
    local s0 = lev_decide_stack_recovery(mk_snap(false, 0, 0, 0, 0), [0, 0, 0, 0], tomb, 2, caps);
    local s1 = lev_decide_stack_recovery(mk_snap(false, 1, 0, 0, 0), dep, tomb, 2, caps);
    local s2 = lev_decide_stack_recovery(mk_snap(false, 0, 1, 1, 1), dep, tomb, 2, caps);
    local s3d = lev_decide_stack_recovery(mk_snap(false, 0, 1, 1, 0), dep, tomb, 2, caps);
    local s3n = lev_decide_stack_recovery(mk_snap(false, 0, 1, 0, 1), dep, tomb, 2, caps);
    local s3b = lev_decide_stack_recovery(mk_snap(true, 0, 1, 0, 0), dep, tomb, 2, caps);
    local s3x = lev_decide_stack_recovery(mk_snap(true, 0, 1, 0, 0), dep, tomb, 2, lev_cap_eval());
    local sc1 = lev_check_security(caps, lev_cap_live_patch(), 99, 1001, lev_expected_zir_hash(99, 1001, lev_cap_live_patch(), true, false), true, true, true, false, false);
    local sc2 = lev_check_security(caps + lev_cap_secret(), lev_cap_live_patch(), 99, 1001, lev_expected_zir_hash(99, 1001, lev_cap_live_patch(), true, true), true, true, true, true, false);
    local sc3 = lev_check_security(caps, lev_cap_live_patch(), 99, 1001, lev_expected_zir_hash(99, 1001, lev_cap_live_patch(), false, true), true, true, false, true, true);
    local eg = lev_verify_envelope(lev_env_magic(), 1, 1, 0, 99, 1001, 64, lev_expected_env_digest(1, 99, 1001, 64));
    local eb = lev_verify_envelope(lev_env_magic(), 1, 1, 0, 99, 1001, 64, 12345);
    local po = lev_patch_wave(lev_build_coord(4, caps, 2), LevPatchReq(
        slot_id: 1, new_alpha: 9001, new_sig: 1001, new_mul: 3, new_add: 4, req_caps: lev_cap_live_patch(),
        zir_hash: lev_expected_zir_hash(9001, 1001, lev_cap_live_patch(), false, false), rc_ok: true, trace_ok: true,
        uses_secret: false, is_untrusted: false, writes_ext: false, force_native: true, dirty_roots: [1], new_root_hash: 8888, capture_changed: false,
    ), mk_snap(false, 0, 1, 1, 1));
    local ok = s0.recovery_tier == lev_rec_tier0() && s1.recovery_tier == lev_rec_tier1_osr()
        && s2.recovery_tier == lev_rec_tier2_rewind() && s2.idempotent_tier2_promotions == 1
        && s3d.recovery_tier == lev_rec_tier3_defer() && s3d.idempotent_tier2_promotions == 0
        && s3n.recovery_tier == lev_rec_tier3_defer() && s3b.recovery_tier == lev_rec_tier3_checkpoint()
        && s3x.recovery_tier == lev_rec_tier3_defer() && sc1 == lev_err_cap_denied()
        && sc2 == lev_err_cap_denied() && sc3 == lev_err_cap_denied() && eg == lev_ok() && eb == lev_err_envelope()
        && po.ok && po.recovery_tier == lev_rec_tier2_rewind() && po.idempotent_tier2_promotions == 1
        && lev_int_str(-9223372036854775807 - 1) == "-9223372036854775808";
    lev_format_verify_report_json(po.coord, po.checkpoint, po.tier, po.recovery_tier, po.duplicated_external_writes, ok, true)
};
"#
    );
    let jit_out = run_jit(
        &compile_checked("r9_live_evolve_4tier.zed", &zed_driver)?,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit_out.live_objects, 0);
    let raw_json = unescape_surface_string(&jit_out.surface)?;
    validate_rfc8259_json(&raw_json).map_err(|e| format!("bad JSON: {e}: {raw_json}"))?;
    assert!(
        validate_rfc8259_json("{\"bad\":}").is_err()
            && validate_rfc8259_json("{\"a\":1} junk").is_err()
    );
    for needle in [
        "\"schema\":\"zed.live_evolve.verify.v1\"",
        "\"ok\":true",
        "\"recovery_tier\":\"Tier2PureRewindReplay\"",
        "\"idempotent_tier2_promotions\":1",
        "\"retired_code_pages\":0",
        "\"leaked_objects\":0",
        "\"duplicated_external_writes\":0",
        "\"four_mode_agreed\":true",
        "\"aot_verified\":true",
    ] {
        assert!(raw_json.contains(needle), "missing {needle}: {raw_json}");
    }
    Ok(())
}
