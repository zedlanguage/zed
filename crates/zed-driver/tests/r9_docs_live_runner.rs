//! End-to-end verification of the Live Reactive Documentation Playground
//! (`R9-01c/docs-live-runner`, `design/05-compilation-and-runtime/07-reactivity-and-staging-theory.md`):
//!
//! 1. Pure-Zed reactive playground modules (`zed/tooling/reactive_playground/profiles.zed`
//!    and `zed/tooling/reactive_playground.zed`) parse with zero errors, format idempotently,
//!    pass `CheckConfig::UNIFORM_BLOCKS`, and pass 4-way differential parity
//!    (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, zero compiler
//!    symbols across defined and undefined, zero host rpaths, `live_objects() == 0`).
//! 2. Native JIT verification of the 5-tier `ChangeStratum` lattice, 4-axis `ReactivityProfile`
//!    invariance (`#tiny == #balanced == #throughput == #playground == FreshBatch`),
//!    `@cryptosafe`/`#secret` isolation, `#untrusted` caps, trap-safe hoisting, and fail-closed checks.
//! 3. Live cross-validation bridging `zed/backend/wasm/wasi.zed` (real V8 Browser Runtime Shim
//!    Wasm bytes), `zed/tooling/reactive_playground.zed` (Zed JIT), and Node 22 execution of
//!    `docs/site/runtime/test_reactive_runner.mjs` (bit-exact cross-language agreement).
//! 4. Offline & LOC hygiene audit for all `docs/site/runtime/*` assets.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, format_source_with_mode, inspect_elf64,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_docs_runner_{tag_name}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_repo_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn compile_checked_with_mode(
    name: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<CompiledUnit, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::DOT_ASSIGN);
    let mut interner = zed_intern::Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        parsed.errors.is_empty(),
        "[{name}] parse errors: {:?}",
        parsed.errors
    );
    let fmt1 = format_source_with_mode(name, src, mode)?;
    let fmt2 = format_source_with_mode(name, &fmt1.formatted, mode)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "[{name}] formatter not idempotent"
    );

    let unit = compile_source_with_mode(name, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{name}] zed-check diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn compile_checked_default(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    compile_checked_with_mode(name, src, SyntaxMode::DotAssign)
}

fn verify_four_way_and_elf_audit(tag_name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked_default(&format!("{tag_name}.zed"), src)?;
    let rep = verify_differential_with_mode(
        tag_name,
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1, "[{tag_name}] duplicated check");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag_name}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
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
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag_name)?;
    let exe_path = tmp.path().join(tag_name);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag_name}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag_name}] AOT run failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.aot_canonical);
    Ok(rep.aot_canonical)
}

fn compile_unit_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let cfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(&elab.module, &elab.rc_plan, cfg)?)
}

fn call_jit_int(
    jit: &JitModule,
    unit: &CompiledUnit,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("symbol `{fn_name}` not interned"))?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_by_name_owned(sym, ctx, &refs)?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or_else(|| format!("`{fn_name}` did not return int"))?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after `{fn_name}`");
    Ok(val)
}

fn call_jit_ints(
    jit: &JitModule,
    unit: &CompiledUnit,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[OwnedWord],
) -> Result<Vec<i64>, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("symbol `{fn_name}` not interned"))?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_by_name_owned(sym, ctx, &refs)?;
    let vals = {
        let wref = out.as_ref(&ctx.heap)?;
        let items = match ctx.heap.inspect_obj_tag(wref)? {
            ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                ctx.heap.inspect_pvec_items(wref)?
            }
            ObjTag::Array => ctx.heap.inspect_array_items(wref)?,
            ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(wref)?,
            other => return Err(format!("unexpected sequence tag {other:?}").into()),
        };
        let mut buf = Vec::with_capacity(items.len());
        for item in items {
            let v = item.as_word().as_int().ok_or("non-int element in Vec")?;
            buf.push(v);
        }
        buf
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after `{fn_name}`");
    Ok(vals)
}

#[test]
fn reactive_playground_zed_modules_pass_uniform_blocks_and_four_way_parity() -> TestRes {
    let prof_src = read_repo_file("zed/tooling/reactive_playground/profiles.zed")?;
    let pg_src = read_repo_file("zed/tooling/reactive_playground.zed")?;

    let c_prof = verify_four_way_and_elf_audit("r9_pg_profiles", &prof_src)?;
    let n_prof: i64 = c_prof
        .strip_prefix("int:")
        .ok_or("non-int profiles result")?
        .parse()?;
    assert!(n_prof >= 40_000, "profiles self-check failed: {n_prof}");

    let c_pg = verify_four_way_and_elf_audit("r9_pg_engine", &pg_src)?;
    let n_pg: i64 = c_pg
        .strip_prefix("int:")
        .ok_or("non-int pg result")?
        .parse()?;
    assert!(n_pg >= 20_000, "playground self-check failed: {n_pg}");

    let composed = format!(
        "{}\n\n{}\n\nmain() -> int = prof_self_check() + pg_self_check();\n",
        strip_main(&prof_src),
        strip_main(&pg_src)
    );
    let c_all = verify_four_way_and_elf_audit("r9_pg_composed", &composed)?;
    assert_eq!(c_all, format!("int:{}", n_prof + n_pg));
    Ok(())
}

fn build_combined_playground_driver() -> Result<String, Box<dyn Error>> {
    let prof_src = strip_main(&read_repo_file(
        "zed/tooling/reactive_playground/profiles.zed",
    )?);
    let pg_src = strip_main(&read_repo_file("zed/tooling/reactive_playground.zed")?);
    let driver = r#"
// Exact 8-node workbench DAG mirroring `SAMPLE_PROGRAM` in `test_reactive_runner.mjs`:
//  0: base_factor = Const(7)                  [@static, c=10]
//  1: cfg_scale   = InitInput(100)            [@initOnce, c=80]
//  2: pre_table   = Mul(1, 0)                 [c=120]
//  3: slider      = WaveInput(42)             [@reactive, c=10]
//  4: band        = Bucket(3, 10)             [@narrow, c=180]
//  5: mapped      = LutMix(4, 3)              [@lut(16), c=180]
//  6: total       = Add(5, 2)                 [c=90]
//  7: key_sched   = SecretOp(3, 0)            [@cryptosafe #secret, c=64]
local make_workbench(profile_id: int) -> PgState =
    pg_init_state(
        profile_id,
        true,
        [0, 1, 6, 3, 10, 11, 4, 12],
        [0, 0, 1, 0, 3, 4, 5, 3],
        [0, 0, 0, 0, 0, 0, 2, 0],
        [7, 100, 0, 42, 10, 3, 0, 99],
        [0, 0, 0, 0, 8, 0, 0, 1],
        [10, 80, 120, 10, 180, 180, 90, 64],
        [8, 8, 8, 8, 8, 8, 8, 8],
        [0, 0, 0, 0, 0, 16, 0, 0],
        [8, 8, 8, 8, 8, 8, 8, 8],
    );

// Returns [v0, v1, v2, evals1, cutoffs1, memoCount, hoistCount, foldCount, lutCount, batchMatch]
wb_profile_snapshot(profile_id: int) -> Vec(int) {
    s0 = make_workbench(profile_id);
    s1 = pg_eval_wave(s0, 3, 45);
    s2 = pg_eval_wave(s1, 3, 73);
    b1 = pg_eval_batch(s1, -1, 0);
    b2 = pg_eval_batch(s2, -1, 0);
    eq1 = loop i {
        while i < s1.n;
        initial .ok = 1;
        ok' = if ok == 0 || pg_get(s1.values, i, -1) != pg_get(b1, i, -2) { 0 } else { 1 };
    }.ok;
    eq2 = loop i {
        while i < s2.n;
        initial .ok = eq1;
        ok' = if ok == 0 || pg_get(s2.values, i, -1) != pg_get(b2, i, -2) { 0 } else { 1 };
    }.ok;
    [
        pg_get(s0.values, 6, -1),
        pg_get(s1.values, 6, -1),
        pg_get(s2.values, 6, -1),
        s1.last_eval_count,
        s1.last_cutoff_hits,
        s0.memo_count,
        s0.hoist_count,
        s0.fold_count,
        s0.lut_count,
        eq2,
    ]
}

wb_verify_security_and_trap_safety() -> int {
    // 1. Secret taint propagation MUST clamp to HotTransient (4) & InlineRecompute (5) even under #throughput with dom_k=8!
    sec_st = pg_init_state(
        2, true,
        [3, 11, 11],
        [0, 0, 1],
        [0, 0, 0],
        [5, 1, 2],
        [1, 8, 0],
        [10, 500, 500],
        [8, 8, 8],
        [0, 8, 8],
        [8, 8, 8],
    );
    ok_sec = if pg_get(sec_st.strata, 1, 0) == 4 && pg_get(sec_st.strata, 2, 0) == 4 && pg_get(sec_st.actions, 1, 0) == 5 && pg_get(sec_st.actions, 2, 0) == 5 && sec_st.lut_count == 0 && sec_st.memo_count == 0 { 1 } else { 0 };

    // 2. Trap-safe hoisting: fallible Div (op=7) with min_trips=0 MUST NOT hoist without FLAG_TOTAL/FLAG_LAZY_GUARD.
    trap_st = pg_init_state(
        1, true,
        [1, 0, 7, 7],
        [0, 0, 1, 1],
        [0, 0, 0, 0],
        [2, 100, 0, 0],
        [0, 0, 0, 32],
        [80, 10, 200, 200],
        [8, 8, 8, 8],
        [0, 0, 0, 0],
        [8, 8, 0, 0],
    );
    ok_trap = if pg_get(trap_st.actions, 2, -1) == 5 && pg_get(trap_st.actions, 3, -1) == 2 { 1 } else { 0 };

    // 3. Fail-closed checks: bad profile, cyclic/OOB operand, mismatched len, negative cost, non-WaveInput edit.
    bad_prof = pg_init_state(9, true, [0], [0], [0], [1], [0], [10], [8], [0], [1]);
    bad_cyc = pg_init_state(1, true, [0, 4], [0, 1], [0, 0], [1, 0], [0, 0], [10, 10], [8, 8], [0, 0], [1, 1]);
    bad_len = pg_init_state(1, true, [0, 0], [0], [0, 0], [1, 1], [0, 0], [10, 10], [8, 8], [0, 0], [1, 1]);
    bad_neg = pg_init_state(1, true, [0], [0], [0], [1], [0], [-5], [8], [0], [1]);
    bad_edit = pg_eval_wave(trap_st, 0, 99);
    ok_fc = (if bad_prof.status == -1 { 1 } else { 0 })
        + (if bad_cyc.status == -1 { 1 } else { 0 })
        + (if bad_len.status == -1 { 1 } else { 0 })
        + (if bad_neg.status == -1 { 1 } else { 0 })
        + (if bad_edit.status == -1 { 1 } else { 0 });

    // 4. Division-by-zero error propagation across waves matches fresh batch & breaks early cutoff when err flips.
    dz0 = pg_init_state(
        3, true,
        [0, 3, 7],
        [0, 0, 0],
        [0, 0, 1],
        [0, 0, 0],
        [0, 0, 8],
        [10, 10, 200],
        [8, 8, 8],
        [0, 0, 0],
        [1, 1, 1],
    );
    dz1 = pg_eval_wave(dz0, 1, 5);
    ok_dz = if pg_get(dz0.errs, 2, 0) == 1 && pg_get(dz1.errs, 2, 1) == 0 && dz1.last_cutoff_hits == 0 { 1 } else { 0 };

    ok_sec * 1000 + ok_trap * 100 + ok_dz * 10 + ok_fc
}

main() -> int = wb_verify_security_and_trap_safety();
"#;
    Ok(format!("{prof_src}\n\n{pg_src}\n\n{driver}"))
}

#[test]
fn reactive_playground_jit_proves_profile_invariance_security_and_trap_safety() -> TestRes {
    let combined = build_combined_playground_driver()?;
    let unit = compile_checked_default("r9_pg_driver.zed", &combined)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    assert_eq!(
        call_jit_int(
            &jit,
            &unit,
            &mut ctx,
            "wb_verify_security_and_trap_safety",
            &[]
        )?,
        1115
    );

    let mut ref_vals = None;
    for prof_id in 0..4i64 {
        let snap = call_jit_ints(
            &jit,
            &unit,
            &mut ctx,
            "wb_profile_snapshot",
            &[OwnedWord::int(prof_id)],
        )?;
        assert_eq!(snap.len(), 10);
        assert_eq!(snap[9], 1, "Reactive != Batch for profile {prof_id}");
        let vals = [snap[0], snap[1], snap[2]];
        if let Some(prev) = ref_vals {
            assert_eq!(vals, prev, "Profile invariance violated for {prof_id}");
        } else {
            ref_vals = Some(vals);
        }
        assert_eq!(vals, [767, 767, 800]);
        if prof_id == 0 {
            assert_eq!(snap[5], 0, "#tiny must admit 0 MemoCheckpoints");
            assert_eq!(snap[4], 0, "#tiny has 0 early-cutoff hits");
            assert_eq!(snap[3], 5, "#tiny re-evaluates all 5 hot-path nodes");
        } else {
            assert_eq!(snap[5], 2, "profile {prof_id} admits 2 MemoCheckpoints");
            assert_eq!(snap[4], 1, "profile {prof_id} triggers 1 early-cutoff hit");
            assert_eq!(
                snap[3], 3,
                "profile {prof_id} evaluates only 3 nodes on cutoff"
            );
        }
    }
    Ok(())
}

#[test]
fn reactive_playground_cross_validates_wasm_shim_and_node_browser_runner() -> TestRes {
    // 1. Emit the REAL V8-valid Browser Runtime Shim Wasm bytes directly from `zed/backend/wasm/wasi.zed`!
    let wasi_src = read_repo_file("zed/backend/wasm/wasi.zed")?;
    let wasi_driver = format!(
        "{}\n\nmain() -> int = wasm_wasi_self_check();\n",
        strip_main(&wasi_src)
    );
    let wasi_unit =
        compile_checked_with_mode("r9_wasi_shim.zed", &wasi_driver, SyntaxMode::DotAssign)?;
    let wasi_jit = compile_unit_jit(&wasi_unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let shim_ints = call_jit_ints(
        &wasi_jit,
        &wasi_unit,
        &mut ctx,
        "wasm_wasi_emit_browser_shim_module",
        &[],
    )?;
    let mut shim_bytes = Vec::with_capacity(shim_ints.len());
    for v in shim_ints {
        shim_bytes.push(u8::try_from(v).map_err(|_| format!("invalid wasm byte {v}"))?);
    }
    assert_eq!(&shim_bytes[0..4], b"\0asm", "expected Wasm magic");
    assert!(shim_bytes.len() > 250, "unexpectedly tiny browser shim");

    // Verify `reactive_runner.js` replaced the legacy `DEFAULT_BROWSER_SHIM_WASM` stub
    // with real `zedc`-compiled standalone Wasm modules under `docs/site/wasm/`.
    let runner_js = read_repo_file("docs/site/runtime/reactive_runner.js")?;
    assert!(
        !runner_js.contains("DEFAULT_BROWSER_SHIM_WASM"),
        "reactive_runner.js must not reintroduce the legacy DEFAULT_BROWSER_SHIM_WASM stub"
    );
    let playground_wasm = fs::read(repo_root().join("docs/site/wasm/zed_playground.wasm"))?;
    assert_eq!(
        &playground_wasm[0..4],
        b"\0asm",
        "docs/site/wasm/zed_playground.wasm must be a real Wasm binary"
    );

    let tmp = TempDirGuard::new("wasm_shim")?;
    let wasm_path = tmp.path().join("browser_shim.wasm");
    fs::write(&wasm_path, &shim_bytes)?;

    // 2. Run Node 22 automated browser runner suite with the live `wasi.zed` Wasm shim + cross-check JSON!
    let test_mjs = repo_root().join("docs/site/runtime/test_reactive_runner.mjs");
    let node_out = Command::new("node")
        .arg(&test_mjs)
        .env("ZED_BROWSER_SHIM_WASM", &wasm_path)
        .env("ZED_CROSS_CHECK_JSON", "1")
        .output()?;
    assert!(
        node_out.status.success(),
        "Node reactive runner suite failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr),
    );
    let stdout = String::from_utf8(node_out.stdout)?;
    assert!(
        stdout.contains("REACTIVE_RUNNER_TESTS_OK"),
        "missing success marker in Node output:\n{stdout}"
    );
    let json_line = stdout
        .lines()
        .find_map(|l| l.strip_prefix("CROSS_CHECK_JSON="))
        .ok_or("missing CROSS_CHECK_JSON line from Node runner")?;

    // 3. Cross-validate EVERY metric across ALL 4 profiles against Pure-Zed `reactive_playground.zed` JIT!
    let combined = build_combined_playground_driver()?;
    let pg_unit = compile_checked_default("r9_pg_xcheck.zed", &combined)?;
    let pg_jit = compile_unit_jit(&pg_unit)?;
    for (prof_id, prof_name) in [
        (0i64, "#tiny"),
        (1, "#balanced"),
        (2, "#throughput"),
        (3, "#playground"),
    ] {
        let zed_snap = call_jit_ints(
            &pg_jit,
            &pg_unit,
            &mut ctx,
            "wb_profile_snapshot",
            &[OwnedWord::int(prof_id)],
        )?;
        let expected_fragment = format!(
            "\"{prof_name}\":{{\"v0\":{},\"v1\":{},\"v2\":{},\"evals1\":{},\"cutoffs1\":{},\"memoCount\":{},\"hoistCount\":{},\"foldCount\":{},\"lutCount\":{}}}",
            zed_snap[0],
            zed_snap[1],
            zed_snap[2],
            zed_snap[3],
            zed_snap[4],
            zed_snap[5],
            zed_snap[6],
            zed_snap[7],
            zed_snap[8],
        );
        assert!(
            json_line.contains(&expected_fragment),
            "Zed JIT vs JS runner mismatch for {prof_name}:\n  wanted: {expected_fragment}\n  got:    {json_line}"
        );
    }
    Ok(())
}

#[test]
fn docs_runtime_assets_satisfy_loc_and_offline_hygiene() -> TestRes {
    let http_scheme = ["ht", "tp://"].concat();
    let https_scheme = ["ht", "tps://"].concat();
    let private_home = ["/", "home", "/"].concat();
    for rel in [
        "docs/site/runtime/unit_algebra.js",
        "docs/site/runtime/min_heap.js",
        "docs/site/runtime/reactive_parser.js",
        "docs/site/runtime/reactive_runner.js",
        "docs/site/runtime/playground_wasm.js",
        "docs/site/runtime/directives.js",
        "docs/site/runtime/code_editor.js",
        "docs/site/runtime/controls_ui.js",
        "docs/site/runtime/lesson_wasm.js",
        "docs/site/runtime/zed0_runner.js",
        "docs/site/runtime/test_reactive_runner.mjs",
        "docs/site/runtime/test_reactive_regressions.mjs",
        "docs/site/runtime/diff_driver.mjs",
        "docs/site/runtime/bench_wave_scaling.mjs",
        "docs/site/workbench.js",
        "docs/site/test_workbench.mjs",
    ] {
        let text = read_repo_file(rel)?;
        let loc = text.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC budget ({loc})");
        assert!(
            !text.contains(&http_scheme) && !text.contains(&https_scheme),
            "external URL found in {rel}"
        );
        assert!(
            !text.to_ascii_lowercase().contains(&private_home),
            "host path found in {rel}"
        );
    }
    let index_html = read_repo_file("docs/site/index.html")?;
    assert!(
        index_html.contains("runtime/playground_wasm.js"),
        "index.html must wire runtime/playground_wasm.js"
    );
    Ok(())
}
