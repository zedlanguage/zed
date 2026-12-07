//! End-to-end Rust-vs-Zed differential parity, AST-verified canonical formatting,
//! collision-free tree merge, and 4-way `< 1 MB` stripped AOT ELF verification
//! for the pure-Zed ports under `zed/bootstrap_full/`:
//! - `zed/bootstrap_full/compiler/live_eval{,.zed,/table.zed,/interp.zed}`
//! - `zed/bootstrap_full/compiler/live_patch{,.zed,/reconcile.zed}`
//! - `zed/bootstrap_full/compiler/idempotent{,.zed,/plan.zed}`
//! - `zed/bootstrap_full/compiler/check_r6_backpatch.zed`
//! - `zed/bootstrap_full/rt/resource.zed`

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::erased::{E_ERASED_IMPURE_EXPR, check_unit_erased};
use zed_check::obligations::semantic_ast_digest_erasing_call_location;
use zed_check::{
    CoalesceStep, Commutes, ConcurrentWriteSite, DceDecision, EffectOpNode, FrameWriteRecord,
    IdempotentWriteSummary, LivePatchTierDecision, LoopWritePlan, ResiliencePolicyKind,
    RewindRejectReason, SpeculationKind, can_promote_idempotent_rewind,
    certify_recovery_or_cleanup_sequence, check_concurrent_idempotent_writes,
    check_dce_cannot_elide_idempotent_write, check_loop_hoist_eligibility,
    check_retry_or_hedge_idempotency, check_speculation_rejects_idempotent_write,
    compose_effect_sequence, plan_adjacent_write_coalescing,
};
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::live_eval::{
    EvalCap as LeEvalCap, LiveCodeTable as LeTable, LivePatchCap as LePatchCap,
    LiveTableConfig as LeTableCfg, ReactivityProfile as LeProfile,
    compile_source_to_zir as le_rust_compile, compile_zir_to_native as le_rust_native,
    interpret_source as le_rust_interp_src, interpret_zir as le_rust_interp_zir,
    run_native_handle as le_rust_run_native,
};
use zed_driver::live_patch::{
    ChangeCheckpoint as LpCp, FieldTypeTag as LpTy, LivePatchCap as LpCap,
    LivePatchEngine as LpEngine, LivePatchReport as LpRep, LiveRecordValue as LpRec,
    LiveValueStore as LpStore, MigrateOutcome as LpMigOut, RecoveryTier as LpTier,
    SchemaFieldSpec as LpFieldSpec, SchemaMigratePlan as LpMigPlan,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source, format_source_verified, format_word_surface, inspect_elf64,
    verify_differential,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{
    BackoffSchedule, Deadline, FailureAtom, HedgeLegResult, HedgePolicy, HedgeWinner, IoReason,
    ManualClock, OwnedWord, PolicyError, PortCaps, ResourceRegistry, ResourceSpec, RetryPolicy,
    RtContext, WriteIdempotencyPolicy,
};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const PORTED_ZED_FILES: &[&str] = &[
    "zed/bootstrap_full/compiler/live_eval.zed",
    "zed/bootstrap_full/compiler/live_eval/table.zed",
    "zed/bootstrap_full/compiler/live_eval/interp.zed",
    "zed/bootstrap_full/compiler/live_patch.zed",
    "zed/bootstrap_full/compiler/live_patch/reconcile.zed",
    "zed/bootstrap_full/compiler/idempotent.zed",
    "zed/bootstrap_full/compiler/idempotent/plan.zed",
    "zed/bootstrap_full/compiler/check_r6_backpatch.zed",
    "zed/bootstrap_full/rt/resource.zed",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_port_le_{tag}_{}_{}",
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
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_group(rels: &[&str]) -> Result<String, Box<dyn Error>> {
    let root = repo_root();
    let mut combined = String::new();
    for rel in rels {
        let txt = fs::read_to_string(root.join(rel))?;
        combined.push_str(&txt);
        combined.push('\n');
    }
    Ok(combined)
}

fn compile_checked(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors() && unit.diagnostics.is_empty(),
        "zed-check diagnostics in `{name}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn run_jit_surface(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked(name, src)?;
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let mut ctx = RtContext::default();
    let owned: OwnedWord = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let surface = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &unit.interner);
    let _ = ctx.heap.release(owned);
    assert_eq!(ctx.heap.live_objects(), 0, "JIT `{name}` leaked RtHeap");
    Ok(surface)
}

fn assert_4way_and_elf_audit(tag: &str, full_src: &str, expected: &str) -> TestRes {
    let unit = compile_checked(&format!("{tag}.zed"), full_src)?;
    let rep = verify_differential(tag, full_src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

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

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let info = inspect_elf64(&elf_bytes)?;
    assert_eq!(info.debug_bytes, 0, "{tag}: stripped ELF kept debug bytes");
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym_name.to_ascii_lowercase();
        for &banned in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(banned),
                "{tag}: leaked compiler symbol `{sym_name}` (`{banned}`)"
            );
        }
    }
    println!(
        "[r9_port_live_evolve_effects] {tag}: 4-way={expected} stripped_elf={} B (< 1 MB, 0 compiler syms, 0 rpaths)",
        linked.size_bytes
    );
    Ok(())
}

fn ascii_array_lit(s: &str) -> String {
    let nums: Vec<String> = s.as_bytes().iter().map(|b| b.to_string()).collect();
    format!("[{}]", nums.join(", "))
}

const LP_4WAY_MAIN: &str = r#"
main() -> int = {
    local cap = LpCap(granted_mask: 2047, allow_splice: true);
    local t0 = lp_table_new();
    local a0 = lp_table_add_fn(cap, t0, 111, 222, 0, []);
    local cut = lp_is_alpha_cutoff_o1(a0[2].slots, 0, 111, 222);
    local d1 = lp_apply_reactive_diff(cap, a0[2], [LpEditSpec(slot_id: 0, sig_hash: 111, alpha_hash: 333, required_caps: 0)]);
    if cut && d1.ok && d1.checkpoint == lp_cp_body_only_cutoff() && d1.swapped_count == 1 { 202 } else { -1 }
};
"#;

const IDEMP_R6_4WAY_MAIN: &str = r#"
main() -> int = {
    local w1 = IdempOpNode(op_id: 1, port_id: 1, has_key: true, key_id: 1, has_arg_digest: true, arg_digest: 11, is_read: false, is_order_independent_read: false, is_write: true, op_idempotent_write: true, is_resource_close: false, args_depend_on_prior_read: false, args_deterministic: true, has_distinct_keys_proof: true, has_verified_contract: false, is_barrier: false);
    local w2 = w1 with { key_id = 2, arg_digest = 22 };
    local s = idemp_compose_sequence([w1, w2]);
    local spec_err = idemp_check_speculation(s);
    local dce = idemp_check_dce(s);
    local r6 = r6g_check_erased_purity([R6gErasedSite(is_erased: true, direct_impure: false, struct_id: 1, supplied_mask: 0, callee_impure: false)], [R6gStructDefault(struct_id: 1, field_idx: 0, default_impure: true, default_taint: 0, default_sink_forbid_mask: 0)]);
    if s.idempotent_write && spec_err == idemp_err_speculation() && dce == idemp_dce_keep_effectful() && r6 == r6g_err_erased_impure_default() { 303 } else { -1 }
};
"#;

const RES_4WAY_MAIN: &str = r#"
main() -> int = {
    local p0 = res_pool_new();
    local sp = res_default_spec(1);
    local a0 = res_acquire(p0, sp, 77);
    local a1 = res_acquire_with_deps(a0[0], sp, 88, [a0[1]]);
    local p1 = res_release(a1[0], a0[1]);
    local ne = res_notify_error(p1, a1[1], res_atom_timeout());
    local p2 = res_release(ne[0], a1[1]);
    if !ne[1] && res_is_conserved(p2) && p2.tracker.physical_close_count == 2 { 404 } else { -1 }
};
"#;

#[test]
fn r9_port_format_check_merge_and_4way_elf_audit() -> TestRes {
    let root = repo_root();
    for rel in PORTED_ZED_FILES {
        let src = fs::read_to_string(root.join(rel))?;
        let fmt1 = format_source_verified(rel, &src)?;
        let fmt2 = format_source_verified(rel, &fmt1.formatted)?;
        assert_eq!(fmt1.formatted, fmt2.formatted, "not idempotent: `{rel}`");
    }
    let mut merged = read_zed_group(PORTED_ZED_FILES)?;
    merged
        .push_str("\nmain() -> int = le_ok() + lp_ok() + idemp_ok() + r6g_ok() + res_ok() + 42;\n");
    assert_eq!(run_jit_surface("r9_port_merged_all", &merged)?, "42");

    let mut le_src = read_zed_group(&PORTED_ZED_FILES[0..3])?;
    le_src.push_str(&format!(
        r#"
main() -> int = {{
    local cap = LeEvalCap(granted_caps: 255, allow_untrusted: false, allow_secret: true, max_ops: 256, max_memory_bytes: 65536);
    local pcap = LeLivePatchCap(eval_cap: cap, allow_native: true, allow_table_mutation: true);
    local e1 = {};
    local r_m1 = le_interpret_source(cap, e1, 1, 0, 0);
    local r_m1b = le_interpret_source(cap, e1, 1, 6, 0);
    local z = le_compile_source_to_zir(cap, e1, 1, 0, le_taint_clean());
    local t0 = le_table_new(le_profile_balanced(), 0);
    local added = le_compile_zir_to_native(pcap, z, t0);
    local r_m4 = le_run_native_handle(cap, added.table, added.handle, 6, 0);
    if r_m1.ok && r_m1.val == 0 && r_m1b.ok && r_m1b.val == 7 && r_m4.ok && r_m4.val == 7 {{ 100 + r_m4.val }} else {{ -1 }}
}};
"#,
        ascii_array_lit("if x == 0 then 0 else 42 div x")
    ));
    assert_4way_and_elf_audit("port_live_eval", &le_src, "int:107")?;

    let mut lp_src = read_zed_group(&PORTED_ZED_FILES[3..5])?;
    lp_src.push_str(LP_4WAY_MAIN);
    assert_4way_and_elf_audit("port_live_patch", &lp_src, "int:202")?;

    let mut idemp_src = read_zed_group(&PORTED_ZED_FILES[5..8])?;
    idemp_src.push_str(IDEMP_R6_4WAY_MAIN);
    assert_4way_and_elf_audit("port_idemp_r6", &idemp_src, "int:303")?;

    let mut res_src = read_zed_group(&PORTED_ZED_FILES[8..9])?;
    res_src.push_str(RES_4WAY_MAIN);
    assert_4way_and_elf_audit("port_resource", &res_src, "int:404")?;
    Ok(())
}

type LeBaseline = (u64, u64, u64, u64, usize, usize);

fn run_rust_live_eval_baseline() -> Result<LeBaseline, Box<dyn Error>> {
    let rust_ecap = LeEvalCap::pure(1, "parity");
    let rust_pcap = LePatchCap::new(2, "parity").with_eval_cap(rust_ecap.clone());
    let iv = |n: i64| Value::Int(Int::from(n));
    let rust_src_arith = "main(x: int, y: int) -> int = (x + y) * 3 - 5;";
    let r_m1 = le_rust_interp_src(&rust_ecap, rust_src_arith, &[iv(4), iv(5)])?;
    let r_zir = le_rust_compile(&rust_ecap, rust_src_arith)?;
    let r_m3 = le_rust_interp_zir(&rust_ecap, &r_zir, &[iv(4), iv(5)])?;
    let mut r_tbl = LeTable::new(LeTableCfg::for_profile(LeProfile::Balanced));
    let r_handle = le_rust_native(&rust_pcap, &r_zir, &mut r_tbl)?;
    let r_m4 = le_rust_run_native(&r_tbl, &r_handle, &[iv(4), iv(5)])?;
    assert_eq!(r_m1, iv(22));
    assert_eq!(r_m3, r_m1);
    assert_eq!(r_m4, r_m1);
    let rust_src_lazy = "main(x: int) -> int = if x == 0 { 0 } else { 42 div x };";
    assert_eq!(
        le_rust_interp_src(&rust_ecap, rust_src_lazy, &[iv(0)])?,
        iv(0)
    );
    assert_eq!(
        le_rust_interp_src(&rust_ecap, rust_src_lazy, &[iv(6)])?,
        iv(7)
    );
    assert!(le_rust_interp_src(&rust_ecap, "main(x: int) -> int = 42 div x;", &[iv(0)]).is_err());
    // Euclidean div (`div_euclid`, b != 0) & positive-modulus mod (`rem_positive`, b > 0 -> #divByZero on b <= 0).
    assert_eq!(
        le_rust_interp_src(
            &rust_ecap,
            "main(x: int, y: int) -> int = if y == 0 { -999 } else { x div y };",
            &[iv(-7), iv(-2)]
        )?,
        iv(4)
    );
    assert_eq!(
        le_rust_interp_src(
            &rust_ecap,
            "main(x: int, y: int) -> int = if y <= 0 { -999 } else { x mod y };",
            &[iv(-7), iv(2)]
        )?,
        iv(1)
    );
    assert_eq!(
        le_rust_interp_src(
            &rust_ecap,
            "main(x: int, y: int) -> int = (x mod y) else #divByZero -> -999;",
            &[iv(-7), iv(-2)]
        )?,
        iv(-999)
    );
    let pin = r_tbl.pin_epoch();
    let r_zir2 = le_rust_compile(&rust_ecap, "main(x: int, y: int) -> int = x + y;")?;
    r_tbl.live_replace_fn(&rust_pcap, r_handle.slot(), r_zir2, None)?;
    let r_reclaim_pinned = r_tbl.drain_epochs();
    assert_eq!(r_reclaim_pinned, 0);
    assert!(r_tbl.unpin_epoch(pin));
    let r_reclaim_unpinned = r_tbl.drain_epochs();
    assert_eq!(r_reclaim_unpinned, 1);
    r_tbl.live_remove_fn(&rust_pcap, r_handle.slot())?;
    assert!(le_rust_run_native(&r_tbl, &r_handle, &[iv(1), iv(2)]).is_err());
    Ok((
        LeProfile::Tiny.break_even_threshold(100, 30, 10),
        LeProfile::Balanced.break_even_threshold(100, 30, 10),
        LeProfile::Throughput.break_even_threshold(100, 30, 10),
        LeProfile::Playground.break_even_threshold(100, 30, 10),
        r_reclaim_pinned,
        r_reclaim_unpinned,
    ))
}

#[test]
fn r9_port_live_rust_vs_zed_live_eval_parity() -> TestRes {
    let (r_be_tiny, r_be_bal, r_be_thr, r_be_ply, r_reclaim_pinned, r_reclaim_unpinned) =
        run_rust_live_eval_baseline()?;
    let mut zed_src = read_zed_group(&PORTED_ZED_FILES[0..3])?;
    zed_src.push_str(&format!(
        r#"
main() -> (int, int, int, int, int, bool, int, int, int, int, int, int, bool, bool, int, int, bool) = {{
    local cap = LeEvalCap(granted_caps: 255, allow_untrusted: false, allow_secret: true, max_ops: 256, max_memory_bytes: 65536);
    local pcap = LeLivePatchCap(eval_cap: cap, allow_native: true, allow_table_mutation: true);
    local s_arith = {};
    local m1 = le_interpret_source(cap, s_arith, 2, 4, 5);
    local z1 = le_compile_source_to_zir(cap, s_arith, 2, 0, le_taint_clean());
    local m3 = le_interpret_zir(cap, z1, 4, 5);
    local t0 = le_table_new(le_profile_balanced(), 0);
    local add1 = le_compile_zir_to_native(pcap, z1, t0);
    local m4 = le_run_native_handle(cap, add1.table, add1.handle, 4, 5);
    local s_lazy = {};
    local lz0 = le_interpret_source(cap, s_lazy, 1, 0, 0);
    local lz6 = le_interpret_source(cap, s_lazy, 1, 6, 0);
    local trap = le_interpret_source(cap, {}, 1, 0, 0);
    local cs_bad = le_compile_source_to_zir(cap, {}, 1, 0, le_taint_clean());
    local neg_d = le_interpret_source(cap, {}, 2, -7, -2);
    local pos_m = le_interpret_source(cap, {}, 2, -7, 2);
    local neg_m = le_interpret_source(cap, {}, 2, -7, -2);
    local ovf_neg = le_interpret_source(cap, {}, 1, -9223372036854775807 - 1, 0);
    local ovf_div = le_interpret_source(cap, {}, 2, -9223372036854775807 - 1, -1);
    local pin = le_table_pin_epoch(add1.table);
    local z2 = le_compile_source_to_zir(cap, {}, 2, 0, le_taint_clean());
    local sw = le_table_swap(pcap, add1.handle.slot_id, z2, le_tier_native(), pin[0]);
    local sw_idx_ok = le_lookup_alpha_o1(sw.table.alpha_keys, sw.table.alpha_vals, sw.table.alpha_mask, z2.alpha_hash) == add1.handle.slot_id
        && le_lookup_alpha_o1(sw.table.alpha_keys, sw.table.alpha_vals, sw.table.alpha_mask, z1.alpha_hash) < 0;
    local t_unp = le_table_unpin_epoch(sw.table, pin[1]);
    local dr = le_table_drain_retired(t_unp);
    local rm = le_table_remove(pcap, add1.handle.slot_id, dr[0]);
    local after_rm = le_run_native_handle(cap, rm.table, add1.handle, 1, 2);
    (
        m1.val, m3.val, m4.val, lz0.val, lz6.val, !trap.ok && trap.err == le_err_div_by_zero(),
        le_break_even_threshold(le_profile_tiny(), 100, 30, 10),
        le_break_even_threshold(le_profile_balanced(), 100, 30, 10),
        le_break_even_threshold(le_profile_throughput(), 100, 30, 10),
        le_break_even_threshold(le_profile_playground(), 100, 30, 10),
        sw.reclaimed, dr[1], !after_rm.ok && after_rm.err == le_err_fn_removed(),
        cs_bad.parse_err == le_err_cryptosafe(),
        neg_d.val, pos_m.val,
        !neg_m.ok && neg_m.err == le_err_div_by_zero() && ovf_neg.ok && ovf_neg.val == 9223372036854775808 && ovf_div.ok && ovf_div.val == 9223372036854775808 && sw_idx_ok
    )
}};
"#,
        ascii_array_lit("(x + y) * 3 - 5"),
        ascii_array_lit("if x == 0 then 0 else 42 div x"),
        ascii_array_lit("42 div x"),
        ascii_array_lit("@cryptosafe secret div 2"),
        ascii_array_lit("x div y"),
        ascii_array_lit("x mod y"),
        ascii_array_lit("x mod y"),
        ascii_array_lit("-x"),
        ascii_array_lit("x div y"),
        ascii_array_lit("x + y"),
    ));
    let got = run_jit_surface("live_eval_parity", &zed_src)?;
    let expected = format!(
        "(22, 22, 22, 0, 7, true, {r_be_tiny}, {r_be_bal}, {r_be_thr}, {r_be_ply}, {r_reclaim_pinned}, {r_reclaim_unpinned}, true, true, 4, 1, true)"
    );
    assert_eq!(got, expected, "Rust vs Zed live_eval parity mismatch");
    Ok(())
}

const LP_PARITY_MAIN: &str = r#"
main() -> (int, int, int, bool, bool, bool, int, int, int, int, int, bool) = {
    local cap = LpCap(granted_mask: lp_cap_stdout(), allow_splice: true);
    local t0 = lp_table_new();
    local s_leaf = lp_compute_sig_hash(1, 1, 0, 0, 0, 0);
    local s_mid = lp_compute_sig_hash(1, 1, 0, 0, 0, 0);
    local a0 = lp_table_add_fn(cap, t0, s_leaf, 1001, 0, [1]);
    local a1 = lp_table_add_fn(cap, a0[2], s_mid, 2001, 0, []);
    local d1 = lp_apply_reactive_diff(cap, a1[2], [LpEditSpec(slot_id: 0, sig_hash: s_leaf, alpha_hash: 1001, required_caps: 0)]);
    local d2 = lp_apply_reactive_diff(cap, d1.table, [LpEditSpec(slot_id: 0, sig_hash: s_leaf, alpha_hash: 1002, required_caps: 0)]);
    local s_leaf_v2 = lp_compute_sig_hash(1, 2, 0, 0, 0, 0);
    local d3 = lp_apply_reactive_diff(cap, d2.table, [LpEditSpec(slot_id: 0, sig_hash: s_leaf_v2, alpha_hash: 1003, required_caps: 0)]);
    local esc_ok = !lp_cap_contains(cap, lp_cap_net_connect());
    local rf0 = [LpRecordFieldVal(field_id: 1, ty_tag: lp_ty_int(), union_mask: 0, val_int: 10), LpRecordFieldVal(field_id: 2, ty_tag: lp_ty_int(), union_mask: 0, val_int: 20)];
    local m_ok = lp_migrate_record(rf0, [LpSchemaField(field_id: 3, ty_tag: lp_ty_int(), union_mask: 0, has_default_int: true, default_int: 99), LpSchemaField(field_id: 1, ty_tag: lp_ty_int(), union_mask: 0, has_default_int: false, default_int: 0)], 2);
    local m_dup = lp_migrate_record(m_ok.fields, [LpSchemaField(field_id: 1, ty_tag: lp_ty_int(), union_mask: 0, has_default_int: false, default_int: 0), LpSchemaField(field_id: 1, ty_tag: lp_ty_int(), union_mask: 0, has_default_int: false, default_int: 0)], 2);
    local m_nar = lp_migrate_record(m_ok.fields, [LpSchemaField(field_id: 1, ty_tag: lp_ty_str(), union_mask: 0, has_default_int: false, default_int: 0)], 2);
    local f_clean = LpLiveFrame(fn_slot: 1, pinned_epoch: 1, zir_pc: 4, port_log_cursor: 0, has_osr_proof: false, osr_skeleton_ok: false, osr_handles_ok: false, osr_local_ty_ok: false, osr_target_pc: 0, write_start: 0, write_len: 0);
    local r_t0 = lp_recover_paused_stack(d2.table, [f_clean], [0], [], [], 0, 0, lp_policy_defer_boundary(), false);
    local f_osr = LpLiveFrame(fn_slot: 0, pinned_epoch: 1, zir_pc: 4, port_log_cursor: 0, has_osr_proof: true, osr_skeleton_ok: true, osr_handles_ok: true, osr_local_ty_ok: true, osr_target_pc: 9, write_start: 0, write_len: 0);
    local r_t1 = lp_recover_paused_stack(d2.table, [f_osr], [0], [], [], 0, 0, lp_policy_defer_boundary(), false);
    local fw_id = LpFrameWrite(op_id: 1, arg_digest: 11, idempotent_write: true, has_key: true, key_id: 1, has_distinct_keys_proof: true);
    local fw_other = LpFrameWrite(op_id: 2, arg_digest: 22, idempotent_write: true, has_key: true, key_id: 2, has_distinct_keys_proof: true);
    local fw_conf = LpFrameWrite(op_id: 1, arg_digest: 99, idempotent_write: true, has_key: true, key_id: 1, has_distinct_keys_proof: true);
    local f_t2 = f_osr with { has_osr_proof = false, write_start = 0, write_len = 1 };
    local r_t2 = lp_recover_paused_stack(d2.table, [f_t2], [0], [fw_id], [fw_id, fw_other], 0, 0, lp_policy_defer_boundary(), false);
    // Multi-epoch Policy-A regression: d3.table has current_epoch=3 and retired pages at epochs 1 & 2; frame pinned_epoch=1 MUST keep BOTH pages retained!
    local f_t3 = f_osr with { has_osr_proof = false, pinned_epoch = 1, write_start = 0, write_len = 3 };
    local r_t3 = lp_recover_paused_stack(d3.table, [f_t3], [0], [fw_id, fw_other, fw_conf], [fw_id, fw_other, fw_conf], 0, 0, lp_policy_defer_boundary(), false);
    // Duplicate-slot edit batch deduplicates `dirty_slots` to length 1.
    local d_dup = lp_apply_reactive_diff(cap, d2.table, [LpEditSpec(slot_id: 0, sig_hash: s_leaf, alpha_hash: 1004, required_caps: 0), LpEditSpec(slot_id: 0, sig_hash: s_leaf, alpha_hash: 1005, required_caps: 0)]);
    local r_pb = lp_recover_paused_stack(d2.table, [f_t3], [0], [fw_id, fw_other, fw_conf], [fw_id, fw_other, fw_conf], 0, 0, lp_policy_wave_checkpoint(), false);
    (
        d1.checkpoint, d2.checkpoint, d3.checkpoint,
        esc_ok && d3.dirty_slots.len == 2 && d_dup.dirty_slots.len == 1,
        m_ok.ok && m_ok.live_rc_after == 2 && !m_dup.ok && !m_nar.ok,
        r_t3.deferred_pin_epoch == 1 && r_t3.table.retired.len == 2,
        r_t0.tier, r_t1.tier, r_t2.tier, r_t2.idempotent_promotions, r_t3.tier,
        !r_pb.ok && r_pb.err == lp_err_missing_checkpoint()
    )
};
"#;

fn run_rust_live_patch_migrations() -> TestRes {
    let mut ctx = RtContext::default();
    let mut rec_fields = BTreeMap::new();
    rec_fields.insert("a".to_owned(), (LpTy::Int, OwnedWord::int(10)));
    rec_fields.insert("b".to_owned(), (LpTy::Int, OwnedWord::int(20)));
    let mut store = LpStore::new();
    let rec_id = store.insert_record(LpRec {
        schema_id: 1,
        fields: rec_fields,
    });
    let mut rep = LpRep::new(LpCp::AlphaCutoff, LpTier::Tier0ZeroRewind);
    let good_plan = LpMigPlan {
        old_schema_id: 1,
        new_schema_id: 2,
        target_fields: vec![
            LpFieldSpec {
                name: "c".to_owned(),
                ty: LpTy::Int,
                default_int: Some(99),
            },
            LpFieldSpec {
                name: "a".to_owned(),
                ty: LpTy::Int,
                default_int: None,
            },
        ],
    };
    assert!(matches!(
        store.migrate_record(&mut ctx.heap, rec_id, &good_plan, &mut rep)?,
        LpMigOut::Migrated {
            fields_transferred: 1,
            fields_added: 1,
            fields_dropped: 1
        }
    ));
    let dup_plan = LpMigPlan {
        old_schema_id: 2,
        new_schema_id: 3,
        target_fields: vec![
            LpFieldSpec {
                name: "a".to_owned(),
                ty: LpTy::Int,
                default_int: None,
            },
            LpFieldSpec {
                name: "a".to_owned(),
                ty: LpTy::Int,
                default_int: None,
            },
        ],
    };
    assert!(matches!(
        store.migrate_record(&mut ctx.heap, rec_id, &dup_plan, &mut rep)?,
        LpMigOut::Incompatible { .. }
    ));
    let bad_ty_plan = LpMigPlan {
        old_schema_id: 2,
        new_schema_id: 4,
        target_fields: vec![LpFieldSpec {
            name: "a".to_owned(),
            ty: LpTy::Str,
            default_int: None,
        }],
    };
    assert!(matches!(
        store.migrate_record(&mut ctx.heap, rec_id, &bad_ty_plan, &mut rep)?,
        LpMigOut::Incompatible { .. }
    ));
    store.clear_all(&mut ctx.heap)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_port_live_rust_vs_zed_live_patch_parity() -> TestRes {
    let mut eng = LpEngine::new();
    let cap_ok = LpCap::new(PortCaps::default(), true);
    let _slots = eng.register_zed_source(
        &cap_ok,
        "u",
        "leaf(x: int) -> int = x + 1;\nmid(x: int) -> int = leaf(x) * 2;\n",
    )?;
    let p_alpha = eng.apply_zed_source_edit(
        &cap_ok,
        "u",
        "leaf(v: int) -> int = v + 1;\nmid(x: int) -> int = leaf(x) * 2;\n",
    )?;
    let p_body = eng.apply_zed_source_edit(
        &cap_ok,
        "u",
        "leaf(x: int) -> int = x + 2;\nmid(x: int) -> int = leaf(x) * 2;\n",
    )?;
    let p_sig = eng.apply_zed_source_edit(
        &cap_ok,
        "u",
        "leaf(x: int) -> bool = x > 0;\nmid(x: int) -> int = 1;\n",
    )?;
    assert_eq!(p_alpha.checkpoint, LpCp::AlphaCutoff);
    assert_eq!(p_body.checkpoint, LpCp::BodyOnlyCutoff);
    assert_eq!(p_sig.checkpoint, LpCp::InterfaceDirtyCone);
    run_rust_live_patch_migrations()?;
    let mut zed_src = read_zed_group(&PORTED_ZED_FILES[3..5])?;
    zed_src.push_str(LP_PARITY_MAIN);
    let got = run_jit_surface("live_patch_parity", &zed_src)?;
    assert_eq!(got, "(1, 2, 3, true, true, true, 0, 1, 2, 1, 3, true)");
    Ok(())
}

struct ParityRes(Arc<AtomicU64>);
struct ParityDefaultSpec;
impl ResourceSpec<ParityRes, Arc<AtomicU64>, ()> for ParityDefaultSpec {
    const TYPE_NAME: &'static str = "ParityDefault";
    fn init(c: Arc<AtomicU64>) -> Result<ParityRes, ()> {
        Ok(ParityRes(c))
    }
    fn close(r: ParityRes) {
        r.0.fetch_add(1, Ordering::AcqRel);
    }
}

const IDEMP_R6_RES_PARITY_MAIN: &str = r#"
main() -> (bool, bool, bool, bool, bool, int, int, int, int, int, int) = {
    local w1 = IdempOpNode(op_id: 1, port_id: 1, has_key: true, key_id: 1, has_arg_digest: true, arg_digest: 11, is_read: false, is_order_independent_read: false, is_write: true, op_idempotent_write: true, is_resource_close: false, args_depend_on_prior_read: false, args_deterministic: true, has_distinct_keys_proof: true, has_verified_contract: false, is_barrier: false);
    local w2 = w1 with { key_id = 2, arg_digest = 22 };
    local rd = w1 with { is_read = true, is_write = false };
    local s_disj = idemp_compose_sequence([w1, w2]);
    local s_rmw = idemp_compose_sequence([rd, w1]);
    local idemp_ok_all = s_disj.idempotent_write && !s_rmw.idempotent_write
        && idemp_check_speculation(s_disj) == idemp_err_speculation()
        && idemp_check_dce(s_disj) == idemp_dce_keep_effectful()
        && idemp_check_loop_hoist(s_disj, 0, true, false, true) == idemp_err_zero_trip_hoist()
        && idemp_check_loop_hoist(s_disj, 1, true, false, false) == idemp_loop_coalesce_single()
        && idemp_check_concurrent(1, idemp_commutes_none(), true, 1, 1, idemp_commutes_none(), true, 1) == idemp_err_concurrent_conflict()
        && idemp_check_retry_or_hedge(IdempSummary(writes_external: true, idempotent_write: false, reason: 5), false, false) == idemp_err_non_idemp_retry()
        && idemp_certify_recovery(w1, w1)[0] && !idemp_certify_recovery(w1 with { args_deterministic = false }, w1)[0];
    local fw1 = IdempFrameWrite(op_id: 1, arg_digest: 11, idempotent_write: true, has_key: true, key_id: 1, has_distinct_keys_proof: true);
    local fw_non = IdempFrameWrite(op_id: 2, arg_digest: 99, idempotent_write: false, has_key: false, key_id: 0, has_distinct_keys_proof: false);
    local rw_ins = idemp_can_promote_rewind([fw1], [fw_non, fw1]);
    local coal = idemp_plan_adjacent_coalesce([w1, w1]);
    local ast_loop = idemp_analyze_ast([
        IdempAstStep(kind: 5, sym_or_op: 0, port_id: 0, src_a: -1, src_b: -1, flag_a: false, flag_b: false),
        IdempAstStep(kind: 2, sym_or_op: 1, port_id: 1, src_a: -1, src_b: -1, flag_a: true, flag_b: false),
        IdempAstStep(kind: 6, sym_or_op: 0, port_id: 0, src_a: -1, src_b: -1, flag_a: false, flag_b: false),
    ], true, false);
    local r6_defs = [
        R6gStructDefault(struct_id: 1, field_idx: 0, default_impure: true, default_taint: r6g_taint_secret(), default_sink_forbid_mask: 0),
        R6gStructDefault(struct_id: 2, field_idx: 30, default_impure: true, default_taint: r6g_taint_secret(), default_sink_forbid_mask: 0),
    ];
    local r6_bad = r6g_check_erased_purity([R6gErasedSite(is_erased: true, direct_impure: false, struct_id: 1, supplied_mask: 0, callee_impure: false)], r6_defs);
    local r6_sup = r6g_check_erased_purity([R6gErasedSite(is_erased: true, direct_impure: false, struct_id: 1, supplied_mask: 1, callee_impure: false)], r6_defs);
    // Field 30 impure default MUST NOT be masked by supplying field 0 (`supplied_mask = 1`)!
    local r6_f30 = r6g_check_erased_purity([R6gErasedSite(is_erased: true, direct_impure: false, struct_id: 2, supplied_mask: 1, callee_impure: false)], r6_defs);
    local h_dir = r6g_call_loc_hash(R6gCallSite(kind: r6g_loc_direct(), file_id: 0, span_start: 10, span_end: 20, callee_id: 1, callback_param_idx: -1, struct_id: -1, field_idx: -1));
    local h_hof = r6g_call_loc_hash(R6gCallSite(kind: r6g_loc_hof_callback(), file_id: 0, span_start: 10, span_end: 20, callee_id: 1, callback_param_idx: 0, struct_id: -1, field_idx: -1));
    local t_rep = r6g_propagate_taint(4, [r6g_taint_secret(), 0, 0, 0], [
        R6gTaintStep(kind: 1, dst_a: 1, dst_b: 2, src_a: 0, src_b: 3, extra: 0),
        R6gTaintStep(kind: 5, dst_a: 0, dst_b: 0, src_a: 2, src_b: -1, extra: r6g_taint_secret()),
    ], r6_defs);
    local r6_ok_all = r6_bad == r6g_err_erased_impure_default() && r6_sup == r6g_ok() && r6_f30 == r6g_err_erased_impure_default() && h_dir != h_hof && !t_rep.ok && t_rep.violations == 1;
    local sp = res_default_spec(1);
    local a0 = res_acquire(res_pool_new(), sp, 1);
    local built = loop {
        initial i = 1; initial p = a0[0]; initial tip = a0[1];
        while i < 64;
        local nxt = res_acquire_with_deps(p, sp, i + 1, [tip]);
        p' = res_release(nxt[0], tip);
        tip' = nxt[1];
        i' = i + 1;
    };
    local ne = res_notify_error(built.p, built.tip, res_atom_timeout());
    local br = res_begin_borrow(ne[0], built.tip);
    local cl_in_br = res_close_once(br[0], built.tip);
    local closed_early_phys = cl_in_br[0].tracker.physical_close_count;
    local after_br = res_end_borrow(cl_in_br[0], built.tip);
    local p_done = res_release(after_br, built.tip);
    local ret_rej = res_retry_checked(res_policy_non_idempotent(), 3, res_backoff_constant(), 10, 0, 0, 0, [res_ok()], [1]);
    local ret_ok = res_retry_checked(res_policy_idempotent(), 3, res_backoff_constant(), 10, 0, 0, 0, [res_atom_io_lost(), res_atom_io_lost(), res_ok()], [0, 0, 42]);
    local hdg_ok = res_hedge_checked(res_policy_pure(), 10, 0, true, true, 50, 10, true, 5, 20);
    local hdg_dl = res_hedge_checked(res_policy_pure(), 10, 100, false, true, 200, 0, true, 500, 99);
    (
        idemp_ok_all,
        rw_ins.tier == idemp_tier3_order_changed() && coal.kept_count == 1 && coal.coalesced_count == 1 && !ast_loop.idempotent_write,
        r6_ok_all,
        !ne[1] && cl_in_br[1] && closed_early_phys == 0 && res_is_conserved(p_done) && !hdg_dl.ok && hdg_dl.err == res_err_timeout() && ret_ok.elapsed_ns == 20,
        !ret_rej.ok && ret_rej.err == res_err_non_idempotent_retry(),
        p_done.tracker.physical_close_count,
        ret_ok.val, ret_ok.attempts, hdg_ok.winner, hdg_ok.val,
        p_done.tracker.drained_count
    )
};
"#;

fn run_rust_idempotent_baseline() {
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let mut r_w1 = EffectOpNode::write("kv.put", 1, Some(1), true, sp);
    r_w1.has_distinct_keys_proof = true;
    r_w1.arg_digest = Some([1u8; 32]);
    let mut r_w2 = EffectOpNode::write("kv.put", 1, Some(2), true, sp);
    r_w2.has_distinct_keys_proof = true;
    r_w2.arg_digest = Some([2u8; 32]);
    let r_disj = compose_effect_sequence(&[r_w1.clone(), r_w2]);
    let r_rmw =
        compose_effect_sequence(&[EffectOpNode::read("kv.get", 1, false, sp), r_w1.clone()]);
    assert!(r_disj.idempotent_write && !r_rmw.idempotent_write);
    assert!(
        check_speculation_rejects_idempotent_write(
            &r_disj,
            SpeculationKind::SpeculativeSelect,
            "kv.put",
            sp
        )
        .is_err()
    );
    assert_eq!(
        check_dce_cannot_elide_idempotent_write(&r_disj),
        DceDecision::KeepEffectful
    );
    assert!(check_loop_hoist_eligibility(&r_disj, 0, true, false, true, "kv.put", sp).is_err());
    assert!(matches!(
        check_loop_hoist_eligibility(&r_disj, 1, true, false, false, "kv.put", sp),
        Ok(LoopWritePlan::CoalesceToSingleWrite)
    ));
    let site = ConcurrentWriteSite {
        op_name: "kv.put".to_owned(),
        port_id: 1,
        key_expr_id: Some(1),
        commutes: Commutes::None,
        idempotent_write: true,
    };
    assert!(check_concurrent_idempotent_writes(&site, &site, sp).is_err());
    assert!(
        check_retry_or_hedge_idempotency(
            &IdempotentWriteSummary::non_idempotent("log.append"),
            ResiliencePolicyKind::Retry,
            false,
            "log.append",
            sp,
        )
        .is_err()
    );
    assert!(certify_recovery_or_cleanup_sequence(&r_w1, &r_w1, sp).is_ok());
    let mut r_w1_nd = r_w1.clone();
    r_w1_nd.args_deterministic = false;
    assert!(certify_recovery_or_cleanup_sequence(&r_w1_nd, &r_w1, sp).is_err());
    run_rust_idempotent_plan_baseline(&r_w1);
}

fn run_rust_idempotent_plan_baseline(r_w1: &EffectOpNode) {
    let fw1 = FrameWriteRecord {
        port_op: "kv.put".to_owned(),
        arg_digest: [1u8; 32],
        idempotent_write: true,
        key_id: Some(1),
        has_distinct_keys_proof: true,
    };
    let fw_non = FrameWriteRecord {
        port_op: "log.append".to_owned(),
        arg_digest: [9u8; 32],
        idempotent_write: false,
        key_id: None,
        has_distinct_keys_proof: false,
    };
    assert!(matches!(
        can_promote_idempotent_rewind(std::slice::from_ref(&fw1), &[fw_non, fw1.clone()]),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::WriteOrderChanged { .. }
        }
    ));
    let r_coal = plan_adjacent_write_coalescing(&[
        CoalesceStep {
            op: r_w1.clone(),
            arg_digest: [1u8; 32],
            is_barrier: false,
        },
        CoalesceStep {
            op: r_w1.clone(),
            arg_digest: [1u8; 32],
            is_barrier: false,
        },
    ]);
    assert!(r_coal.kept_indices == vec![0] && r_coal.coalesced_indices == vec![1]);
}

fn run_rust_r6_baseline() {
    let mut interner = Interner::new();
    let p_bad = parse_module(
        FileId(0),
        "side(out: int) -> int = { out <- 1; 0 };\nstruct BadDef { x: int = side(1) }\nf() -> int = { @erased local b = BadDef(); 0 };\n",
        &mut interner,
    );
    assert!(p_bad.errors.is_empty());
    let rep_bad = check_unit_erased(&p_bad.arena, &p_bad.top_decls, &interner);
    assert!(
        rep_bad
            .refusals
            .iter()
            .any(|r| r.code() == E_ERASED_IMPURE_EXPR)
    );
    let p_ok = parse_module(
        FileId(1),
        "side(out: int) -> int = { out <- 1; 0 };\nstruct BadDef { x: int = side(1) }\nf() -> int = { @erased local b = BadDef(x: 5); 0 };\n",
        &mut interner,
    );
    assert!(p_ok.errors.is_empty());
    assert!(
        check_unit_erased(&p_ok.arena, &p_ok.top_decls, &interner)
            .refusals
            .is_empty()
    );
    assert_ne!(
        semantic_ast_digest_erasing_call_location(&p_bad.arena, &p_bad.top_decls, &interner),
        semantic_ast_digest_erasing_call_location(&p_ok.arena, &p_ok.top_decls, &interner),
    );
}

struct RustResBaseline {
    closed_count: u64,
    retry_val: u32,
    retry_attempts: u32,
    hedge_winner: u8,
    hedge_val: u32,
    drained_count: u64,
}

fn run_rust_resource_baseline() -> Result<RustResBaseline, Box<dyn Error>> {
    let reg = ResourceRegistry::new();
    let ctr = Arc::new(AtomicU64::new(0));
    let mut tip = reg
        .acquire::<ParityRes, _, _, ParityDefaultSpec>(Arc::clone(&ctr))
        .map_err(|()| "acquire")?;
    for _ in 1..64 {
        let next = reg
            .acquire_with_deps::<ParityRes, _, _, ParityDefaultSpec>(
                Arc::clone(&ctr),
                vec![tip.erase()],
            )
            .map_err(|()| "dep")?;
        drop(tip);
        tip = next;
    }
    assert!(!tip.notify_error(FailureAtom::timeout()));
    drop(tip);
    let closed_count = ctr.load(Ordering::Acquire);
    assert!(reg.is_conserved() && closed_count == 64);
    run_rust_retry_hedge_baseline(closed_count)
}

fn run_rust_retry_hedge_baseline(closed_count: u64) -> Result<RustResBaseline, Box<dyn Error>> {
    let mut clk = ManualClock::new(0);
    let retry = RetryPolicy::new(3, BackoffSchedule::Constant { delay_ns: 10 });
    assert!(matches!(
        retry.execute_checked(
            WriteIdempotencyPolicy::NON_IDEMPOTENT_WRITE,
            &mut clk,
            None,
            |_, _| Ok(1u32)
        ),
        Err(PolicyError::NonIdempotentRetry { .. })
    ));
    let r_ok = retry.execute_checked(
        WriteIdempotencyPolicy::IDEMPOTENT_WRITE,
        &mut clk,
        None,
        |a, _| {
            if a < 2 {
                Err(PolicyError::Io(IoReason::Busy))
            } else {
                Ok(42u32)
            }
        },
    )?;
    assert_eq!(r_ok.total_backoff_ns, 20);
    assert_eq!(clk.reading().monotonic_ns, 20);
    let h_ok = HedgePolicy::new(10)?.execute_raced_checked(
        WriteIdempotencyPolicy::PURE,
        &mut clk,
        None,
        || HedgeLegResult {
            duration_ns: 50,
            outcome: Ok(10u32),
        },
        || HedgeLegResult {
            duration_ns: 5,
            outcome: Ok(20u32),
        },
    )?;
    let mut clk_dl = ManualClock::new(0);
    let h_dl = HedgePolicy::new(10)?.execute_raced_checked(
        WriteIdempotencyPolicy::PURE,
        &mut clk_dl,
        Some(Deadline::at_ns(100)),
        || HedgeLegResult {
            duration_ns: 200,
            outcome: Err(PolicyError::Io(IoReason::Busy)),
        },
        || HedgeLegResult {
            duration_ns: 500,
            outcome: Ok(99u32),
        },
    );
    assert!(matches!(h_dl, Err(PolicyError::Timeout { .. })));
    let hedge_winner = match h_ok.winner {
        HedgeWinner::Primary => 1,
        HedgeWinner::Secondary => 2,
    };
    Ok(RustResBaseline {
        closed_count,
        retry_val: r_ok.value,
        retry_attempts: r_ok.attempts,
        hedge_winner,
        hedge_val: h_ok.value,
        drained_count: closed_count,
    })
}

#[test]
fn r9_port_live_rust_vs_zed_idempotent_r6_and_resource_parity() -> TestRes {
    run_rust_idempotent_baseline();
    run_rust_r6_baseline();
    let rust = run_rust_resource_baseline()?;
    let mut zed_src = read_zed_group(&PORTED_ZED_FILES[5..9])?;
    zed_src.push_str(IDEMP_R6_RES_PARITY_MAIN);
    let got = run_jit_surface("idemp_r6_res_parity", &zed_src)?;
    let expected = format!(
        "(true, true, true, true, true, {}, {}, {}, {}, {}, {})",
        rust.closed_count,
        rust.retry_val,
        rust.retry_attempts,
        rust.hedge_winner,
        rust.hedge_val,
        rust.drained_count
    );
    assert_eq!(got, expected);
    Ok(())
}
