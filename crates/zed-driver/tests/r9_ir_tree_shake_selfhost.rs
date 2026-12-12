#![forbid(unsafe_code)]
//! Self-hosted pure-Zed IR tree-shaking verification suite
//! (`R9-04b/tree-shake-selfhost`):
//! 1. Validates parse, AST-verified idempotent formatting, `<= 500` LOC,
//!    `<= 110` cols, `PortCaps = []`, 0-warning workspace compilation, standalone
//!    `CheckConfig::UNIFORM_BLOCKS`, and `TraceOrderCert` `Grade::Proved` across
//!    all `zed/compiler/tree_shake*.zed` and `zed/bootstrap_full/compiler/tree_shake*.zed`.
//! 2. Proves bit-identical Rust-vs-Zed differential parity (`zed-zir`/`zed-stage`
//!    == workspace `zed/compiler/tree_shake.zed` == standalone
//!    `zed/bootstrap_full/compiler/tree_shake.zed`) across synthetic and live
//!    compiled ZIR modules.
//! 3. Verifies `@cryptosafe` & non-`@cryptosafe` `full_scan` propagation, CSR
//!    `@equivalent` multi-group compaction, post-PE residual policy/target/roots
//!    validation, fast-path structural validation & dead-edge stripping, 4-way
//!    differential parity (`< 1 MB` stripped AOT ELF, `0` dead/compiler symbols,
//!    `live_objects() == 0`), and fail-closed negative controls.

#[path = "r9_ir_tree_shake_selfhost/helpers.rs"]
mod helpers;

use std::fs;

use helpers::{
    BOOTSTRAP_TS_FILES, COMPILER_TS_FILES, TempDirGuard, TestRes, assert_3way_rust_zed_parity,
    assert_4way_and_elf, build_cyclic_dead_and_diamond_closure_zir, build_multi_entry_library_zir,
    detect_external_mode, dot_assign_pkg, encode_zir_module, fmt_equiv_lit, fmt_fn_lit,
    fmt_node_lit, fmt_reg_lit, link_compiler_tree_shake_src, read_bootstrap_ts_src, read_rel,
    repo_root, run_jit_canonical, run_zed_module_shake_canonical, verify_exec_trace_order_proved,
    verify_zed_file_hygiene,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, RunConfig, SyntaxMode, compile_source_with_mode,
    compile_workspace_file, emit_aot_object, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, run_workspace_jit,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::parse_manifest;
use zed_span::{FileId, Span};
use zed_stage::{
    StageLimits, TreeShakeRoots, compile_unit_interleaved, compose_func_remap,
    default_residual_roots,
};
use zed_zir::{ConstVal, EdgeFact, FuncId, ModuleBuilder, ZirType, validate_module};

// --- Test 1: File Hygiene, Manifest, Workspace & Standalone Check, TraceOrderCert ---

#[test]
fn selfhost_files_parse_format_uniform_check_trace_order_and_manifest() -> TestRes {
    for rel in COMPILER_TS_FILES.iter().chain(BOOTSTRAP_TS_FILES.iter()) {
        verify_zed_file_hygiene(rel)?;
    }
    let manifest = parse_manifest(FileId(0), &read_rel("zed/compiler/zed.manifest")?)
        .map_err(|e| format!("manifest parse errors: {e:?}"))?;
    assert!(
        manifest.grants.is_empty(),
        "zed.manifest must hold PortCaps = []"
    );
    for rel in COMPILER_TS_FILES {
        let cw = compile_workspace_file(&repo_root().join(rel), dot_assign_pkg())?;
        assert!(
            !cw.has_errors() && cw.diagnostics.warning_count() == 0,
            "{rel} workspace errors/warnings:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
    }
    for (rel, src, check_fn) in [
        (
            "zed/bootstrap_full/compiler/tree_shake/model.zed",
            read_rel("zed/bootstrap_full/compiler/tree_shake/model.zed")?,
            "bs_ts_model_self_check",
        ),
        (
            "zed/bootstrap_full/compiler/tree_shake.zed",
            read_bootstrap_ts_src()?,
            "bs_ts_self_check",
        ),
        (
            "zed/bootstrap_full/compiler/tree_shake/cone_plan.zed",
            read_rel("zed/bootstrap_full/compiler/tree_shake/cone_plan.zed")?,
            "bs_ts_cone_plan_self_check",
        ),
    ] {
        let mode = detect_external_mode(&src);
        let mut interner = Interner::new();
        let (pc, rc, tc) = check_module_source_with_config(
            FileId(0),
            &src,
            &mut interner,
            CheckConfig {
                dot_assign: mode == SyntaxMode::DotAssign,
                ..CheckConfig::UNIFORM_BLOCKS
            },
        );
        assert!(pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty());
        verify_exec_trace_order_proved(rel, &format!("{src}\n\nmain() -> int = {check_fn}();\n"))?;
    }
    let linked = format!(
        "{}\n\nmain() -> int = ts_self_check();\n",
        link_compiler_tree_shake_src()?
    );
    verify_exec_trace_order_proved("tree_shake_ws", &linked)
}

// --- Test 2: Exact 3-Way Rust vs Workspace Zed vs Standalone Bootstrap Parity ---

fn assert_rootless_fallback_parity(
    compiler_src: &str,
    bootstrap_src: &str,
    interner: &mut Interner,
) -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    for (name, val) in [("_local_f", 1i64), ("_local_g", 2i64)] {
        let (_, r, _) = b.begin_function(interner.intern(name), &[], false, sp)?;
        let (_, c) = b.emit_const(r, ConstVal::Int(Int::from(val)), int_f.clone(), sp)?;
        b.set_region_results(r, &[c])?;
    }
    let rootless = b.finish();
    validate_module(&rootless)?;
    assert!(default_residual_roots(&rootless).is_none());
    let enc_local = encode_zir_module(&rootless);
    let fb_compiler = run_zed_module_shake_canonical(
        compiler_src,
        true,
        "ts_tree_shake_module",
        &enc_local,
        0,
        &[],
        false,
    )?;
    let fb_boot = run_zed_module_shake_canonical(
        bootstrap_src,
        false,
        "bs_tree_shake_module",
        &enc_local,
        0,
        &[],
        false,
    )?;
    assert_eq!(fb_compiler, fb_boot, "rootless fallback diverged");
    assert!(fb_compiler.starts_with("tuple:(bool:true,int:2,int:2,int:0,int:0,int:-1,"));
    assert_3way_rust_zed_parity(
        "rootless_strict_prunes_all",
        compiler_src,
        bootstrap_src,
        &rootless,
        &TreeShakeRoots::EntryAndExported,
    )
}

#[test]
fn rust_vs_zed_exact_differential_parity_zir_and_stage_corpus() -> TestRes {
    let compiler_src = link_compiler_tree_shake_src()?;
    let bootstrap_src = read_bootstrap_ts_src()?;
    let mut interner = Interner::new();

    let cyc_mod = build_cyclic_dead_and_diamond_closure_zir(&mut interner)?;
    assert_3way_rust_zed_parity(
        "cyclic_dead_diamond_patch",
        &compiler_src,
        &bootstrap_src,
        &cyc_mod,
        &TreeShakeRoots::EntryAndExported,
    )?;

    let lib_mod = build_multi_entry_library_zir(&mut interner)?;
    assert_3way_rust_zed_parity(
        "multi_entry_lib_all",
        &compiler_src,
        &bootstrap_src,
        &lib_mod,
        &TreeShakeRoots::EntryAndExported,
    )?;
    assert_3way_rust_zed_parity(
        "multi_entry_lib_explicit_api_two",
        &compiler_src,
        &bootstrap_src,
        &lib_mod,
        &TreeShakeRoots::Explicit(vec![FuncId(4)]),
    )?;

    let real_src = r#"
local dead_arm(x: int) -> int = x * 999;
local live_arm(x: int) -> int = x + 1;
local dispatch(flag: bool, x: int) -> int = if flag { dead_arm(x) } else { live_arm(x) };
unused_public(x: int) -> int = x * 777;
entry_api(x: int) -> int = dispatch(false, x);
main() -> int = entry_api(41);
"#;
    let staged =
        compile_unit_interleaved(FileId(10), real_src, &mut interner, StageLimits::default())?;
    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
    let res = staged.residual.as_ref().ok_or("missing residual")?;
    assert_3way_rust_zed_parity(
        "real_zed_pre_spec_entry_and_exported",
        &compiler_src,
        &bootstrap_src,
        &elab.module,
        &TreeShakeRoots::EntryAndExported,
    )?;
    assert_3way_rust_zed_parity(
        "real_zed_post_pe_residual_exec_only",
        &compiler_src,
        &bootstrap_src,
        &res.residual_module,
        &TreeShakeRoots::Explicit(vec![res.residual_module.entry.ok_or("missing entry")?]),
    )?;
    assert_rootless_fallback_parity(&compiler_src, &bootstrap_src, &mut interner)
}

// --- Test 3: `@cryptosafe`, CSR `@equivalent`, Const/Str, Post-PE & Remap Algebra ---

#[test]
fn selfhost_cryptosafe_equiv_const_str_post_pe_and_remap_algebra() -> TestRes {
    let compiler_src = link_compiler_tree_shake_src()?;
    let rust_comp = compose_func_remap(
        &[Some(FuncId(0)), None, Some(FuncId(1)), Some(FuncId(2))],
        &[Some(FuncId(0)), None, Some(FuncId(1))],
    );
    assert_eq!(
        rust_comp,
        vec![Some(FuncId(0)), None, None, Some(FuncId(1))]
    );

    let probe = format!(
        "{compiler_src}\n\n\
         main() -> (int, int, int, int, int, int) = {{\n\
             m = ts_mk_module(0,\n\
                 [ts_mk_func(1, 0, true, true, false, false), ts_mk_func(2, 1, true, false, false, false),\n\
                  ts_mk_func(3, 2, false, true, true, false), ts_mk_func(4, 3, false, false, false, false),\n\
                  ts_mk_func(5, 4, false, false, false, false)],\n\
                 [ts_mk_region(0, 0, 1, false), ts_mk_region(0, 1, 2, false), ts_mk_region(0, 2, 3, false),\n\
                  ts_mk_region(0, 3, 4, false), ts_mk_region(0, 4, 5, false)],\n\
                 [ts_mk_node(0, 0, 0, 0, 0, false), ts_mk_node(1, 0, 1, 0, 0, false),\n\
                  ts_mk_node(2, 13, 0, 0, 0, true), ts_mk_node(3, 1, 0, 0, 0, false),\n\
                  ts_mk_node(4, 1, 1, 0, 0, false)],\n\
                 [], [], [10, 20], [30, 40], [0, 2],\n\
                 [ts_mk_equiv(0, 3, true), ts_mk_equiv(0, 4, false)]);\n\
             r_exec = ts_shake_post_pe_residual(m, -1, 1, []);\n\
             r_tgt = ts_shake_post_pe_residual(m, 1, 1, []);\n\
             r_def = ts_defensive_codegen_shake(m, false);\n\
             comp = ts_remap_compose([0, -1, 1, 2], [0, -1, 1]);\n\
             inv = ts_remap_invert(comp, 2);\n\
             (r_exec.stats.funcs_after, r_exec.stats.consts_removed, r_exec.stats.equivs_removed,\n\
              r_tgt.stats.funcs_after, r_def.stats.funcs_removed, inv[1] else #outOfBounds -> -1)\n\
         }};\n"
    );
    let canonical = run_jit_canonical("ts_features_probe", &probe)?;
    assert_eq!(canonical, "tuple:(int:4,int:1,int:0,int:5,int:0,int:3)");
    Ok(())
}

// --- Test 4: 4-Way Differential Parity & Stripped AOT ELF Symbol Audit ---

fn verify_multi_mod_dead_symbol_pruning() -> TestRes {
    let ws = TempDirGuard::new("multi_mod_dead")?;
    fs::write(ws.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        ws.path().join("helpers.zed"),
        "local dead_prelude_a(x: int) -> int = x * 111;\n\
         local dead_prelude_b(x: int) -> int = dead_prelude_a(x) + 2;\n\
         unused_mod_fn(x: int) -> int = dead_prelude_b(x);\n\
         live_add(x: int) -> int = x + 10;\n",
    )?;
    let entry = ws.path().join("main.zed");
    fs::write(
        &entry,
        "import helpers.{live_add};\n\
         local dead_branch_fn(x: int) -> int = x * 999;\n\
         main() -> int = if false { dead_branch_fn(5) } else { live_add(32) };\n",
    )?;
    let loaded = load_workspace_from_file(&entry, &dot_assign_pkg())?;
    assert!(!loaded.has_errors());
    let linked = link_workspace_to_source(&loaded);
    assert_4way_and_elf("r9_ts_multi_mod_4way", &linked, "int:42")?;
    let unit = compile_source_with_mode(
        "r9_ts_multi_mod_obj",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let obj = emit_aot_object(&unit, &BuildConfig::new(ws.path().join("multi_mod_bin")))?;
    let info = inspect_elf64(&obj.bytes)?;
    let fn_syms: Vec<&str> = info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| {
            n.strip_prefix("zed_fn_")
                .is_some_and(|r| !r.is_empty() && r.bytes().all(|b| b.is_ascii_digit()))
        })
        .collect();
    assert!(fn_syms.len() <= 2, "dead symbols leaked: {fn_syms:?}");
    let jit_ws = run_workspace_jit(&entry, dot_assign_pkg(), &RunConfig::default(), None)?;
    assert_eq!(jit_ws.canonical, "int:42");
    assert_eq!(jit_ws.live_objects, 0);
    Ok(())
}

#[test]
fn selfhost_4way_differential_parity_and_stripped_aot_elf_audit() -> TestRes {
    let compiler_src = link_compiler_tree_shake_src()?;
    assert_4way_and_elf(
        "r9_ts_compiler_ws_4way",
        &format!("{compiler_src}\n\nmain() -> int = ts_self_check();\n"),
        "int:1",
    )?;
    let boot_ts = read_bootstrap_ts_src()?;
    assert_4way_and_elf(
        "r9_ts_bootstrap_4way",
        &format!("{boot_ts}\n\nmain() -> int = bs_ts_self_check();\n"),
        "int:1",
    )?;
    let boot_cone = read_rel("zed/bootstrap_full/compiler/tree_shake/cone_plan.zed")?;
    assert_4way_and_elf(
        "r9_ts_boot_cone_4way",
        &format!("{boot_cone}\n\nmain() -> int = bs_ts_cone_plan_self_check();\n"),
        "int:1",
    )?;
    verify_multi_mod_dead_symbol_pruning()
}

// --- Test 5: Fail-Closed Negative Controls Across Compiler & Bootstrap Mirrors ---

fn build_neg_probe_src(use_facade: bool, is_dot_assign: bool, shake_fn: &str) -> String {
    let lp = if is_dot_assign { "" } else { "local " };
    let mk_m = |entry: i64, f: &str, n: &str, cr: &str, cd: &str| -> String {
        if use_facade {
            format!("ts_mk_module({entry}, [{f}], [base_r], [{n}], [{cr}], [{cd}], [], [], [], [])")
        } else {
            format!(
                "BsTsModule(entry: {entry}, funcs: [{f}], regions: [base_r], nodes: [{n}], \
                 child_regions: [{cr}], child_dead: [{cd}], const_pool: [], str_pool: [], \
                 equiv_off: [], equiv_arms: [])"
            )
        }
    };
    let bf = fmt_fn_lit(use_facade, (1, 0, true, true, false, false));
    let bad_f = fmt_fn_lit(use_facade, (1, 9, true, true, false, false));
    let br = fmt_reg_lit(use_facade, (0, 0, 1, false));
    let ok_n = fmt_node_lit(use_facade, (0, 15, -1, 0, 0, false));
    let n_call = fmt_node_lit(use_facade, (0, 3, 7, 0, 0, false));
    let n_const = fmt_node_lit(use_facade, (0, 0, 4, 0, 0, false));
    let n_str = fmt_node_lit(use_facade, (0, 1, 4, 0, 0, false));
    let n_eq = fmt_node_lit(use_facade, (0, 13, 88, 0, 0, false));
    format!(
        "main() -> (int, int, int, int, int, int, int, int) = {{\n\
             {lp}base_f = {bf}; {lp}base_r = {br}; {lp}ok_n = {ok_n};\n\
             {lp}m_entry = {}; {lp}m_reg = {}; {lp}m_call = {}; {lp}m_const = {};\n\
             {lp}m_str = {}; {lp}m_eq = {}; {lp}m_pool = {}; {lp}m_ok = {};\n\
             ({shake_fn}(m_entry, 0, [], true).err_code, {shake_fn}(m_reg, 0, [], true).err_code,\n\
              {shake_fn}(m_call, 0, [], true).err_code, {shake_fn}(m_const, 0, [], true).err_code,\n\
              {shake_fn}(m_str, 0, [], true).err_code, {shake_fn}(m_eq, 0, [], true).err_code,\n\
              {shake_fn}(m_pool, 0, [], true).err_code, {shake_fn}(m_ok, 99, [], true).err_code)\n\
         }};\n",
        mk_m(5, "base_f", "ok_n", "", ""),
        mk_m(0, &bad_f, "ok_n", "", ""),
        mk_m(0, "base_f", &n_call, "", ""),
        mk_m(0, "base_f", &n_const, "", ""),
        mk_m(0, "base_f", &n_str, "", ""),
        mk_m(0, "base_f", &n_eq, "", ""),
        mk_m(0, "base_f", "ok_n", "0", "false, true"),
        mk_m(0, "base_f", "ok_n", "", ""),
    )
}

#[test]
fn selfhost_negative_controls_fail_closed() -> TestRes {
    let compiler_src = link_compiler_tree_shake_src()?;
    let boot_src = read_bootstrap_ts_src()?;
    let expected = "tuple:(int:1,int:3,int:2,int:5,int:6,int:7,int:8,int:9)";
    for (tag, base, use_facade, sfn) in [
        ("neg_compiler", &compiler_src, true, "ts_tree_shake_module"),
        ("neg_bootstrap", &boot_src, false, "bs_tree_shake_module"),
    ] {
        let is_da = detect_external_mode(base) == SyntaxMode::DotAssign;
        let src = format!("{base}\n\n{}", build_neg_probe_src(use_facade, is_da, sfn));
        let canonical = run_jit_canonical(tag, &src)?;
        assert_eq!(canonical, expected, "[{tag}] error codes mismatch");
    }
    Ok(())
}

// --- Test 6: Hardening Regressions (P0-1 CSR Equiv, P0-2 `full_scan`, P0-3 Validation/Policy) ---

fn build_full_scan_and_csr_equiv_probe(
    use_facade: bool,
    is_dot_assign: bool,
    sfn: &str,
    reach_fn: &str,
) -> String {
    let lp = if is_dot_assign { "" } else { "local " };
    let f = |id: i64, br: i64, ex: bool| fmt_fn_lit(use_facade, (id, br, ex, ex, false, false));
    let r = |k: i64, s: i64, e: i64, p: bool| fmt_reg_lit(use_facade, (k, s, e, p));
    let n = |rg: i64, k: i64, t: i64, cs: i64, cl: i64, fs: bool| {
        fmt_node_lit(use_facade, (rg, k, t, cs, cl, fs))
    };
    let eq = |g: i64, a: i64, sel: bool| fmt_equiv_lit(use_facade, g, a, sel);
    // f0 (non-crypto!) has ParBool{full_scan=true} -> pruned r5 (calls f1 + equiv group 2),
    // Gamma{full_scan=false} -> pruned r6 (calls f2, MUST prune), and equiv group 1 (live=f4, dead=f2).
    // Equiv group 0 is dead (on dead f2) -> must drop; group 1 -> 0 (1 arm), group 2 -> 1 (2 arms).
    let fs = format!(
        "[{}, {}, {}, {}, {}]",
        f(10, 0, true),
        f(11, 1, false),
        f(12, 2, false),
        f(13, 3, false),
        f(14, 4, false),
    );
    let rs = format!(
        "[{}, {}, {}, {}, {}, {}, {}]",
        r(0, 0, 3, false),
        r(0, 3, 4, false),
        r(0, 4, 5, false),
        r(0, 5, 6, false),
        r(0, 6, 7, false),
        r(4, 7, 9, true),
        r(1, 9, 10, true),
    );
    let ns = format!(
        "[{}, {}, {}, {}, {}, {}, {}, {}, {}, {}]",
        n(0, 9, -1, 0, 1, true),
        n(0, 6, -1, 1, 1, false),
        n(0, 13, 1, 0, 0, false),
        n(1, 15, -1, 0, 0, false),
        n(2, 13, 0, 0, 0, false),
        n(3, 15, -1, 0, 0, false),
        n(4, 15, -1, 0, 0, false),
        n(5, 3, 1, 0, 0, false),
        n(5, 13, 2, 0, 0, false),
        n(6, 3, 2, 0, 0, false),
    );
    let eas = format!(
        "[{}, {}, {}, {}, {}]",
        eq(0, 2, true),
        eq(1, 4, true),
        eq(1, 2, false),
        eq(2, 1, true),
        eq(2, 3, false),
    );
    let m_lit = if use_facade {
        format!(
            "ts_mk_module(0, {fs}, {rs}, {ns}, [5, 6], [true, true], [], [], [0, 1, 3, 5], {eas})"
        )
    } else {
        format!(
            "BsTsModule(entry: 0, funcs: {fs}, regions: {rs}, nodes: {ns}, \
             child_regions: [5, 6], child_dead: [true, true], const_pool: [], str_pool: [], \
             equiv_off: [0, 1, 3, 5], equiv_arms: {eas})"
        )
    };
    let cone_check = if use_facade {
        format!("{lp}c = ts_run_live_cone(m, [0]); {lp}c_ok = c.ok && c.live_funcs.len == 4;")
    } else {
        format!("{lp}c_ok = true;")
    };
    format!(
        "main() -> (bool, int, bool, bool, bool, int, int, bool) = {{\n\
             {lp}m = {m_lit};\n\
             {lp}r1 = {sfn}(m, 0, [], false);\n\
             {lp}r2 = {sfn}(r1.module, 0, [], false);\n\
             {cone_check}\n\
             (r1.ok && r2.ok && c_ok, r1.stats.funcs_after,\n\
              {reach_fn}(r1.stats.func_remap, 1) && {reach_fn}(r1.stats.func_remap, 3),\n\
              !{reach_fn}(r1.stats.func_remap, 2), {reach_fn}(r1.stats.func_remap, 4),\n\
              r1.module.equiv_off.len, r1.module.equiv_arms.len,\n\
              r1.digest == r2.digest && r2.stats.funcs_removed == 0)\n\
         }};\n"
    )
}

fn build_fastpath_and_validation_probe(
    use_facade: bool,
    is_dot_assign: bool,
    sfn: &str,
    vfn: &str,
) -> String {
    let lp = if is_dot_assign { "" } else { "local " };
    let f0 = fmt_fn_lit(use_facade, (1, 0, true, true, false, false));
    let f1 = fmt_fn_lit(use_facade, (2, 1, true, true, false, false));
    let r0 = fmt_reg_lit(use_facade, (0, 0, 1, false));
    let r1 = fmt_reg_lit(use_facade, (0, 1, 2, false));
    let n_bad_oob = fmt_node_lit(use_facade, (999, 15, -1, 0, 0, false));
    let n_bad_own = fmt_node_lit(use_facade, (1, 15, -1, 0, 0, false));
    let n_ok1 = fmt_node_lit(use_facade, (1, 15, -1, 0, 0, false));
    let n_dead_ch = fmt_node_lit(use_facade, (0, 6, -1, 0, 1, false));
    let n_c_oob = fmt_node_lit(use_facade, (0, 0, 5, 0, 0, false));
    let n_s_oob = fmt_node_lit(use_facade, (0, 1, 5, 0, 0, false));
    let n_e_oob = fmt_node_lit(use_facade, (0, 13, 0, 0, 0, false));
    let mk = |fs: &str, rs: &str, ns: &str, cr: &str, cd: &str| -> String {
        if use_facade {
            format!("ts_mk_module(0, [{fs}], [{rs}], [{ns}], [{cr}], [{cd}], [], [], [], [])")
        } else {
            format!(
                "BsTsModule(entry: 0, funcs: [{fs}], regions: [{rs}], nodes: [{ns}], \
                 child_regions: [{cr}], child_dead: [{cd}], const_pool: [], str_pool: [], \
                 equiv_off: [], equiv_arms: [])"
            )
        }
    };
    let f_cr = fmt_fn_lit(use_facade, (3, 0, true, true, true, false));
    let r_pr = fmt_reg_lit(use_facade, (0, 0, 1, true));
    let n_ok0 = fmt_node_lit(use_facade, (0, 15, -1, 0, 0, false));
    let cone_oob = if use_facade {
        "ts_run_live_cone(m_oob, [0]).err_code == 3"
    } else {
        "true"
    };
    format!(
        "main() -> (int, int, bool, int, int, int, int, bool) = {{\n\
             {lp}m_oob = {};\n\
             {lp}m_own = {};\n\
             {lp}m_dead_ch = {};\n\
             {lp}m_pruned = {};\n\
             {lp}r_oob = {sfn}(m_oob, 0, [], true);\n\
             {lp}r_own = {sfn}(m_own, 0, [], true);\n\
             {lp}r_ch = {sfn}(m_dead_ch, 0, [], true);\n\
             {lp}r_pr = {sfn}(m_pruned, 0, [], true);\n\
             {lp}r0_pr = (r_pr.module.regions[0] else #outOfBounds -> {r_pr}).pruned_branch;\n\
             (r_oob.err_code, r_own.err_code, r_ch.ok, r_ch.module.child_regions.len,\n\
              {vfn}({}), {vfn}({}), {vfn}({}), r_pr.ok && !r0_pr && {cone_oob})\n\
         }};\n",
        mk(&f0, &r0, &n_bad_oob, "", ""),
        mk(
            &format!("{f0}, {f1}"),
            &format!("{r0}, {r1}"),
            &format!("{n_bad_own}, {n_ok1}"),
            "",
            ""
        ),
        mk(&f0, &r0, &n_dead_ch, "999", "true"),
        mk(&f_cr, &r_pr, &n_ok0, "", ""),
        mk(&f0, &r0, &n_c_oob, "", ""),
        mk(&f0, &r0, &n_s_oob, "", ""),
        mk(&f0, &r0, &n_e_oob, "", ""),
    )
}

#[test]
fn selfhost_full_scan_csr_equiv_and_post_pe_regressions() -> TestRes {
    let compiler_src = link_compiler_tree_shake_src()?;
    let boot_src = read_bootstrap_ts_src()?;

    // 1. P0-1 + P0-2: Non-`@cryptosafe` `full_scan` + CSR multi-group `@equivalent` compaction.
    let exp_fs = "tuple:(bool:true,int:4,bool:true,bool:true,bool:true,int:3,int:3,bool:true)";
    for (tag, base, fac, sfn, rfn) in [
        (
            "r2_fs_compiler",
            &compiler_src,
            true,
            "ts_tree_shake_module",
            "ts_query_is_reachable",
        ),
        (
            "r2_fs_bootstrap",
            &boot_src,
            false,
            "bs_tree_shake_module",
            "bs_ts_is_reachable",
        ),
    ] {
        let is_da = detect_external_mode(base) == SyntaxMode::DotAssign;
        let src = format!(
            "{base}\n\n{}",
            build_full_scan_and_csr_equiv_probe(fac, is_da, sfn, rfn)
        );
        assert_eq!(run_jit_canonical(tag, &src)?, exp_fs, "[{tag}] mismatch");
    }

    // 2. P0-3a: `ts_shake_post_pe_residual` rejects bad policy (even with target_func=0),
    //    rejects OOB target_func (99 and -2), and honors explicit_roots across policies 0/1/2.
    let pe_probe = format!(
        "{compiler_src}\n\n\
         main() -> (int, int, int, int, int, int, int) = {{\n\
             m = ts_mk_module(0,\n\
                 [ts_mk_func(1, 0, true, true, false, false), ts_mk_func(2, 1, true, false, false, false),\n\
                  ts_mk_func(3, 2, false, false, false, false)],\n\
                 [ts_mk_region(0, 0, 1, false), ts_mk_region(0, 1, 2, false), ts_mk_region(0, 2, 3, false)],\n\
                 [ts_mk_node(0, 15, -1, 0, 0, false), ts_mk_node(1, 15, -1, 0, 0, false),\n\
                  ts_mk_node(2, 15, -1, 0, 0, false)],\n\
                 [], [], [], [], [], []);\n\
             (ts_shake_post_pe_residual(m, 0, 99, []).err_code,\n\
              ts_shake_post_pe_residual(m, 99, 0, []).err_code,\n\
              ts_shake_post_pe_residual(m, -2, 1, []).err_code,\n\
              ts_shake_post_pe_residual(m, -1, 0, [2]).stats.funcs_after,\n\
              ts_shake_post_pe_residual(m, -1, 1, [2]).stats.funcs_after,\n\
              ts_shake_post_pe_residual(m, -1, 2, [2]).stats.funcs_after,\n\
              ts_shake_post_pe_residual(m, -1, 0, [99]).err_code)\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical("r2_post_pe_policy_roots", &pe_probe)?,
        "tuple:(int:9,int:2,int:2,int:3,int:2,int:1,int:2)"
    );
    Ok(())
}

#[test]
fn selfhost_fastpath_validation_and_cone_bounds_regressions() -> TestRes {
    let compiler_src = link_compiler_tree_shake_src()?;
    let boot_src = read_bootstrap_ts_src()?;
    let boot_cone = read_rel("zed/bootstrap_full/compiler/tree_shake/cone_plan.zed")?;

    // 3. P0-3b: All-live fast-path validation (`nd.region` OOB & wrong owner -> 3),
    //    dead `child_regions` stripping (`len == 0`), exact validator codes `5`/`6`/`7`.
    let exp_val = "tuple:(int:3,int:3,bool:true,int:0,int:5,int:6,int:7,bool:true)";
    for (tag, base, fac, sfn, vfn) in [
        (
            "r2_val_compiler",
            &compiler_src,
            true,
            "ts_tree_shake_module",
            "ts_check_valid",
        ),
        (
            "r2_val_bootstrap",
            &boot_src,
            false,
            "bs_tree_shake_module",
            "bs_ts_check_valid",
        ),
    ] {
        let is_da = detect_external_mode(base) == SyntaxMode::DotAssign;
        let src = format!(
            "{base}\n\n{}",
            build_fastpath_and_validation_probe(fac, is_da, sfn, vfn)
        );
        assert_eq!(run_jit_canonical(tag, &src)?, exp_val, "[{tag}] mismatch");
    }

    // 4. `cone_plan.zed`: mismatched `func_crypto` / `name_ids` lengths fail closed (`err_code == 8`).
    let lp = if detect_external_mode(&boot_cone) == SyntaxMode::DotAssign {
        ""
    } else {
        "local "
    };
    let cone_bad = format!(
        "{boot_cone}\n\n\
         main() -> (int, int) = {{\n\
             {lp}g1 = BsConeGraph(func_count: 2, name_ids: [1, 2], edge_off: [0, 0, 0],\n\
                 edge_dst: [], edge_dead: [], func_crypto: [false]);\n\
             {lp}g2 = BsConeGraph(func_count: 2, name_ids: [1], edge_off: [0, 0, 0],\n\
                 edge_dst: [], edge_dead: [], func_crypto: []);\n\
             (bs_plan_live_cone(g1, [0]).err_code, bs_plan_live_cone(g2, [0]).err_code)\n\
         }};\n"
    );
    assert_eq!(
        run_jit_canonical("r2_cone_plan_bounds", &cone_bad)?,
        "tuple:(int:8,int:8)"
    );
    Ok(())
}
