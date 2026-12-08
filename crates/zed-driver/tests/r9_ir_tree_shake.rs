#![forbid(unsafe_code)]
//! End-to-end IR generation reachability, post-specialization `ResidualZir`
//! tree-shaking, defensive codegen pruning, ELF symbol audit, 4-way
//! differential parity, and negative controls (`R9-04b/tree-shake-pipeline-cg`).

use std::collections::BTreeSet;
use std::error::Error;
use std::process::Command;

use zed_check::elab::reach::ElabReachRoots;
use zed_check::{
    check_module_source, compute_live_top_decls, elaborate_unit_checked,
    elaborate_unit_checked_with_roots,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, CodegenError, FuelLimits, JitConfig, JitModule, OptLevel,
    check_standalone_elf, emit_module_object,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, Span};
use zed_stage::{
    BtaSeeds, EquivConfig, MixConfig, MixResidualCache, StageLimits, TreeShakeRoots,
    build_residual_zir, compile_unit_interleaved, executable_entry_roots,
    identity_tree_shake_stats, mix_function, mix_module, mix_staged_unit, shake_residual_zir,
    verify_mix_equivalence,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionId,
    RegionKind, ShareRoots, ValueId, ZirModule, ZirType, compute_reachable_funcs, plan_module_rc,
    validate_module,
};

use zed_driver::{
    BuildConfig, CompileConfig, LiveCodeTable, LivePatchCap, LiveTableConfig,
    MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot, compile_source,
    compile_source_to_native_named, emit_aot_object, inspect_elf64, run_jit, run_native_handle,
    run_tests_source, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn func_names(module: &ZirModule, interner: &Interner) -> BTreeSet<String> {
    module
        .funcs
        .iter_enumerated()
        .map(|(_, f)| interner.resolve(f.name).unwrap_or("<anon>").to_owned())
        .collect()
}

fn assert_no_unreachable_zir_funcs(module: &ZirModule, roots: &TreeShakeRoots) -> TestRes {
    let reach = compute_reachable_funcs(module, roots)?;
    let dead = reach.iter().filter(|&&live| !live).count();
    if dead > 0 {
        return Err(format!("expected 0 unreachable ZIR functions, found {dead}").into());
    }
    Ok(())
}

fn is_base_zed_fn_sym(name: &str) -> bool {
    name.strip_prefix("zed_fn_")
        .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
}

fn count_defined_zed_fn_symbols(obj_bytes: &[u8]) -> Result<(usize, usize), Box<dyn Error>> {
    let info = inspect_elf64(obj_bytes)?;
    let fn_syms = info
        .defined
        .iter()
        .filter(|s| is_base_zed_fn_sym(&s.name))
        .count();
    let entry_syms = info
        .defined
        .iter()
        .filter(|s| s.name.starts_with("zed_entry_"))
        .count();
    Ok((fn_syms, entry_syms))
}

fn assert_aot_object_symbol_count(obj_bytes: &[u8], expected_funcs: usize) -> TestRes {
    let (fn_syms, entry_syms) = count_defined_zed_fn_symbols(obj_bytes)?;
    if fn_syms != expected_funcs || entry_syms != expected_funcs {
        return Err(format!(
            "expected {expected_funcs} zed_fn_*/zed_entry_* symbols in .o, got fn={fn_syms} entry={entry_syms}"
        )
        .into());
    }
    Ok(())
}

fn build_raw_unshaken_module(
    interner: &mut Interner,
    export_dead: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let dead_a = interner.intern("dead_before_entry");
    let (_, dr0, ps0) =
        b.begin_function(dead_a, &[ParamSpec::new(int_f.clone())], export_dead, sp)?;
    let (_, c99) = b.emit_const(dr0, ConstVal::Int(Int::from(99)), int_f.clone(), sp)?;
    let (_, dadd) = b.emit_prim(dr0, PrimOp::Add, &[ps0[0], c99], int_f.clone(), sp)?;
    b.set_region_results(dr0, &[dadd])?;

    let live_h = interner.intern("live_helper");
    let (live_fid, lr, lps) =
        b.begin_function(live_h, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (_, c1) = b.emit_const(lr, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, ladd) = b.emit_prim(lr, PrimOp::Add, &[lps[0], c1], int_f.clone(), sp)?;
    b.set_region_results(lr, &[ladd])?;

    let main_n = interner.intern("main");
    let (main_fid, mr, _) = b.begin_function(main_n, &[], true, sp)?;
    let (_, c41) = b.emit_const(mr, ConstVal::Int(Int::from(41)), int_f.clone(), sp)?;
    let (_, outs) = b.emit_apply(
        mr,
        ApplyTarget::Direct(live_fid),
        &[c41],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(mr, &[outs[0]])?;
    b.set_entry(main_fid);

    let dead_b = interner.intern("dead_after_entry");
    let (_, dr2, _) = b.begin_function(dead_b, &[], export_dead, sp)?;
    let (_, c7) = b.emit_const(dr2, ConstVal::Int(Int::from(7)), int_f, sp)?;
    b.set_region_results(dr2, &[c7])?;

    let module = b.finish();
    validate_module(&module)?;
    Ok(module)
}

const ELAB_DEAD_BRANCH_SRC: &str = r#"
struct Boxed { v: int = def_val() }
local def_val() -> int = 5;
local _dead_orphan(x: int) -> int = x * 111;
local dead_if_then(x: int) -> int = x * 222;
local dead_if_else(x: int) -> int = x * 333;
local dead_short_and(x: int) -> bool = x > 0;
local dead_short_or(x: int) -> bool = x < 0;
local dead_match_arm(x: int) -> int = x * 444;
local dead_else_arm(x: int) -> int = x * 555;
local dead_par_bool(x: int) -> bool = x == 99;
local live_leaf(x: int) -> int = x + 1;
local live_default(k: int = def_val()) -> int = k + 2;
public_unused(x: int) -> int = x * 777;
@export("c")
exported_api(x: i64) -> i64 = x;

main() -> int = {
    local a = if false { dead_if_then(1) } else { live_leaf(10) };
    local b = if true { live_default() } else { dead_if_else(2) };
    local c = if false && dead_short_and(3) { 1 } else { 0 };
    local d = if true || dead_short_or(4) { 1 } else { 0 };
    local e = match 1 { n where false -> dead_match_arm(n), _ -> 10 };
    local f = (1 + 2) else #missing -> dead_else_arm(6);
    local g = if (false &&& dead_par_bool(7)) { 1 } else { 0 };
    local h = if (true ||| dead_par_bool(8)) { 1 } else { 0 };
    local rf = (if false { { a: dead_if_then(1) } } else { { a: 1 } }).a;
    local bx = Boxed();
    a + b + c + d + e + f + g + h + rf + bx.v
};
"#;

#[test]
fn elab_skips_unreachable_local_and_dead_branch_callees() -> TestRes {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source(FileId(0), ELAB_DEAD_BRANCH_SRC, &mut interner);
    assert!(parsed.errors.is_empty() && resolved.errors.is_empty() && !typed.has_errors());
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let names = func_names(&elab.module, &interner);
    for dead in [
        "_dead_orphan",
        "dead_if_then",
        "dead_if_else",
        "dead_short_and",
        "dead_short_or",
        "dead_match_arm",
        "dead_else_arm",
        "dead_par_bool",
    ] {
        assert!(
            !names.contains(dead),
            "dead local `{dead}` leaked: {names:?}"
        );
    }
    for live in [
        "main",
        "live_leaf",
        "live_default",
        "def_val",
        "exported_api",
        "public_unused",
    ] {
        assert!(names.contains(live), "live `{live}` missing: {names:?}");
    }
    assert_eq!(
        elab.kernel.eval_entry(&mut interner)?,
        Some(zed_kernel::Value::Int(Int::from(39)))
    );
    Ok(())
}

#[test]
fn elab_root_modes_rootless_fallback_and_cryptosafe_preserved() -> TestRes {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source(FileId(0), ELAB_DEAD_BRANCH_SRC, &mut interner);
    let elab_exec = elaborate_unit_checked_with_roots(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &[],
        &ElabReachRoots::EntryAndExplicitExports,
        &interner,
    )?;
    let exec_names = func_names(&elab_exec.module, &interner);
    assert!(
        !exec_names.contains("public_unused")
            && exec_names.contains("exported_api")
            && exec_names.contains("main")
    );

    let main_sym = interner.get("main").ok_or("main")?;
    let main_def = resolved
        .defs
        .iter_enumerated()
        .find_map(|(d, info)| (info.is_top && info.name == main_sym).then_some(d))
        .ok_or("main def")?;
    let elab_only = elaborate_unit_checked_with_roots(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &[],
        &ElabReachRoots::Explicit(vec![main_def]),
        &interner,
    )?;
    let only_names = func_names(&elab_only.module, &interner);
    assert!(
        !only_names.contains("exported_api")
            && !only_names.contains("public_unused")
            && only_names.contains("live_leaf")
    );

    let local_only = "local _f(x: int) -> int = x + 1;\nlocal _g(x: int) -> int = x + 2;\n";
    let (lp, lr, lt) = check_module_source(FileId(1), local_only, &mut interner);
    let summary = compute_live_top_decls(
        &lp.arena,
        &lp.top_decls,
        &lr,
        &lt,
        &interner,
        &ElabReachRoots::EntryAndExported,
    );
    assert!(summary.kept_all_fallback && summary.callables_live == 2);

    let cs_src = "local ct_left(x: int) -> bool = x > 0;\nlocal ct_right(x: int) -> bool = x < 10;\n@cryptosafe\nct_pick(s: bool with taint(#secret), x: int) -> bool = (s &&& ct_left(x)) ||| (!s &&& ct_right(x));\nmain() -> int = if ct_pick(false, 5) { 1 } else { 0 };\n";
    let (cp, cr, ct) = check_module_source(FileId(2), cs_src, &mut interner);
    assert!(
        cp.errors.is_empty() && cr.errors.is_empty() && !ct.has_errors(),
        "{:?}",
        ct.diags
    );
    let cs_elab = elaborate_unit_checked(&cp.arena, &cp.top_decls, &cr, &ct, &interner)?;
    let cs_names = func_names(&cs_elab.module, &interner);
    assert!(cs_names.contains("ct_left") && cs_names.contains("ct_right"));
    Ok(())
}

const SPEC_MIX_SRC: &str = r#"
local dead_arm(x: int) -> int = x * 999;
local live_arm(x: int) -> int = x + 1;
local dispatch(flag: bool, x: int) -> int = if flag { dead_arm(x) } else { live_arm(x) };
unused_exported(x: int) -> int = x * 500;
entry_api(x: int) -> int = dispatch(false, x);
main() -> int = entry_api(41);
"#;

#[test]
fn post_spec_dedup_eliminates_folded_and_superseded_callees() -> TestRes {
    let folded_src = "local dead_arm(x: int) -> int = x * 999;\nlocal live_arm(x: int) -> int = x + 1;\nlocal dispatch(flag: bool, x: int) -> int = if flag { dead_arm(x) } else { live_arm(x) };\nmain() -> int = dispatch(false, 41);\n";
    let mut interner = Interner::new();
    let folded_staged =
        compile_unit_interleaved(FileId(0), folded_src, &mut interner, StageLimits::default())?;
    let folded_res = folded_staged
        .residual
        .as_ref()
        .ok_or("missing folded residual")?;
    assert_eq!(
        func_names(&folded_res.residual_module, &interner),
        BTreeSet::from(["main".to_owned()])
    );
    assert_eq!(folded_res.tree_shake_stats.funcs_removed, 4);

    let staged = compile_unit_interleaved(
        FileId(1),
        SPEC_MIX_SRC,
        &mut interner,
        StageLimits::default(),
    )?;
    let res = staged.residual.as_ref().ok_or("missing residual")?;
    let res_names = func_names(&res.residual_module, &interner);
    assert!(
        !res_names.contains("dispatch")
            && !res_names.contains("dead_arm")
            && res_names.contains("live_arm")
    );
    assert!(
        res_names.iter().any(|n| n.starts_with("dispatch__spec_"))
            && res.tree_shake_stats.funcs_removed >= 2
    );
    assert_no_unreachable_zir_funcs(&res.residual_module, &TreeShakeRoots::EntryAndExported)?;

    let exec_roots = executable_entry_roots(&res.residual_module, &[]);
    let (exec_res, step_stats) = shake_residual_zir(res, &exec_roots)?;
    assert!(!func_names(&exec_res.residual_module, &interner).contains("unused_exported"));
    assert!(step_stats.funcs_removed >= 1);
    Ok(())
}

#[test]
fn post_mix_eliminates_superseded_originals_and_preserves_equiv() -> TestRes {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(
        FileId(1),
        SPEC_MIX_SRC,
        &mut interner,
        StageLimits::default(),
    )?;
    let mut cache = MixResidualCache::default();
    let mix_out = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mix output")?;
    let mix_names = func_names(&mix_out.residual.residual_module, &interner);
    assert!(!mix_names.contains("dispatch") && !mix_names.contains("dead_arm"));
    assert!(mix_out.stats.tree_shake_funcs_removed >= 2);

    let elab = staged.elaborated.as_ref().ok_or("missing elab")?;
    let mut cache2 = MixResidualCache::default();
    let mod_mix = mix_module(
        &elab.module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache2,
    )?;
    assert!(!func_names(&mod_mix.residual.residual_module, &interner).contains("dead_arm"));

    let disp_fid = elab
        .module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (interner.resolve(f.name) == Some("dispatch")).then_some(fid))
        .ok_or("missing dispatch in pre_spec")?;
    let mut cache3 = MixResidualCache::default();
    let fn_mix = mix_function(
        &elab.module,
        disp_fid,
        &[
            zed_stage::SpecArg::Const(ConstVal::Bool(false)),
            zed_stage::SpecArg::Dynamic,
        ],
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache3,
    )?;
    assert!(!func_names(&fn_mix.residual.residual_module, &interner).contains("dead_arm"));
    let cert = verify_mix_equivalence(
        &elab.module,
        &elab.module,
        None,
        &mut interner,
        EquivConfig::default(),
    )?;
    assert!(!cert.proofs.is_empty());
    Ok(())
}

#[test]
fn defensive_codegen_prunes_bypassed_raw_zir_for_jit_and_aot() -> TestRes {
    let mut interner = Interner::new();
    let raw = build_raw_unshaken_module(&mut interner, false)?;
    let raw_rc = plan_module_rc(&raw)?;
    assert_eq!(raw.funcs.len(), 4);

    let jit = JitModule::compile(&raw, &raw_rc, JitConfig::default())?;
    let dead0 = interner.get("dead_before_entry").ok_or("dead0")?;
    let dead2 = interner.get("dead_after_entry").ok_or("dead2")?;
    let main_sym = interner.get("main").ok_or("main")?;
    assert!(jit.func_by_name(dead0).is_none() && jit.func_by_name(dead2).is_none());
    assert_eq!(jit.func_by_name(main_sym), Some(FuncId(2)));

    let mut rt = RtContext::new(64);
    assert!(matches!(
        jit.call_func_owned(FuncId(0), &mut rt, &[]),
        Err(CodegenError::InvalidFuncId(_))
    ));
    let w_entry = jit.call_entry_owned(&mut rt)?;
    let w_orig = jit.call_func_owned(FuncId(2), &mut rt, &[])?;
    assert_eq!((w_entry.as_int(), w_orig.as_int()), (Some(42), Some(42)));
    rt.heap.release(w_entry)?;
    rt.heap.release(w_orig)?;

    let fuel = FuelLimits::new().with_limit(FuncId(1), 10);
    let wf = JitModule::compile_with_fuel(&raw, &raw_rc, JitConfig::default(), &fuel)?
        .call_entry_owned(&mut rt)?;
    assert_eq!(wf.as_int(), Some(42));
    rt.heap.release(wf)?;

    let mut sr_funcs = ShareRoots::default();
    sr_funcs.parallel_funcs.insert(FuncId(1));
    let jit_sr =
        JitModule::compile_with_share_roots(&raw, &raw_rc, JitConfig::default(), &sr_funcs)?;
    assert!(jit_sr.func_by_name(dead0).is_none());
    let ws = jit_sr.call_entry_owned(&mut rt)?;
    assert_eq!(ws.as_int(), Some(42));
    rt.heap.release(ws)?;

    let mut sr_raw = ShareRoots::default();
    sr_raw.parallel_regions.insert(RegionId(1));
    let wsr = JitModule::compile_with_share_roots(&raw, &raw_rc, JitConfig::default(), &sr_raw)?
        .call_entry_owned(&mut rt)?;
    assert_eq!(wsr.as_int(), Some(42));
    rt.heap.release(wsr)?;

    let aot_cfg = AotConfig {
        atoms: AtomTable::from_interner(&mut interner),
        emit_main: true,
        emit_dwarf: true,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&raw, &raw_rc, None, Some(&interner), &aot_cfg)?;
    assert_aot_object_symbol_count(&obj.bytes, 2)?;
    assert_eq!(obj.debug_summary.functions, 3);
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn defensive_codegen_keeps_rootless_fragment_intact() -> TestRes {
    let mut interner = Interner::new();
    let mut frag_b = ModuleBuilder::new();
    let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let (ffid, frid, _) = frag_b.begin_function(interner.intern("frag_fn"), &[], false, sp)?;
    let (_, fc) = frag_b.emit_const(frid, ConstVal::Int(Int::from(9)), int_f, sp)?;
    frag_b.set_region_results(frid, &[fc])?;
    let frag = frag_b.finish();
    let frag_rc = plan_module_rc(&frag)?;
    let mut rt = RtContext::new(64);
    let wfrag = JitModule::compile(&frag, &frag_rc, JitConfig::default())?.call_func_owned(
        ffid,
        &mut rt,
        &[],
    )?;
    assert_eq!(wfrag.as_int(), Some(9));
    rt.heap.release(wfrag)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

fn audit_unstripped_nm_counts(
    path: &std::path::Path,
    want_base: usize,
    want_fueled: usize,
) -> TestRes {
    let nm_out = Command::new("nm").arg(path).output()?;
    assert!(nm_out.status.success());
    let nm_text = String::from_utf8_lossy(&nm_out.stdout);
    let nm_base_fns = nm_text
        .lines()
        .filter(|l| l.split_whitespace().last().is_some_and(is_base_zed_fn_sym))
        .count();
    let nm_fueled_fns = nm_text
        .lines()
        .filter(|l| {
            l.split_whitespace()
                .last()
                .is_some_and(|s| s.starts_with("zed_fn_") && s.ends_with("_fueled"))
        })
        .count();
    assert_eq!(
        nm_base_fns, want_base,
        "unexpected base zed_fn_* count:\n{nm_text}"
    );
    assert_eq!(
        nm_fueled_fns, want_fueled,
        "unexpected fueled companion count:\n{nm_text}"
    );
    Ok(())
}

const E2E_PARITY_SRC: &str = r#"
local _dead_local_unused(x: int) -> int = x * 12345;
dead_public_unused(x: int) -> int = x * 54321;
local dead_spec_arm(x: int) -> int = x * 7777;
dead_public_spec_arm(x: int) -> int = x * 8888;
local live_leaf(x: int) -> int = x + 3;
local spec_router(flag: bool, x: int) -> int =
    if flag { dead_spec_arm(x) + dead_public_spec_arm(x) } else { live_leaf(x) };
@fuel(20)
local fueled_sum(n: int, acc: int) -> int | #fuelExhausted =
    if n <= 0 { acc } else { fueled_sum(n - 1, acc + n) };
@export("c")
keep_c_api(x: i64) -> i64 = x;

main() -> int = {
    local s = fueled_sum(5, 0) else #fuelExhausted -> -1;
    local r = spec_router(false, s);
    s + r
};
"#;

#[test]
fn end_to_end_four_way_parity_and_elf_symbol_audit() -> TestRes {
    let report = verify_differential(
        "r9_tree_shake_e2e",
        E2E_PARITY_SRC,
        &OracleConfig::default(),
    )?;
    assert_eq!(
        (
            report.kernel_canonical.as_str(),
            report.jit_pre_pe_canonical.as_str(),
            report.jit_post_pe_canonical.as_str(),
            report.aot_canonical.as_str()
        ),
        ("int:33", "int:33", "int:33", "int:33")
    );
    assert!(report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source(
        "r9_tree_shake_e2e.zed",
        E2E_PARITY_SRC,
        CompileConfig::default(),
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let elab_names = func_names(&unit.elaborated().ok_or("elab")?.module, &unit.interner);
    let res_names = func_names(
        &unit.residual().ok_or("res")?.residual_module,
        &unit.interner,
    );
    assert!(
        !elab_names.contains("_dead_local_unused") && !res_names.contains("_dead_local_unused")
    );
    assert!(!res_names.contains("spec_router") && !res_names.contains("dead_spec_arm"));

    let tmp_dir = std::env::temp_dir().join(format!("zed-r9-ts-audit-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir)?;
    let (stripped_path, unstripped_path) =
        (tmp_dir.join("e2e_stripped"), tmp_dir.join("e2e_unstripped"));
    let build_cfg = BuildConfig {
        strip: true,
        emit_dwarf: true,
        opt_level: OptLevel::Speed,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&stripped_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg)?;
    assert_aot_object_symbol_count(&obj.bytes, 5)?;
    for sym in &inspect_elf64(&obj.bytes)?.defined {
        for bad in ["dead_local", "dead_public", "dead_spec"] {
            assert!(!sym.name.contains(bad), "dead symbol leaked: {}", sym.name);
        }
    }
    let built = build_aot(&unit, &build_cfg)?;
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    check_standalone_elf(
        &std::fs::read(&stripped_path)?,
        zed_codegen::COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES - 1),
    )?;
    let _ = build_aot(
        &unit,
        &BuildConfig {
            strip: false,
            ..BuildConfig::new(&unstripped_path)
        },
    )?;
    audit_unstripped_nm_counts(&unstripped_path, 4, 1)?;
    let run_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(
        (run_out.canonical.as_str(), run_out.live_objects),
        ("int:33", 0)
    );
    let _ = std::fs::remove_dir_all(&tmp_dir);
    Ok(())
}

#[test]
fn live_eval_test_runner_and_library_compatibility() -> TestRes {
    // 1. `zedc test` on a file with BOTH `main()` and `test { ... }` plus dead `local` helpers.
    let test_src = r#"
local _dead_helper(x: int) -> int = x * 999;
inc(x: int) -> int = x + 1
test { 1 -> 2, 41 -> 42 }
main() -> int = inc(10);
"#;
    let rep = run_tests_source("compat_test.zed", test_src, &RunConfig::default())?;
    assert_eq!((rep.passed, rep.failed), (2, 0));

    // 2. `live_eval` targeting a named exported function on a unit with dead `local` helpers.
    let live_src = r#"
local _dead_local_before(x: int) -> int = x * 100;
local live_step(x: int) -> int = x + 5;
compute(x: int) -> int = live_step(x) * 2;
main() -> int = 0;
"#;
    let mut table = LiveCodeTable::new(LiveTableConfig::default());
    let patch_cap = LivePatchCap::new(1, "r9-tree-shake");
    let handle = compile_source_to_native_named(&patch_cap, live_src, "compute", &mut table)?;
    let val = run_native_handle(&table, &handle, &[zed_kernel::Value::Int(Int::from(7))])?;
    assert_eq!(val, zed_kernel::Value::Int(Int::from(24)));

    // 3. Library unit (no `main()`): keeps all exported APIs while pruning unreachable `local` helpers.
    let lib_src = r#"
local _dead_internal(x: int) -> int = x * 999;
local shared_internal(x: int) -> int = x + 1;
api_a(x: int) -> int = shared_internal(x);
api_b(x: int) -> int = shared_internal(x) * 2;
"#;
    let lib_unit = compile_source("lib_unit.zed", lib_src, CompileConfig::default())?;
    assert!(!lib_unit.has_errors());
    let lib_res = lib_unit.residual().ok_or("lib residual")?;
    let lib_names = func_names(&lib_res.residual_module, &lib_unit.interner);
    assert!(!lib_names.contains("_dead_internal"));
    assert!(
        lib_names.contains("api_a")
            && lib_names.contains("api_b")
            && lib_names.contains("shared_internal")
    );

    let jit = JitModule::compile(
        &lib_res.residual_module,
        &lib_res.residual_rc_plan,
        JitConfig {
            atoms: lib_unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut rt = RtContext::new(64);
    let a_sym = lib_unit.interner.get("api_a").ok_or("api_a")?;
    let b_sym = lib_unit.interner.get("api_b").ok_or("api_b")?;
    let wa = jit.call_by_name_owned(a_sym, &mut rt, &[&OwnedWord::int(9)])?;
    let wb = jit.call_by_name_owned(b_sym, &mut rt, &[&OwnedWord::int(9)])?;
    assert_eq!((wa.as_int(), wb.as_int()), (Some(10), Some(20)));
    rt.heap.release(wa)?;
    rt.heap.release(wb)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn negative_controls_detect_unshaken_dead_functions_in_zir_and_elf() -> TestRes {
    let mut interner = Interner::new();
    // Negative control 1: unshaken raw ZIR fails the zero-unreachable-functions audit.
    let raw_unshaken = build_raw_unshaken_module(&mut interner, false)?;
    assert!(
        assert_no_unreachable_zir_funcs(&raw_unshaken, &TreeShakeRoots::EntryAndExported).is_err(),
        "negative control 1 MUST fail when unreachable ZIR functions remain"
    );

    // Negative control 2: simulating a broken tree-shake that keeps dead functions exported
    // emits 4 symbols instead of 2 and MUST fail the ELF `.o` symbol-table audit.
    let unpruned_export = build_raw_unshaken_module(&mut interner, true)?;
    let rc = plan_module_rc(&unpruned_export)?;
    let aot_cfg = AotConfig {
        atoms: AtomTable::from_interner(&mut interner),
        emit_main: true,
        emit_dwarf: false,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&unpruned_export, &rc, None, Some(&interner), &aot_cfg)?;
    assert!(
        assert_aot_object_symbol_count(&obj.bytes, 2).is_err(),
        "negative control 2 MUST fail when dead functions leak into ELF .o"
    );
    Ok(())
}

const RICH_REACH_SRC: &str = r#"
struct Pair { a: int, b: int = def_b() }
struct SubPair { import Pair, c: int = 2 }
local def_b() -> int = 4;
local _dead_rec(n: int) -> int = if n <= 0 { 0 } else { _dead_rec(n - 1) };
local Pair._dead_method() -> int = this.a * 7;
local dead_unit() { log <- "1"; }
local dead_else_u() -> int = 999;
local base_x = 3;
local p_lo, p_hi = (1, 2);
local Pair.sum_pair(bias: int = def_b()) -> int = this.a + this.b + bias;
local ov(x: int) -> int = x + 1;
local ov(s: Utf8String) -> int = len(s);
local use_pun(a: int) -> int = a + 10;
local early_ret(x: int) -> int { local inner(k: int = 1) -> int = k + 1; return inner() + x; }

main() -> int = {
    local a = base_x + p_lo + p_hi;
    local tbl[i in 0..<3] = i + 1;
    local pr = Pair(a:);
    local pr2 = pr with { a = 2 };
    local sp = SubPair(a:);
    local rec = { a: };
    local s0 = "hi";
    local s = "v=${s0}";
    local m = Map((1, 2));
    local st = Set(1, 2);
    local fl = for k in 0..<3 where k > 0 { k * 2 };
    local lp = loop t { while t < 2; initial acc = 0; acc' = acc + t; };
    local lam = (z: int = 1) -> z + 1;
    if false { dead_unit(); };
    local pure_else = (-(1) + 2) else #missing -> dead_else_u();
    local tup_else = ([1, 2], (3, 4)) else #missing -> ([0], (0, 0));
    local ok_is = if a is int { 1 } else { 0 };
    pr2.sum_pair() + sp.c + use_pun(a:) + rec.a + ov(a) + ov(s) + m.len + st.len + fl.len + lp.acc + lp::len + lam(1) + early_ret(1) + (tbl[0] else #outOfBounds -> 0) + pure_else + tup_else[0].len + ok_is
};
"#;

#[test]
fn reachability_surface_and_library_fallback_edges() -> TestRes {
    let unit = compile_source("rich_reach.zed", RICH_REACH_SRC, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let enames = func_names(&unit.elaborated().ok_or("elab")?.module, &unit.interner);
    assert!(
        !enames.contains("_dead_rec")
            && !enames.contains("dead_unit")
            && !enames.contains("dead_else_u")
    );
    assert!(enames.contains("def_b") && enames.contains("sum_pair"));

    let mut interner = Interner::new();
    let (lp, lr, lt) = check_module_source(
        FileId(10),
        "api_fn(x: int) -> int = x + 1;\nlocal _dead_l(x: int) -> int = x;\n",
        &mut interner,
    );
    let lib_sum = compute_live_top_decls(
        &lp.arena,
        &lp.top_decls,
        &lr,
        &lt,
        &interner,
        &ElabReachRoots::EntryAndExplicitExports,
    );
    assert!(!lib_sum.kept_all_fallback && lib_sum.callables_live == 1);

    let (lp2, lr2, lt2) = check_module_source(
        FileId(11),
        "local _only_l(x: int) -> int = x;\n",
        &mut interner,
    );
    let loc_sum = compute_live_top_decls(
        &lp2.arena,
        &lp2.top_decls,
        &lr2,
        &lt2,
        &interner,
        &ElabReachRoots::EntryAndExplicitExports,
    );
    assert!(loc_sum.kept_all_fallback && loc_sum.callables_live == 1);
    Ok(())
}

const AST_EXTRA_SRC: &str = r#"
local add_d(x: int, y: int, z: int = 1) -> int = x + y + z;
grid[i in 1..<3] = grid[i - 1] + 1 with grid[0] = 0;
out[0] <- 1;
1 ~add_d~ 2;
main() -> int = {
    struct LocalBox { v: int }
    local lb = LocalBox(v: 1);
    local sf = lb?.v;
    local l = loop t {
        initial s[0] = 0;
        s' = s + t;
        out[t] <- t;
        if t == 2 { break; };
        until t == 3;
    };
    l.s + grid[2] + (sf else #none -> 0)
};
"#;

#[test]
fn ast_extra_reach_and_rootless_stage_edges() -> TestRes {
    let mut interner = Interner::new();
    let (ap, ar, at) = check_module_source(FileId(12), AST_EXTRA_SRC, &mut interner);
    assert!(ap.errors.is_empty(), "{:?}", ap.errors);
    let asum = compute_live_top_decls(
        &ap.arena,
        &ap.top_decls,
        &ar,
        &at,
        &interner,
        &ElabReachRoots::EntryAndExported,
    );
    assert!(asum.callables_live >= 2);
    let (ep, er, et) = check_module_source(FileId(13), "1 + 2;\n3 + 4;\n", &mut interner);
    let elab_exprs = elaborate_unit_checked(&ep.arena, &ep.top_decls, &er, &et, &interner)?;
    assert_eq!(elab_exprs.module.funcs.len(), 1);

    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (ffid, frid, fps) = b.begin_function(
        interner.intern("frag_rootless"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, c1) = b.emit_const(frid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, add) = b.emit_prim(frid, PrimOp::Add, &[fps[0], c1], int_f, sp)?;
    b.set_region_results(frid, &[add])?;
    let frag = b.finish();
    assert_eq!(
        executable_entry_roots(&frag, &[]),
        TreeShakeRoots::EntryAndExported
    );
    assert_eq!(
        executable_entry_roots(&frag, &[ffid, ffid]),
        TreeShakeRoots::Explicit(vec![ffid])
    );
    assert_eq!(identity_tree_shake_stats(&frag).funcs_after, 1);
    assert_eq!(
        build_residual_zir(&frag, &Default::default(), &interner)?
            .residual_module
            .funcs
            .len(),
        1
    );
    let mut cache = MixResidualCache::default();
    assert_eq!(
        mix_module(
            &frag,
            &BtaSeeds::default(),
            &mut interner,
            MixConfig::default(),
            &mut cache
        )?
        .residual
        .residual_module
        .funcs
        .len(),
        1
    );
    Ok(())
}

#[test]
fn codegen_contify_and_share_roots_edges() -> TestRes {
    let mut interner = Interner::new();
    let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let mut b2 = ModuleBuilder::new();
    let (_, dr, _) = b2.begin_function(interner.intern("dead_c"), &[], false, sp)?;
    let (_, dc) = b2.emit_const(dr, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    b2.set_region_results(dr, &[dc])?;
    let (efid, er, _) = b2.begin_function(interner.intern("main"), &[], true, sp)?;
    let (lr, lps) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, lc1) = b2.emit_const(lr, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, ladd) = b2.emit_prim(lr, PrimOp::Add, &[lps[0], lc1], int_f.clone(), sp)?;
    b2.set_region_results(lr, &[ladd])?;
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, lam_v) = b2.emit_lambda(er, lr, 1, 1, &[], fn_f, sp)?;
    let (_, c41) = b2.emit_const(er, ConstVal::Int(Int::from(41)), int_f.clone(), sp)?;
    let (_, call_o) = b2.emit_apply(
        er,
        ApplyTarget::Indirect,
        &[lam_v, c41],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b2.set_region_results(er, &[call_o[0]])?;
    b2.set_entry(efid);
    let cont_mod = b2.finish();
    let cont_rc = plan_module_rc(&cont_mod)?;
    let mut rt = RtContext::new(64);
    let wc =
        JitModule::compile(&cont_mod, &cont_rc, JitConfig::default())?.call_entry_owned(&mut rt)?;
    assert_eq!(wc.as_int(), Some(42));
    rt.heap.release(wc)?;

    let mut sr_n = ShareRoots::default();
    sr_n.parallel_nodes.insert(NodeId(0));
    let _ = JitModule::compile_with_share_roots(&cont_mod, &cont_rc, JitConfig::default(), &sr_n)?;
    let mut sr_v = ShareRoots::default();
    sr_v.shared_values.insert(ValueId(0));
    let _ = JitModule::compile_with_share_roots(&cont_mod, &cont_rc, JitConfig::default(), &sr_v)?;
    let mut bad_mod = cont_mod;
    bad_mod.entry = Some(FuncId(99));
    assert!(JitModule::compile(&bad_mod, &cont_rc, JitConfig::default()).is_err());
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn pre_pe_fuel_lib_aot_and_noop_reshake_edges() -> TestRes {
    let fuel_pre_src = "dead_pub(x: int) -> int = x * 2;\n@fuel(15)\nlocal countdown(n: int) -> int | #fuelExhausted = if n <= 0 { 7 } else { countdown(n - 1) };\nmain() -> int = countdown(3) else #fuelExhausted -> -1;\n";
    let fu = compile_source("fuel_pre.zed", fuel_pre_src, CompileConfig::default())?;
    let pre_out = run_jit(
        &fu,
        &RunConfig {
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(
        (pre_out.canonical.as_str(), pre_out.live_objects),
        ("int:7", 0)
    );

    let lib_u = compile_source(
        "lib_aot.zed",
        "pub_id(x: int) -> int = x;\n",
        CompileConfig::default(),
    )?;
    assert!(
        !emit_aot_object(&lib_u, &BuildConfig::new("/tmp/zed-r9-lib-unused"))?
            .bytes
            .is_empty()
    );

    let res_fu = fu.residual().ok_or("fu res")?;
    let (_, noop_stats) = shake_residual_zir(res_fu, &TreeShakeRoots::EntryAndExported)?;
    assert_eq!(noop_stats.funcs_removed, 0);
    assert!(
        verify_differential("bad_err", "main() -> int = nope;", &OracleConfig::default()).is_err()
    );
    assert_eq!(
        zed_driver::verify_differential("", "main() -> int = 1;\n", &OracleConfig::default())?
            .aot_canonical,
        "int:1"
    );
    assert_eq!(
        zed_driver::verify_native_parity("np", "main() -> int = 2;\n", &OracleConfig::default())?
            .aot_canonical,
        "int:2"
    );
    assert_eq!(
        zed_driver::oracle::verify_kernel_wire_parity_typed(
            9,
            "tuple:(int:1)",
            "array:[int:1]",
            false,
            None,
            &lib_u.staged.typed.arena,
        )?,
        "array:[int:1]"
    );
    Ok(())
}
