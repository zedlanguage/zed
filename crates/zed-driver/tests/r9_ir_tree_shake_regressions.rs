#![forbid(unsafe_code)]
//! Targeted soundness regressions for `R9-04b/tree-shake-pipeline-cg` covering
//! sound match reachability, nested literal `if` inside dead outer subtrees,
//! inherited `StructField::Import` defaults, raw AOT fuel/share-roots
//! remapping, and `verify_mix_equivalence` pruned-function soundness.

use std::collections::BTreeSet;
use std::error::Error;

use zed_check::elab::reach::ElabReachRoots;
use zed_check::{check_module_source, compute_live_top_decls, elaborate_unit_checked};
use zed_codegen::{
    AotConfig, AtomTable, FuelLimits, emit_module_object_with_fuel,
    emit_module_object_with_share_roots,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, inspect_elf64, verify_differential};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_stage::{EquivConfig, EquivalenceMismatch, verify_mix_equivalence};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    ShareRoots, ZirModule, ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn func_names(module: &ZirModule, interner: &Interner) -> BTreeSet<String> {
    module
        .funcs
        .iter_enumerated()
        .filter_map(|(_, f)| interner.resolve(f.name).map(str::to_owned))
        .collect()
}

fn is_base_zed_fn_sym(name: &str) -> bool {
    name.strip_prefix("zed_fn_")
        .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
}

fn build_raw_unshaken_fueled_module(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();

    // FuncId(0): dead non-exported function before the fueled helper.
    let (_, r0, _) = b.begin_function(interner.intern("dead_before"), &[], false, sp)?;
    let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::from(999)), int_f.clone(), sp)?;
    b.set_region_results(r0, &[c0])?;

    // FuncId(1): live helper called from `main` (shifts to FuncId(0) after pruning).
    let (f1, r1, ps1) = b.begin_function(
        interner.intern("fueled_work"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, c1) = b.emit_const(r1, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, add) = b.emit_prim(r1, PrimOp::Add, &[ps1[0], c1], int_f.clone(), sp)?;
    b.set_region_results(r1, &[add])?;

    // FuncId(2): `main` calling `fueled_work(40)`.
    let (f2, r2, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    let (_, c40) = b.emit_const(r2, ConstVal::Int(Int::from(40)), int_f.clone(), sp)?;
    let (_, call) = b.emit_apply(
        r2,
        ApplyTarget::Direct(f1),
        &[c40],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r2, &[call[0]])?;
    b.set_entry(f2);

    let module = b.finish();
    validate_module(&module)?;
    Ok(module)
}

fn build_pruned_local_equiv_module(
    interner: &mut Interner,
    delta: i64,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();

    // FuncId(0): unreachable private helper `dead_fn(x) = x + delta`.
    let (_, r0, ps0) = b.begin_function(
        interner.intern("dead_fn"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, cd) = b.emit_const(r0, ConstVal::Int(Int::from(delta)), int_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[ps0[0], cd], int_f.clone(), sp)?;
    b.set_region_results(r0, &[sum])?;

    // FuncId(1): entry `main() = 42` (shifts to FuncId(0) after `mix_module` tree-shaking).
    let (f1, r1, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    let (_, c42) = b.emit_const(r1, ConstVal::Int(Int::from(42)), int_f, sp)?;
    b.set_region_results(r1, &[c42])?;
    b.set_entry(f1);

    let module = b.finish();
    validate_module(&module)?;
    Ok(module)
}

#[test]
fn p0_1_guardless_dead_match_and_all_where_false_elaborate_cleanly() -> TestRes {
    let guardless_src = r#"
local dead_local() -> int = 999;
local dead_guard(y: int) -> bool = y == 1;
f(x: int[0..=5], y: int) -> int =
    if x > 10 { match y { n where dead_guard(n) -> dead_local(), _ -> 0 } } else { 10 };
main() -> int = f(3, 1);
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), guardless_src, &mut interner);
    assert!(
        p.errors.is_empty() && r.errors.is_empty() && !t.has_errors(),
        "{:?}",
        t.diags
    );
    let elab = elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let names = func_names(&elab.module, &interner);
    assert!(names.contains("dead_local") && names.contains("dead_guard"));
    let rep = verify_differential(
        "p0_1_match_guardless",
        guardless_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.aot_canonical, "int:10");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // All-`where false` match falls back to keeping all arms (1-to-1 with `lower_expr_else.rs`).
    let all_wf_src = r#"
local dead_wf(x: int) -> int = x + 1;
main() -> int = match 1 { n where false -> dead_wf(n) };
"#;
    let (ap, ar, at) = check_module_source(FileId(1), all_wf_src, &mut interner);
    assert!(ap.errors.is_empty() && ar.errors.is_empty());
    let sum = compute_live_top_decls(
        &ap.arena,
        &ap.top_decls,
        &ar,
        &at,
        &interner,
        &ElabReachRoots::EntryAndExported,
    );
    assert_eq!(sum.callables_live, 2);
    Ok(())
}

#[test]
fn p0_2_nested_literal_if_inside_non_literal_dead_subtree_preserves_true_arm() -> TestRes {
    let src = r#"
local h_true() -> int = 111;
local h_false() -> int = 222;
f(x: int[0..=5]) -> int =
    if x > 10 { if true { h_true() } else { h_false() } } else { 42 };
main() -> int = f(3);
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        p.errors.is_empty() && r.errors.is_empty() && !t.has_errors(),
        "{:?}",
        t.diags
    );
    let elab = elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let names = func_names(&elab.module, &interner);
    assert!(
        names.contains("h_true"),
        "live inner true arm dropped: {names:?}"
    );
    assert!(
        !names.contains("h_false"),
        "dead inner false arm leaked: {names:?}"
    );
    let rep = verify_differential("p0_2_nested_if", src, &OracleConfig::default())?;
    assert_eq!(rep.aot_canonical, "int:42");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn p0_3_inherited_struct_import_defaults_kept_without_base_ctor() -> TestRes {
    let src = r#"
local def_b() -> int = 41;
struct Pair { a: int, b: int = def_b() }
struct SubPair { import Pair, c: int = 1 }
main() -> int = {
    local sp = SubPair(a: 0);
    sp.b + sp.c
};
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        p.errors.is_empty() && r.errors.is_empty() && !t.has_errors(),
        "{:?}",
        t.diags
    );
    let elab = elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    assert!(func_names(&elab.module, &interner).contains("def_b"));
    let rep = verify_differential("p0_3_import_default", src, &OracleConfig::default())?;
    assert_eq!(rep.aot_canonical, "int:42");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn p0_4_raw_aot_emit_remaps_fuel_limits_and_honors_share_roots_raw_ids() -> TestRes {
    let mut interner = Interner::new();
    let raw = build_raw_unshaken_fueled_module(&mut interner)?;
    let rc = plan_module_rc(&raw)?;
    let aot_cfg = AotConfig {
        atoms: AtomTable::from_interner(&mut interner),
        emit_main: true,
        emit_dwarf: false,
        ..AotConfig::default()
    };

    // 1. `emit_module_object_with_fuel` prunes dead FuncId(0) AND remaps FuelLimits(FuncId(1) -> FuncId(0))!
    let fuel = FuelLimits::new().with_limit(FuncId(1), 10);
    let obj_fuel = emit_module_object_with_fuel(&raw, &rc, None, Some(&interner), &aot_cfg, &fuel)?;
    let info_fuel = inspect_elf64(&obj_fuel.bytes)?;
    let base_fns: Vec<&str> = info_fuel
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| is_base_zed_fn_sym(n))
        .collect();
    let fueled_fns: Vec<&str> = info_fuel
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| n.starts_with("zed_fn_") && n.ends_with("_fueled"))
        .collect();
    assert_eq!(
        base_fns.len(),
        2,
        "dead FuncId(0) must be pruned: {base_fns:?}"
    );
    assert_eq!(
        fueled_fns,
        vec!["zed_fn_0_fueled"],
        "shifted fueled companion missing: {fueled_fns:?}"
    );

    // 2. `emit_module_object_with_share_roots` remaps `parallel_funcs` (prunes to 2) and skips raw IDs (keeps 3).
    let mut sr_funcs = ShareRoots::default();
    sr_funcs.parallel_funcs.insert(FuncId(1));
    let obj_srf =
        emit_module_object_with_share_roots(&raw, &rc, None, Some(&interner), &aot_cfg, &sr_funcs)?;
    let srf_count = inspect_elf64(&obj_srf.bytes)?
        .defined
        .iter()
        .filter(|s| is_base_zed_fn_sym(&s.name))
        .count();
    assert_eq!(srf_count, 2);

    let mut sr_raw = ShareRoots::default();
    sr_raw.parallel_regions.insert(RegionId(1));
    let obj_raw =
        emit_module_object_with_share_roots(&raw, &rc, None, Some(&interner), &aot_cfg, &sr_raw)?;
    let raw_count = inspect_elf64(&obj_raw.bytes)?
        .defined
        .iter()
        .filter(|s| is_base_zed_fn_sym(&s.name))
        .count();
    assert_eq!(raw_count, 3);
    Ok(())
}

#[test]
fn p0_5_verify_mix_equivalence_rejects_diverging_pruned_local_function() -> TestRes {
    let mut interner = Interner::new();
    let before = build_pruned_local_equiv_module(&mut interner, 1)?;
    let after = build_pruned_local_equiv_module(&mut interner, 999)?;
    let res = verify_mix_equivalence(&before, &after, None, &mut interner, EquivConfig::default());
    assert!(
        matches!(
            res,
            Err(EquivalenceMismatch::ValueDivergence { ref func_name, .. })
                if func_name == "dead_fn"
        ),
        "expected ValueDivergence on pruned `dead_fn`, got: {res:?}"
    );
    Ok(())
}
