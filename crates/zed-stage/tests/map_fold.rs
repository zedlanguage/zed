//! S0 partial evaluation tests for compile-time constant-map tracking and
//! folding (`crates/zed-stage/src/mix/map_fold.rs`): verifies zero residual
//! `MapMake`/`MapGet`/`MapContains`/`MapLen` when all uses fold, lazy
//! materialization on dynamic consumers, swap-remove, overwrite, float-key
//! fallback, budget caps, and `Gamma`/spliced-branch propagation.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::FileId;
use zed_stage::{
    BtaSeeds, MixBudgetPolicy, MixConfig, MixResidualCache, StageLimits, compile_unit_interleaved,
    mix_module, mix_staged_unit,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirModule,
};

type TestRes = Result<(), Box<dyn Error>>;

fn count_prim(module: &ZirModule, target: PrimOp) -> usize {
    module
        .nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(op) if op == target))
        .count()
}

fn stage_src(src: &str) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(
        !staged.typed.has_errors(),
        "unexpected type errors: {:#?}",
        staged.typed.diags
    );
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?;
    Ok(mixed.ok_or("missing mixed ZIR")?.residual.residual_module)
}

#[test]
fn folded_const_map_eliminates_map_make_get_contains_and_len() -> TestRes {
    let src = r#"
main() -> int = {
    m0 = { #bic -> 0, #orr -> 1, #orn -> 2 };
    m1 = m0.set(#and, 3);
    m2 = m1.set(#bic, 10);
    m3 = m2.remove(#orr);
    m4 = m3.remove(#missing);
    m5 = m4.remove(#and);
    a = m5[#bic];
    b = m5[#orn];
    c = m5[#orr] else #notFound -> 7;
    has_bic = if m5.contains(#bic) { 1 } else { 0 };
    has_orr = if m5.contains(#orr) { 1 } else { 0 };
    n = m5.len;
    a + b + c + has_bic + has_orr + n
};
"#;
    let zir = stage_src(src)?;
    assert_eq!(
        count_prim(&zir, PrimOp::MapMake),
        0,
        "MapMake must fold away"
    );
    assert_eq!(count_prim(&zir, PrimOp::MapSet), 0, "MapSet must fold away");
    assert_eq!(
        count_prim(&zir, PrimOp::MapRemove),
        0,
        "MapRemove must fold away"
    );
    assert_eq!(count_prim(&zir, PrimOp::MapGet), 0, "MapGet must fold away");
    assert_eq!(
        count_prim(&zir, PrimOp::MapContains),
        0,
        "MapContains must fold away"
    );
    assert_eq!(count_prim(&zir, PrimOp::MapLen), 0, "MapLen must fold away");
    Ok(())
}

#[test]
fn const_map_folds_all_scalar_key_types_and_skips_float_keys() -> TestRes {
    let src_scalar = r#"
main() -> int = {
    m_unit = { () -> 1 };
    m_bool = { true -> 2, false -> 3 };
    m_int = { 10 -> 4, 20 -> 5 };
    m_str = { "alpha" -> 6, "beta" -> 7 };
    m_ctor = Map((#k, 8)).set(#k, 9);
    m_unit[()] + m_bool[true] + m_int[20] + m_str["alpha"] + m_ctor[#k]
};
"#;
    let zir_scalar = stage_src(src_scalar)?;
    assert_eq!(count_prim(&zir_scalar, PrimOp::MapMake), 0);
    assert_eq!(count_prim(&zir_scalar, PrimOp::MapGet), 0);

    // Float keys are intentionally excluded from StaticConstMap hash folding
    // to preserve -0.0/+0.0/NaN kernel parity.
    let src_float = r#"
main() -> int = {
    mf = { 1.5 -> 42 };
    mf[1.5]
};
"#;
    let zir_float = stage_src(src_float)?;
    assert!(
        count_prim(&zir_float, PrimOp::MapMake) >= 1,
        "float-key map must remain materialized for kernel parity"
    );
    Ok(())
}

#[test]
fn dynamic_consumer_materializes_const_map_on_demand() -> TestRes {
    let src = r#"
lookup(op: #bic | #orr | #orn) -> int = {
    m = { #bic -> 0, #orr -> 1, #orn -> 2 };
    m[op]
};

main() -> int = lookup(#orr);
"#;
    let zir = stage_src(src)?;
    // Even if `main` specializes `lookup(#orr)`, the exported/base `lookup(op)`
    // function needs a materialized `MapMake` + `MapGet` for dynamic `op`.
    assert!(
        count_prim(&zir, PrimOp::MapMake) >= 1,
        "dynamic lookup must materialize MapMake on demand"
    );
    Ok(())
}

#[test]
fn gamma_branch_and_spliced_gamma_propagate_const_map() -> TestRes {
    let src = r#"
pick(flag: bool) -> int = {
    m = { #bic -> 10, #orr -> 20 };
    if flag { m[#bic] } else { m[#orr] }
};

spliced() -> int = {
    m = { #bic -> 10, #orr -> 20 };
    if true { m[#bic] } else { m[#orr] }
};

main(flag: bool) -> int = pick(flag) + spliced();
"#;
    let zir = stage_src(src)?;
    // Both `pick` (residual Gamma branch with propagated const_map) and
    // `spliced` (spliced Gamma arm) fold `m[#bic]` / `m[#orr]` completely.
    assert_eq!(
        count_prim(&zir, PrimOp::MapGet),
        0,
        "Gamma branch and spliced Gamma must both fold MapGet"
    );
    Ok(())
}

#[test]
fn oversized_const_map_above_entry_cap_falls_back_cleanly() -> TestRes {
    let mut pairs = String::new();
    for i in 0..260 {
        if i > 0 {
            pairs.push_str(", ");
        }
        pairs.push_str(&format!("{} -> {}", i * 2, i + 1));
    }
    let src = format!(
        "f(k: int) -> int = {{\n    m = {{ {pairs} }};\n    m[k] else #notFound -> 0\n}};\nmain(x: int) -> int = f(x);\n"
    );
    let zir = stage_src(&src)?;
    assert!(
        count_prim(&zir, PrimOp::MapMake) >= 1,
        "maps exceeding MAX_STATIC_MAP_ENTRIES (256) must fall back to residual MapMake"
    );
    Ok(())
}

#[test]
fn map_fold_covers_dynamic_args_float_keys_swap_remove_and_cap_in_set() -> TestRes {
    let src = r#"
dyn_edges(
    m_dyn: Map(int, int),
    k_dyn: int,
    v_dyn: int,
) -> int = {
    // Dynamic receiver on set/remove/get/contains/len:
    d1 = m_dyn.set(1, 2);
    d2 = d1.remove(1);
    d3 = d2[1] else #notFound -> 0;
    d4 = if d2.contains(1) { 1 } else { 0 };
    d5 = d2.len;
    // Const map with dynamic key/value on set/remove/get/contains:
    cm = { 1 -> 10, 2 -> 20, 3 -> 30 };
    // Swap-remove non-last (1) and remove last (3):
    cm_r1 = cm.remove(1);
    cm_r2 = cm_r1.remove(3);
    c_hit = cm_r2[2];
    c1 = cm.set(k_dyn, 1);
    c2 = cm.set(1, v_dyn);
    c3 = cm.remove(k_dyn);
    c4 = cm[k_dyn] else #outOfBounds -> 0;
    c5 = if cm.contains(k_dyn) { 1 } else { 0 };
    // Non-foldable float-keyed map on set/remove/get/contains:
    fm = { 1.5 -> 9 };
    f1 = fm.set(2.5, 10);
    f2 = f1.remove(1.5);
    f3 = f2[2.5];
    f4 = if f2.contains(2.5) { 1 } else { 0 };
    d3 + d4 + d5 + c_hit + c1.len + c2.len + c3.len + c4 + c5 + f1.len + f2.len + f3 + f4
};

main(x: int) -> int = dyn_edges({ 1 -> 2 }, x, x + 1);
"#;
    let _zir = stage_src(src)?;

    // 256-entry map + `.set(999, 1)` folds `MapSet` into `StaticConstMap` and materializes on demand.
    let mut pairs = String::new();
    for i in 0..256 {
        if i > 0 {
            pairs.push_str(", ");
        }
        pairs.push_str(&format!("{} -> {}", i * 2, i + 1));
    }
    let src_cap = format!(
        "f(k: int) -> int = {{\n    m = {{ {pairs} }};\n    m2 = m.set(999, 1);\n    m2[k] else #notFound -> 0\n}};\nmain(x: int) -> int = f(x);\n"
    );
    let zir_cap = stage_src(&src_cap)?;
    assert_eq!(count_prim(&zir_cap, PrimOp::MapSet), 0);
    assert!(count_prim(&zir_cap, PrimOp::MapMake) >= 1);
    Ok(())
}

#[test]
fn map_fold_non_foldable_keys_dynamic_make_and_budget_limits() -> TestRes {
    let src = r#"
edge_fold(k_dyn: int, flag: bool) -> int = {
    // Dynamic-key MapMake returns false in try_fold_map_make:
    m_dyn = { k_dyn -> 1 };
    // Tracked StaticConstMap with non-foldable float key on set/remove/get/contains:
    cm: Map(int | f64[0.0..=10.0], int) = { 1 -> 10, 2 -> 20 };
    s1 = cm.set(1.5, 30);
    r1 = cm.remove(1.5);
    g1 = cm[1.5] else #notFound -> 0;
    c1 = if cm.contains(1.5) { 1 } else { 0 };
    // Branching with tracked const_map passed into Gamma and overwritten/restored:
    b_res = if flag {
        cm2 = cm.set(1, 99);
        cm2[1] else #notFound -> 0
    } else {
        cm[2] else #notFound -> 0
    };
    always_t = if flag || true { 1 } else { 0 };
    m_dyn.len + s1.len + r1.len + g1 + c1 + b_res + always_t
};

main(k: int, f: bool) -> int = edge_fold(k, f);
"#;
    let _zir = stage_src(src)?;

    // Exercise budget exhaustion across MapMake/MapSet/MapRemove/MapGet/MapContains/MapLen.
    let budget_src = r#"
main() -> int = {
    m0 = { 1 -> 10, 2 -> 20 };
    m1 = m0.set(3, 30);
    m2 = m1.remove(1);
    a = m2[2];
    b = if m2.contains(3) { 1 } else { 0 };
    c = m2.len;
    a + b + c
};
"#;
    for work_limit in 0..=60 {
        let mut interner = Interner::new();
        let staged =
            compile_unit_interleaved(FileId(0), budget_src, &mut interner, StageLimits::default())?;
        assert!(!staged.typed.has_errors());
        let mut cfg = MixConfig::default().with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit);
        cfg.limits.work_limit = work_limit;
        let mut cache = MixResidualCache::default();
        let _ = mix_staged_unit(&staged, &mut interner, cfg, &mut cache);
    }
    Ok(())
}

#[test]
fn gamma_region_param_propagates_and_unwinds_const_map_binding() -> TestRes {
    let mut interner = Interner::new();
    let span = zed_span::Span::synthetic();
    let mut b = ModuleBuilder::new();
    let main_sym = interner.intern("main");
    let flag_spec = ParamSpec {
        name: Some(interner.intern("flag")),
        fact: EdgeFact::unknown(),
    };
    let (_fid, entry, _params) = b.begin_function(main_sym, &[flag_spec], true, span)?;
    let (_, flag_v) = b.emit_load_param(entry, 0, EdgeFact::unknown(), span)?;
    let (_, k1) = b.emit_const(
        entry,
        ConstVal::Int(zed_num::Int::from(1)),
        EdgeFact::unknown(),
        span,
    )?;
    let (_, v1) = b.emit_const(
        entry,
        ConstVal::Int(zed_num::Int::from(42)),
        EdgeFact::unknown(),
        span,
    )?;
    let (_, map_v) = b.emit_prim(entry, PrimOp::MapMake, &[k1, v1], EdgeFact::unknown(), span)?;

    // Two Gamma branches that receive `map_v` as a region parameter (param 0).
    let map_param = ParamSpec {
        name: None,
        fact: EdgeFact::unknown(),
    };
    let (br0, _) = b.create_region(RegionKind::GammaBranch, std::slice::from_ref(&map_param))?;
    let (_, br0_m) = b.emit_load_param(br0, 0, EdgeFact::unknown(), span)?;
    let (_, br0_k) = b.emit_const(
        br0,
        ConstVal::Int(zed_num::Int::from(1)),
        EdgeFact::unknown(),
        span,
    )?;
    let (_, br0_v) = b.emit_prim(
        br0,
        PrimOp::MapGet,
        &[br0_m, br0_k],
        EdgeFact::unknown(),
        span,
    )?;
    b.set_region_results(br0, &[br0_v])?;

    let (br1, _) = b.create_region(RegionKind::GammaBranch, std::slice::from_ref(&map_param))?;
    let (_, br1_m) = b.emit_load_param(br1, 0, EdgeFact::unknown(), span)?;
    let (_, br1_l) = b.emit_prim(br1, PrimOp::MapLen, &[br1_m], EdgeFact::unknown(), span)?;
    b.set_region_results(br1, &[br1_l])?;

    let (_, gamma_outs) = b.emit_gamma(
        entry,
        flag_v,
        &[map_v],
        &[br0, br1],
        &[EdgeFact::unknown()],
        span,
    )?;
    b.set_region_results(entry, &gamma_outs)?;
    let module = b.finish();

    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    assert_eq!(count_prim(&out.residual.residual_module, PrimOp::MapGet), 0);
    assert_eq!(count_prim(&out.residual.residual_module, PrimOp::MapLen), 0);
    Ok(())
}
