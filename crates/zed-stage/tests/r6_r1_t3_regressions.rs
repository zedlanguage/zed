//! Adversarial soundness regressions for `R6-R1-T3` (`U9`: `@sanitizer` taint
//! clearing in `fact_wave` and unannotated secret-returning helpers in `spec/crypto`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::effects::ExternalEffects;
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::FileId;
use zed_stage::fact_wave::{extract_staged_fact_wave_input, verify_staged_fact_waves};
use zed_stage::{CanonicalSpecId, StageLimits, compile_unit_interleaved};
use zed_syntax::ast::Decl;

type TestRes = Result<(), Box<dyn Error>>;

fn def_by_name(
    staged: &zed_stage::StagedUnit,
    interner: &Interner,
    target: &str,
) -> Result<DefId, Box<dyn Error>> {
    for &raw in &staged.parsed.top_decls {
        let mut cur = raw;
        while let Some(Decl::Annotated { decl, .. }) = staged.parsed.arena.decl(cur) {
            cur = *decl;
        }
        let name = match staged.parsed.arena.decl(cur) {
            Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => Some(*name),
            _ => None,
        };
        if name.and_then(|s| interner.resolve(s)) == Some(target)
            && let Some(def) = staged.resolved.decl_def(cur)
        {
            return Ok(def);
        }
    }
    Err(format!("missing def `{target}`").into())
}

#[test]
fn u9_fact_wave_preserves_sanitizer_clears_taints_boundary() -> TestRes {
    let src = r#"
@sanitizer
clean_sql(flag: bool, x: int with taint(#sql)) -> int =
    if flag {
        @taint(#sql) local t = x;
        t + 1
    } else {
        log <- Utf8String(x);
        x
    };

pass_sql(flag: bool, x: int with taint(#sql)) -> int =
    if flag {
        @taint(#sql) local t = x;
        t + 1
    } else {
        log <- Utf8String(x);
        x
    };

use_clean(x: int with taint(#sql)) -> int = clean_sql(true, x);
use_pass(x: int with taint(#sql)) -> int = pass_sql(true, x);
main(x: int with taint(#sql)) -> int = use_clean(x) + use_pass(x);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(
        !staged.typed.has_errors(),
        "unexpected type errors: {:?}",
        staged.typed.diags
    );

    let clean_def = def_by_name(&staged, &interner, "clean_sql")?;
    let pass_def = def_by_name(&staged, &interner, "pass_sql")?;
    let clean_base_entry = staged
        .spec_dedup
        .table
        .entry(CanonicalSpecId::Base(clean_def))
        .ok_or("missing clean_sql base dedup entry")?;
    assert!(clean_base_entry.is_sanitizer);
    assert!(
        staged
            .spec_dedup
            .table
            .shared_entries()
            .iter()
            .filter(|e| e.source_def == clean_def)
            .all(|e| e.is_sanitizer)
    );
    assert!(
        !staged
            .spec_dedup
            .table
            .entry(CanonicalSpecId::Base(pass_def))
            .ok_or("missing pass_sql base dedup entry")?
            .is_sanitizer
    );

    let wave_in = extract_staged_fact_wave_input(&staged);
    let clean_seeds: Vec<_> = wave_in
        .seeds
        .iter()
        .filter(|s| s.source_def == clean_def)
        .collect();
    let pass_seeds: Vec<_> = wave_in
        .seeds
        .iter()
        .filter(|s| s.source_def == pass_def)
        .collect();
    assert!(
        !clean_seeds.is_empty(),
        "expected seeds for @sanitizer clean_sql"
    );
    assert!(
        clean_seeds.iter().all(|s| s.clears_taints),
        "every @sanitizer seed (base and specialized clone) MUST set clears_taints == true: {:?}",
        clean_seeds
    );
    assert!(
        pass_seeds.iter().all(|s| !s.clears_taints),
        "non-sanitizer seeds MUST keep clears_taints == false"
    );

    let rep = verify_staged_fact_waves(&staged, &interner, StageLimits::default())?;
    let clean_base = rep
        .get(CanonicalSpecId::Base(clean_def))
        .ok_or("missing settled clean_sql base entry")?;
    assert!(
        clean_base.facts.taints.is_empty(),
        "@sanitizer clean_sql must clear settled taints, got {:?}",
        clean_base.facts.taints
    );
    Ok(())
}

#[test]
fn u9_cryptosafe_unannotated_secret_helper_blocks_branch_pruning() -> TestRes {
    let src = r#"
secret_key: int with taint(#secret) = 1;

get_flag() -> bool = secret_key == 1;

get_flag_2hop() -> bool = get_flag();

@cryptosafe
caller_direct(pub_mode: bool, x: int) -> int =
    if pub_mode {
        if get_flag() { x + 1 } else { log <- Utf8String(x); x + 2 }
    } else {
        log <- Utf8String(x);
        x
    };

@cryptosafe
caller_2hop(pub_mode: bool, x: int) -> int =
    if pub_mode {
        if get_flag_2hop() { x + 1 } else { log <- Utf8String(x); x + 2 }
    } else {
        log <- Utf8String(x);
        x
    };

entry(x: int) -> int = caller_direct(true, x) + caller_2hop(true, x);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(
        !staged.typed.has_errors(),
        "unexpected type errors: {:?}",
        staged.typed.diags
    );

    let d_direct = def_by_name(&staged, &interner, "caller_direct")?;
    let d_2hop = def_by_name(&staged, &interner, "caller_2hop")?;

    // Because `get_flag()` and `get_flag_2hop()` return secret-derived values,
    // `@cryptosafe` MUST NOT prune the `else { print(x); ... }` arm inside `if get_flag()`
    // or `if get_flag_2hop()`, so both specialized clones MUST retain `WRITES`!
    let specs_direct: Vec<_> = staged
        .spec
        .specs
        .iter()
        .filter(|s| s.def == d_direct)
        .collect();
    let specs_2hop: Vec<_> = staged
        .spec
        .specs
        .iter()
        .filter(|s| s.def == d_2hop)
        .collect();
    assert!(!specs_direct.is_empty(), "expected caller_direct clone");
    assert!(!specs_2hop.is_empty(), "expected caller_2hop clone");
    for s in specs_direct {
        assert_eq!(
            s.effects,
            ExternalEffects::WRITES,
            "unannotated secret helper `get_flag()` MUST block @cryptosafe branch pruning (got {:?})",
            s.effects
        );
    }
    for s in specs_2hop {
        assert_eq!(
            s.effects,
            ExternalEffects::WRITES,
            "2-hop unannotated secret helper `get_flag_2hop()` MUST block @cryptosafe branch pruning (got {:?})",
            s.effects
        );
    }
    Ok(())
}

#[test]
fn nb1_coverage_const_eval_ctrl_and_crypto_edges() -> TestRes {
    use zed_hash::FastHashMap;
    use zed_stage::dag::CompileDag;
    use zed_stage::{PureFnTable, SpecConfig, specialize_unit_with_config};

    // 1. Exercise `const_eval.rs`, `eval_ctrl.rs`, and `crypto.rs` edge branches through
    // `specialize_unit_with_config` with a constant `mode` arg and dynamic `dyn_b`.
    let src_edges = r#"
@secret
type SecretRec = { v: int };

@secret
type SecretDiff = SecretRec \ int;

secret_val: int with taint(#secret) = 7;

helper1(a: int) -> int = a + 1;

eval_cases(mode: bool, dyn_b: bool, x: int, out: int) -> int {
    local c_mode = if mode { 1 } else { 0 };
    local c_or = if true || dyn_b { 1 } else { print(x); 2 };
    local c_bad_and = if 1 && true { 1 } else { 2 };
    local c_bad_if = if (if 1 { 2 } else { 3 }) == 0 { 1 } else { 2 };
    local c_unit_if = if (if false { 1 }) == 0 { 1 } else { 2 };
    local c_dyn_if = if dyn_b { 1 };
    local c_unary_err = if -true { 1 } else { 2 };
    local c_bin_err = if 1 / 0 == 0 { 1 } else { 2 };
    local c_flt = if 1.5 == 1.5 { 1 } else { 2 };
    local c_str = if "hello" == "hello" { 1 } else { 2 };
    local c_arity = if helper1(1, 2) == 0 { 1 } else { 2 };
    local c_lbl = if helper1(wrong: 1) == 0 { 1 } else { 2 };
    local c_non_fn = if print(1) == 0 { 1 } else { 2 };
    local c_unres = if unresolved_sym == 0 { 1 } else { 2 };
    dp[i] = i + 1;
    @after(c_or) out <- x;
    type LocalAlias = int;
    local lp = loop {
        initial arr[0] = secret_val;
        while false;
        arr' = arr;
    };
    local m = match secret_val {
        s -> s + 1
    };
    return c_mode + c_or + m;
}

@cryptosafe
cs_entry(mode: bool, b: bool, x: int, out: int) -> int = eval_cases(mode, b, x, out);

main_call(b: bool, x: int, out: int) -> int = cs_entry(true, b, x, out);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        zed_check::check_module_source(FileId(20), src_edges, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let mut pure_fns = PureFnTable::default();
    for &did in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, did);
    }
    pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &interner);
    let mut dag = CompileDag::new();
    let plan = specialize_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &FastHashMap::default(),
        &pure_fns,
        &interner,
        &mut dag,
        None,
        SpecConfig::default(),
    );
    assert!(
        !plan.specs.is_empty(),
        "expected specialization plan output"
    );

    // 2. Hit `SpecBudget::charge_bytes` -> `SpecFallbackReason::MemoryLimitExceeded` on
    // a string literal in `eval_spec_expr` via tight `StageLimits`.
    let src_mem = r#"
mk(b: bool) -> int = if b && ("0123456789abcdef0123456789abcdef" == "a") { 1 } else { 2 };
top() -> int = mk(true);
"#;
    let (p_mem, r_mem, t_mem) = zed_check::check_module_source(FileId(21), src_mem, &mut interner);
    assert!(p_mem.errors.is_empty(), "parse errors: {:?}", p_mem.errors);
    let mut pure_mem = PureFnTable::default();
    for &did in &p_mem.top_decls {
        pure_mem.register_decl(&p_mem.arena, &r_mem, did);
    }
    pure_mem.finalize_transitive_purity(&p_mem.arena, &r_mem, &interner);
    let mut dag_mem = CompileDag::new();
    let tight = SpecConfig {
        limits: StageLimits {
            mem_limit_bytes: 8,
            ..StageLimits::default()
        },
        ..SpecConfig::default()
    };
    let plan_mem = specialize_unit_with_config(
        &p_mem.arena,
        &p_mem.top_decls,
        &r_mem,
        &t_mem,
        &FastHashMap::default(),
        &pure_mem,
        &interner,
        &mut dag_mem,
        None,
        tight,
    );
    assert!(
        !plan_mem.fallbacks.is_empty(),
        "tight memory limit must record fallback"
    );
    Ok(())
}
