//! Regression tests for `STG-002` (shared `SpecBudget` enforcement across
//! `drain_base_scans`, `seed_and_specialize_roots`, and `spec/const_eval`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_unit;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_stage::{
    CompileDag, PureFnTable, SpecConfig, SpecFallbackReason, StageLimits,
    specialize_unit_with_config,
};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn stg_002_spec_engine_enforces_configured_limits_during_root_and_base_scans() -> TestRes {
    let src = "\
helper(x: int) -> int = x + 1 + 2 + 3 + 4 + 5;
spec_fn(flag: bool, x: int) -> int = if flag { helper(x) } else { x };
root_a = helper(10);
root_b = spec_fn(true, 42);
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
    );
    assert!(!typed.has_errors(), "check diags: {:?}", typed.diags);

    let known = FastHashMap::default();
    let pure_fns = PureFnTable::default();
    let mut dag = CompileDag::new();
    let tight = SpecConfig {
        limits: StageLimits {
            work_limit: 2,
            ..StageLimits::default()
        },
        ..SpecConfig::default()
    };
    let unit = specialize_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &known,
        &pure_fns,
        &interner,
        &mut dag,
        None,
        tight,
    );
    assert!(
        unit.fallbacks
            .iter()
            .any(|(_, r)| *r == SpecFallbackReason::WorkLimitExceeded),
        "tight SpecConfig.limits must trigger WorkLimitExceeded fallback; got {:?}",
        unit.fallbacks
    );
    Ok(())
}

#[test]
fn stg_002_spec_engine_enforces_memory_and_const_eval_unary_binary_limits() -> TestRes {
    let src = "\
u_chain(x: int) -> int = -(-(x + 1)) + (x * 2);
root_u = u_chain(7);
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(1), src, &mut interner);
    assert!(parsed.errors.is_empty());
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty());
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
    );
    assert!(!typed.has_errors());

    let known = FastHashMap::default();
    let pure_fns = PureFnTable::default();
    let mut dag = CompileDag::new();
    let tight_mem = SpecConfig {
        limits: StageLimits {
            mem_limit_bytes: 1,
            ..StageLimits::default()
        },
        ..SpecConfig::default()
    };
    let u_mem = specialize_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &known,
        &pure_fns,
        &interner,
        &mut dag,
        None,
        tight_mem,
    );
    assert!(
        u_mem.fallbacks.iter().any(|(_, r)| matches!(
            r,
            SpecFallbackReason::WorkLimitExceeded | SpecFallbackReason::MemoryLimitExceeded
        )) || u_mem.specs.is_empty(),
        "tight memory limit must bound specialization: {:?}",
        u_mem.fallbacks
    );

    // Also run with generous limits to exercise unary/binary metered const_eval success paths.
    let mut dag2 = CompileDag::new();
    let u_ok = specialize_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &known,
        &pure_fns,
        &interner,
        &mut dag2,
        None,
        SpecConfig::default(),
    );
    assert!(u_ok.fallbacks.is_empty());
    Ok(())
}

#[test]
fn stg_002_spec_engine_triggers_limit_fallback_inside_spawn_clone_and_const_eval() -> TestRes {
    let src = "\
heavy(flag: bool, x: int) -> int = if flag { (x + 1) + (x + 2) + (x + 3) + (x + 4) + (-x) } else { x };
root_h = heavy(true, 10);
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(2), src, &mut interner);
    assert!(parsed.errors.is_empty());
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty());
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
    );
    assert!(!typed.has_errors());

    let known = FastHashMap::default();
    let pure_fns = PureFnTable::default();
    // Sweep small work limits so we hit both root-scan and mid-spawn_clone fallback paths.
    let mut saw_fallback = false;
    for lim in [0u64, 1, 3, 5, 8, 12, 16] {
        let mut dag = CompileDag::new();
        let cfg = SpecConfig {
            limits: StageLimits {
                work_limit: lim,
                ..StageLimits::default()
            },
            ..SpecConfig::default()
        };
        let u = specialize_unit_with_config(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &known,
            &pure_fns,
            &interner,
            &mut dag,
            None,
            cfg,
        );
        if lim == 0 {
            assert_eq!(u.spec_nodes_spawned, 0);
            assert!(
                u.fallbacks
                    .iter()
                    .any(|(_, r)| *r == SpecFallbackReason::WorkLimitExceeded),
                "work_limit = 0 must still record WorkLimitExceeded fallback; got {:?}",
                u.fallbacks
            );
        }
        if u.fallbacks
            .iter()
            .any(|(_, r)| *r == SpecFallbackReason::WorkLimitExceeded)
        {
            saw_fallback = true;
        }
    }
    assert!(saw_fallback);
    Ok(())
}
