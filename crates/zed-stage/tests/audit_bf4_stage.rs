//! Non-vacuous `#1077` regression suite for `BF-4-STAGE` (`S4-16(1)` typed
//! `StageError::{Elab, RcPlan}` with `#[from]` + structured downcasting, and
//! `S4-16(2)` cross-call-site `(DefId, args_hash)` `PeCache` memoization).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::ElabError;
use zed_check::standard_prelude_with_collections;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, resolve_unit};
use zed_span::FileId;
use zed_stage::{
    PeCache, PeEvalOutcome, PureFnTable, StageError, StageLimits, compile_unit_interleaved,
    eval_r1_expr_with_cache,
};
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId};
use zed_syntax::parse_module;
use zed_zir::{ConstVal, RcPlanError, RegionId};

type TestRes = Result<(), Box<dyn Error>>;

fn bind_value_expr(ast: &AstArena, decl: DeclId) -> Result<ExprId, Box<dyn Error>> {
    match ast.decl(decl) {
        Some(Decl::Bind { value, .. }) => Ok(*value),
        other => Err(format!("expected Decl::Bind, got {other:?}").into()),
    }
}

#[test]
fn s4_16_1_stage_error_preserves_typed_elab_and_rc_plan_variants_with_from() -> TestRes {
    // 1. Live `compile_unit_interleaved` elaboration error returns structured `ElabError`
    //    (not an erased `String`), with working `std::error::Error::source()` downcasting.
    let mut interner = Interner::new();
    let src = "mk(x: int) -> Utf8String = show(x);\n";
    let err =
        match compile_unit_interleaved(FileId(900), src, &mut interner, StageLimits::default()) {
            Err(e) => e,
            Ok(_) => return Err("unsupported `show` expression must fail elaboration".into()),
        };
    match &err {
        StageError::Elab(ElabError::UnsupportedExpr { kind, span }) => {
            assert_eq!(*kind, "unsupported prelude function");
            assert_eq!(span.file, FileId(900));
            assert!(span.end > span.start);
        }
        other => {
            return Err(
                format!("expected typed StageError::Elab(UnsupportedExpr), got {other:?}").into(),
            );
        }
    }
    let src_err = err
        .source()
        .expect("StageError::Elab must expose Error::source()");
    let downcast_elab = src_err
        .downcast_ref::<ElabError>()
        .expect("StageError::Elab source must downcast to ElabError");
    assert!(matches!(
        downcast_elab,
        ElabError::UnsupportedExpr {
            kind: "unsupported prelude function",
            ..
        }
    ));

    // 2. `From<ElabError>` and `From<RcPlanError>` construct typed variants without string erasure.
    let raw_elab = ElabError::UntypecheckedInput { error_count: 3 };
    let from_elab: StageError = raw_elab.clone().into();
    assert_eq!(from_elab, StageError::Elab(raw_elab));
    assert!(
        from_elab
            .source()
            .and_then(|e| e.downcast_ref::<ElabError>())
            .is_some()
    );

    let raw_rc = RcPlanError::MissingRegionPlan {
        region: RegionId(42),
    };
    let from_rc: StageError = raw_rc.clone().into();
    assert_eq!(from_rc, StageError::RcPlan(raw_rc));
    let downcast_rc = from_rc
        .source()
        .and_then(|e| e.downcast_ref::<RcPlanError>())
        .expect("StageError::RcPlan source must downcast to RcPlanError");
    assert_eq!(
        *downcast_rc,
        RcPlanError::MissingRegionPlan {
            region: RegionId(42)
        }
    );
    Ok(())
}

#[test]
fn s4_16_2_pe_cache_memoizes_pure_calls_across_distinct_call_site_expr_ids() -> TestRes {
    // 1. Interleaved compilation across 4 distinct call-site `ExprId`s with identical
    //    evaluated arguments (`poly(7)`, `poly(3 + 4)`, `poly(7) + poly(7)`) MUST hit
    //    `PeCache` 3 times (reverts to `0` hits under `ExprId`-only caching!).
    let mut interner = Interner::new();
    let src = "\
poly(x: int) -> int = x * x + 3 * x + 1;
a = poly(7);
b = poly(3 + 4);
c = poly(7) + poly(7);
";
    let staged = compile_unit_interleaved(FileId(901), src, &mut interner, StageLimits::default())
        .expect("cross-call-site staging succeeds");
    assert!(!staged.typed.has_errors());
    assert_eq!(
        staged.pe_cache_hits, 3,
        "expected exactly 3 cross-call-site PeCache hits across distinct ExprIds"
    );

    let val_of = |idx: usize| {
        let def = staged
            .resolved
            .decl_def(staged.parsed.top_decls[idx])
            .expect("decl def");
        staged.known.const_defs.get(&def).cloned()
    };
    assert_eq!(val_of(1), Some(ConstVal::Int(Int::from(71))));
    assert_eq!(val_of(2), Some(ConstVal::Int(Int::from(71))));
    assert_eq!(val_of(3), Some(ConstVal::Int(Int::from(142))));

    // 2. Direct `eval_r1_expr_with_cache` over two distinct `ExprId`s invoking the same pure fn.
    let parsed = parse_module(FileId(902), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pure_fns = PureFnTable::default();
    for &d in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, d);
    }
    pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &interner);

    let expr_a = bind_value_expr(&parsed.arena, parsed.top_decls[1])?;
    let expr_b = bind_value_expr(&parsed.arena, parsed.top_decls[2])?;
    assert_ne!(
        expr_a, expr_b,
        "test requires two distinct call-site ExprIds"
    );

    let known = FastHashMap::default();
    let mut cache = PeCache::new();
    let out_a = eval_r1_expr_with_cache(
        &parsed.arena,
        &resolved,
        &interner,
        expr_a,
        &known,
        &pure_fns,
        StageLimits::default(),
        &mut cache,
    );
    assert_eq!(
        out_a,
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(71)))
    );
    assert_eq!(cache.hits, 0);
    assert_eq!(cache.misses, 1);

    let out_b = eval_r1_expr_with_cache(
        &parsed.arena,
        &resolved,
        &interner,
        expr_b,
        &known,
        &pure_fns,
        StageLimits::default(),
        &mut cache,
    );
    assert_eq!(
        out_b,
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(71)))
    );
    assert_eq!(
        cache.hits, 1,
        "second distinct ExprId `poly(3 + 4)` must hit cached `(poly, [7])`"
    );
    assert_eq!(cache.misses, 1);

    // 3. Default-parameter equivalence in BOTH directions:
    //    - `add_def(5, 10)` populates `(add_def, [5, 10])` and `add_def(5)` hits it;
    //    - `add_def(6)` misses via post-default lookup, caches `(add_def, [6, 10])`,
    //      and `add_def(6, 10)` hits it!
    let def_src = "\
def_k = 10;
add_def(a: int, b: int = def_k) -> int = a + b;
x = add_def(5, 10);
y = add_def(5);
z = add_def(6);
w = add_def(6, 10);
";
    let st_def =
        compile_unit_interleaved(FileId(903), def_src, &mut interner, StageLimits::default())
            .expect("default param memoization succeeds");
    assert!(!st_def.typed.has_errors());
    assert_eq!(st_def.pe_cache_hits, 2);
    let y_def = st_def
        .resolved
        .decl_def(st_def.parsed.top_decls[3])
        .expect("y def");
    let w_def = st_def
        .resolved
        .decl_def(st_def.parsed.top_decls[5])
        .expect("w def");
    assert_eq!(
        st_def.known.const_defs.get(&y_def),
        Some(&ConstVal::Int(Int::from(15)))
    );
    assert_eq!(
        st_def.known.const_defs.get(&w_def),
        Some(&ConstVal::Int(Int::from(16)))
    );

    // 4. Overlapping recursive subproblems (`fib(25)`) under `work_limit = 5_000`:
    //    impossible without cross-call-site `(DefId, args_hash)` memoization (> 240k calls!),
    //    succeeds in `O(n)` with exact `24` cache hits when memoized.
    let fib_src = "\
fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };
ans = fib(25);
";
    let tight_fib = StageLimits {
        work_limit: 5_000,
        ..StageLimits::default()
    };
    let st_fib = compile_unit_interleaved(FileId(904), fib_src, &mut interner, tight_fib)
        .expect("memoized fib(25) fits comfortably under 5_000 steps");
    assert!(!st_fib.typed.has_errors());
    assert_eq!(st_fib.pe_cache_hits, 23);
    let ans_def = st_fib
        .resolved
        .decl_def(st_fib.parsed.top_decls[1])
        .expect("ans def");
    assert_eq!(
        st_fib.known.const_defs.get(&ans_def),
        Some(&ConstVal::Int(Int::from(75_025)))
    );

    // 5. Soundness isolation: updating a transitive constant `k` read by `f(x)` MUST NOT
    //    return a stale cached result across evaluations sharing the same `PeCache`.
    let dep_src = "\
k = 10;
add_k(x: int) -> int = x + k;
call1 = add_k(7);
call2 = add_k(7);
";
    let dep_parsed = parse_module(FileId(905), dep_src, &mut interner);
    let dep_prelude = standard_prelude_with_collections(&mut interner);
    let dep_resolved = resolve_unit(
        &dep_parsed.arena,
        &dep_parsed.top_decls,
        &interner,
        &dep_prelude,
    );
    let mut dep_pure = PureFnTable::default();
    for &d in &dep_parsed.top_decls {
        dep_pure.register_decl(&dep_parsed.arena, &dep_resolved, d);
    }
    dep_pure.finalize_transitive_purity(&dep_parsed.arena, &dep_resolved, &interner);
    let k_def = dep_resolved
        .decl_def(dep_parsed.top_decls[0])
        .expect("k def");
    let c1_expr = bind_value_expr(&dep_parsed.arena, dep_parsed.top_decls[2])?;
    let c2_expr = bind_value_expr(&dep_parsed.arena, dep_parsed.top_decls[3])?;
    let mut dep_known = FastHashMap::default();
    dep_known.insert(k_def, ConstVal::Int(Int::from(10)));
    let mut shared_cache = PeCache::new();
    assert_eq!(
        eval_r1_expr_with_cache(
            &dep_parsed.arena,
            &dep_resolved,
            &interner,
            c1_expr,
            &dep_known,
            &dep_pure,
            StageLimits::default(),
            &mut shared_cache,
        ),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(17)))
    );
    // Same transitive `k = 10` at distinct `c2_expr` -> cache HIT!
    assert_eq!(
        eval_r1_expr_with_cache(
            &dep_parsed.arena,
            &dep_resolved,
            &interner,
            c2_expr,
            &dep_known,
            &dep_pure,
            StageLimits::default(),
            &mut shared_cache,
        ),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(17)))
    );
    assert_eq!(shared_cache.hits, 1);

    // Mutate transitive `k = 20`: MUST miss and evaluate `27` (zero stale hit!).
    dep_known.insert(k_def, ConstVal::Int(Int::from(20)));
    assert_eq!(
        eval_r1_expr_with_cache(
            &dep_parsed.arena,
            &dep_resolved,
            &interner,
            c2_expr,
            &dep_known,
            &dep_pure,
            StageLimits::default(),
            &mut shared_cache,
        ),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(27)))
    );
    assert_eq!(shared_cache.hits, 1);

    // 6. `PeCache::key_for_call` content-addressing & canonical atom spelling invariance.
    let mut i1 = Interner::new();
    let ok1 = ConstVal::Atom(i1.intern("ok"));
    let mut i2 = Interner::new();
    let _ = i2.intern("shift_a");
    let _ = i2.intern("shift_b");
    let ok2 = ConstVal::Atom(i2.intern("ok"));
    assert_eq!(
        PeCache::key_for_call(
            DefId(3),
            &[ConstVal::Int(Int::from(7)), ok1.clone()],
            Some(&i1)
        ),
        PeCache::key_for_call(DefId(3), &[ConstVal::Int(Int::from(7)), ok2], Some(&i2)),
    );
    assert_ne!(
        PeCache::key_for_call(DefId(3), &[ConstVal::Int(Int::from(7))], Some(&i1)),
        PeCache::key_for_call(DefId(4), &[ConstVal::Int(Int::from(7))], Some(&i1)),
    );
    assert_ne!(
        PeCache::key_for_call(DefId(3), &[ConstVal::Int(Int::from(7))], Some(&i1)),
        PeCache::key_for_call(DefId(3), &[ConstVal::Int(Int::from(8))], Some(&i1)),
    );
    Ok(())
}

#[test]
fn unit_env_top_wildcard_atoms_and_method_return_ctx() -> TestRes {
    let mut interner = Interner::new();

    // 1. Clean top-level wildcard (no atoms), tuple wildcard (no atoms), and method with `if` guard.
    let ok_src = "\
_ = 42;
a, _ = (10, 20);
int.pick_m(x: int) -> int = if x > 0 { this + x } else { this };
int.inc_m() = this + 1;
use_m(n: int) -> int = n.pick_m(a) + n.inc_m();
";
    let st_ok =
        compile_unit_interleaved(FileId(910), ok_src, &mut interner, StageLimits::default())?;
    assert!(!st_ok.typed.has_errors());

    // 2. Top-level wildcard discarding concrete atom, `#_` (`AnyAtom`), union/inter/diff containing
    //    `#_`, and tuple element atom MUST diagnose an unhandled failure error.
    let atom_cases = [
        "_ = #fail;\n",
        "f() -> #_ = #err;\n_ = f();\n",
        "f(b: bool) -> int | #_ = if b { 1 } else { #err };\n_ = f(true);\n",
        "f(x: #_ & #_) -> #_ & #_ = x;\n_ = f(#err);\n",
        "f(x: #_ \\ #ok) -> #_ \\ #ok = x;\n_ = f(#err);\n",
        "a, _ = (1, #boom);\n",
    ];
    for (idx, src) in atom_cases.iter().enumerate() {
        let st = compile_unit_interleaved(
            FileId(911 + idx as u32),
            src,
            &mut interner,
            StageLimits::default(),
        )?;
        assert!(
            st.typed.has_errors(),
            "expected unhandled wildcard failure error on case {idx}: {src}"
        );
    }

    // 3. `any`-typed wildcard binding completes cleanly without panicking (compatible across R3-R2-T3).
    let any_src = "id_any(x: any) -> any = x;\n_ = id_any(1);\n";
    let _st_any =
        compile_unit_interleaved(FileId(920), any_src, &mut interner, StageLimits::default())?;
    Ok(())
}
