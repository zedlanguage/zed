//! Regression tests for append-only prefix-sharing [`CandidateSlice`],
//! [`OverloadInterner`] deduplication/forking, and Invariant 18 unused tracking
//! on interleaved local overload chains.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use zed_intern::StringInterner;
use zed_resolve::{
    CandidateSlice, DefId, DefKind, LexicalEnv, OverloadInterner, PreludeConfig, Resolution,
    ResolveError, ScopeKind, UnitId, Visibility, resolve_unit,
};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;

fn resolve_src(src: &str) -> (StringInterner, zed_resolve::ResolvedUnit) {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    (interner, resolved)
}

fn unused_names(interner: &StringInterner, errors: &[ResolveError]) -> Vec<String> {
    errors
        .iter()
        .filter_map(|e| match e {
            ResolveError::UnusedBinding { name, .. } => {
                Some(interner.resolve_or_empty(*name).to_owned())
            }
            _ => None,
        })
        .collect()
}

#[test]
fn candidate_slice_and_overload_interner_prefix_sharing_and_dedup() {
    let empty = CandidateSlice::default();
    assert!(empty.is_empty());
    assert_eq!(empty.as_ref(), &[]);
    assert_eq!(format!("{empty:?}"), "[]");

    let s1 = CandidateSlice::from(vec![DefId(1), DefId(2)]);
    let s2 = CandidateSlice::from(vec![DefId(1), DefId(2)]);
    assert_eq!(s1, s2);
    assert_eq!(s1, vec![DefId(1), DefId(2)]);
    assert_eq!(s1.as_ref(), &[DefId(1), DefId(2)]);
    assert_eq!(
        (&s1).into_iter().copied().collect::<Vec<_>>(),
        vec![DefId(1), DefId(2)]
    );
    let hash_of = |c: &CandidateSlice| {
        let mut h = DefaultHasher::new();
        c.hash(&mut h);
        h.finish()
    };
    assert_eq!(hash_of(&s1), hash_of(&s2));

    let mut interner = StringInterner::new();
    let f = interner.intern("f");
    let mut ov = OverloadInterner::new();
    let empty_id = ov.intern(f, Vec::new());
    let empty_id2 = ov.intern(f, Vec::new());
    assert_eq!(empty_id, empty_id2);
    assert_eq!(ov.candidates_of(empty_id), Some(&[][..]));
    let a = ov.intern(f, vec![DefId(3), DefId(1)]);
    let ov_clone = ov.clone();
    assert!(format!("{ov_clone:?}").contains("OverloadInterner"));
    assert_eq!(ov.get(a).expect("set").candidates, vec![DefId(1), DefId(3)]);
    let arena = ov.into_arena();
    assert_eq!(
        arena.get(a).expect("arena set").candidates,
        vec![DefId(1), DefId(3)]
    );
}

#[test]
fn lexical_env_forks_reuses_and_dedups_non_monotonic_overload_chains() {
    let mut interner = StringInterner::new();
    let f = interner.intern("f");
    let span = Span::synthetic();
    let mut env = LexicalEnv::with_prelude(&PreludeConfig::empty());
    let _ = env.enter_scope(ScopeKind::Unit, UnitId(0), span);
    let overload_id = |res: Option<Resolution>| match res {
        Some(Resolution::Overload(id)) => Some(id),
        _ => None,
    };
    let d0 = env
        .define_value(f, DefKind::Func, Visibility::Public, span, true, true)
        .expect("d0");
    let d1 = env
        .define_value(f, DefKind::Func, Visibility::Public, span, true, true)
        .expect("d1");
    let outer_id = overload_id(env.lookup_value(f)).expect("outer overload");

    // Nested Unit tier A (Tier 2 over Tier 3) extends the chain in place.
    let _ = env.enter_scope(ScopeKind::Unit, UnitId(0), span);
    let d2 = env
        .define_value(f, DefKind::Func, Visibility::Public, span, true, true)
        .expect("d2");
    let a_id = overload_id(env.lookup_value(f)).expect("scope a overload");
    // Duplicate binds keep the set sorted and deduplicated.
    env.bind_existing_value(f, d2, span, true)
        .expect("tail dup");
    env.bind_existing_value(f, d0, span, true)
        .expect("prefix dup");
    env.exit_scope();

    // Nested Unit tier B reuses the exact next element (d2).
    let _ = env.enter_scope(ScopeKind::Unit, UnitId(0), span);
    env.bind_existing_value(f, d2, span, true)
        .expect("reuse next");
    let b_same = overload_id(env.lookup_value(f)).expect("scope b overload");
    assert_eq!(a_id, b_same);
    env.exit_scope();

    // Nested Unit tier C diverges from outer chain with d3 and deduplicates via `intern_prefix`.
    let _ = env.enter_scope(ScopeKind::Unit, UnitId(0), span);
    let d3 = env
        .define_value(f, DefKind::Func, Visibility::Public, span, true, true)
        .expect("d3");
    let explicit = env.overloads.intern(f, vec![d3, d1, d0]);
    let c_id = overload_id(env.lookup_value(f)).expect("scope c overload");
    assert_ne!(a_id, c_id);
    assert_eq!(explicit, c_id);
    env.exit_scope();

    // Tier-1 Block scope shadows outer Tiers (2)-(4) via `new_list` in O(1),
    // merges within the same block, and is itself shadowed by inner blocks.
    let _ = env.enter_scope(ScopeKind::Block, UnitId(0), span);
    let b0 = env
        .define_value(f, DefKind::Func, Visibility::Local, span, false, true)
        .expect("b0");
    assert_eq!(env.lookup_value(f), Some(Resolution::Single(b0)));
    let b1 = env
        .define_value(f, DefKind::Func, Visibility::Local, span, false, true)
        .expect("b1");
    let blk_id = overload_id(env.lookup_value(f)).expect("same-block overload");
    let _ = env.enter_scope(ScopeKind::Block, UnitId(0), span);
    let inner0 = env
        .define_value(f, DefKind::Func, Visibility::Local, span, false, true)
        .expect("inner0");
    assert_eq!(env.lookup_value(f), Some(Resolution::Single(inner0)));
    env.exit_scope();
    assert_eq!(env.lookup_value(f), Some(Resolution::Overload(blk_id)));
    env.exit_scope();
    assert_eq!(env.lookup_value(f), Some(Resolution::Overload(outer_id)));

    let arena = env.overloads.into_arena();
    assert_eq!(arena.get(outer_id).expect("outer").candidates, vec![d0, d1]);
    assert_eq!(arena.get(a_id).expect("a").candidates, vec![d0, d1, d2]);
    assert_eq!(arena.get(c_id).expect("c").candidates, vec![d0, d1, d3]);
    assert_eq!(arena.get(blk_id).expect("blk").candidates, vec![b0, b1]);
}

#[test]
fn ufcs_merges_methods_and_local_overloads_incrementally_and_unwinds_cleanly() {
    let mut interner = StringInterner::new();
    let f = interner.intern("f");
    let recv = interner.intern("Box");
    let span = Span::synthetic();
    let mut env = LexicalEnv::with_prelude(&PreludeConfig::empty());
    let _ = env.enter_scope(ScopeKind::Unit, UnitId(0), span);

    // Pure method chain (no value overloads yet via direct `register_method`).
    let m0 = env
        .define_value(
            f,
            DefKind::Method { receiver: recv },
            Visibility::Public,
            span,
            true,
            true,
        )
        .expect("m0");
    let m_only = env.lookup_ufcs_set(f).expect("method set");
    assert_eq!(env.lookup_ufcs(f), vec![m0]);

    // Block shadows value chain while keeping method `m0` visible for UFCS.
    let _ = env.enter_scope(ScopeKind::Block, UnitId(0), span);
    let l0 = env
        .define_value(f, DefKind::Func, Visibility::Local, span, false, true)
        .expect("l0");
    let u0 = env.lookup_ufcs_set(f).expect("merged 0");
    assert_ne!(u0, m_only);
    assert_eq!(env.lookup_ufcs(f), vec![m0, l0]);

    // Incremental monotonic delta append into merged UFCS chain.
    let l1 = env
        .define_value(f, DefKind::Func, Visibility::Local, span, false, true)
        .expect("l1");
    let u1 = env.lookup_ufcs_set(f).expect("merged 1");
    assert_ne!(u1, u0);
    assert_eq!(env.lookup_ufcs(f), vec![m0, l0, l1]);
    // Second method registered while merged cache is warm exercises `m_delta`.
    let m1 = env.alloc_def(zed_resolve::DefInfo {
        name: f,
        kind: DefKind::Method { receiver: recv },
        visibility: Visibility::Local,
        unit: UnitId(0),
        scope: env.current_scope(),
        span,
        is_top: false,
    });
    env.register_method(f, m1);
    let u2 = env.lookup_ufcs_set(f).expect("merged 2");
    assert_ne!(u2, u1);
    assert_eq!(env.lookup_ufcs(f), vec![m0, l0, l1, m1]);

    // Cold `lookup_ufcs` before cache refresh after block exit restores `[m0]`.
    env.exit_scope();
    assert_eq!(env.lookup_ufcs(f), vec![m0]);
    assert_eq!(env.lookup_ufcs_set(f), Some(m_only));

    // Cold `lookup_ufcs` edge branches: absent symbol, method-only symbol, and `b[j] < a[i]`
    // merge order (value def allocated before method def) plus `max_results == 1` suggestion.
    let absent = interner.intern("never_bound_ufcs");
    assert!(env.lookup_ufcs(absent).is_empty());
    let meth_only = interner.intern("only_meth");
    let mo_def = env.alloc_def(zed_resolve::DefInfo {
        name: meth_only,
        kind: DefKind::Method { receiver: recv },
        visibility: Visibility::Public,
        unit: UnitId(0),
        scope: env.current_scope(),
        span,
        is_top: true,
    });
    env.register_method(meth_only, mo_def);
    assert_eq!(env.lookup_ufcs(meth_only), vec![mo_def]);
    let swapped = interner.intern("val_before_meth");
    let v0 = env
        .define_value(swapped, DefKind::Func, Visibility::Public, span, true, true)
        .expect("v0");
    let m_after = env.alloc_def(zed_resolve::DefInfo {
        name: swapped,
        kind: DefKind::Method { receiver: recv },
        visibility: Visibility::Public,
        unit: UnitId(0),
        scope: env.current_scope(),
        span,
        is_top: true,
    });
    env.register_method(swapped, m_after);
    assert_eq!(env.lookup_ufcs(swapped), vec![v0, m_after]);
    let typo = interner.intern("val_before_metx");
    assert_eq!(env.suggest_value_typos(&interner, typo, 1).len(), 1);
}

#[test]
fn interleaved_local_overloads_preserve_self_recursion_and_nested_active_tracking() {
    // Trailing self-recursive overload is uncalled outside its body -> UnusedBinding.
    let (interner, res) = resolve_src(
        r#"
struct S0 { x: int }
struct S1 { x: int }
main() -> int {
    local f(a: S0) -> int = f(a);
    local f(a: S1) -> int = f(a);
    0
}
"#,
    );
    assert_eq!(unused_names(&interner, &res.errors), vec!["f"]);

    // Nested local overloads inside an outer active `local f` keep outer `f` unread
    // until called outside its body, while sibling inner overloads mark predecessors read.
    let (_, res2) = resolve_src(
        r#"
struct A { x: int }
struct B { x: int }
struct C { x: int }
main(a: A) -> int {
    local f(x: A) -> int {
        local f(y: B) -> int = f(y);
        local f(z: C) -> int = f(z);
        f(x)
    }
    f(a)
}
"#,
    );
    assert!(res2.errors.is_empty(), "{:?}", res2.errors);

    // Outer `local f` never called outside its own body is still flagged even when
    // nested overloads call `f` inside it.
    let (interner3, res3) = resolve_src(
        r#"
struct A { x: int }
struct B { x: int }
main() -> int {
    local f(x: A) -> int {
        local f(y: B) -> int = f(y);
        f(x)
    }
    0
}
"#,
    );
    assert_eq!(unused_names(&interner3, &res3.errors), vec!["f"]);
}
