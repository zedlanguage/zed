//! Regression tests for append-only prefix-sharing [`CandidateSlice`],
//! [`OverloadInterner`] deduplication/forking, and Invariant 18 unused tracking
//! on interleaved local overload chains.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use zed_intern::{StringInterner, SymId};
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
    assert_eq!(empty.as_single_slice(), Some(&[][..]));
    assert_eq!(empty.first(), None);
    assert_eq!(format!("{empty:?}"), "[]");

    let s1 = CandidateSlice::from(vec![DefId(1), DefId(2)]);
    let s2 = CandidateSlice::from(vec![DefId(1), DefId(2)]);
    assert_eq!(s1, s2);
    assert_eq!(s1, vec![DefId(1), DefId(2)]);
    assert_eq!(s1.as_single_slice(), Some(&[DefId(1), DefId(2)][..]));
    assert_eq!(s1.first(), Some(&DefId(1)));
    assert!(s1.contains(&DefId(2)));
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
    assert!(
        ov.candidates_of(empty_id)
            .is_some_and(|v| v.is_empty() && v == &[][..])
    );
    let a = ov.intern(f, vec![DefId(3), DefId(1)]);
    assert!(
        ov.candidates_of(a)
            .is_some_and(|v| v == vec![DefId(1), DefId(3)])
    );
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

#[test]
fn tier2_unit_merges_with_tier4_manifest_prelude_and_lazy_two_chain_ufcs_dedups() {
    let mut interner = StringInterner::new();
    let p_prel = parse_module(FileId(0), "choose(x: int) -> int = x + 1;\n", &mut interner);
    let p_main = parse_module(
        FileId(1),
        "\
choose(x: bool) -> int = if x { 7 } else { 8 };
main() -> int = choose(4) + choose(true);
shadowed() -> int = {
    local choose(x: bool) -> int = if x { 1 } else { 2 };
    choose(true)
};
",
        &mut interner,
    );
    assert!(p_prel.errors.is_empty());
    assert!(p_main.errors.is_empty());

    let mut graph = zed_resolve::UnitGraph::new();
    let u_prel = graph.add_unit(vec![interner.intern("std"), interner.intern("prel")]);
    let u_main = graph.add_unit(vec![interner.intern("main")]);
    let inputs = [
        zed_resolve::WorkspaceUnitInput {
            unit: u_prel,
            arena: &p_prel.arena,
            top_decls: &p_prel.top_decls,
        },
        zed_resolve::WorkspaceUnitInput {
            unit: u_main,
            arena: &p_main.arena,
            top_decls: &p_main.top_decls,
        },
    ];
    let builtin = PreludeConfig::standard(&mut interner);
    let ws = zed_resolve::resolve_workspace_with_prelude(
        &mut graph,
        &inputs,
        &interner,
        &builtin,
        &[u_prel],
    );
    assert!(ws.errors.is_empty(), "errors: {:?}", ws.errors);

    let main_res = ws.units.get(u_main).expect("main unit");
    let prel_res = ws.units.get(u_prel).expect("prelude unit");
    let prel_choose = prel_res.decl_def(p_prel.top_decls[0]).expect("prel choose");
    let unit_choose = main_res.decl_def(p_main.top_decls[0]).expect("unit choose");

    let mut saw_merged_tier2_tier4 = false;
    let mut saw_tier1_single = false;
    for raw in 0..u32::try_from(p_main.arena.expr_count()).unwrap_or(0) {
        match main_res.expr_resolution(zed_syntax::ast::ExprId(raw)) {
            Some(Resolution::Overload(sid)) => {
                let view = ws.overload_candidates(*sid);
                if view.contains(&prel_choose) && view.contains(&unit_choose) {
                    assert_eq!(view.len(), 2);
                    saw_merged_tier2_tier4 = true;
                }
            }
            Some(Resolution::Single(d))
                if ws.defs.get(*d).is_some_and(|info| {
                    interner.resolve(info.name) == Some("choose") && !info.is_top
                }) =>
            {
                saw_tier1_single = true;
            }
            _ => {}
        }
    }
    assert!(
        saw_merged_tier2_tier4,
        "Tier-2 unit overload must merge with Tier-4 manifest prelude overload"
    );
    assert!(
        saw_tier1_single,
        "Tier-1 local `choose` must still shadow outer overloads cleanly"
    );

    // R5-04c: `CandidateSlice::from(Vec<DefId>)` must canonically sort & dedup
    // so `contains()` (binary search) never contradicts `iter()`.
    let unsorted = CandidateSlice::from(vec![DefId(9), DefId(2), DefId(9), DefId(5), DefId(2)]);
    assert_eq!(unsorted.to_vec(), vec![DefId(2), DefId(5), DefId(9)]);
    assert_eq!(unsorted.len(), 3);
    assert_eq!(unsorted.first(), Some(&DefId(2)));
    assert!(unsorted.contains(&DefId(2)));
    assert!(unsorted.contains(&DefId(5)));
    assert!(unsorted.contains(&DefId(9)));
    assert!(!unsorted.contains(&DefId(4)));
    assert_eq!(
        unsorted.as_single_slice(),
        Some(&[DefId(2), DefId(5), DefId(9)][..])
    );
    let sorted_via_iter: Vec<DefId> = (&unsorted).into_iter().copied().collect();
    assert_eq!(sorted_via_iter, vec![DefId(2), DefId(5), DefId(9)]);

    // Exercise `OverloadArena` metadata (`len`, `is_empty`, `values`, `push`, `entry_chains`).
    let mut ov_meta = OverloadInterner::new();
    let empty_arena = OverloadInterner::new().into_arena();
    assert!(empty_arena.is_empty());
    assert_eq!(empty_arena.len(), 0);
    let _ = ov_meta.intern(SymId(7), vec![DefId(3), DefId(1)]);
    let mut meta_arena = ov_meta.into_arena();
    assert!(!meta_arena.is_empty());
    assert_eq!(meta_arena.len(), 1);
    let pushed_id = meta_arena.push(zed_resolve::OverloadSet {
        name: SymId(8),
        candidates: CandidateSlice::from(vec![DefId(11), DefId(4)]),
    });
    assert_eq!(meta_arena.len(), 2);
    assert_eq!(
        meta_arena.candidates_of(pushed_id),
        vec![DefId(4), DefId(11)]
    );
    assert!(meta_arena.entry_chains(pushed_id).is_some());
    assert_eq!(meta_arena.values().count(), 2);

    // Exercise two-chain `CandidateView` methods on overlapping and disjoint UFCS sets
    // against independent expected `DefId` sets (with negative controls).
    let (_, ufcs_res) = resolve_src(
        r#"
struct A { v: int }
struct B { v: int }
A.tag() -> int = this.v;
B.tag() -> int = this.v;
tag(x: int) -> int = x;
run(a: A, b: B) -> int = {
    r1 = { local tag(z: bool) -> int = if z { 1 } else { 0 }; a.tag() };
    r2 = b.tag();
    r1 + r2
};
"#,
    );
    assert!(ufcs_res.errors.is_empty(), "{:?}", ufcs_res.errors);
    let expected_local_two_chain: Vec<DefId> = ufcs_res
        .defs
        .iter_enumerated()
        .filter(|(_, info)| {
            matches!(info.kind, DefKind::Method { .. })
                || (info.kind == DefKind::Func && !info.is_top)
        })
        .map(|(d, _)| d)
        .collect();
    let expected_top_two_chain: Vec<DefId> = ufcs_res
        .defs
        .iter_enumerated()
        .filter(|(_, info)| {
            matches!(info.kind, DefKind::Method { .. })
                || (info.kind == DefKind::Func
                    && info.is_top
                    && ufcs_res.def(DefId(0)).is_some()
                    && info.span != Span::synthetic()
                    && info.name
                        == ufcs_res
                            .defs
                            .get(expected_local_two_chain[0])
                            .map_or(SymId(0), |m| m.name))
        })
        .map(|(d, _)| d)
        .collect();
    let mut saw_local_two_chain = false;
    let mut saw_top_two_chain = false;
    let mut seen_views = Vec::new();
    for (_, r) in ufcs_res.expr_resolutions() {
        if let Resolution::Ufcs { candidates, .. } = r {
            let v = ufcs_res.overload_candidates(*candidates);
            let set = ufcs_res.overload_set(*candidates).expect("set");
            if v.as_single_slice().is_none() {
                let expected = if v == expected_local_two_chain {
                    saw_local_two_chain = true;
                    &expected_local_two_chain
                } else {
                    saw_top_two_chain = true;
                    &expected_top_two_chain
                };
                let mut h1 = DefaultHasher::new();
                let mut h2 = DefaultHasher::new();
                v.hash(&mut h1);
                set.candidates.hash(&mut h2);
                assert_eq!(h1.finish(), h2.finish());
                assert_eq!(v, *expected);
                assert_eq!(v, expected.as_slice());
                assert_eq!(v, set.candidates);
                assert_ne!(v, vec![expected[0]]);
                assert!(v.single().is_none());
                assert_eq!(set.candidates.len(), expected.len());
                assert_eq!(set.candidates.first(), expected.first());
                let via_into_iter: Vec<_> = v.into_iter().copied().collect();
                assert_eq!(via_into_iter, *expected);
                let slice_via_with = v.with_slice(|s| s.to_vec());
                assert_eq!(slice_via_with, *expected);
                assert_eq!(v.len(), 3);
                assert!(!format!("{v:?}").is_empty());
                assert!(!format!("{:?}", set.candidates).is_empty());
                seen_views.push(v);
            }
        }
    }
    assert!(
        saw_local_two_chain,
        "expected local two-chain UFCS CandidateView"
    );
    assert!(
        saw_top_two_chain,
        "expected top two-chain UFCS CandidateView"
    );
    assert_eq!(seen_views.len(), 2);
    assert_ne!(seen_views[0], seen_views[1]);
}

#[test]
fn manifest_tier4_prelude_merges_with_root_builtins_and_tier2_overloads() {
    let mut interner = StringInterner::new();
    let prel_src = r#"
struct Tag { id: int }
Utf8String(t: Tag) -> Utf8String = "tag";
"#;
    let app_src = r#"
struct Custom { n: int }
Utf8String(c: Custom) -> Utf8String = "custom";
use_all(s: Utf8String, t: Tag, c: Custom) -> Utf8String = "${s}:${t}:${c}";
shadow_local(t: Tag) -> Utf8String = {
    local Utf8String(x: Tag) -> Utf8String = "local";
    Utf8String(t)
};
"#;
    let p_prel = parse_module(FileId(0), prel_src, &mut interner);
    let p_app = parse_module(FileId(1), app_src, &mut interner);
    assert!(p_prel.errors.is_empty(), "{:?}", p_prel.errors);
    assert!(p_app.errors.is_empty(), "{:?}", p_app.errors);

    let mut graph = zed_resolve::UnitGraph::new();
    let u_prel = graph.add_unit(vec![interner.intern("std"), interner.intern("prel")]);
    let u_app = graph.add_unit(vec![interner.intern("app")]);
    let inputs = [
        zed_resolve::WorkspaceUnitInput {
            unit: u_prel,
            arena: &p_prel.arena,
            top_decls: &p_prel.top_decls,
        },
        zed_resolve::WorkspaceUnitInput {
            unit: u_app,
            arena: &p_app.arena,
            top_decls: &p_app.top_decls,
        },
    ];
    let builtin = PreludeConfig::standard(&mut interner);
    let ws = zed_resolve::resolve_workspace_with_prelude(
        &mut graph,
        &inputs,
        &interner,
        &builtin,
        &[u_prel],
    );
    assert!(ws.errors.is_empty(), "errors: {:?}", ws.errors);

    let prel_res = ws.units.get(u_prel).expect("prel unit");
    let app_res = ws.units.get(u_app).expect("app unit");
    let prel_utf8 = prel_res
        .decl_def(p_prel.top_decls[1])
        .expect("prel Utf8String");
    let app_utf8 = app_res
        .decl_def(p_app.top_decls[1])
        .expect("app Utf8String");
    let builtin_utf8 = ws
        .defs
        .iter_enumerated()
        .find(|(_, info)| {
            info.scope == zed_resolve::ScopeId(0)
                && interner.resolve(info.name) == Some("Utf8String")
                && matches!(info.kind, DefKind::Prelude { is_func: true })
        })
        .map(|(d, _)| d)
        .expect("root ScopeId(0) built-in Utf8String");

    let mut saw_three_way = false;
    let mut saw_local_shadow = false;
    for raw in 0..u32::try_from(p_app.arena.expr_count()).unwrap_or(0) {
        match app_res.expr_resolution(zed_syntax::ast::ExprId(raw)) {
            Some(Resolution::Overload(sid)) => {
                let cands = ws.overload_candidates(*sid);
                if cands.contains(&builtin_utf8)
                    && cands.contains(&prel_utf8)
                    && cands.contains(&app_utf8)
                {
                    assert_eq!(cands.len(), 3);
                    saw_three_way = true;
                }
            }
            Some(Resolution::Single(d))
                if ws.defs.get(*d).is_some_and(|info| {
                    !info.is_top && interner.resolve(info.name) == Some("Utf8String")
                }) =>
            {
                saw_local_shadow = true;
            }
            _ => {}
        }
    }
    assert!(
        saw_three_way,
        "manifest Tier-4 Utf8String(Tag) must merge with root ScopeId(0) built-in and Tier-2 Utf8String(Custom)"
    );
    assert!(
        saw_local_shadow,
        "Tier-1 local Utf8String must still shadow outer overloads cleanly"
    );

    // Non-local overload calling a later `local` sibling marks that `local` helper read
    // at both block scope and top-level unit scope (0 false UnusedBinding errors).
    let (i_pub_blk, res_pub_blk) = resolve_src(
        r#"
main() -> int {
    f(x: int) -> int = f("hi") + x;
    local f(s: Utf8String) -> int = s.len();
    0
}
"#,
    );
    assert!(
        unused_names(&i_pub_blk, &res_pub_blk.errors).is_empty(),
        "public block overload calling later local sibling must mark it read: {:?}",
        res_pub_blk.errors
    );
    let (i_pub_top, res_pub_top) = resolve_src(
        r#"
f(x: int) -> int = f("hi") + x;
local f(s: Utf8String) -> int = s.len();
"#,
    );
    assert!(
        unused_names(&i_pub_top, &res_pub_top.errors).is_empty(),
        "top-level public overload calling later local sibling must mark it read: {:?}",
        res_pub_top.errors
    );
}

#[test]
fn r4_n1_forward_local_overload_call_resolves_full_overload_set() {
    let src = r#"
main() -> int {
    local f(a: int) -> int = f(true) + a;
    local f(a: bool) -> int = if a { 7 } else { 0 };
    f(1)
}
"#;
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    let res = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(res.errors.is_empty(), "unexpected errors: {:?}", res.errors);

    let f_sym = interner.get("f").expect("interned f");
    let local_f_defs: Vec<DefId> = res
        .defs
        .iter_enumerated()
        .filter(|(_, info)| !info.is_top && info.kind == DefKind::Func && info.name == f_sym)
        .map(|(d, _)| d)
        .collect();
    assert_eq!(local_f_defs.len(), 2, "expected 2 local `f` overloads");

    // Both `f(true)` (forward call inside earlier `local f` body) and `f(1)` (block tail)
    // must resolve to the full 2-arm local overload set.
    let mut f_call_sets = Vec::new();
    for raw in 0..u32::try_from(parsed.arena.expr_count()).unwrap_or(0) {
        let eid = zed_syntax::ast::ExprId(raw);
        if matches!(parsed.arena.expr(eid), Some(zed_syntax::ast::Expr::Name(s)) if *s == f_sym) {
            let resolved = res.expr_resolution(eid);
            assert!(
                matches!(resolved, Some(Resolution::Overload(_))),
                "expected 2-arm Resolution::Overload for `f`, got {resolved:?}"
            );
            if let Some(Resolution::Overload(sid)) = resolved {
                let cands = res.overload_candidates(*sid);
                assert_eq!(cands.len(), 2);
                assert!(cands.contains(&local_f_defs[0]));
                assert!(cands.contains(&local_f_defs[1]));
                f_call_sets.push(*sid);
            }
        }
    }
    assert_eq!(
        f_call_sets.len(),
        2,
        "expected both forward `f(true)` and tail `f(1)` calls to resolve to the full overload set"
    );
}

#[test]
fn annotated_local_fn_forward_call_unused_neg_control_and_overloads() {
    // Forward call to `@inline local f` must resolve cleanly to the pre-pass DefId
    // with zero duplicate defs and zero spurious `UnusedBinding` errors.
    let (i_fwd, res_fwd) = resolve_src(
        r#"
main() -> int {
    local caller(x: int) -> int = f(x) + 1;
    @inline local f(x: int) -> int = x * 2;
    caller(5)
}
"#,
    );
    assert!(
        res_fwd.errors.is_empty(),
        "forward call to `@inline local f` must produce no errors: {:?}",
        res_fwd.errors
    );
    let f_sym = i_fwd.get("f").expect("interned f");
    let f_defs: Vec<DefId> = res_fwd
        .defs
        .iter_enumerated()
        .filter(|(_, info)| !info.is_top && info.kind == DefKind::Func && info.name == f_sym)
        .map(|(d, _)| d)
        .collect();
    assert_eq!(
        f_defs.len(),
        1,
        "must reuse pre-pass DefId for `@inline local f`"
    );

    // Negative control: self-recursive unused `@inline local dead` MUST still emit `UnusedBinding`.
    let (i_dead, res_dead) = resolve_src(
        r#"
main() -> int {
    @inline local dead(n: int) -> int = if n <= 0 { 0 } else { dead(n - 1) };
    42
}
"#,
    );
    assert_eq!(
        unused_names(&i_dead, &res_dead.errors),
        vec!["dead"],
        "unused self-recursive `@inline local dead` must still emit UnusedBinding: {:?}",
        res_dead.errors
    );

    // Overloaded `@inline local f` forward-called from an earlier local function resolves to both arms.
    let src_ov = r#"
main() -> int {
    local caller() -> int = f(1) + f("hi");
    @inline local f(x: int) -> int = x + 1;
    @inline local f(s: Utf8String) -> int = s.len;
    caller()
}
"#;
    let mut i_ov = StringInterner::new();
    let parsed_ov = parse_module(FileId(0), src_ov, &mut i_ov);
    assert!(parsed_ov.errors.is_empty(), "{:?}", parsed_ov.errors);
    let prelude = PreludeConfig::standard(&mut i_ov);
    let res_ov = resolve_unit(&parsed_ov.arena, &parsed_ov.top_decls, &i_ov, &prelude);
    assert!(
        res_ov.errors.is_empty(),
        "overloaded `@inline local f` must resolve cleanly: {:?}",
        res_ov.errors
    );
    let f_ov_sym = i_ov.get("f").expect("interned f");
    let ov_defs: Vec<DefId> = res_ov
        .defs
        .iter_enumerated()
        .filter(|(_, info)| !info.is_top && info.kind == DefKind::Func && info.name == f_ov_sym)
        .map(|(d, _)| d)
        .collect();
    assert_eq!(ov_defs.len(), 2, "expected 2 `@inline local f` defs");
}
