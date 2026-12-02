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

    // Inner scope A extends the chain in place.
    let _ = env.enter_scope(ScopeKind::Block, UnitId(0), span);
    let d2 = env
        .define_value(f, DefKind::Func, Visibility::Local, span, false, true)
        .expect("d2");
    let a_id = overload_id(env.lookup_value(f)).expect("scope a overload");
    // Duplicate binds keep the set sorted and deduplicated.
    env.bind_existing_value(f, d2, span, true)
        .expect("tail dup");
    env.bind_existing_value(f, d0, span, true)
        .expect("prefix dup");
    env.exit_scope();

    // Inner scope B reuses the exact next element (d2).
    let _ = env.enter_scope(ScopeKind::Block, UnitId(0), span);
    env.bind_existing_value(f, d2, span, true)
        .expect("reuse next");
    let b_same = overload_id(env.lookup_value(f)).expect("scope b overload");
    assert_eq!(a_id, b_same);
    env.exit_scope();

    // Inner scope C diverges from outer chain with d3 and deduplicates via `intern_prefix`.
    let _ = env.enter_scope(ScopeKind::Block, UnitId(0), span);
    let d3 = env
        .define_value(f, DefKind::Func, Visibility::Local, span, false, true)
        .expect("d3");
    let explicit = env.overloads.intern(f, vec![d3, d1, d0]);
    let c_id = overload_id(env.lookup_value(f)).expect("scope c overload");
    assert_ne!(a_id, c_id);
    assert_eq!(explicit, c_id);
    env.exit_scope();

    let arena = env.overloads.into_arena();
    assert_eq!(arena.get(outer_id).expect("outer").candidates, vec![d0, d1]);
    assert_eq!(arena.get(a_id).expect("a").candidates, vec![d0, d1, d2]);
    assert_eq!(arena.get(c_id).expect("c").candidates, vec![d0, d1, d3]);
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
