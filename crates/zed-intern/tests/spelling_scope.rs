//! Integration tests for [`SpellingIndex::remove`], [`SpellingIndex::from_subset`],
//! and the reversible lexical [`SpellingScope`] wrapper.

use zed_intern::{SpellingIndex, SpellingScope, StringInterner, SymId, SymSet};

#[test]
fn remove_from_subset_and_reversible_spelling_scope_preserve_avl_invariants() {
    let mut interner = StringInterner::new();
    let mut ids = Vec::new();
    for ch in 'a'..='z' {
        ids.push(interner.intern(&format!("k_{ch}")));
    }
    let sym_dup = interner.intern("aaa");
    let sym_empty = interner.intern("");

    let subset: SymSet = [ids[2], ids[5], ids[9]].into_iter().collect();
    let sub_idx = SpellingIndex::from_subset(&interner, &subset);
    assert_eq!(sub_idx.len(), 3);
    assert_eq!(
        sub_idx.nearest(&interner, "k_?").map(|s| s.sym),
        Some(ids[2])
    );

    let empty_scope = SpellingScope::new();
    assert!(empty_scope.is_empty());
    assert!(!format!("{empty_scope:?}").is_empty());

    let mut scope = SpellingScope::with_capacity(32, 128);
    assert!(scope.is_empty());
    assert!(!scope.exit_scope(&interner));
    assert_eq!(scope.scope_depth(), 0);

    assert!(scope.bind(&interner, ids[25]));
    assert!(scope.bind(&interner, sym_dup));
    assert!(scope.bind(&interner, sym_empty));
    assert!(!scope.bind(&interner, ids[25]));

    scope.enter_scope();
    assert_eq!(scope.scope_depth(), 1);
    for &id in &ids[..20] {
        assert!(scope.bind(&interner, id));
    }
    assert!(!scope.bind(&interner, ids[25]));
    assert!(scope.contains(ids[0]));
    assert_eq!(scope.len(), 23);
    assert_eq!(scope.as_index().len(), 23);
    assert_eq!(scope.nearest(&interner, "k_?").map(|s| s.sym), Some(ids[0]));
    assert_eq!(
        scope
            .suggest(&interner, "k_?", 3)
            .iter()
            .map(|s| s.sym)
            .collect::<Vec<_>>(),
        vec![ids[0], ids[1], ids[2]]
    );
    assert_eq!(scope.suggest_typos(&interner, "k_a", 2)[0].sym, ids[1]);

    // Exiting inner scope removes k_a..=k_t (triggering AVL deletes) while keeping k_z.
    assert!(scope.exit_scope(&interner));
    assert_eq!(scope.scope_depth(), 0);
    assert!(!scope.contains(ids[0]));
    assert!(scope.contains(ids[25]));
    assert_eq!(
        scope.nearest(&interner, "k_?").map(|s| s.sym),
        Some(ids[25])
    );

    // Re-entering and binding reuses freed AVL node slots cleanly, and removing
    // in scrambled order exercises 0-child, left-only, right-only, and deep
    // 2-child successor splices in `avl_remove`.
    scope.enter_scope();
    for &id in ids[10..24].iter().rev() {
        assert!(scope.bind(&interner, id));
    }
    assert_eq!(
        scope.nearest(&interner, "k_?").map(|s| s.sym),
        Some(ids[10])
    );
    assert!(scope.exit_scope(&interner));

    let mut raw = SpellingIndex::new();
    for &id in &ids {
        assert!(raw.insert(&interner, id));
    }
    // Remove root/interior nodes and descending tails to hit every AVL delete case.
    for idx in [
        15, 7, 23, 19, 11, 25, 24, 22, 21, 20, 18, 17, 16, 14, 13, 12,
    ] {
        assert!(raw.remove(&interner, ids[idx]));
    }
    assert_eq!(raw.nearest(&interner, "k_?").map(|s| s.sym), Some(ids[0]));
    assert!(!raw.remove(&interner, SymId(999)));
    assert!(!raw.remove(&interner, ids[15]));
    assert!(raw.remove(&interner, ids[0]));
    assert!(!raw.remove(&interner, ids[0]));

    scope.clear();
    assert!(scope.is_empty());
    assert_eq!(scope.scope_depth(), 0);
}
