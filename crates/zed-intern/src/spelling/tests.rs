use super::*;

#[test]
fn suggests_exact_insert_delete_substitute_swap_and_folded_matches() {
    let mut interner = StringInterner::new();
    let words = [
        "format", "from", "count", "counter", "my_var", "café", "αβγ", "a", "",
    ];
    for w in words {
        let _ = interner.intern(w);
    }
    let index = SpellingIndex::from_interner(&interner);
    assert_eq!(index.len(), words.len());
    assert!(!index.is_empty());
    assert!(index.contains(interner.get("format").unwrap()));

    let exact = index.suggest(&interner, "count", 5);
    assert_eq!(exact[0].distance, 0);
    assert_eq!(exact[0].kind, MatchKind::Exact);
    assert_eq!(interner.resolve(exact[0].sym), Some("count"));

    let swap = index.nearest(&interner, "form").unwrap();
    assert_eq!(interner.resolve(swap.sym), Some("from"));
    assert_eq!(swap.distance, 1);
    assert_eq!(swap.kind, MatchKind::OneEdit);

    assert_eq!(
        interner.resolve(index.nearest(&interner, "cont").unwrap().sym),
        Some("count")
    );
    assert_eq!(
        interner.resolve(index.nearest(&interner, "countx").unwrap().sym),
        Some("count")
    );
    assert_eq!(
        interner.resolve(index.nearest(&interner, "formet").unwrap().sym),
        Some("format")
    );

    let folded = index.nearest(&interner, "myVar").unwrap();
    assert_eq!(interner.resolve(folded.sym), Some("my_var"));
    assert_eq!(folded.kind, MatchKind::CaseFolded);

    assert_eq!(
        interner.resolve(index.nearest(&interner, "cafe").unwrap().sym),
        Some("café")
    );
    assert_eq!(
        interner.resolve(index.nearest(&interner, "αγβ").unwrap().sym),
        Some("αβγ")
    );

    let near_empty = index.suggest_typos(&interner, "", 5);
    assert_eq!(near_empty.len(), 1);
    assert_eq!(interner.resolve(near_empty[0].sym), Some("a"));

    assert!(
        index
            .suggest(&interner, "completely_different", 5)
            .is_empty()
    );
    assert!(index.suggest(&interner, "count", 0).is_empty());
    assert!(index.suggest_typos(&interner, "count", 0).is_empty());
}

#[test]
fn tie_breaking_is_strictly_lexicographic_regardless_of_insertion_order() {
    let orders = [
        ["mat", "hat", "cat", "bat"],
        ["bat", "cat", "hat", "mat"],
        ["hat", "bat", "mat", "cat"],
    ];
    for order in orders {
        let mut interner = StringInterner::new();
        let mut index = SpellingIndex::new();
        for w in order {
            let id = interner.intern(w);
            assert!(index.insert(&interner, id));
            assert!(!index.insert(&interner, id));
        }
        let ranked: Vec<&str> = index
            .suggest(&interner, "rat", 10)
            .into_iter()
            .map(|s| interner.resolve_or_empty(s.sym))
            .collect();
        assert_eq!(ranked, vec!["bat", "cat", "hat", "mat"]);
    }
}

#[test]
fn nearest_in_scope_duplicate_chars_and_long_strings() {
    let mut interner = StringInterner::new();
    let aaa = interner.intern("aaa");
    let bat = interner.intern("bat");
    let cat = interner.intern("cat");
    let long_a = interner.intern(&format!("{}a", "z".repeat(120)));

    let mut index = SpellingIndex::new();
    assert!(!index.insert(&interner, SymId(999)));
    for id in [aaa, bat, cat, long_a] {
        assert!(index.insert(&interner, id));
    }

    let near_aaa = index.suggest_typos(&interner, "aa", 5);
    assert_eq!(near_aaa.len(), 1);
    assert_eq!(near_aaa[0].sym, aaa);

    let query_long = format!("{}b", "z".repeat(120));
    assert_eq!(
        index.nearest(&interner, &query_long).map(|s| s.sym),
        Some(long_a)
    );

    let mut visible = SymSet::new();
    assert_eq!(index.nearest_in_scope(&interner, "rat", &visible), None);
    visible.insert(cat);
    assert_eq!(
        index
            .nearest_in_scope(&interner, "rat", &visible)
            .map(|s| s.sym),
        Some(cat)
    );
    visible.insert(bat);
    assert_eq!(
        index
            .nearest_in_scope(&interner, "rat", &visible)
            .map(|s| s.sym),
        Some(bat)
    );
}

#[test]
fn hash_collision_rejection_and_clear_behave_cleanly() {
    let mut interner = StringInterner::new();
    let bat = interner.intern("bat");
    let cat = interner.intern("cat");
    let decoy = interner.intern("unrelated_decoy_symbol");

    let mut index = SpellingIndex::from_interner(&interner);

    // Inject synthetic hash collisions into Exact and Folded buckets to prove
    // exact string confirmation rejects false positives.
    let ph = PrefixHash::new("cat");
    index.push_posting(SpellingKey::exact(3, ph.full_hash()), decoy);
    let (flen, fhash) = hash_folded("cat");
    index.push_posting(SpellingKey::folded(flen, fhash), decoy);

    let matches = index.suggest(&interner, "cat", 10);
    assert!(matches.iter().all(|s| s.sym != decoy));
    assert_eq!(matches[0].sym, cat);

    let typos = index.suggest_typos(&interner, "cat", 10);
    assert!(typos.iter().all(|s| s.sym != cat && s.sym != decoy));
    assert_eq!(typos.len(), 1);
    assert_eq!(typos[0].sym, bat);

    index.clear();
    assert!(index.is_empty());
    assert_eq!(index.nearest(&interner, "cat"), None);
    assert_eq!(index.suggest_typos(&interner, "cat", 5), Vec::new());
}
