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
    index.folded.insert(&interner, flen, fhash, decoy);
    // Duplicate folded insert is a clean idempotent no-op.
    index.folded.insert(&interner, flen, fhash, decoy);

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

#[test]
fn adversarial_case_variant_bucket_ranks_deterministically_and_handles_scope() {
    // 256 case variants of a 12-letter identifier inserted in scrambled order
    // (exercises LL, LR, RR, RL AVL rotations and bounded folded-bucket queries).
    let mut interner = StringInterner::new();
    let mut variants = Vec::with_capacity(256);
    for mask in 0u32..256 {
        let scrambled = (mask.wrapping_mul(173).wrapping_add(37)) & 255;
        let mut s = String::with_capacity(12);
        for bit in 0..12 {
            let base = b'a' + (bit as u8);
            let ch = if bit < 8 && ((scrambled >> bit) & 1) != 0 {
                base.to_ascii_uppercase()
            } else {
                base
            };
            s.push(ch as char);
        }
        variants.push(s);
    }
    let mut index = SpellingIndex::new();
    for v in &variants {
        let id = interner.intern(v);
        assert!(index.insert(&interner, id));
    }

    let mut expected_sorted = variants.clone();
    expected_sorted.sort();

    // Query with underscores (not in index, distance > 1 edit from every variant)
    // so every match comes strictly from the AVL-ordered folded bucket.
    let top5 = index.suggest(&interner, "a_b_c_d_e_f_g_h_i_j_k_l", 5);
    let top5_texts: Vec<&str> = top5
        .iter()
        .map(|s| interner.resolve_or_empty(s.sym))
        .collect();
    assert_eq!(top5_texts, expected_sorted[..5]);
    assert!(top5.iter().all(|s| s.kind == MatchKind::CaseFolded));

    // Exact match saturates `nearest` immediately without scanning the folded bucket.
    let exact_target = &expected_sorted[100];
    let exact = index.nearest(&interner, exact_target).unwrap();
    assert_eq!(exact.kind, MatchKind::Exact);
    assert_eq!(interner.resolve(exact.sym), Some(exact_target.as_str()));

    // `suggest_typos` skips exact match and merges OneEdit + CaseFolded cleanly
    // (preferring `OneEdit` when a candidate is both 1-edit and case-folded).
    let typos = index.suggest_typos(&interner, &expected_sorted[0], 4);
    assert_eq!(typos.len(), 4);
    let typo_texts: Vec<&str> = typos
        .iter()
        .map(|s| interner.resolve_or_empty(s.sym))
        .collect();
    assert_eq!(typo_texts, expected_sorted[1..5]);

    // Small `visible` set (< bucket_count) uses the `O(|visible| * L)` fast path,
    // including non-matching visible symbols and empty-match exit.
    let mut small_vis = SymSet::new();
    let target_sym = interner.get(&expected_sorted[200]).unwrap();
    let unindexed_sym = interner.intern("never_indexed_sym");
    let other_indexed = interner.intern("totally_unrelated");
    assert!(index.insert(&interner, other_indexed));
    small_vis.insert(unindexed_sym);
    small_vis.insert(other_indexed);
    assert_eq!(
        index.nearest_in_scope(&interner, "a_b_c_d_e_f_g_h_i_j_k_l", &small_vis),
        None
    );
    small_vis.insert(target_sym);
    let scoped = index
        .nearest_in_scope(&interner, "a_b_c_d_e_f_g_h_i_j_k_l", &small_vis)
        .unwrap();
    assert_eq!(scoped.sym, target_sym);

    // Mixed merge of `OneEdit` + `CaseFolded` spanning both before and after edit hits,
    // plus `Clone` and `Debug` coverage on the AVL folded index.
    let s_edit = interner.intern("ab_ce");
    let s_fold_lo = interner.intern("abCD");
    let s_fold_hi = interner.intern("abcd");
    for s in [s_edit, s_fold_lo, s_fold_hi] {
        assert!(index.insert(&interner, s));
    }
    let mixed: Vec<&str> = index
        .suggest(&interner, "ab_cd", 5)
        .into_iter()
        .map(|s| interner.resolve_or_empty(s.sym))
        .collect();
    assert_eq!(mixed, vec!["abCD", "ab_ce", "abcd"]);
    let cloned = index.clone();
    assert!(!format!("{cloned:?}").is_empty());

    // Large `visible` set (>= bucket_count) walks the AVL tree and stops at first match.
    let mut big_vis = SymSet::new();
    for v in &expected_sorted[10..] {
        big_vis.insert(interner.get(v).unwrap());
    }
    for i in 0..300 {
        big_vis.insert(interner.intern(&format!("pad_{i}")));
    }
    let big_scoped = index
        .nearest_in_scope(&interner, "a_b_c_d_e_f_g_h_i_j_k_l", &big_vis)
        .unwrap();
    assert_eq!(
        interner.resolve(big_scoped.sym),
        Some(expected_sorted[10].as_str())
    );
}
