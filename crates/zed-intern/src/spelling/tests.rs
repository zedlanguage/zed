use super::*;
use crate::spelling::buckets::checked_node_budget;
use crate::spelling::rank::{SeenSyms, TopMatches};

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
    assert!(
        index
            .suggest(&interner, "completely_different", 1)
            .is_empty()
    );
    assert_eq!(index.suggest(&interner, "count", 1).len(), 1);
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
    let aaaa = interner.intern("aaaa");
    let aaab = interner.intern("aaab");
    let bat = interner.intern("bat");
    let cat = interner.intern("cat");
    let long_a = interner.intern(&format!("{}a", "z".repeat(120)));

    let mut index = SpellingIndex::new();
    assert!(!index.insert(&interner, SymId(999)));
    for id in [aaa, aaaa, aaab, bat, cat, long_a] {
        assert!(index.insert(&interner, id));
    }

    let near_aaa = index.suggest_typos(&interner, "aa", 5);
    assert_eq!(near_aaa.len(), 1);
    assert_eq!(near_aaa[0].sym, aaa);

    // Repeated-letter run must still find substitutions at every position (`aaab`).
    let near_aaaa = index.suggest_typos(&interner, "aaaa", 5);
    assert_eq!(
        near_aaaa.iter().map(|s| s.sym).collect::<Vec<_>>(),
        vec![aaa, aaab]
    );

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
    // Exact match inside visible scope saturates immediately.
    assert_eq!(
        index
            .nearest_in_scope(&interner, "cat", &visible)
            .map(|s| s.kind),
        Some(MatchKind::Exact)
    );
    // Out-of-scope exact match falls back to visible 1-edit neighbors (Del/DelAt/Swap).
    let vis_bat_only: SymSet = [aaa, bat, long_a].into_iter().collect();
    assert_eq!(
        index
            .nearest_in_scope(&interner, "cat", &vis_bat_only)
            .map(|s| s.sym),
        Some(bat)
    );
    let vis_one: SymSet = [bat].into_iter().collect();
    for q in ["ba", "batx", "bta"] {
        assert_eq!(
            index
                .nearest_in_scope(&interner, q, &vis_one)
                .map(|s| s.sym),
            Some(bat)
        );
    }
    // Disjoint range exits immediately in O(L) with zero bucket walks.
    let disjoint: SymSet = [SymId(500)].into_iter().collect();
    assert_eq!(index.nearest_in_scope(&interner, "cat", &disjoint), None);
}

#[test]
fn hash_collision_rejection_and_clear_behave_cleanly() {
    let mut interner = StringInterner::new();
    let bat = interner.intern("bat");
    let cat = interner.intern("cat");
    let decoy_lo = interner.intern("aaa_decoy");
    let decoy_hi = interner.intern("zzz_decoy");

    let mut index = SpellingIndex::from_interner(&interner);

    // Inject synthetic hash collisions into Exact and Folded buckets to prove
    // exact string confirmation rejects false positives on both sides of `cat`.
    let ph = PrefixHash::new("cat");
    let exact_key = SpellingKey::exact(3, ph.full_hash());
    index.buckets.insert(&interner, exact_key, decoy_lo);
    index.buckets.insert(&interner, exact_key, decoy_hi);
    let (flen, fhash) = hash_folded("cat");
    let folded_key = SpellingKey::folded(flen, fhash);
    index.buckets.insert(&interner, folded_key, decoy_hi);
    // Duplicate insert is a clean idempotent no-op.
    index.buckets.insert(&interner, folded_key, decoy_hi);

    let matches = index.suggest(&interner, "cat", 10);
    assert!(
        matches
            .iter()
            .all(|s| s.sym != decoy_lo && s.sym != decoy_hi)
    );
    assert_eq!(matches[0].sym, cat);

    let typos = index.suggest_typos(&interner, "cat", 10);
    assert!(typos.iter().all(|s| s.sym != cat && s.sym != decoy_hi));
    assert_eq!(typos.len(), 1);
    assert_eq!(typos[0].sym, bat);

    index.clear();
    assert!(index.is_empty());
    assert_eq!(index.nearest(&interner, "cat"), None);
    assert_eq!(index.suggest_typos(&interner, "cat", 5), Vec::new());
}

#[test]
fn underscore_only_identifiers_match_folded_without_matching_empty_string() {
    let mut interner = StringInterner::new();
    let empty = interner.intern("");
    let u2 = interner.intern("__");
    let u4 = interner.intern("____");
    let other = interner.intern("alpha");

    let mut index = SpellingIndex::new();
    for sym in [empty, u2, other] {
        assert!(index.insert(&interner, sym));
    }

    // Distance between `__` and `____` is 2 edits; folded lookup must find `__`.
    let found = index.nearest(&interner, "____").unwrap();
    assert_eq!(found.sym, u2);
    assert_eq!(found.kind, MatchKind::CaseFolded);
    assert_eq!(found.distance, 1);

    // Empty string must NOT fold-match `__` (unscoped or scoped).
    assert!(index.suggest_typos(&interner, "", 10).is_empty());
    let vis_u2: SymSet = [u2].into_iter().collect();
    assert_eq!(index.nearest_in_scope(&interner, "", &vis_u2), None);
    assert_eq!(
        index
            .nearest_in_scope(&interner, "____", &vis_u2)
            .map(|s| s.sym),
        Some(u2)
    );

    // `__` must NOT fold-match empty string `""`.
    let vis_empty: SymSet = [empty].into_iter().collect();
    assert_eq!(index.nearest_in_scope(&interner, "__", &vis_empty), None);

    // Adding `____` and querying `____` with `suggest_typos` still returns `__`.
    assert!(index.insert(&interner, u4));
    let typos = index.suggest_typos(&interner, "____", 5);
    assert_eq!(typos.len(), 1);
    assert_eq!(typos[0].sym, u2);
}

#[test]
fn adversarial_case_variant_and_shared_stem_edit_buckets_rank_deterministically() {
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

    let top5 = index.suggest(&interner, "a_b_c_d_e_f_g_h_i_j_k_l", 5);
    let top5_texts: Vec<&str> = top5
        .iter()
        .map(|s| interner.resolve_or_empty(s.sym))
        .collect();
    assert_eq!(top5_texts, expected_sorted[..5]);
    assert!(top5.iter().all(|s| s.kind == MatchKind::CaseFolded));

    let exact_target = &expected_sorted[100];
    let exact = index.nearest(&interner, exact_target).unwrap();
    assert_eq!(exact.kind, MatchKind::Exact);
    assert_eq!(interner.resolve(exact.sym), Some(exact_target.as_str()));

    let typos = index.suggest_typos(&interner, &expected_sorted[0], 4);
    let typo_texts: Vec<&str> = typos
        .iter()
        .map(|s| interner.resolve_or_empty(s.sym))
        .collect();
    assert_eq!(typo_texts, expected_sorted[1..5]);

    // Shared-stem Unicode edit-bucket collisions (256 symbols in one `DelAt` AVL).
    let mut stems = Vec::with_capacity(256);
    for i in 0u32..256 {
        let scrambled = (i.wrapping_mul(197).wrapping_add(19)) & 255;
        let ch = char::from_u32(0x0100 + scrambled).unwrap();
        let name = format!("item_{ch}");
        let id = interner.intern(&name);
        assert!(index.insert(&interner, id));
        stems.push(name);
    }
    stems.sort();
    let best_edit = index.nearest(&interner, "item_\u{2000}").unwrap();
    assert_eq!(best_edit.kind, MatchKind::OneEdit);
    assert_eq!(interner.resolve(best_edit.sym), Some(stems[0].as_str()));
    let top4_edits: Vec<&str> = index
        .suggest(&interner, "item_\u{2000}", 4)
        .into_iter()
        .map(|s| interner.resolve_or_empty(s.sym))
        .collect();
    assert_eq!(top4_edits, stems[..4]);

    // Small `visible` set exercises direct scan across OneEdit + CaseFolded.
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
    assert_eq!(
        index
            .nearest_in_scope(&interner, "a_b_c_d_e_f_g_h_i_j_k_l", &small_vis)
            .map(|s| s.sym),
        Some(target_sym)
    );

    // Large `visible` set (> bucket_count) walks AVL buckets with early-stop.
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
    // Large `visible` set (> bucket_count) over a OneEdit bucket with skips and early-stop.
    for name in &stems[15..] {
        big_vis.insert(interner.get(name).unwrap());
    }
    let big_edit_scoped = index
        .nearest_in_scope(&interner, "item_\u{2000}", &big_vis)
        .unwrap();
    assert_eq!(
        interner.resolve(big_edit_scoped.sym),
        Some(stems[15].as_str())
    );
    let cloned = index.clone();
    assert!(!format!("{cloned:?}").is_empty());
}

#[test]
fn capacity_budget_seen_spill_and_top_matches_heap_work_at_boundaries() {
    // A1-15: exact u32::MAX posting arena boundary & free-slot credit.
    let cap = u32::MAX as usize;
    assert!(checked_node_budget(cap - 10, 0, 4, true)); // needs 2*4+2 = 10 -> total == cap
    assert!(!checked_node_budget(cap - 9, 0, 4, true)); // needs 10 -> cap + 1 > cap
    assert!(checked_node_budget(cap - 9, 1, 4, true)); // 1 free slot reduces net growth to 9
    assert!(checked_node_budget(cap, 10, 4, true)); // fully covered by free list
    assert!(!checked_node_budget(0, 0, cap, true)); // char_len >= u32::MAX rejected
    assert!(!checked_node_budget(0, 0, usize::MAX / 2, true));
    assert!(!checked_node_budget(usize::MAX, 0, 1, false));

    // SeenSyms inline -> HashTable spill + resize (> 64 unique symbols).
    let mut seen = SeenSyms::new();
    for i in 0..80u32 {
        assert!(!seen.contains(SymId(i)));
        assert!(seen.insert(SymId(i)));
        assert!(!seen.insert(SymId(i)));
        assert!(seen.contains(SymId(i)));
    }

    // TopMatches max-heap sift-up / sift-down evictions (both full descent and early break).
    let mut interner = StringInterner::new();
    let mut top = TopMatches::new(5);
    for ch in ['z', 'a', 'y', 'b', 'x', 'm', 'w', 'c', 'd', 'e', 'k', 'f'] {
        let sym = interner.intern(&format!("v_{ch}"));
        top.push(
            &interner,
            Suggestion {
                sym,
                distance: 1,
                kind: MatchKind::OneEdit,
            },
        );
    }
    let best: Vec<&str> = top
        .into_vec(&interner)
        .into_iter()
        .map(|s| interner.resolve_or_empty(s.sym))
        .collect();
    assert_eq!(best, vec!["v_a", "v_b", "v_c", "v_d", "v_e"]);
}

#[test]
fn ordered_buckets_tightens_min_and_max_sym_on_every_removal() {
    use std::collections::BTreeSet;

    let mut interner = StringInterner::new();
    let mut syms = Vec::new();
    // Mix text order vs SymId order to trigger AVL rotations and 0/1/2-child removals.
    let names = [
        "m_00", "a_01", "z_02", "f_03", "q_04", "b_05", "y_06", "k_07", "d_08", "w_09", "c_10",
        "x_11", "h_12", "r_13", "e_14", "t_15",
    ];
    for name in names {
        syms.push(interner.intern(name));
    }
    let key = SpellingKey::folded(4, 0x1234_5678);
    let mut buckets = OrderedBuckets::default();
    let mut live = BTreeSet::new();

    for &sym in &syms {
        buckets.insert(&interner, key, sym);
        live.insert(sym);
        let head = buckets.head(key).unwrap();
        assert_eq!(head.count as usize, live.len());
        assert_eq!(head.min_sym, *live.iter().next().unwrap());
        assert_eq!(head.max_sym, *live.iter().next_back().unwrap());
    }

    // Remove boundaries alternately (min, max, interior, root) until empty.
    let removal_order = [
        syms[0], syms[15], syms[1], syms[14], syms[7], syms[13], syms[2], syms[12], syms[3],
        syms[11], syms[4], syms[10], syms[5], syms[9], syms[6], syms[8],
    ];
    for sym in removal_order {
        buckets.remove(&interner, key, sym);
        live.remove(&sym);
        if live.is_empty() {
            assert!(buckets.head(key).is_none());
        } else {
            let head = buckets.head(key).unwrap();
            assert_eq!(head.count as usize, live.len());
            assert_eq!(head.min_sym, *live.iter().next().unwrap());
            assert_eq!(head.max_sym, *live.iter().next_back().unwrap());
        }
    }
}
