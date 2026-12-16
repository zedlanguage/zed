//! Foundation soundness & UTF-8 edge-case audit tests for `zed-intern`.

use zed_intern::{StringInterner, SymId, SymMap, SymSet, matches_folded, osa_distance_le_one};

#[test]
fn interner_deterministic_ids_empty_utf8_and_long_strings() {
    let mut a = StringInterner::new();
    let mut b = StringInterner::new();

    let long_utf8 = "λ_".repeat(2_048); // > 6 KiB multi-byte UTF-8
    let samples = [
        "",
        "x",
        "café",
        "日本語_識別子",
        "🦀🔥✨",
        "e\u{0301}",
        long_utf8.as_str(),
    ];

    for (expected_idx, &s) in samples.iter().enumerate() {
        let id_a = a.intern(s);
        let id_b = b.intern(s);
        assert_eq!(id_a, id_b);
        assert_eq!(id_a.index(), expected_idx);
        assert_eq!(a.resolve(id_a), Some(s));
        assert_eq!(a.get(s), Some(id_a));
        // Re-interning is idempotent.
        assert_eq!(a.intern(s), id_a);
    }
    assert_eq!(a.len(), samples.len());
    assert_eq!(a.resolve(SymId(u32::MAX)), None);
    assert_eq!(a.get("never_interned"), None);
}

#[test]
fn sym_set_word_boundaries_and_sym_map_reinsert_determinism() {
    let mut set = SymSet::new();
    let ids = [
        SymId(0),
        SymId(63),
        SymId(64),
        SymId(127),
        SymId(128),
        SymId(191),
        SymId(192),
    ];
    for &id in &ids {
        assert!(set.insert(id));
        assert!(set.contains(id));
    }
    assert_eq!(set.iter().collect::<Vec<_>>(), ids);
    assert!(set.remove(SymId(63)));
    assert!(set.remove(SymId(64)));
    assert!(!set.contains(SymId(63)));
    assert!(!set.contains(SymId(64)));
    assert_eq!(set.len(), ids.len() - 2);

    let mut map: SymMap<String> = SymMap::new();
    for &id in &ids {
        assert_eq!(map.insert(id, format!("s{}", id.raw())), None);
    }
    assert_eq!(map.remove(SymId(64)), Some("s64".to_owned()));
    assert_eq!(
        map.get_or_insert_with(SymId(64), || "reborn".to_owned()),
        "reborn"
    );
    assert_eq!(map.len(), ids.len());
    assert_eq!(map.keys().collect::<Vec<_>>(), ids);
}

#[test]
fn osa_distance_and_folded_matching_handle_unicode_boundaries() {
    assert_eq!(osa_distance_le_one("🦀a", "a🦀"), Some(1));
    assert_eq!(osa_distance_le_one("日本語", "日本"), Some(1));
    assert_eq!(osa_distance_le_one("日本語", "日語本"), Some(1));
    assert_eq!(osa_distance_le_one("日本語", "語本日"), None);
    assert!(matches_folded("Alpha_Beta", "alphabeta"));
    assert!(matches_folded("Straße", "straße"));
    assert!(!matches_folded("a", "b"));
}
