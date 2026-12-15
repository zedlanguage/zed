//! White-box unit tests for [`super::ValArena`], [`super::RtMemoTable`],
//! and iterative [`Drop`] on [`crate::user_grammar_rt::RtGrammarVal`].

#![forbid(unsafe_code)]

use crate::user_grammar_rt::RtGrammarVal;

use super::{ACTIVE_GEN, IMMORTAL_GEN, LazyVal, MatchRes, MemoEntry, RtMemoTable, ValArena};

#[test]
fn val_arena_interning_sorting_dedup_and_iterative_materialization() {
    let lv_none = LazyVal::NoneAtom;
    let lv_copy = lv_none;
    let lv_span = LazyVal::Span { start: 0, end: 5 };
    assert_eq!(lv_copy, LazyVal::NoneAtom);
    assert_ne!(lv_none, lv_span);
    assert!(!format!("{lv_span:?}").is_empty());

    let mr = MatchRes {
        end: 5,
        val: lv_span,
        fields_id: None,
    };
    let me = MemoEntry::Done(Some(mr));
    assert!(!format!("{mr:?} {me:?}").is_empty());

    let mut arena = ValArena::with_capacity(0);
    let _arena_large = ValArena::with_capacity(128);
    assert_eq!(arena.intern_fields(Vec::new()), None);

    let f_single = arena.intern_single_field(20, lv_span);
    assert_eq!(f_single, Some(0));

    let lv_oob = LazyVal::Span {
        start: 99,
        end: 150,
    };
    let list_id = arena.push_list(vec![lv_none, lv_span, lv_oob]);
    assert_eq!(list_id, 0);

    let f_multi = arena.intern_fields(vec![
        (30, LazyVal::List(list_id)),
        (10, lv_none),
        (20, LazyVal::Span { start: 6, end: 11 }),
        (10, lv_span),
    ]);
    let mut collected = Vec::new();
    arena.append_fields_into(None, &mut collected);
    arena.append_fields_into(Some(999), &mut collected);
    assert!(collected.is_empty());
    arena.append_fields_into(f_single, &mut collected);
    assert_eq!(collected.len(), 1);

    // `build_sorted_record(None)` produces an empty record; `Some(f_multi)` sorts & deduplicates.
    let empty_rec = arena.build_sorted_record(None);
    assert_eq!(
        arena.materialize("hello world", LazyVal::Record(empty_rec)),
        RtGrammarVal::Record(Vec::new())
    );

    let sorted_rec = arena.build_sorted_record(f_multi);
    let outer_list = arena.push_list(vec![LazyVal::Record(sorted_rec), LazyVal::NoneAtom]);
    let mat = arena.materialize("hello world", LazyVal::List(outer_list));
    assert_eq!(
        mat,
        RtGrammarVal::List(vec![
            RtGrammarVal::Record(vec![
                (10, RtGrammarVal::NoneAtom),
                (20, RtGrammarVal::Str("world".to_owned())),
                (
                    30,
                    RtGrammarVal::List(vec![
                        RtGrammarVal::NoneAtom,
                        RtGrammarVal::Str("hello".to_owned()),
                        RtGrammarVal::Str(String::new()),
                    ]),
                ),
            ]),
            RtGrammarVal::NoneAtom,
        ])
    );
}

#[test]
fn memo_table_collisions_lr_generations_wraparound_and_grow_eviction() {
    let mut tbl = RtMemoTable::new(4);
    assert_eq!(tbl.slots.len(), 64);
    assert_eq!(tbl.mask, 63);
    assert!(tbl.get(0, 0).is_none());
    assert!(tbl.get(0, 99).is_none());

    // Out-of-bounds `bump_lr_gen` is a safe no-op; `ACTIVE_GEN - 1` wraps back to `0`.
    tbl.bump_lr_gen(99);
    tbl.lr_gen[1] = ACTIVE_GEN - 1;
    tbl.bump_lr_gen(1);
    assert_eq!(tbl.lr_gen[1], 0);
    tbl.bump_lr_gen(1);
    assert_eq!(tbl.lr_gen[1], 1);

    // Deterministically find 3 distinct rule IDs that collide at `(hash_key(r, 0) & 63)`.
    let target_bucket = RtMemoTable::hash_key(1, 0) & tbl.mask;
    let mut colliding = vec![1u32];
    let mut cand = 2u32;
    while colliding.len() < 3 {
        if (RtMemoTable::hash_key(cand, 0) & tbl.mask) == target_bucket {
            colliding.push(cand);
        }
        cand += 1;
    }

    let done_none = MemoEntry::Done(None);
    let done_some = MemoEntry::Done(Some(MatchRes {
        end: 2,
        val: LazyVal::NoneAtom,
        fields_id: None,
    }));

    // Insert colliding keys (immortal, active, and LR) plus in-place slot overwrite.
    tbl.insert(colliding[0], 0, false, done_none);
    tbl.insert_active(colliding[1], 0, MemoEntry::Active);
    tbl.insert(colliding[2], 0, true, done_some);
    // Overwrite existing LR slot in place after linear probing past `colliding[0]` & `[1]`.
    tbl.insert(colliding[2], 0, true, done_none);
    // Out-of-bounds `pos` with `is_lr = true` defaults `gen_tag` to `0`.
    tbl.insert(7, 99, true, done_none);
    assert!(matches!(tbl.get(7, 99), Some(MemoEntry::Done(None))));

    assert!(matches!(
        tbl.get(colliding[0], 0),
        Some(MemoEntry::Done(None))
    ));
    assert!(matches!(tbl.get(colliding[1], 0), Some(MemoEntry::Active)));
    assert!(matches!(
        tbl.get(colliding[2], 0),
        Some(MemoEntry::Done(None))
    ));

    // Bumping LR generation at pos 0 invalidates `colliding[2]` while preserving immortal & active!
    tbl.bump_lr_gen(0);
    assert!(matches!(
        tbl.get(colliding[0], 0),
        Some(MemoEntry::Done(None))
    ));
    assert!(matches!(tbl.get(colliding[1], 0), Some(MemoEntry::Active)));
    assert!(tbl.get(colliding[2], 0).is_none());

    // Insert a fresh valid LR entry at the new generation for pos 2 so `grow()` sees all 4 states:
    // IMMORTAL_GEN (`colliding[0]`), ACTIVE_GEN (`colliding[1]`), stale LR (`colliding[2]`),
    // and valid current LR (`rule 500, pos 2`).
    tbl.bump_lr_gen(2);
    tbl.insert(500, 2, true, done_some);

    // Fill up to exact 70% threshold (`(44 + 1) * 10 = 450 >= 64 * 7 = 448`) and trigger `grow()`
    // via `insert_active`!
    let mut fill_rule = 1_000u32;
    while (tbl.occupied + 1) * 10 < tbl.slots.len() * 7 {
        tbl.insert(fill_rule, 3, false, done_none);
        fill_rule += 1;
    }
    assert_eq!(tbl.slots.len(), 64);
    tbl.insert_active(9_999, 1, MemoEntry::Active);
    assert_eq!(tbl.slots.len(), 128);
    // Stale `colliding[2]` was evicted during `grow()`; immortal, active, and valid LR survived!
    assert!(tbl.get(colliding[2], 0).is_none());
    assert!(tbl.get(colliding[0], 0).is_some());
    assert!(tbl.get(colliding[1], 0).is_some());
    assert!(tbl.get(500, 2).is_some());
    assert!(tbl.get(9_999, 1).is_some());

    // Also trigger `grow()` via `insert()` from 128 -> 256.
    while (tbl.occupied + 1) * 10 < tbl.slots.len() * 7 {
        tbl.insert(fill_rule, 4, false, done_none);
        fill_rule += 1;
    }
    tbl.insert(fill_rule, 4, false, done_none);
    assert_eq!(tbl.slots.len(), 256);
    assert_eq!(IMMORTAL_GEN, u32::MAX);
}

#[test]
fn rt_grammar_val_iterative_drop_handles_mixed_nested_lists_and_records() {
    // Non-nested scalar and empty container fast-return paths.
    drop(RtGrammarVal::NoneAtom);
    drop(RtGrammarVal::Bool(true));
    drop(RtGrammarVal::Int(42));
    drop(RtGrammarVal::F64(1.5));
    drop(RtGrammarVal::Str("leaf".to_owned()));
    drop(RtGrammarVal::Bytes(vec![1, 2, 3]));
    drop(RtGrammarVal::List(Vec::new()));
    drop(RtGrammarVal::Record(Vec::new()));

    // Deeply nested alternating `List` and `Record` tree mixed with scalar/empty leaves.
    let mut cur = RtGrammarVal::List(vec![
        RtGrammarVal::Str("base".to_owned()),
        RtGrammarVal::List(Vec::new()),
        RtGrammarVal::Record(Vec::new()),
    ]);
    for depth in 0..256u32 {
        if depth % 2 == 0 {
            cur = RtGrammarVal::List(vec![RtGrammarVal::Int(i64::from(depth)), cur]);
        } else {
            cur = RtGrammarVal::Record(vec![(1, RtGrammarVal::Bytes(vec![depth as u8])), (2, cur)]);
        }
    }
    drop(cur);
}
