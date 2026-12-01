//! Exhaustive runtime tests for persistent iterative three-region binary joins,
//! 15-form catalog classification, Perceus `rc == 1` reuse, zero-copy subtree
//! sharing, `JoinEntry` absence distinction, canonical `AssertEmpty` priority,
//! `WordOrder`, and OOM budget rollback.

use std::collections::BTreeMap;
use std::error::Error;

use zed_rt::join::{
    Join3Kind, JoinEntry, OwnedJoin3Opts, SameKeyCombine, canonicalize_region_error_by,
    classify_join3, join3_entries, join3_owned, join3_owned_by_budgeted, policy_for_kind,
};
use zed_rt::{
    Join3Policy, JoinRegion, PamBudget, PamError, PamTree, RegionPolicy, RtHeap, SizeOnly, StdOrd,
    Word, WordOrder,
};

type TestResult = Result<(), Box<dyn Error>>;
type EntrySlice<'a> = &'a [(i64, i64)];
type DatasetPair<'a> = (EntrySlice<'a>, EntrySlice<'a>);

fn build_tree(
    entries: &[(i64, i64)],
    budget: &mut Option<&mut PamBudget>,
) -> Result<PamTree<i64, i64>, PamError> {
    PamTree::from_sorted_budgeted(entries.iter().copied(), budget)
}

fn oracle_join3(
    a: &[(i64, i64)],
    b: &[(i64, i64)],
    policy: Join3Policy,
    mode: SameKeyCombine,
) -> Result<Vec<(i64, i64)>, JoinRegion> {
    let ma: BTreeMap<i64, i64> = a.iter().copied().collect();
    let mb: BTreeMap<i64, i64> = b.iter().copied().collect();
    let mut all_keys: Vec<i64> = ma.keys().chain(mb.keys()).copied().collect();
    all_keys.sort_unstable();
    all_keys.dedup();
    if policy.left_only == RegionPolicy::AssertEmpty
        && all_keys
            .iter()
            .any(|k| ma.contains_key(k) && !mb.contains_key(k))
    {
        return Err(JoinRegion::LeftOnly);
    }
    if policy.both == RegionPolicy::AssertEmpty
        && all_keys
            .iter()
            .any(|k| ma.contains_key(k) && mb.contains_key(k))
    {
        return Err(JoinRegion::Both);
    }
    if policy.right_only == RegionPolicy::AssertEmpty
        && all_keys
            .iter()
            .any(|k| !ma.contains_key(k) && mb.contains_key(k))
    {
        return Err(JoinRegion::RightOnly);
    }
    let mut out = Vec::new();
    for k in all_keys {
        match (ma.get(&k), mb.get(&k)) {
            (Some(&va), None) if policy.left_only == RegionPolicy::Keep => out.push((k, va)),
            (None, Some(&vb)) if policy.right_only == RegionPolicy::Keep => out.push((k, vb)),
            (Some(&va), Some(&vb)) if policy.both == RegionPolicy::Keep => {
                let v = match mode {
                    SameKeyCombine::KeepLeft => va,
                    SameKeyCombine::KeepRight => vb,
                    SameKeyCombine::Custom => va + vb,
                };
                out.push((k, v));
            }
            _ => {}
        }
    }
    Ok(out)
}

#[test]
fn all_27_policies_classify_and_match_oracle_across_shapes() -> TestResult {
    let all_pols = [
        RegionPolicy::Keep,
        RegionPolicy::Drop,
        RegionPolicy::AssertEmpty,
    ];
    let mut meaningful = 0usize;
    let mut degenerate = 0usize;
    for l in all_pols {
        for b in all_pols {
            for r in all_pols {
                let p = Join3Policy {
                    left_only: l,
                    both: b,
                    right_only: r,
                };
                let kind = classify_join3(p);
                if kind == Join3Kind::Degenerate {
                    degenerate += 1;
                } else {
                    meaningful += 1;
                    assert_eq!(policy_for_kind(kind), p);
                }
            }
        }
    }
    assert_eq!(meaningful, 15);
    assert_eq!(degenerate, 12);
    assert_eq!(Join3Kind::ALL_MEANINGFUL.len(), 15);
    assert_eq!(
        policy_for_kind(Join3Kind::Degenerate),
        Join3Policy {
            left_only: RegionPolicy::Drop,
            both: RegionPolicy::Drop,
            right_only: RegionPolicy::Drop,
        }
    );

    let datasets: &[DatasetPair<'_>] = &[
        (&[], &[]),
        (&[(1, 10), (3, 30)], &[]),
        (&[], &[(2, 20), (4, 40)]),
        (
            &[(1, 10), (2, 20), (3, 30)],
            &[(1, 100), (2, 200), (3, 300)],
        ),
        (
            &[(1, 1), (2, 2), (5, 5)],
            &[(2, 20), (3, 30), (5, 50), (8, 80)],
        ),
        (&[(1, 1), (3, 3)], &[(2, 2), (4, 4)]),
        (&[(2, 2), (5, 5)], &[(1, 1), (2, 20)]),
    ];

    for &(a_data, b_data) in datasets {
        for &kind in &Join3Kind::ALL_MEANINGFUL {
            let p = policy_for_kind(kind);
            for mode in [
                SameKeyCombine::KeepLeft,
                SameKeyCombine::KeepRight,
                SameKeyCombine::Custom,
            ] {
                let mut budget = PamBudget::new();
                let ta = build_tree(a_data, &mut Some(&mut budget))?;
                let tb = build_tree(b_data, &mut Some(&mut budget))?;
                let mut opts = OwnedJoin3Opts {
                    ord: &StdOrd,
                    policy: p,
                    combine_mode: mode,
                    on_both: &mut |_, va, vb| va + vb,
                };
                let res = join3_owned_by_budgeted(ta, tb, &mut opts, &mut Some(&mut budget));
                let expected = oracle_join3(a_data, b_data, p, mode);
                match (res, expected) {
                    (Ok(tree), Ok(exp)) => {
                        assert_eq!(tree.check_invariants(), Ok(()));
                        let got: Vec<(i64, i64)> = tree.iter().map(|(&k, &v)| (k, v)).collect();
                        assert_eq!(got, exp, "mismatch for {kind:?} {mode:?}");
                        tree.drop_budgeted(&mut budget);
                    }
                    (Err(PamError::RegionNotEmpty { region }), Err(exp_r)) => {
                        assert_eq!(region, exp_r, "error priority mismatch for {kind:?}");
                    }
                    (got, exp) => {
                        assert_eq!(
                            got.is_ok(),
                            exp.is_ok(),
                            "verdict mismatch for {kind:?}: exp={exp:?}"
                        );
                    }
                }
                assert_eq!(budget.stats().live_nodes, 0, "zero leaks on {kind:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn owned_join3_proves_perceus_reuse_and_pointer_identity_fast_paths() -> TestResult {
    let mut budget = PamBudget::new();
    let big: Vec<(i64, i64)> = (0..256).map(|i| (i * 2, i)).collect();
    let small: Vec<(i64, i64)> = (0..16).map(|i| (i * 20 + 1, i * 10)).collect();
    let t_big = build_tree(&big, &mut Some(&mut budget))?;
    let t_small = build_tree(&small, &mut Some(&mut budget))?;
    let mut opts = OwnedJoin3Opts {
        ord: &StdOrd,
        policy: Join3Policy::disjoint_union(),
        combine_mode: SameKeyCombine::KeepLeft,
        on_both: &mut |_, a, _| *a,
    };
    let merged = join3_owned_by_budgeted(t_big, t_small, &mut opts, &mut Some(&mut budget))?;
    assert_eq!(merged.check_invariants(), Ok(()));
    assert_eq!(merged.len(), 272);
    assert!(
        budget.stats().total_reuses > 0,
        "owned join3 must exercise Perceus rc==1 spine reuse"
    );
    merged.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);

    // Pointer-identity O(1) fast paths on identical shared snapshots.
    let base = build_tree(&big, &mut Some(&mut budget))?;
    let (s1, s2) = (base.share()?, base.share()?);
    let allocs_before = budget.stats().total_allocs;
    let mut drop_opts = OwnedJoin3Opts {
        ord: &StdOrd,
        policy: Join3Policy::symmetric_diff(),
        combine_mode: SameKeyCombine::KeepLeft,
        on_both: &mut |_, a, _| *a,
    };
    let empty = join3_owned_by_budgeted(s1, s2, &mut drop_opts, &mut Some(&mut budget))?;
    assert!(empty.is_empty());
    assert_eq!(budget.stats().total_allocs, allocs_before);

    let (s1, s2) = (base.share()?, base.share()?);
    let mut keep_opts = OwnedJoin3Opts {
        ord: &StdOrd,
        policy: Join3Policy::outer_join(),
        combine_mode: SameKeyCombine::KeepLeft,
        on_both: &mut |_, a, _| *a,
    };
    let kept = join3_owned_by_budgeted(s1, s2, &mut keep_opts, &mut Some(&mut budget))?;
    assert_eq!(kept.len(), base.len());
    assert_eq!(budget.stats().total_allocs, allocs_before);
    kept.drop_budgeted(&mut budget);

    let (s1, s2) = (base.share()?, base.share()?);
    let mut ae_opts = OwnedJoin3Opts {
        ord: &StdOrd,
        policy: Join3Policy::disjoint_union(),
        combine_mode: SameKeyCombine::KeepLeft,
        on_both: &mut |_, a, _| *a,
    };
    assert_eq!(
        join3_owned_by_budgeted(s1, s2, &mut ae_opts, &mut Some(&mut budget)).err(),
        Some(PamError::RegionNotEmpty {
            region: JoinRegion::Both
        })
    );

    let (s1, s2) = (base.share()?, base.share()?);
    let mut custom_opts = OwnedJoin3Opts {
        ord: &StdOrd,
        policy: Join3Policy::inner_join(),
        combine_mode: SameKeyCombine::Custom,
        on_both: &mut |_, a, b| a + b,
    };
    let doubled = join3_owned_by_budgeted(s1, s2, &mut custom_opts, &mut Some(&mut budget))?;
    assert_eq!(doubled.lookup(&10), Some(&10));
    doubled.drop_budgeted(&mut budget);
    base.drop_budgeted(&mut budget);
    assert_eq!(budget.stats().live_nodes, 0);
    Ok(())
}

#[test]
fn join3_entries_preserves_stored_none_vs_missing_key_and_supports_word_order() -> TestResult {
    let a: PamTree<i64, Option<i64>, SizeOnly> =
        PamTree::from_sorted([(1, Some(10)), (2, None), (3, Some(30))])?;
    let b: PamTree<i64, Option<&str>, SizeOnly> =
        PamTree::from_sorted([(2, None), (3, Some("ok")), (4, Some("r"))])?;

    let out = join3_entries(&a, &b, Join3Policy::outer_join())?;
    assert_eq!(out.check_invariants(), Ok(()));
    assert_eq!(out.lookup(&1), Some(&JoinEntry::LeftOnly(Some(10))));
    assert_eq!(out.lookup(&2), Some(&JoinEntry::Both(None, None)));
    assert_eq!(out.lookup(&3), Some(&JoinEntry::Both(Some(30), Some("ok"))));
    assert_eq!(out.lookup(&4), Some(&JoinEntry::RightOnly(Some("r"))));

    let x = PamTree::<i64, i64>::from_sorted([(1, 1), (2, 2)])?;
    let y = PamTree::<i64, i64>::from_sorted([(2, 20), (3, 30)])?;
    let merged = join3_owned(
        x,
        y,
        Join3Policy::outer_join(),
        SameKeyCombine::Custom,
        |_, l, r| l + r,
    )?;
    assert_eq!(merged.lookup(&2), Some(&22));

    let ta = PamTree::<i64, i64>::from_sorted([(1, 1), (2, 2)])?;
    let tb = PamTree::<i64, i64>::from_sorted([(2, 20), (3, 30)])?;
    assert_eq!(
        canonicalize_region_error_by(&ta, &tb, &StdOrd, Join3Policy::zip(), JoinRegion::RightOnly),
        Ok(JoinRegion::LeftOnly)
    );
    assert_eq!(
        canonicalize_region_error_by(&ta, &tb, &StdOrd, Join3Policy::zip(), JoinRegion::LeftOnly),
        Ok(JoinRegion::LeftOnly)
    );
    let both_ae = Join3Policy {
        left_only: RegionPolicy::Drop,
        both: RegionPolicy::AssertEmpty,
        right_only: RegionPolicy::AssertEmpty,
    };
    assert_eq!(
        canonicalize_region_error_by(&ta, &tb, &StdOrd, both_ae, JoinRegion::RightOnly),
        Ok(JoinRegion::Both)
    );
    let tc = PamTree::<i64, i64>::from_sorted([(1, 1)])?;
    let td = PamTree::<i64, i64>::from_sorted([(1, 1), (2, 2)])?;
    assert_eq!(
        canonicalize_region_error_by(&tc, &td, &StdOrd, Join3Policy::zip(), JoinRegion::RightOnly),
        Ok(JoinRegion::RightOnly)
    );

    let heap = RtHeap::new();
    #[expect(
        unsafe_code,
        reason = "test constructs WordOrder over immediate scalar Words"
    )]
    // SAFETY: All Word keys inserted into `wa`/`wb` below are immediate `Word::int(...)` scalars.
    let ord = unsafe { WordOrder::new(&heap) };
    let wa = PamTree::<Word, i64>::from_sorted_checked_by(
        &ord,
        [(Word::int(1), 10), (Word::int(3), 30)],
    )?;
    let wb = PamTree::<Word, i64>::from_sorted_checked_by(
        &ord,
        [(Word::int(2), 20), (Word::int(3), 300)],
    )?;
    let mut opts = OwnedJoin3Opts {
        ord: &ord,
        policy: Join3Policy::inner_join(),
        combine_mode: SameKeyCombine::Custom,
        on_both: &mut |_, u, v| u + v,
    };
    let wout = join3_owned_by_budgeted(wa, wb, &mut opts, &mut None)?;
    assert_eq!(wout.lookup_by(&ord, &Word::int(3)), Ok(Some(&330)));
    Ok(())
}

#[test]
fn owned_join3_oom_budget_leaves_zero_leaked_nodes() -> TestResult {
    let mut setup = PamBudget::new();
    let a = build_tree(
        &(0..32).map(|i| (i * 2, i)).collect::<Vec<_>>(),
        &mut Some(&mut setup),
    )?;
    let b = build_tree(
        &(0..32).map(|i| (i * 2 + 1, i)).collect::<Vec<_>>(),
        &mut Some(&mut setup),
    )?;
    let mut tight = PamBudget::with_limit(256);
    let (a2, b2) = (a.share()?, b.share()?);
    let mut opts = OwnedJoin3Opts {
        ord: &StdOrd,
        policy: Join3Policy::outer_join(),
        combine_mode: SameKeyCombine::KeepLeft,
        on_both: &mut |_, l, _| *l,
    };
    let res = join3_owned_by_budgeted(a2, b2, &mut opts, &mut Some(&mut tight));
    assert!(matches!(res, Err(PamError::OutOfMemory { .. })));
    assert_eq!(tight.stats().live_nodes, 0);
    a.drop_budgeted(&mut setup);
    b.drop_budgeted(&mut setup);
    assert_eq!(setup.stats().live_nodes, 0);
    Ok(())
}
