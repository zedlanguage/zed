//! Static [`OrderRelation`] / [`SeqOrderFact`] preservation rules for ordered
//! binary three-region joins, n-way joins, structural `diff`, and interval
//! overlap joins (`R3-02b2/join-3reg`).

use crate::join::policy::{DiffMode, Join3Policy, NWayJoinKind, RegionPolicy};
use crate::order::{OrderDir, OrderKeyId, OrderRelation, SeqOrderFact};

/// Propagates [`SeqOrderFact`] across a binary three-region join.
///
/// - When `keyed_unique` is `true` (keyed PAM/Map morphism with distinct keys),
///   ordered output preserves strictness (`strict == true`) along the join key.
/// - When `output_trivial` is `true` (`U'` statically has `<= 1` inhabitant),
///   the output refines to [`SeqOrderFact::Trivial`].
#[must_use]
pub fn propagate_binary_join_order(
    policy: Join3Policy,
    order_a: &SeqOrderFact,
    order_b: &SeqOrderFact,
    output_trivial: bool,
    keyed_unique: bool,
) -> SeqOrderFact {
    if output_trivial {
        return SeqOrderFact::Trivial;
    }
    let keep_l = policy.left_only == RegionPolicy::Keep;
    let keep_b = policy.both == RegionPolicy::Keep;
    let keep_r = policy.right_only == RegionPolicy::Keep;
    let raw = match (keep_l, keep_b, keep_r) {
        (false, false, false) => SeqOrderFact::Trivial,
        (true, false, false) => order_a.preserve_subsequence(),
        (false, false, true) => order_b.preserve_subsequence(),
        (true, true, false) => propagate_one_sided_keep(order_a, order_b, keyed_unique),
        (false, true, true) => propagate_one_sided_keep(order_b, order_a, keyed_unique),
        (false, true, false) => propagate_intersection_order(order_a, order_b, keyed_unique),
        (true, _, true) => propagate_union_order(order_a, order_b, keyed_unique),
    };
    raw.refine_trivial(output_trivial)
}

/// Propagates [`SeqOrderFact`] across an n-way relational join.
#[must_use]
pub fn propagate_nway_join_order(
    kind: NWayJoinKind,
    orders: &[SeqOrderFact],
    output_trivial: bool,
    keyed_unique: bool,
) -> SeqOrderFact {
    if output_trivial || orders.is_empty() {
        return SeqOrderFact::Trivial;
    }
    let raw = match kind {
        NWayJoinKind::LeftOuter => {
            let mut acc = orders[0].clone();
            for other in &orders[1..] {
                acc = propagate_one_sided_keep(&acc, other, keyed_unique);
            }
            acc
        }
        NWayJoinKind::Inner | NWayJoinKind::Zip => {
            let mut acc = orders[0].clone();
            for other in &orders[1..] {
                acc = propagate_intersection_order(&acc, other, keyed_unique);
            }
            acc
        }
        NWayJoinKind::FullOuter | NWayJoinKind::DisjointUnion => {
            let mut acc = orders[0].clone();
            for other in &orders[1..] {
                acc = propagate_union_order(&acc, other, keyed_unique);
            }
            acc
        }
    };
    raw.refine_trivial(output_trivial)
}

/// Propagates [`SeqOrderFact`] across a structural `diff` operation.
#[must_use]
pub fn propagate_diff_order(
    mode: DiffMode,
    order_old: &SeqOrderFact,
    order_new: &SeqOrderFact,
    output_trivial: bool,
    keyed_unique: bool,
) -> SeqOrderFact {
    if output_trivial {
        return SeqOrderFact::Trivial;
    }
    let raw = match mode {
        DiffMode::LeftOnly => order_old.preserve_subsequence(),
        DiffMode::RightOnly | DiffMode::AddedOrChanged => order_new.preserve_subsequence(),
        DiffMode::Symmetric => propagate_union_order(order_old, order_new, keyed_unique),
    };
    raw.refine_trivial(output_trivial)
}

/// Propagates [`SeqOrderFact`] across an interval overlap join.
///
/// Output pairs are ordered lexicographically by `(left_key, right_key)`, so
/// whenever both inputs are ascending on interval start (`lo`), the output
/// preserves non-strict ascending start-key order (non-strict because one left
/// interval can overlap multiple right intervals).
#[must_use]
pub fn propagate_interval_join_order(
    order_a: &SeqOrderFact,
    order_b: &SeqOrderFact,
    output_trivial: bool,
) -> SeqOrderFact {
    if output_trivial {
        return SeqOrderFact::Trivial;
    }
    match (order_a, order_b) {
        (SeqOrderFact::Trivial, SeqOrderFact::Trivial) => SeqOrderFact::Trivial,
        (SeqOrderFact::Trivial, SeqOrderFact::Ordered(b)) if b.dir == OrderDir::Asc => {
            SeqOrderFact::Ordered(OrderRelation::new(
                b.key_id.clone(),
                OrderDir::Asc,
                false,
                b.stable,
            ))
        }
        (SeqOrderFact::Ordered(a), SeqOrderFact::Trivial) if a.dir == OrderDir::Asc => {
            SeqOrderFact::Ordered(OrderRelation::new(
                a.key_id.clone(),
                OrderDir::Asc,
                a.strict,
                a.stable,
            ))
        }
        (SeqOrderFact::Ordered(a), SeqOrderFact::Ordered(b))
            if a.key_id == b.key_id && a.dir == OrderDir::Asc && b.dir == OrderDir::Asc =>
        {
            SeqOrderFact::Ordered(OrderRelation::new(
                a.key_id.clone(),
                OrderDir::Asc,
                false,
                a.stable && b.stable,
            ))
        }
        _ => SeqOrderFact::Unknown,
    }
}

/// Canonical PAM keyed order fact: strictly ascending along `key_id`.
#[must_use]
pub fn canonical_keyed_order(key_id: OrderKeyId, output_trivial: bool) -> SeqOrderFact {
    if output_trivial {
        SeqOrderFact::Trivial
    } else {
        SeqOrderFact::Ordered(OrderRelation::strict_asc(key_id))
    }
}

fn propagate_one_sided_keep(
    primary: &SeqOrderFact,
    secondary: &SeqOrderFact,
    keyed_unique: bool,
) -> SeqOrderFact {
    match primary {
        SeqOrderFact::Trivial => {
            if keyed_unique
                || matches!(
                    secondary,
                    SeqOrderFact::Trivial
                        | SeqOrderFact::Ordered(OrderRelation { strict: true, .. })
                )
            {
                SeqOrderFact::Trivial
            } else if let SeqOrderFact::Ordered(rel_s) = secondary {
                SeqOrderFact::Ordered(OrderRelation::new(
                    rel_s.key_id.clone(),
                    rel_s.dir,
                    false,
                    rel_s.stable,
                ))
            } else {
                SeqOrderFact::Unknown
            }
        }
        SeqOrderFact::Unknown => SeqOrderFact::Unknown,
        SeqOrderFact::Ordered(rel_p) => {
            let strict = if keyed_unique {
                rel_p.strict
            } else {
                rel_p.strict
                    && matches!(
                        secondary,
                        SeqOrderFact::Trivial
                            | SeqOrderFact::Ordered(OrderRelation { strict: true, .. })
                    )
            };
            SeqOrderFact::Ordered(OrderRelation::new(
                rel_p.key_id.clone(),
                rel_p.dir,
                strict,
                rel_p.stable,
            ))
        }
    }
}

fn propagate_intersection_order(
    order_a: &SeqOrderFact,
    order_b: &SeqOrderFact,
    keyed_unique: bool,
) -> SeqOrderFact {
    match (order_a, order_b) {
        (SeqOrderFact::Trivial, _) | (_, SeqOrderFact::Trivial) => {
            if keyed_unique {
                SeqOrderFact::Trivial
            } else {
                order_a.join(order_b)
            }
        }
        (SeqOrderFact::Ordered(a), SeqOrderFact::Ordered(b))
            if a.key_id == b.key_id && a.dir == b.dir =>
        {
            SeqOrderFact::Ordered(OrderRelation::new(
                a.key_id.clone(),
                a.dir,
                if keyed_unique {
                    a.strict || b.strict
                } else {
                    a.strict && b.strict
                },
                a.stable && b.stable,
            ))
        }
        _ => SeqOrderFact::Unknown,
    }
}

fn propagate_union_order(
    order_a: &SeqOrderFact,
    order_b: &SeqOrderFact,
    keyed_unique: bool,
) -> SeqOrderFact {
    match (order_a, order_b) {
        (SeqOrderFact::Trivial, other) | (other, SeqOrderFact::Trivial) => match other {
            SeqOrderFact::Trivial | SeqOrderFact::Unknown => SeqOrderFact::Unknown,
            SeqOrderFact::Ordered(r) => SeqOrderFact::Ordered(OrderRelation::new(
                r.key_id.clone(),
                r.dir,
                keyed_unique && r.strict,
                r.stable,
            )),
        },
        (SeqOrderFact::Ordered(a), SeqOrderFact::Ordered(b))
            if a.key_id == b.key_id && a.dir == b.dir =>
        {
            SeqOrderFact::Ordered(OrderRelation::new(
                a.key_id.clone(),
                a.dir,
                keyed_unique && a.strict && b.strict,
                a.stable && b.stable,
            ))
        }
        _ => SeqOrderFact::Unknown,
    }
}
