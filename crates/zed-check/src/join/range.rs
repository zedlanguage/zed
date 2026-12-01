//! Static typing for range-algebra join domains (`int[a..b]`, `Range(T)`) and
//! interval overlap joins with static disjointness detection and exact
//! interval-summary extraction (`R3-02b2/join-3reg`).

use zed_diag::DiagDoc;
use zed_domains::{Bound, Interval};
use zed_hash::{ContentAddress, Domain, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeNode, normalize_dnf};

use crate::join::diag::{diag_incompatible_keys, diag_invalid_interval};
use crate::join::domain::{Join3CheckOutcome, Join3Plan, check_binary_join3};
use crate::join::helpers::{check_key_validity, is_empty_sound};
use crate::join::order::propagate_interval_join_order;
use crate::join::policy::{Join3Policy, JoinInput, write_type_id};
use crate::order::SeqOrderFact;

const INTERVAL_OVERLAP_TAG: &str = "zed.join.interval_overlap.v1";

/// Static operand descriptor for an interval overlap join.
#[derive(Clone, Debug)]
pub struct IntervalJoinInput {
    /// Static type of interval lower endpoints `lo`.
    pub lo_ty: TypeId,
    /// Static type of interval upper endpoints `hi`.
    pub hi_ty: TypeId,
    /// Static value type carried by each interval entry.
    pub val_ty: TypeId,
    /// Optional known bounding envelope `[min_lo, max_hi]` over exact integers.
    pub envelope: Option<Interval>,
    /// Static ordering of intervals by start key `lo`.
    pub order: SeqOrderFact,
    /// Source span of the operand expression.
    pub span: Span,
}

impl IntervalJoinInput {
    /// Creates an [`IntervalJoinInput`].
    #[must_use]
    pub const fn new(
        lo_ty: TypeId,
        hi_ty: TypeId,
        val_ty: TypeId,
        envelope: Option<Interval>,
        order: SeqOrderFact,
        span: Span,
    ) -> Self {
        Self {
            lo_ty,
            hi_ty,
            val_ty,
            envelope,
            order,
            span,
        }
    }
}

/// Content-addressed static plan for an interval overlap join.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntervalOverlapPlan {
    /// `true` for half-open `[lo, hi)` semantics; `false` for closed `[lo, hi]`.
    pub half_open: bool,
    /// Unified common endpoint key domain type.
    pub endpoint_ty: TypeId,
    /// Static bounding intersection envelope of overlapping points (when known).
    pub overlap_envelope: Option<Interval>,
    /// Output entry value pair type `(V_a, V_b)`.
    pub pair_val_ty: TypeId,
    /// `true` iff static interval envelopes prove zero pairs can ever overlap.
    pub provably_empty: bool,
    /// Propagated output start-key order fact.
    pub output_order: SeqOrderFact,
    /// Framed BLAKE3-256 digest (`Domain::Cert`).
    pub digest: ContentAddress,
}

impl IntervalOverlapPlan {
    /// Recomputes and verifies [`Self::digest`].
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        hash_interval_plan(self) == self.digest
    }
}

/// Outcome of statically checking an interval overlap join.
#[derive(Clone, Debug)]
pub enum IntervalOverlapOutcome {
    /// Well-typed interval overlap join plan.
    Checked(IntervalOverlapPlan),
    /// Rejected with structured diagnostic.
    Rejected(Box<DiagDoc>),
}

/// Statically checks an interval overlap join between `left` and `right`.
#[must_use]
pub fn check_interval_overlap_join(
    arena: &mut TypeArena,
    interner: &Interner,
    left: &IntervalJoinInput,
    right: &IntervalJoinInput,
    half_open: bool,
    call_span: Span,
) -> IntervalOverlapOutcome {
    let op_name = "intervalOverlapJoin";
    if let Err(diag) = validate_interval_endpoints(arena, interner, op_name, left) {
        return IntervalOverlapOutcome::Rejected(diag);
    }
    if let Err(diag) = validate_interval_endpoints(arena, interner, op_name, right) {
        return IntervalOverlapOutcome::Rejected(diag);
    }
    let left_dom = arena.union([left.lo_ty, left.hi_ty]);
    let right_dom = arena.union([right.lo_ty, right.hi_ty]);
    if left_dom != arena.never
        && right_dom != arena.never
        && !arena
            .carriers(left_dom)
            .intersects(arena.carriers(right_dom))
    {
        return IntervalOverlapOutcome::Rejected(Box::new(diag_incompatible_keys(
            arena,
            interner,
            op_name,
            (left_dom, left.span),
            (right_dom, right.span),
            call_span,
        )));
    }
    let left_env = left
        .envelope
        .clone()
        .or_else(|| infer_int_envelope(arena, left.lo_ty, left.hi_ty));
    let right_env = right
        .envelope
        .clone()
        .or_else(|| infer_int_envelope(arena, right.lo_ty, right.hi_ty));
    let (overlap_envelope, env_disjoint) =
        intersect_envelopes(left_env.as_ref(), right_env.as_ref(), half_open);
    let provably_empty =
        env_disjoint || is_empty_sound(arena, left_dom) || is_empty_sound(arena, right_dom);
    let endpoint_ty = arena.union([left_dom, right_dom]);
    let pair_val_ty = if provably_empty {
        arena.never
    } else {
        arena.tuple([left.val_ty, right.val_ty])
    };
    let output_order = propagate_interval_join_order(&left.order, &right.order, provably_empty);
    let mut plan = IntervalOverlapPlan {
        half_open,
        endpoint_ty,
        overlap_envelope,
        pair_val_ty,
        provably_empty,
        output_order,
        digest: ContentAddress::ZERO,
    };
    plan.digest = hash_interval_plan(&plan);
    IntervalOverlapOutcome::Checked(plan)
}

/// Range-algebra join result enriching a [`Join3Plan`] with exact disjoint
/// integer [`Interval`] decompositions of `L'` and `U'` when keys are integers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RangeAlgebraJoinPlan {
    /// Underlying unified 3-region binary join plan.
    pub join_plan: Join3Plan,
    /// Exact disjoint ascending integer intervals covering `L'` (if integer-keyed).
    pub guarantee_intervals: Option<Vec<Interval>>,
    /// Exact disjoint ascending integer intervals covering `U'` (if integer-keyed).
    pub permission_intervals: Option<Vec<Interval>>,
    /// `true` iff `L' == U'` is a single contiguous integer interval (enables zero-overhead rank array!).
    pub exact_contiguous_range: bool,
}

/// Outcome of checking a range-algebra three-region join.
#[derive(Clone, Debug)]
pub enum RangeAlgebraOutcome {
    /// Well-typed range-algebra join plan.
    Checked(RangeAlgebraJoinPlan),
    /// Rejected with structured diagnostic.
    Rejected(Box<DiagDoc>),
}

/// Checks a binary three-region join and extracts exact integer range-algebra
/// interval decompositions of `L'` and `U'` (`design/04-01 §3.2`).
#[must_use]
pub fn check_range_algebra_join(
    arena: &mut TypeArena,
    interner: &mut Interner,
    left: &JoinInput,
    right: &JoinInput,
    policy: Join3Policy,
    call_span: Span,
) -> RangeAlgebraOutcome {
    let join_plan = match check_binary_join3(arena, interner, left, right, policy, call_span) {
        Join3CheckOutcome::Checked(plan) => plan,
        Join3CheckOutcome::Rejected(diag) => return RangeAlgebraOutcome::Rejected(diag),
    };
    let guarantee_intervals = extract_int_intervals(arena, join_plan.bounds.guarantee);
    let permission_intervals = extract_int_intervals(arena, join_plan.bounds.permission);
    let exact_contiguous_range = matches!(
        (&guarantee_intervals, &permission_intervals),
        (Some(gs), Some(ps)) if gs.len() == 1 && gs == ps
    );
    RangeAlgebraOutcome::Checked(RangeAlgebraJoinPlan {
        join_plan,
        guarantee_intervals,
        permission_intervals,
        exact_contiguous_range,
    })
}

/// Extracts exact canonical disjoint ascending [`Interval`]s when `ty` is a
/// pure integer-interval boolean combination (`Int`, `Union`, `Inter`, `Diff`).
#[must_use]
pub fn extract_int_intervals(arena: &TypeArena, ty: TypeId) -> Option<Vec<Interval>> {
    if is_empty_sound(arena, ty) {
        return Some(Vec::new());
    }
    let dnf = normalize_dnf(arena, ty).ok()?;
    let only_int = !dnf.atoms.cofinite
        && dnf.atoms.bare.is_empty()
        && dnf.atoms.payloads.is_empty()
        && dnf.bool_bits == 0
        && !dnf.unit
        && !dnf.rat
        && !dnf.str_ty
        && !dnf.bytes_ty
        && dnf.f16.is_empty()
        && dnf.bf16.is_empty()
        && dnf.f32.is_empty()
        && dnf.f64.is_empty()
        && dnf.tuples.is_empty()
        && dnf.structs.is_empty()
        && dnf.arrays.is_empty()
        && dnf.sets.is_empty()
        && dnf.maps.is_empty()
        && dnf.ranges.is_empty()
        && dnf.fns.is_empty();
    if !only_int {
        return None;
    }
    match dnf.int {
        zed_types::IntSet::Pure(spans) => {
            Some(spans.into_iter().map(|s| s.to_interval()).collect())
        }
        zed_types::IntSet::General(_) => None,
    }
}

fn validate_interval_endpoints(
    arena: &TypeArena,
    interner: &Interner,
    op_name: &str,
    input: &IntervalJoinInput,
) -> Result<(), Box<DiagDoc>> {
    check_key_validity(arena, interner, op_name, input.lo_ty, input.span)?;
    check_key_validity(arena, interner, op_name, input.hi_ty, input.span)?;
    if input.lo_ty != arena.never
        && input.hi_ty != arena.never
        && !arena
            .carriers(input.lo_ty)
            .intersects(arena.carriers(input.hi_ty))
    {
        return Err(Box::new(diag_invalid_interval(
            arena,
            interner,
            input.lo_ty,
            input.hi_ty,
            input.span,
        )));
    }
    Ok(())
}

fn infer_int_envelope(arena: &TypeArena, lo_ty: TypeId, hi_ty: TypeId) -> Option<Interval> {
    let lo_iv = match arena.get(lo_ty)? {
        TypeNode::Int(dom) => dom.interval().clone(),
        _ => return None,
    };
    let hi_iv = match arena.get(hi_ty)? {
        TypeNode::Int(dom) => dom.interval().clone(),
        _ => return None,
    };
    match (lo_iv, hi_iv) {
        (Interval::Range { lo, .. }, Interval::Range { hi, .. }) => Some(Interval::closed(lo, hi)),
        _ => Some(Interval::Empty),
    }
}

fn intersect_envelopes(
    a: Option<&Interval>,
    b: Option<&Interval>,
    half_open: bool,
) -> (Option<Interval>, bool) {
    let (Some(ia), Some(ib)) = (a, b) else {
        return (None, false);
    };
    if half_open {
        let (Interval::Range { lo: lo_a, hi: hi_a }, Interval::Range { lo: lo_b, hi: hi_b }) =
            (ia, ib)
        else {
            return (Some(Interval::Empty), true);
        };
        let lo = if lo_a >= lo_b {
            lo_a.clone()
        } else {
            lo_b.clone()
        };
        let hi = if hi_a <= hi_b {
            hi_a.clone()
        } else {
            hi_b.clone()
        };
        // Half-open `[lo, hi)` is empty whenever `lo >= hi`.
        let empty = match (&lo, &hi) {
            (Bound::Finite(l), Bound::Finite(h)) => l >= h,
            _ => false,
        };
        if empty {
            (Some(Interval::Empty), true)
        } else {
            let closed_hi = match hi {
                Bound::Finite(h) => Bound::Finite(h.sub(&Int::one())),
                other => other,
            };
            (Some(Interval::closed(lo, closed_hi)), false)
        }
    } else {
        let inter = ia.meet(ib);
        let empty = inter.is_empty();
        (Some(inter), empty)
    }
}

fn write_bound(h: &mut Hasher, b: &Bound) {
    match b {
        Bound::NegInf => h.write_u8(0),
        Bound::Finite(n) => {
            h.write_u8(1);
            h.write_str(&n.to_string());
        }
        Bound::PosInf => h.write_u8(2),
    }
}

fn write_opt_interval(h: &mut Hasher, iv: Option<&Interval>) {
    match iv {
        None => h.write_u8(0),
        Some(Interval::Empty) => h.write_u8(1),
        Some(Interval::Range { lo, hi }) => {
            h.write_u8(2);
            write_bound(h, lo);
            write_bound(h, hi);
        }
    }
}

fn hash_interval_plan(p: &IntervalOverlapPlan) -> ContentAddress {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(INTERVAL_OVERLAP_TAG);
    h.write_u8(u8::from(p.half_open));
    write_type_id(&mut h, p.endpoint_ty);
    write_type_id(&mut h, p.pair_val_ty);
    write_opt_interval(&mut h, p.overlap_envelope.as_ref());
    h.write_u8(u8::from(p.provably_empty));
    h.write_bytes(p.output_order.digest().as_bytes());
    h.finish()
}
