//! Static sort-pruning discharge (`ElideNoOp` / `ReverseOnly` / `StableSort`)
//! with deterministic witness rationales and framed BLAKE3 digests (`R3-02b2`).

use zed_hash::{ContentAddress, Domain, Hasher};

use crate::order::lattice::{
    OrderDir, OrderKeyId, OrderRelation, SeqOrderFact, write_order_fact, write_order_key,
};
use crate::order::mono_alg::Monotonicity;

const SORT_PLAN_TAG: &str = "zed.order.sort_pruning.v1";

/// Static sort-pruning decision discharged for `xs.sort(...)` / `xs.sortBy(...)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SortPruningDecision {
    /// Input is already compatibly ordered (or length `<= 1`): elide sort to `O(1)` no-op.
    ElideNoOp,
    /// Input is strictly oppositely ordered (or stability not required): lower to `O(n)` reverse.
    ReverseOnly,
    /// Full deterministic stable sort is required.
    StableSort,
}

impl SortPruningDecision {
    pub(crate) const fn hash_tag(self) -> u8 {
        match self {
            Self::ElideNoOp => 1,
            Self::ReverseOnly => 2,
            Self::StableSort => 3,
        }
    }
}

/// Parameters describing a sort operation to discharge against a known [`SeqOrderFact`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SortRequest {
    /// Requested canonical sort key.
    pub key_id: OrderKeyId,
    /// Requested ordering direction (`Asc` or `Desc`).
    pub dir: OrderDir,
    /// Whether Zed's Sort Stability Theorem (preserving equal-key relative order) is required.
    pub require_stable: bool,
    /// Optional monotone derivation of `key_id` from an underlying key.
    pub derived_from: Option<(OrderKeyId, Monotonicity)>,
}

impl SortRequest {
    /// Builds a standard stable sort request (`require_stable = true`).
    #[must_use]
    pub const fn stable(key_id: OrderKeyId, dir: OrderDir) -> Self {
        Self {
            key_id,
            dir,
            require_stable: true,
            derived_from: None,
        }
    }

    /// Attaches a monotonicity derivation witness for `key_id`.
    #[must_use]
    pub fn with_derivation(mut self, base_key: OrderKeyId, mono: Monotonicity) -> Self {
        self.derived_from = Some((base_key, mono));
        self
    }

    /// Overrides whether equal-key stability must be preserved.
    #[must_use]
    pub const fn with_require_stable(mut self, require_stable: bool) -> Self {
        self.require_stable = require_stable;
        self
    }
}

/// Content-addressed static sort-pruning plan with deterministic witness rationale.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SortPruningPlan {
    /// Discharged execution strategy (`ElideNoOp`, `ReverseOnly`, or `StableSort`).
    pub decision: SortPruningDecision,
    /// Input order fact observed before the sort.
    pub input_order: SeqOrderFact,
    /// Output order fact guaranteed after the sort.
    pub output_order: SeqOrderFact,
    /// Canonical sort key requested.
    pub requested_key: OrderKeyId,
    /// Sort direction requested.
    pub requested_dir: OrderDir,
    /// Whether equal-key stability was required.
    pub require_stable: bool,
    /// Optional monotonicity witness used in the discharge.
    pub monotonicity_witness: Option<Monotonicity>,
    /// Deterministic witness rationale explaining the decision.
    pub rationale: String,
    /// Framed BLAKE3-256 plan digest (`Domain::Cert`).
    pub digest: ContentAddress,
}

impl SortPruningPlan {
    /// Recomputes and verifies [`Self::digest`] against all semantic fields.
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        hash_sort_plan(
            self.decision,
            &self.input_order,
            &self.output_order,
            &self.requested_key,
            self.requested_dir,
            self.require_stable,
            self.monotonicity_witness,
        ) == self.digest
    }
}

/// Builds a sound `StableSort` plan when the sort key callback or callback
/// expression carries failure atoms and therefore must execute rather than
/// eliding or reversing without key evaluation.
pub(crate) fn force_stable_sort_plan(
    input_order: &SeqOrderFact,
    req: &SortRequest,
    rationale: impl Into<String>,
) -> SortPruningPlan {
    let decision = SortPruningDecision::StableSort;
    let output_order = if input_order.is_trivial() {
        SeqOrderFact::Trivial
    } else {
        SeqOrderFact::Ordered(OrderRelation::new(req.key_id.clone(), req.dir, false, true))
    };
    let digest = hash_sort_plan(
        decision,
        input_order,
        &output_order,
        &req.key_id,
        req.dir,
        req.require_stable,
        None,
    );
    SortPruningPlan {
        decision,
        input_order: input_order.clone(),
        output_order,
        requested_key: req.key_id.clone(),
        requested_dir: req.dir,
        require_stable: req.require_stable,
        monotonicity_witness: None,
        rationale: rationale.into(),
        digest,
    }
}

/// Builds a sound `StableSort` plan whose output order is `Unknown` (or `Trivial`
/// when `input_order` is trivial) when a 2-arg callback may depend on pre-sort
/// positions/keys and therefore cannot establish a reusable sequence order.
pub(crate) fn force_stable_sort_unknown_order(
    input_order: &SeqOrderFact,
    req: &SortRequest,
    rationale: impl Into<String>,
) -> SortPruningPlan {
    let decision = SortPruningDecision::StableSort;
    let output_order = if input_order.is_trivial() {
        SeqOrderFact::Trivial
    } else {
        SeqOrderFact::Unknown
    };
    let digest = hash_sort_plan(
        decision,
        input_order,
        &output_order,
        &req.key_id,
        req.dir,
        req.require_stable,
        None,
    );
    SortPruningPlan {
        decision,
        input_order: input_order.clone(),
        output_order,
        requested_key: req.key_id.clone(),
        requested_dir: req.dir,
        require_stable: req.require_stable,
        monotonicity_witness: None,
        rationale: rationale.into(),
        digest,
    }
}

/// Discharges static sort pruning for `req` given `input_order`.
#[must_use]
pub fn discharge_sort_pruning(input_order: &SeqOrderFact, req: &SortRequest) -> SortPruningPlan {
    let (decision, output_order, mono_witness, rationale) = match input_order {
        SeqOrderFact::Trivial => (
            SortPruningDecision::ElideNoOp,
            SeqOrderFact::Trivial,
            None,
            "input has static length <= 1; sort elided to O(1) no-op".to_owned(),
        ),
        _ if matches!(req.derived_from, Some((_, Monotonicity::Constant))) => {
            let out =
                SeqOrderFact::Ordered(OrderRelation::new(req.key_id.clone(), req.dir, false, true));
            (
                SortPruningDecision::ElideNoOp,
                out,
                Some(Monotonicity::Constant),
                format!(
                    "constant sort key `{}` places all elements in one tie class; stable sort elided to O(1) no-op",
                    req.key_id.canonical
                ),
            )
        }
        SeqOrderFact::Ordered(rel) => discharge_ordered_sort(rel, req),
        SeqOrderFact::Unknown => (
            SortPruningDecision::StableSort,
            SeqOrderFact::Ordered(OrderRelation::new(req.key_id.clone(), req.dir, false, true)),
            None,
            format!(
                "input order is unknown; executing deterministic stable {} sort by `{}`",
                req.dir.as_str(),
                req.key_id.canonical
            ),
        ),
    };

    let digest = hash_sort_plan(
        decision,
        input_order,
        &output_order,
        &req.key_id,
        req.dir,
        req.require_stable,
        mono_witness,
    );
    SortPruningPlan {
        decision,
        input_order: input_order.clone(),
        output_order,
        requested_key: req.key_id.clone(),
        requested_dir: req.dir,
        require_stable: req.require_stable,
        monotonicity_witness: mono_witness,
        rationale,
        digest,
    }
}

fn discharge_ordered_sort(
    rel: &OrderRelation,
    req: &SortRequest,
) -> (
    SortPruningDecision,
    SeqOrderFact,
    Option<Monotonicity>,
    String,
) {
    let Some((eff_dir, eff_strict, mono_w)) = resolve_effective_sort_order(rel, req) else {
        let out =
            SeqOrderFact::Ordered(OrderRelation::new(req.key_id.clone(), req.dir, false, true));
        let reason = format!(
            "input order (`{}`) does not match requested sort key `{}`; executing stable {} sort",
            rel.describe(),
            req.key_id.canonical,
            req.dir.as_str(),
        );
        return (SortPruningDecision::StableSort, out, None, reason);
    };

    if eff_dir == req.dir {
        let out = if rel.key_id == req.key_id {
            SeqOrderFact::Ordered(rel.clone())
        } else {
            SeqOrderFact::Ordered(OrderRelation::new(
                req.key_id.clone(),
                req.dir,
                eff_strict,
                rel.stable,
            ))
        };
        let reason = format!(
            "input is already {} under `{}` (from `{}`); redundant sort elided to O(1) no-op",
            req.dir.as_str(),
            req.key_id.canonical,
            rel.describe(),
        );
        return (SortPruningDecision::ElideNoOp, out, mono_w, reason);
    }

    discharge_opposite_sort(req, eff_dir, eff_strict, mono_w)
}

fn discharge_opposite_sort(
    req: &SortRequest,
    eff_dir: OrderDir,
    eff_strict: bool,
    mono_w: Option<Monotonicity>,
) -> (
    SortPruningDecision,
    SeqOrderFact,
    Option<Monotonicity>,
    String,
) {
    if eff_strict || !req.require_stable {
        let out = SeqOrderFact::Ordered(OrderRelation::new(
            req.key_id.clone(),
            req.dir,
            eff_strict,
            eff_strict,
        ));
        let reason = if eff_strict {
            format!(
                "input is strictly {} under `{}` (no equal-key ties); sort discharged to O(n) reverse",
                eff_dir.as_str(),
                req.key_id.canonical,
            )
        } else {
            format!(
                "input is {} under `{}` and stability is not required; sort discharged to O(n) reverse",
                eff_dir.as_str(),
                req.key_id.canonical,
            )
        };
        return (SortPruningDecision::ReverseOnly, out, mono_w, reason);
    }

    let out = SeqOrderFact::Ordered(OrderRelation::new(req.key_id.clone(), req.dir, false, true));
    let reason = format!(
        "input is non-strictly {} under `{}`; reversing would invert equal-key ties, so stable {} sort is required",
        eff_dir.as_str(),
        req.key_id.canonical,
        req.dir.as_str(),
    );
    (SortPruningDecision::StableSort, out, mono_w, reason)
}

fn resolve_effective_sort_order(
    rel: &OrderRelation,
    req: &SortRequest,
) -> Option<(OrderDir, bool, Option<Monotonicity>)> {
    if rel.key_id == req.key_id {
        return Some((rel.dir, rel.strict, None));
    }
    let (base_key, mono) = req.derived_from.as_ref()?;
    if *base_key != rel.key_id {
        return None;
    }
    match mono {
        Monotonicity::StrictIncreasing => Some((rel.dir, rel.strict, Some(*mono))),
        Monotonicity::WeakIncreasing => Some((rel.dir, false, Some(*mono))),
        Monotonicity::StrictDecreasing => Some((rel.dir.flip(), rel.strict, Some(*mono))),
        Monotonicity::WeakDecreasing => Some((rel.dir.flip(), false, Some(*mono))),
        Monotonicity::Constant | Monotonicity::NonMonotone => None,
    }
}

fn hash_sort_plan(
    decision: SortPruningDecision,
    input: &SeqOrderFact,
    output: &SeqOrderFact,
    req_key: &OrderKeyId,
    req_dir: OrderDir,
    require_stable: bool,
    mono: Option<Monotonicity>,
) -> ContentAddress {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(SORT_PLAN_TAG);
    h.write_u8(decision.hash_tag());
    write_order_fact(&mut h, input);
    write_order_fact(&mut h, output);
    write_order_key(&mut h, req_key);
    h.write_u8(req_dir.hash_tag());
    h.write_u8(u8::from(require_stable));
    h.write_u8(mono.map_or(0, Monotonicity::hash_tag));
    h.finish()
}
