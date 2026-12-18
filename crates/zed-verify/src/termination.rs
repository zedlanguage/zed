//! Independent tiny-TCB termination, BKN07 lexicographic ranking, linear
//! measure, loop/combinator, and `@preallocated` static-memory obligation
//! verifier (`design/05-02 §4.1–§4.4`, `R4-02a/term-verify`).
//!
//! Depends ONLY on Layer 0/1/2 primitives (`zed-ds`, `zed-hash`, `zed-intern`,
//! `zed-num`, `zed-span`, `zed-zir`) and replays embedded 3-opcode Farkas
//! certificates directly via [`crate::verify_farkas`]. Never trusts checker
//! flags: every proof obligation, call-graph cycle property, linear decrease,
//! and whole-SCC `@preallocated` static stack bound is re-checked from scratch.

#[path = "termination_builders.rs"]
mod builders;
#[path = "termination_zir.rs"]
pub(crate) mod zir;

use zed_hash::Digest;
use zed_num::Int;

use crate::Grade;
use crate::linear::{FarkasCert, LinearProblem};
use crate::termination_check::verify_scc_obligations;
use crate::termination_codec::compute_termination_cert_digest;

pub use crate::termination_codec::{
    KIND_TERMINATION_CERT, TERM_CERT_HASH_TAG, compute_termination_cert_digest as term_cert_digest,
    encode_termination_cert,
};
pub use crate::termination_decode::decode_termination_cert;
pub use crate::termination_error::TerminationVerifyError;
pub use builders::{
    build_constant_halving_witness, build_constant_halving_witness_with_floor,
    build_guarded_halving_witness, build_guarded_linear_decrease_witness,
    build_halving_as_linear_decrease_witness, build_linear_decrease_witness,
    build_measure_decrease_witness, build_measure_floor_witness, build_weak_non_increase_witness,
};
pub use zir::verify_termination_cert_against_zir;

/// Parameter size-change relation carried on an intra-SCC call edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TermSizeRel {
    /// Strict decrease (`dst < src`).
    Strict,
    /// Non-increasing preservation (`dst <= src`).
    Weak,
}

/// Evidence origin justifying a [`TermSizeEdge`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TermEdgeOrigin {
    /// Proper structural subterm on a non-negative contractive `Mu`/compound type.
    StructuralSubterm,
    /// Linear numeric difference decrease (`dst <= src - c`, `c >= 1`).
    NumericDiff,
    /// Constant-factor integer division (`dst <= src div d`, `d >= 2`, `src >= 1`).
    NumericDiv(i64),
}

/// Directed parameter relation `src_param -> dst_param` at one intra-SCC call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TermSizeEdge {
    /// Zero-based parameter index in the caller function.
    pub src_param: u32,
    /// Zero-based parameter index in the callee function.
    pub dst_param: u32,
    /// Strict (`<`) or weak (`<=`) relation.
    pub rel: TermSizeRel,
    /// Justifying evidence origin.
    pub origin: TermEdgeOrigin,
}

/// Embedded 3-opcode Farkas linear witness `(LinearProblem, FarkasCert)` replayed
/// independently via [`crate::verify_farkas`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LinearObligationWitness {
    /// Exact integer/rational constraint store with explicit target `goal`.
    pub problem: LinearProblem,
    /// 3-opcode Farkas / Gomory–Chvátal contradiction certificate refuting `!goal`.
    pub cert: FarkasCert,
}

/// Independently replayed numeric decrease & well-founded floor witness for one
/// recursive call or numeric loop step.
///
/// Variable `0` denotes the source value `x` and variable `1` denotes the
/// next/argument value `y`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NumericEdgeWitness {
    /// Proves `x >= lower_bound` (`-x <= -lower_bound`) and `y <= x - 1` (`-x + y <= -1`).
    LinearDecrease {
        /// Verified finite integer lower bound establishing well-foundedness.
        lower_bound: Int,
        /// Farkas witness entailing `-x[0] <= -lower_bound`.
        floor: LinearObligationWitness,
        /// Farkas witness entailing `-x[0] + x[1] <= -1`.
        decrease: LinearObligationWitness,
    },
    /// Proves `x >= lower_bound >= 1` (`-x <= -lower_bound`) and `divisor * y <= x`
    /// (`-x + divisor * y <= 0`) for `divisor >= 2`.
    ConstantHalving {
        /// Constant integer divisor (`>= 2`).
        divisor: i64,
        /// Verified positive integer lower bound (`>= 1`).
        lower_bound: Int,
        /// Farkas witness entailing `-x[0] <= -lower_bound`.
        floor: LinearObligationWitness,
        /// Farkas witness entailing `-x[0] + divisor * x[1] <= 0`.
        decrease: LinearObligationWitness,
    },
    /// Proves `x >= lower_bound` (`-x <= -lower_bound`) and weak non-increase `y <= x` (`-x + y <= 0`).
    WeakNonIncrease {
        /// Verified finite integer lower bound establishing well-foundedness.
        lower_bound: Int,
        /// Farkas witness entailing `-x[0] <= -lower_bound`.
        floor: LinearObligationWitness,
        /// Farkas witness entailing `-x[0] + x[1] <= 0`.
        non_increase: LinearObligationWitness,
    },
}

impl NumericEdgeWitness {
    /// Returns the claimed integer floor lower bound for this numeric witness.
    #[must_use]
    pub const fn lower_bound(&self) -> &Int {
        match self {
            Self::LinearDecrease { lower_bound, .. }
            | Self::ConstantHalving { lower_bound, .. }
            | Self::WeakNonIncrease { lower_bound, .. } => lower_bound,
        }
    }
}

/// Numeric Farkas decrease witness bound strictly to one `(src_param -> dst_param)`
/// parameter slot on a [`TermCallEdge`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SlotNumericWitness {
    /// Zero-based parameter index in the caller function.
    pub src_param: u32,
    /// Zero-based parameter index in the callee function.
    pub dst_param: u32,
    /// Independently replayed Farkas floor & decrease witness for `(src_param -> dst_param)`.
    pub witness: NumericEdgeWitness,
}

/// Single intra-SCC recursive call edge inside [`TerminationSccCert`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TermCallEdge {
    /// Zero-based caller index in [`TerminationSccCert::members`].
    pub caller: u32,
    /// Zero-based callee index in [`TerminationSccCert::members`].
    pub callee: u32,
    /// Proved `(src_param -> dst_param)` size-change edges at this call site.
    pub edges: Vec<TermSizeEdge>,
    /// True iff this intra-SCC call is strictly in tail position.
    pub is_tail_call: bool,
    /// Per-slot numeric Farkas witnesses keyed strictly by `(src_param, dst_param)`.
    pub numeric_witnesses: Vec<SlotNumericWitness>,
}

impl TermCallEdge {
    /// Looks up the numeric Farkas witness explicitly bound to `(src_param, dst_param)`.
    #[must_use]
    pub fn numeric_witness_for(
        &self,
        src_param: u32,
        dst_param: u32,
    ) -> Option<&NumericEdgeWitness> {
        self.numeric_witnesses
            .iter()
            .find(|sw| sw.src_param == src_param && sw.dst_param == dst_param)
            .map(|sw| &sw.witness)
    }
}

/// External (out-of-SCC) callee obligation recorded on an SCC member.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExternalCalleeObligation {
    /// Canonical callee name.
    pub name: String,
    /// True iff the callee was independently verified terminating.
    pub is_proved_total: bool,
    /// Callee's verified static stack bytes (`None` if allocating or non-static).
    pub static_bytes: Option<u64>,
}

/// Per-member structural & memory metadata within one SCC certificate.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TerminationMemberSpec {
    /// Canonical callable name.
    pub name: String,
    /// Formal parameter arity (`0..param_count`).
    pub param_count: u32,
    /// Local static stack frame footprint in bytes (`>= 16`).
    pub own_frame_bytes: u64,
    /// True iff the member performs any heap allocation.
    pub has_heap_alloc: bool,
    /// True iff the member invokes a collection combinator requiring linear workspace.
    pub has_combinator_alloc: bool,
    /// True iff the member invokes a value carrying a negative recursive `Mu` type.
    pub has_negative_mu_call: bool,
    /// True iff the member performs an indirect call through an unproved closure/param.
    pub has_indirect_call: bool,
    /// External callees referenced by this member.
    pub external_callees: Vec<ExternalCalleeObligation>,
}

/// Canonical sparse affine measure `Σ coeff_i * x[var_i] + constant` (`terms`
/// strictly ascending by `var < param_count`, every `coeff != 0`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct AffineMeasure {
    /// Strictly ascending nonzero `(param_idx, coeff)` terms.
    pub terms: Vec<(u32, Int)>,
    /// Exact integer constant offset.
    pub constant: Int,
}

/// Finite collection combinator obligation witness (Catalog Entry 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CombinatorSiteWitness {
    /// True iff the receiver is statically proved finite
    /// (`[T]`, `Map`, `Set`, finite range, or fold-eligible `Mu`).
    pub is_finite_receiver: bool,
    /// True iff the combinator body/callback is itself verified total.
    pub body_is_total: bool,
}

/// Finite lattice height witness for an `IterationOrder::Fix` loop (Catalog Entry 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FixHeightWitness {
    /// Monotone updates over a provably finite domain of height `max_height >= 1`.
    FiniteDomain {
        /// Strict positive upper bound on ascending chain height (`>= 1`).
        max_height: u64,
    },
    /// Idempotent monotone join over `invariant_operands >= 1` loop-invariant finite inputs.
    InvariantJoin {
        /// Positive count of loop-invariant finite operand inputs (`>= 1`).
        invariant_operands: u32,
    },
}

/// Per-loop termination witness (Catalog Entry 5).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LoopWitnessKind {
    /// Bounded `for` loop over a provably finite domain.
    FiniteFor {
        /// Must be `true` (rejects open/unbounded domains).
        domain_is_finite: bool,
    },
    /// Numeric countdown/countup/halving `loop` variant with Farkas decrease proof.
    NumericVariant {
        /// True iff the loop variant is explicitly initialized in `initial`.
        initialized: bool,
        /// True iff no step-local binding shadows the variant variable.
        not_shadowed: bool,
        /// Exact finite lower bound on the loop variant.
        floor_bound: Int,
        /// Independently replayed Farkas witness proving `floor_bound` & strict decrease.
        witness: Box<NumericEdgeWitness>,
    },
    /// Monotone `IterationOrder::Fix` loop with verified finite lattice height.
    FiniteFix {
        /// Finite-height evidence (rejects infinite-height ascending chains).
        height: FixHeightWitness,
    },
}

/// Single level of a BKN07 lexicographic ranking witness (Catalog Entry 6).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LexLevelSpec {
    /// Standard BKN07 parameter assignment (`slots[member_idx] = Some(p)` for
    /// every member participating in active cycles at this level).
    ParamTuple {
        /// One optional parameter index per SCC member (`slots.len() == members.len()`).
        slots: Vec<Option<u32>>,
    },
    /// Symmetric single-function swap sum-descent (`f(a, b) -> f(b, a - 1)`).
    SwapSum {
        /// Single SCC member index.
        member_idx: u32,
        /// First swapped parameter index.
        param_a: u32,
        /// Second swapped parameter index (`param_a != param_b`).
        param_b: u32,
    },
}

/// Per-call-edge Farkas witness for explicit `@measure(e)` proofs.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MeasureCallWitness {
    /// Index into [`TerminationSccCert::call_edges`].
    pub call_edge_idx: u32,
    /// Farkas witness entailing caller measure non-negativity (`-M_caller(x) <= 0`).
    pub floor: LinearObligationWitness,
    /// Farkas witness entailing strict decrease (`M_callee(y) - M_caller(x) <= -1`).
    pub decrease: LinearObligationWitness,
}

/// Closed 6-entry termination catalog + `@measure` + `@fuel(n)` proof witness.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TerminationProofWitness {
    /// Entry 1: Acyclic call graph (zero cycles and zero self-loops).
    Acyclic,
    /// Entry 2: Strict structural subterm descent on `member_param` across every cycle edge.
    StructuralDescent {
        /// Zero-based descending parameter index on member 0.
        member_param: u32,
    },
    /// Entry 3: Lower-bounded numeric descent on `member_param` backed by Farkas witnesses.
    NumericDescent {
        /// Zero-based descending parameter index on member 0.
        member_param: u32,
        /// Verified finite lower bound.
        lower_bound: Int,
    },
    /// Entry 4: Finite collection combinators with total bodies.
    FiniteCombinator {
        /// Verified combinator call-site witnesses (must be non-empty).
        sites: Vec<CombinatorSiteWitness>,
    },
    /// Entry 5: Bounded `for` / numeric-variant `loop` / finite-height `fix`.
    BoundedLoop {
        /// Verified loop witnesses (must be non-empty).
        loops: Vec<LoopWitnessKind>,
    },
    /// Entry 6: Polynomial BKN07 lexicographic size-change rank tuple.
    LexicographicRank {
        /// Ordered ranking levels eliminating every cycle in `call_edges`.
        levels: Vec<LexLevelSpec>,
    },
    /// Explicit per-member `@measure(e)` proved non-negative & strictly decreasing via Farkas.
    ExplicitMeasure {
        /// One canonical [`AffineMeasure`] per SCC member (`len == members.len()`).
        member_measures: Vec<AffineMeasure>,
        /// One verified [`MeasureCallWitness`] per intra-SCC call edge.
        call_witnesses: Vec<MeasureCallWitness>,
    },
    /// Explicit `@fuel(n)` cap carrying `| #fuelExhausted` capability (`Grade::Checked`).
    FuelBounded {
        /// Strictly positive fuel cap (`>= 1`).
        fuel: u64,
        /// Exhaustion atom name (non-empty, e.g. `"fuelExhausted"`).
        exhaust_atom: String,
    },
    /// Joint recursive-SCC proof paired with verified loop witnesses grounding every
    /// embedded `NodeKind::Theta` (or compiler-synthesized Euler-tour driver) inside
    /// the recursive SCC bodies (`R5-03/ddg-trace-cert`).
    RecursiveWithLoops {
        /// Underlying recursive SCC proof (`StructuralDescent`, `NumericDescent`,
        /// `LexicographicRank`, or `ExplicitMeasure`).
        recursion: Box<TerminationProofWitness>,
        /// Non-empty loop witnesses grounding every embedded loop in the SCC.
        embedded_loops: Vec<LoopWitnessKind>,
    },
}

/// Complete self-contained SCC termination & `@preallocated` obligation payload.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TerminationSccCert {
    /// Deterministic SCC identifier (`CompileNodeKind::Effects(scc_id)`).
    pub scc_id: u32,
    /// SCC member definitions in deterministic order.
    pub members: Vec<TerminationMemberSpec>,
    /// All intra-SCC recursive call edges with size-change & optional Farkas witnesses.
    pub call_edges: Vec<TermCallEdge>,
    /// Termination proof witness from the closed catalog, `@measure`, or `@fuel(n)`.
    pub proof: TerminationProofWitness,
    /// True iff `@preallocated` static constant memory is required for this SCC.
    pub claim_preallocated: bool,
    /// Optional claimed static stack-byte upper bound verified across the entire SCC.
    pub claimed_static_bytes: Option<u64>,
}

/// Content-addressed, snapshot-free termination certificate verified by `zed-verify`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TerminationCert {
    /// Self-contained SCC termination & memory obligations.
    pub scc: TerminationSccCert,
    /// Framed `Domain::Zir` BLAKE3-256 digest over canonical encoding of `scc`.
    pub digest: Digest,
}

impl TerminationCert {
    /// Wraps `scc` with its canonical framed `Domain::Zir` BLAKE3-256 digest.
    #[must_use]
    pub fn new(scc: TerminationSccCert) -> Self {
        let mut cert = Self {
            scc,
            digest: Digest::ZERO,
        };
        cert.digest = compute_termination_cert_digest(&cert);
        cert
    }

    /// Returns `true` iff [`Self::digest`] matches the recomputed canonical hash.
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        self.digest == compute_termination_cert_digest(self)
    }
}

/// Independent verification outcome returned by [`verify_termination_cert`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct VerifiedTerminationReport {
    /// Verified SCC identifier.
    pub scc_id: u32,
    /// Number of verified members in the SCC.
    pub member_count: usize,
    /// Number of intra-SCC call edges verified.
    pub call_edge_count: usize,
    /// Independent proof grade (`Grade::Proved` for `AlwaysEnds`, `Grade::Checked` for `FuelBounded`).
    pub grade: Grade,
    /// True iff termination is unconditionally proved (`AlwaysEnds`).
    pub verified_always_ends: bool,
    /// True iff whole-SCC `@preallocated` static constant memory was independently verified.
    pub verified_preallocated: bool,
    /// Independently recomputed static stack byte bound when verified.
    pub verified_static_bytes: Option<u64>,
    /// Verified canonical `Domain::Zir` certificate digest.
    pub digest: Digest,
}

/// Independently verifies `cert` without trusting any checker flags, replaying
/// all structural, cycle, BKN07 lexicographic, Farkas linear, loop/combinator,
/// and whole-SCC `@preallocated` obligations in polynomial time.
///
/// # Errors
/// Returns the first [`TerminationVerifyError`] detected on any invalid,
/// incomplete, or tampered obligation.
pub fn verify_termination_cert(
    cert: &TerminationCert,
) -> Result<VerifiedTerminationReport, TerminationVerifyError> {
    if !cert.verify_digest() {
        return Err(TerminationVerifyError::DigestMismatch);
    }
    verify_scc_obligations(&cert.scc, cert.digest)
}
