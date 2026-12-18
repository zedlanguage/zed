//! Structured rejection reasons for [`crate::termination::verify_termination_cert`].

use thiserror::Error;

use crate::cert_error::CertError;
use crate::farkas::FarkasError;

/// Rejection reasons returned by [`crate::termination::verify_termination_cert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TerminationVerifyError {
    /// Certificate digest does not match its canonical `Domain::Zir` BLAKE3 hash.
    #[error("termination certificate digest mismatch")]
    DigestMismatch,
    /// SCC contains zero members.
    #[error("termination certificate SCC {scc_id} has no members")]
    EmptyScc {
        /// SCC identifier.
        scc_id: u32,
    },
    /// Member has empty or duplicated name within the SCC.
    #[error("invalid or duplicate SCC member name `{name}`")]
    InvalidMemberName {
        /// Offending member name.
        name: String,
    },
    /// Member reports zero static frame bytes (minimum is 16-byte ABI word).
    #[error("SCC member {member_idx} has zero own_frame_bytes")]
    ZeroFrameBytes {
        /// Member index.
        member_idx: usize,
    },
    /// Call edge references an out-of-range caller or callee member index.
    #[error("call edge {edge_idx} references out-of-range member ({caller} -> {callee})")]
    InvalidMemberIndex {
        /// Call edge index.
        edge_idx: usize,
        /// Caller index.
        caller: u32,
        /// Callee index.
        callee: u32,
    },
    /// Parameter index exceeds member arity.
    #[error("parameter index {param} out of range for member {member_idx} (arity {arity})")]
    InvalidParamIndex {
        /// Member index.
        member_idx: usize,
        /// Offending parameter index.
        param: u32,
        /// Member parameter count.
        arity: u32,
    },
    /// Member invokes a negative recursive `Mu` type (rejected even under `@fuel(n)`).
    #[error("SCC member {member_idx} invokes a negative recursive type")]
    NegativeMuCallNotTotal {
        /// Member index.
        member_idx: usize,
    },
    /// Member performs an indirect call through an unproved function value.
    #[error("SCC member {member_idx} performs an unproved indirect call")]
    IndirectCallNotTotal {
        /// Member index.
        member_idx: usize,
    },
    /// Member invokes an external callee whose termination is unproved.
    #[error("SCC member {member_idx} invokes unproved external callee `{callee}`")]
    UnprovedExternalCallee {
        /// Member index.
        member_idx: usize,
        /// Unproved callee name.
        callee: String,
    },
    /// `Acyclic` proof claimed on a graph containing a cycle or self-loop.
    #[error("SCC claims Acyclic but contains a recursive call cycle")]
    NotAcyclic,
    /// Recursive proof kind claimed with zero intra-SCC call edges.
    #[error("recursive proof witness requires at least one intra-SCC call edge")]
    MissingCallEdgesForRecursiveProof,
    /// `StructuralDescent` edge lacks a strict `StructuralSubterm` relation on the claimed slot.
    #[error("call edge {edge_idx} lacks strict StructuralSubterm edge on parameter {param}")]
    MissingStrictStructuralEdge {
        /// Call edge index.
        edge_idx: usize,
        /// Claimed descending parameter index.
        param: u32,
    },
    /// `NumericDiv(d)` or `ConstantHalving` specifies divisor `< 2`.
    #[error("numeric halving divisor {divisor} must be >= 2")]
    InvalidNumericDivisor {
        /// Invalid divisor.
        divisor: i64,
    },
    /// Numeric call edge lacks a required matching Farkas linear decrease witness.
    #[error("call edge {edge_idx} is missing a required matching Farkas numeric witness")]
    MissingNumericWitness {
        /// Call edge index.
        edge_idx: usize,
    },
    /// Call edge carries duplicate numeric witnesses for the same `(src_param, dst_param)` slot.
    #[error(
        "call edge {edge_idx} carries duplicate numeric witness for slot ({src_param} -> {dst_param})"
    )]
    DuplicateNumericWitness {
        /// Call edge index.
        edge_idx: usize,
        /// Caller parameter index.
        src_param: u32,
        /// Callee parameter index.
        dst_param: u32,
    },
    /// Embedded Farkas linear problem goal does not match the required floor/decrease inequality.
    #[error("linear obligation goal mismatch: {detail}")]
    NumericGoalMismatch {
        /// Mismatch detail.
        detail: &'static str,
    },
    /// Embedded Farkas witness relies on an unsatisfiable row or tautological self-premise.
    #[error("vacuous linear obligation premise: {detail}")]
    VacuousLinearPremise {
        /// Rejection detail.
        detail: &'static str,
    },
    /// Embedded 3-opcode Farkas certificate failed independent replay.
    #[error("Farkas linear replay failed: {0}")]
    LinearReplayFailed(#[from] FarkasError),
    /// `FiniteCombinator` witness lists zero combinator sites.
    #[error("FiniteCombinator proof requires at least one combinator site")]
    EmptyCombinatorSites,
    /// Combinator site targets a non-finite receiver.
    #[error("combinator site {site_idx} targets a non-finite receiver")]
    NonFiniteCombinator {
        /// Combinator site index.
        site_idx: usize,
    },
    /// Combinator body/callback is not verified total.
    #[error("combinator site {site_idx} body is not verified total")]
    NonTotalCombinatorBody {
        /// Combinator site index.
        site_idx: usize,
    },
    /// `BoundedLoop` witness lists zero loop obligations.
    #[error("BoundedLoop proof requires at least one loop obligation")]
    EmptyLoopObligations,
    /// `FiniteFor` loop iterates over a non-finite domain.
    #[error("loop {loop_idx} FiniteFor domain is not finite")]
    NonFiniteForDomain {
        /// Loop index.
        loop_idx: usize,
    },
    /// `NumericVariant` loop variant is uninitialized or shadowed by a step-local.
    #[error("loop {loop_idx} numeric variant is uninitialized or shadowed")]
    ShadowedOrUninitializedLoopVariant {
        /// Loop index.
        loop_idx: usize,
    },
    /// `FiniteFix` loop lacks a positive finite lattice height bound.
    #[error("loop {loop_idx} FiniteFix lacks a positive finite height witness")]
    NonFiniteFixHeight {
        /// Loop index.
        loop_idx: usize,
    },
    /// `LexicographicRank` lists zero ranking levels.
    #[error("LexicographicRank requires at least one ranking level")]
    EmptyLexLevels,
    /// `ParamTuple` slot count disagrees with SCC member count.
    #[error("lex level {level_idx} has {found} slots, expected {expected}")]
    LexLevelArityMismatch {
        /// Level index.
        level_idx: usize,
        /// Expected member count.
        expected: usize,
        /// Provided slot count.
        found: usize,
    },
    /// `SwapSum` level references invalid or equal parameter indices.
    #[error("lex level {level_idx} SwapSum has invalid parameters ({param_a}, {param_b})")]
    InvalidSwapSum {
        /// Level index.
        level_idx: usize,
        /// First parameter index.
        param_a: u32,
        /// Second parameter index.
        param_b: u32,
    },
    /// Active cyclic call edge is not `Weak` or `Strict` at lexicographic level `level_idx`.
    #[error("lex level {level_idx} leaves cyclic call edge {edge_idx} unranked")]
    LexUnrankedEdge {
        /// Level index.
        level_idx: usize,
        /// Call edge index.
        edge_idx: usize,
    },
    /// Active cyclic call edge mixes structural and numeric domains at lexicographic level `level_idx`.
    #[error("lex level {level_idx} mixes structural and numeric domains on edge {edge_idx}")]
    LexDomainMismatch {
        /// Level index.
        level_idx: usize,
        /// Call edge index.
        edge_idx: usize,
    },
    /// Active numeric call edges on lexicographic level `level_idx` disagree on their well-founded floor.
    #[error("lex level {level_idx} disagrees on numeric floor lower bound at edge {edge_idx}")]
    LexFloorMismatch {
        /// Level index.
        level_idx: usize,
        /// Call edge index.
        edge_idx: usize,
    },
    /// Lexicographic level eliminated zero active cyclic edges.
    #[error("lex level {level_idx} makes no strict progress on active cycles")]
    LexNoProgress {
        /// Level index.
        level_idx: usize,
    },
    /// At least one directed cycle survives after all lexicographic ranking levels.
    #[error("directed cycle survives after all lexicographic ranking levels")]
    LexCycleSurvives,
    /// `ExplicitMeasure` member measure count disagrees with SCC member count.
    #[error("ExplicitMeasure has {found} member measures, expected {expected}")]
    MeasureCountMismatch {
        /// Expected member count.
        expected: usize,
        /// Provided measure count.
        found: usize,
    },
    /// `AffineMeasure` terms are unsorted, duplicate, zero-coeff, or out-of-range.
    #[error("malformed affine measure for member {member_idx}: {detail}")]
    MalformedAffineMeasure {
        /// Member index.
        member_idx: usize,
        /// Defect detail.
        detail: &'static str,
    },
    /// `ExplicitMeasure` is missing a witness for call edge `edge_idx` (or duplicates one).
    #[error("ExplicitMeasure missing or duplicate call witness for call edge {edge_idx}")]
    MissingMeasureWitness {
        /// Call edge index.
        edge_idx: usize,
    },
    /// `FuelBounded` specifies `fuel == 0`.
    #[error("FuelBounded requires fuel >= 1")]
    ZeroFuelBound,
    /// `FuelBounded` specifies an empty exhaustion atom name.
    #[error("FuelBounded requires a non-empty exhaustion atom name")]
    EmptyExhaustAtom,
    /// `RecursiveWithLoops` wraps a non-recursive proof witness as its base proof.
    #[error(
        "RecursiveWithLoops requires StructuralDescent, NumericDescent, \
         LexicographicRank, or ExplicitMeasure as its base proof"
    )]
    InvalidRecursiveWithLoopsBase,
    /// `@preallocated` / `StaticBytes` rejected because member allocates on heap.
    #[error("preallocated obligation violated: member {member_idx} performs heap allocation")]
    PreallocatedHeapAlloc {
        /// Member index.
        member_idx: usize,
    },
    /// `@preallocated` / `StaticBytes` rejected because member uses linear combinator workspace.
    #[error("preallocated obligation violated: member {member_idx} uses allocating combinator")]
    PreallocatedCombinatorAlloc {
        /// Member index.
        member_idx: usize,
    },
    /// `@preallocated` / `StaticBytes` rejected because intra-SCC call is not a tail call.
    #[error("preallocated obligation violated: recursive call edge {edge_idx} is not a tail call")]
    PreallocatedNonTailCall {
        /// Call edge index.
        edge_idx: usize,
    },
    /// `@preallocated` / `StaticBytes` rejected because external callee lacks static byte bound.
    #[error(
        "preallocated obligation violated: member {member_idx} calls non-static callee `{callee}`"
    )]
    PreallocatedUnboundedCallee {
        /// Member index.
        member_idx: usize,
        /// Callee name.
        callee: String,
    },
    /// `@preallocated` / `StaticBytes` rejected because member performs an indirect call.
    #[error("preallocated obligation violated: member {member_idx} performs an indirect call")]
    PreallocatedIndirectCall {
        /// Member index.
        member_idx: usize,
    },
    /// `@preallocated` / `StaticBytes` rejected because member invokes a negative recursive `Mu` type.
    #[error(
        "preallocated obligation violated: member {member_idx} invokes a negative recursive type"
    )]
    PreallocatedNegativeMuCall {
        /// Member index.
        member_idx: usize,
    },
    /// `@preallocated` / `StaticBytes` static stack sum overflowed `u64::MAX`.
    #[error("preallocated obligation violated: static stack byte sum overflowed u64::MAX")]
    StaticBytesOverflow,
    /// Claimed `StaticBytes(claimed)` is smaller than independently computed `required`.
    #[error("claimed static bytes {claimed} is below verified minimum {required}")]
    StaticBytesUnderclaimed {
        /// Claimed static byte bound.
        claimed: u64,
        /// Independently computed minimum static stack bytes.
        required: u64,
    },
    /// Claimed `StaticBytes(claimed)` was provided while `claim_preallocated` is `false`.
    #[error("claimed static bytes {claimed} requires claim_preallocated = true")]
    UnclaimedStaticBytes {
        /// Claimed static byte bound.
        claimed: u64,
    },
    /// Certificate payload does not match the target SCC identity, member count, or proof category.
    #[error("certificate SCC binding mismatch: {detail}")]
    SccBindingMismatch {
        /// Mismatch detail.
        detail: &'static str,
    },
    /// Certificate obligations disagree with the independently inspected ZIR module.
    #[error("termination certificate ZIR binding mismatch: {detail}")]
    ZirBindingMismatch {
        /// Mismatch detail.
        detail: &'static str,
    },
    /// Binary certificate decode failure.
    #[error("termination certificate codec error: {0}")]
    Codec(#[from] CertError),
}
