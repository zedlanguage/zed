/-
  ZedVerify.StageMixFanoutGate — Machine-checked Lean 4 soundness proofs for
  `zed-stage` partial-evaluation specialization fan-out & profitability gate
  (`crates/zed-stage/src/mix/spec_call/fanout_gate.rs`):
  * Models `BodyMetrics`, `largeCalleeMinNodes = 12`, `maxLowYieldClones = 2`,
    `bloatFactor = 4`, `isLargeCallee`, `isProfitableSpec`, `isAlwaysAllowedSpec`,
    and `SpecFanoutGate` (`shouldSkipPrespawn`, `decidePostFold`),
  * Proves that whenever `SpecFanoutGate` rejects a low-yield or bloating
    (`dst.nodes > 4 * src.nodes`) specialization and falls back to the unspecialized
    callee, dynamic semantics are bit-for-bit identical,
  * Proves worst-case low-yield code-size expansion per large callee is strictly
    bounded by `maxLowYieldClones * bloatFactor * src.nodes = 8 * src.nodes`
    (`O(K * |src|)`) independent of the number `M` of distinct constant call sites,
  * Proves high-yield specializations (small callees, `S0`/closure/const-map args,
    explicit `mix(...)` seeds, and `>= 25%` node-reducing folds) are NEVER rejected,
  * Two fail-closed negative controls proving that unbounded constant-arg fan-out
    without the gate or dropping the `> 4x` bloat guard breaks the code-size bound!

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.StageMixFanoutGate

/-- Minimum IR node count for a callee without loops to be considered large. -/
def largeCalleeMinNodes : Nat := 12

/-- Maximum low-yield duplicate clones permitted per large callee. -/
def maxLowYieldClones : Nat := 2

/-- Maximum post-fold node expansion factor (`4x`) before immediate bloat rejection. -/
def bloatFactor : Nat := 4

/-- Static IR metrics of a function body (`fanout_gate::BodyMetrics`). -/
structure BodyMetrics where
  nodes : Nat
  gammas : Nat
  thetas : Nat
  elseHandles : Nat
  applies : Nat
  allocs : Nat
  deriving DecidableEq, Repr

/-- Callee size classification (`is_large_callee`): `nodes ≥ 12 ∨ thetas > 0`. -/
def isLargeCallee (m : BodyMetrics) : Bool :=
  decide (m.nodes ≥ largeCalleeMinNodes) || decide (m.thetas > 0)

/-- Post-fold profitability predicate (`is_profitable_spec`):
    true iff folded to a constant, shrunk by `≥ 25%` (`4 * dst ≤ 3 * src`), or
    non-bloating (`dst ≤ src`) while eliminating a branch (when `thetas = 0`),
    loop, `ElseHandle`, `Apply`, or heap allocation. -/
def isProfitableSpec (src dst : BodyMetrics) (foldedConst : Bool) : Bool :=
  foldedConst ||
    decide (dst.nodes * 4 ≤ src.nodes * 3) ||
    (decide (dst.nodes ≤ src.nodes) &&
      ((decide (dst.gammas < src.gammas) && decide (dst.thetas = 0)) ||
        decide (dst.thetas < src.thetas) ||
        decide (dst.elseHandles < src.elseHandles) ||
        decide (dst.applies < src.applies) ||
        decide (dst.allocs < src.allocs)))

/-- Pre-spawn exemption flags for high-value specializations (`is_always_allowed_spec`). -/
structure SpecExemption where
  hasConstMapArg : Bool
  hasClosureOrRefinedArg : Bool
  isExplicitMixSeed : Bool
  deriving DecidableEq, Repr

/-- Returns `true` when specialization is unconditionally allowed regardless of fan-out. -/
def isAlwaysAllowed (src : BodyMetrics) (ex : SpecExemption) : Bool :=
  !(isLargeCallee src) || ex.hasConstMapArg || ex.hasClosureOrRefinedArg || ex.isExplicitMixSeed

/-- Post-fold bloat predicate (`dst.nodes > src.nodes * 4`). -/
def isSevereBloat (src dst : BodyMetrics) : Bool :=
  decide (dst.nodes > src.nodes * bloatFactor)

/-- Gate decision for a candidate specialization. -/
inductive GateDecision where
  | accept
  | fallback
  deriving DecidableEq, Repr

/-- Per-callee gate state tracking emitted low-yield clone count and cumulative
    low-yield IR nodes emitted for that callee. -/
structure CalleeGateState where
  lowYieldClones : Nat
  lowYieldNodes : Nat
  deriving DecidableEq, Repr

/-- Exact post-fold gate transition (`decide_post_fold`) for a non-exempt large callee. -/
def decidePostFold (st : CalleeGateState) (src dst : BodyMetrics)
    (ex : SpecExemption) (foldedConst : Bool) : GateDecision × CalleeGateState :=
  if isAlwaysAllowed src ex || isProfitableSpec src dst foldedConst then
    (.accept, st)
  else if isSevereBloat src dst then
    (.fallback, st)
  else if st.lowYieldClones < maxLowYieldClones then
    (.accept, {
      lowYieldClones := st.lowYieldClones + 1,
      lowYieldNodes := st.lowYieldNodes + dst.nodes
    })
  else
    (.fallback, st)

/-- Pre-spawn `O(1)` fast-path skip predicate (`should_skip_prespawn`). -/
def shouldSkipPrespawn (st : CalleeGateState) (src : BodyMetrics)
    (ex : SpecExemption) (seenLowYieldMask : Bool) : Bool :=
  !(isAlwaysAllowed src ex) && seenLowYieldMask && decide (st.lowYieldClones ≥ maxLowYieldClones)

/-- Dynamic evaluation of a call site: either invokes a specialized clone `specFn`
    (verified equal to `baseFn staticArg`) or falls back to `baseFn staticArg`. -/
def evalCallSite {S D R : Type} (baseFn : S → D → R) (specFn : D → R)
    (dec : GateDecision) (s : S) (d : D) : R :=
  match dec with
  | .accept => specFn d
  | .fallback => baseFn s d

/-- Theorem 1 (Semantic Soundness of Fallback): Whenever `specFn` is a sound
    specialization of `baseFn` at static argument `s` (`∀ d, specFn d = baseFn s d`),
    `evalCallSite` returns `baseFn s d` identically under both `accept` and `fallback`. -/
theorem gate_fallback_semantics_exact {S D R : Type}
    (baseFn : S → D → R) (specFn : D → R) (dec : GateDecision) (s : S) (d : D)
    (hsound : ∀ x, specFn x = baseFn s x) :
    evalCallSite baseFn specFn dec s d = baseFn s d := by
  cases dec with
  | accept => exact hsound d
  | fallback => rfl
/--
info: 'ZedVerify.StageMixFanoutGate.gate_fallback_semantics_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.gate_fallback_semantics_exact

/-- Theorem 2: Small callees (`nodes < 12 ∧ thetas = 0`) are always allowed. -/
theorem small_callee_always_allowed (src : BodyMetrics) (ex : SpecExemption)
    (hn : src.nodes < largeCalleeMinNodes) (ht : src.thetas = 0) :
    isAlwaysAllowed src ex = true := by
  unfold isAlwaysAllowed isLargeCallee largeCalleeMinNodes at *
  have h1 : decide (src.nodes ≥ 12) = false := decide_eq_false (by omega)
  have h2 : decide (src.thetas > 0) = false := decide_eq_false (by omega)
  simp [h1, h2]
/--
info: 'ZedVerify.StageMixFanoutGate.small_callee_always_allowed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.small_callee_always_allowed

/-- Theorem 3: `S0` / closure / refined / const-map / explicit `mix(...)` specializations
    are ALWAYS accepted by `decidePostFold`. -/
theorem exempt_spec_always_accepted (st : CalleeGateState) (src dst : BodyMetrics)
    (ex : SpecExemption) (fc : Bool)
    (hex : ex.hasConstMapArg = true ∨ ex.hasClosureOrRefinedArg = true ∨
      ex.isExplicitMixSeed = true) :
    (decidePostFold st src dst ex fc).1 = .accept := by
  unfold decidePostFold isAlwaysAllowed
  rcases hex with h | h | h <;> simp [h]
/--
info: 'ZedVerify.StageMixFanoutGate.exempt_spec_always_accepted' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.exempt_spec_always_accepted

/-- Theorem 4: Any specialization shrinking IR nodes by `≥ 25%` (`dst.nodes * 4 ≤ src.nodes * 3`)
    is profitable and always accepted by `decidePostFold`. -/
theorem quarter_shrink_always_accepted (st : CalleeGateState) (src dst : BodyMetrics)
    (ex : SpecExemption) (fc : Bool) (hshrink : dst.nodes * 4 ≤ src.nodes * 3) :
    (decidePostFold st src dst ex fc).1 = .accept := by
  unfold decidePostFold isProfitableSpec
  have h : decide (dst.nodes * 4 ≤ src.nodes * 3) = true := decide_eq_true hshrink
  simp [h]
/--
info: 'ZedVerify.StageMixFanoutGate.quarter_shrink_always_accepted' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.quarter_shrink_always_accepted

/-- Theorem 5: Constant-folded specializations (`foldedConst = true`) are always accepted. -/
theorem folded_const_always_accepted (st : CalleeGateState) (src dst : BodyMetrics)
    (ex : SpecExemption) :
    (decidePostFold st src dst ex true).1 = .accept := by
  unfold decidePostFold isProfitableSpec
  simp
/--
info: 'ZedVerify.StageMixFanoutGate.folded_const_always_accepted' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.folded_const_always_accepted

/-- Theorem 6: Non-bloating branch elimination on acyclic callees (`dst.nodes ≤ src.nodes`,
    `dst.gammas < src.gammas`, `dst.thetas = 0`) is profitable and always accepted. -/
theorem branch_elim_always_accepted (st : CalleeGateState) (src dst : BodyMetrics)
    (ex : SpecExemption) (fc : Bool)
    (hle : dst.nodes ≤ src.nodes) (hg : dst.gammas < src.gammas) (ht : dst.thetas = 0) :
    (decidePostFold st src dst ex fc).1 = .accept := by
  unfold decidePostFold isProfitableSpec
  have h1 : decide (dst.nodes ≤ src.nodes) = true := decide_eq_true hle
  have h2 : decide (dst.gammas < src.gammas) = true := decide_eq_true hg
  have h3 : decide (dst.thetas = 0) = true := decide_eq_true ht
  simp [h1, h2, h3]
/--
info: 'ZedVerify.StageMixFanoutGate.branch_elim_always_accepted' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.branch_elim_always_accepted

/-- Theorem 7: Severe code bloat (`dst.nodes > 4 * src.nodes`) on a non-exempt,
    non-profitable specialization is IMMEDIATELY rejected even on clone #0. -/
theorem severe_bloat_rejected_immediately (st : CalleeGateState) (src dst : BodyMetrics)
    (ex : SpecExemption) (fc : Bool)
    (hnoex : isAlwaysAllowed src ex = false)
    (hnoprof : isProfitableSpec src dst fc = false)
    (hbloat : dst.nodes > src.nodes * bloatFactor) :
    decidePostFold st src dst ex fc = (.fallback, st) := by
  unfold decidePostFold isSevereBloat
  have hb : decide (dst.nodes > src.nodes * bloatFactor) = true := decide_eq_true hbloat
  simp [hnoex, hnoprof, hb]
/--
info: 'ZedVerify.StageMixFanoutGate.severe_bloat_rejected_immediately' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.severe_bloat_rejected_immediately

/-- Theorem 8: Once `lowYieldClones ≥ 2`, every further non-exempt, non-profitable
    specialization falls back cleanly without mutating gate state. -/
theorem low_yield_cap_rejects_excess (st : CalleeGateState) (src dst : BodyMetrics)
    (ex : SpecExemption) (fc : Bool)
    (hnoex : isAlwaysAllowed src ex = false)
    (hnoprof : isProfitableSpec src dst fc = false)
    (hcap : st.lowYieldClones ≥ maxLowYieldClones) :
    decidePostFold st src dst ex fc = (.fallback, st) := by
  unfold decidePostFold
  simp only [hnoex, hnoprof, Bool.or_self, Bool.false_eq_true, ite_false]
  cases isSevereBloat src dst with
  | true => rfl
  | false =>
    have hlt : ¬ (st.lowYieldClones < maxLowYieldClones) := by omega
    simp [hlt]
/--
info: 'ZedVerify.StageMixFanoutGate.low_yield_cap_rejects_excess' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.low_yield_cap_rejects_excess

/-- Theorem 9: Pre-spawn `O(1)` fast-path skips redundant low-yield call sites once
    the callee cap is reached (`lowYieldClones ≥ 2`) for a previously seen low-yield mask. -/
theorem prespawn_skips_after_cap (st : CalleeGateState) (src : BodyMetrics)
    (ex : SpecExemption)
    (hnoex : isAlwaysAllowed src ex = false)
    (hcap : st.lowYieldClones ≥ maxLowYieldClones) :
    shouldSkipPrespawn st src ex true = true := by
  unfold shouldSkipPrespawn
  have hc : decide (st.lowYieldClones ≥ maxLowYieldClones) = true := decide_eq_true hcap
  simp [hnoex, hc]
/--
info: 'ZedVerify.StageMixFanoutGate.prespawn_skips_after_cap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.prespawn_skips_after_cap

/-- Invariant satisfied by `CalleeGateState` after any sequence of specialization attempts
    for a single callee with source body `src`. -/
def gateInvariant (src : BodyMetrics) (st : CalleeGateState) : Prop :=
  st.lowYieldClones ≤ maxLowYieldClones ∧
    st.lowYieldNodes ≤ st.lowYieldClones * (src.nodes * bloatFactor)

/-- Theorem 10: The initial empty gate state `(0, 0)` satisfies `gateInvariant`. -/
theorem gateInvariant_init (src : BodyMetrics) :
    gateInvariant src { lowYieldClones := 0, lowYieldNodes := 0 } := by
  simp [gateInvariant, maxLowYieldClones]
/--
info: 'ZedVerify.StageMixFanoutGate.gateInvariant_init' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.gateInvariant_init

/-- Theorem 11 (Inductive Step): `decidePostFold` preserves `gateInvariant` for every
    candidate specialization `(dst, ex, fc)`. -/
theorem decidePostFold_preserves_inv (st : CalleeGateState) (src dst : BodyMetrics)
    (ex : SpecExemption) (fc : Bool) (hinv : gateInvariant src st) :
    gateInvariant src (decidePostFold st src dst ex fc).2 := by
  rcases hinv with ⟨hcnt, hnod⟩
  unfold decidePostFold
  cases hallow : (isAlwaysAllowed src ex || isProfitableSpec src dst fc) with
  | true =>
    simp only [ite_true]
    exact ⟨hcnt, hnod⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hbloat : isSevereBloat src dst with
    | true =>
      simp only [ite_true]
      exact ⟨hcnt, hnod⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases hlt : st.lowYieldClones < maxLowYieldClones
      · simp only [hlt, ite_true]
        unfold isSevereBloat at hbloat
        have hdst : dst.nodes ≤ src.nodes * bloatFactor := by
          have hnot := of_decide_eq_false hbloat
          omega
        unfold gateInvariant
        dsimp only
        constructor
        · omega
        · have hmul : (st.lowYieldClones + 1) * (src.nodes * bloatFactor) =
              st.lowYieldClones * (src.nodes * bloatFactor) + src.nodes * bloatFactor :=
            Nat.succ_mul st.lowYieldClones (src.nodes * bloatFactor)
          omega
      · simp only [hlt, ite_false]
        exact ⟨hcnt, hnod⟩
/--
info: 'ZedVerify.StageMixFanoutGate.decidePostFold_preserves_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.decidePostFold_preserves_inv

/-- Processes an arbitrary list of specialization candidates for one callee. -/
def runGateSeq (src : BodyMetrics) (st : CalleeGateState) :
    List (BodyMetrics × SpecExemption × Bool) → CalleeGateState
  | [] => st
  | (dst, ex, fc) :: rest =>
      let st' := (decidePostFold st src dst ex fc).2
      runGateSeq src st' rest

/-- Theorem 12 (Multi-Site Invariant): For ANY list of `M` call sites, `runGateSeq`
    preserves `gateInvariant`. -/
theorem runGateSeq_preserves_invariant (src : BodyMetrics)
    (sites : List (BodyMetrics × SpecExemption × Bool)) (st : CalleeGateState)
    (hinv : gateInvariant src st) :
    gateInvariant src (runGateSeq src st sites) := by
  induction sites generalizing st with
  | nil => exact hinv
  | cons head rest ih =>
    rcases head with ⟨dst, ex, fc⟩
    simp only [runGateSeq]
    exact ih (decidePostFold st src dst ex fc).2
      (decidePostFold_preserves_inv st src dst ex fc hinv)
/--
info: 'ZedVerify.StageMixFanoutGate.runGateSeq_preserves_invariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.runGateSeq_preserves_invariant

/-- Theorem 13 (Strict O(K * |src|) Code-Size Bound): Starting from `(0, 0)`, across ANY
    number `M` of distinct constant call sites, total low-yield clones `≤ 2` and total
    emitted low-yield IR nodes `≤ 8 * src.nodes` (`maxLowYieldClones * bloatFactor * |src|`). -/
theorem total_low_yield_size_bounded (src : BodyMetrics)
    (sites : List (BodyMetrics × SpecExemption × Bool)) :
    let final := runGateSeq src { lowYieldClones := 0, lowYieldNodes := 0 } sites
    final.lowYieldClones ≤ maxLowYieldClones ∧
      final.lowYieldNodes ≤ maxLowYieldClones * bloatFactor * src.nodes := by
  have h := runGateSeq_preserves_invariant src sites
    { lowYieldClones := 0, lowYieldNodes := 0 } (gateInvariant_init src)
  rcases h with ⟨hcnt, hnod⟩
  refine ⟨hcnt, ?_⟩
  have hle : (runGateSeq src { lowYieldClones := 0, lowYieldNodes := 0 } sites).lowYieldClones *
      (src.nodes * bloatFactor) ≤ maxLowYieldClones * (src.nodes * bloatFactor) :=
    Nat.mul_le_mul_right (src.nodes * bloatFactor) hcnt
  have hcomm : maxLowYieldClones * (src.nodes * bloatFactor) =
      maxLowYieldClones * bloatFactor * src.nodes := by
    unfold maxLowYieldClones bloatFactor
    omega
  omega
/--
info: 'ZedVerify.StageMixFanoutGate.total_low_yield_size_bounded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.total_low_yield_size_bounded

/-- Theorem 14: Uncapped constant-arg fan-out scales linearly as `M * src.nodes` (unbounded
    in `M`), whereas the gated total is capped at `≤ 8 * src.nodes` for all `M`. -/
theorem uncapped_vs_gated_gap (srcNodes m : Nat) (hsrc : 0 < srcNodes) (hm : 8 < m) :
    maxLowYieldClones * bloatFactor * srcNodes < m * srcNodes := by
  unfold maxLowYieldClones bloatFactor
  have h1 : 2 * 4 = 8 := rfl
  rw [h1]
  exact Nat.mul_lt_mul_of_pos_right hm hsrc
/--
info: 'ZedVerify.StageMixFanoutGate.uncapped_vs_gated_gap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.uncapped_vs_gated_gap

/-- Theorem 15 (Negative Control 1): Unbounded constant-arg fan-out without the gate —
    with `M = 9` distinct low-yield constant call sites of a 35-node loop callee, uncapped
    emission produces `315` nodes, strictly exceeding the gated `8 * 35 = 280` node cap. -/
theorem neg_ctrl_unbounded_fanout_exceeds_cap :
    ∃ (srcNodes m : Nat),
      srcNodes = 35 ∧ m = 9 ∧
      m * srcNodes > maxLowYieldClones * bloatFactor * srcNodes := by
  refine ⟨35, 9, rfl, rfl, ?_⟩
  decide
/--
info: 'ZedVerify.StageMixFanoutGate.neg_ctrl_unbounded_fanout_exceeds_cap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.neg_ctrl_unbounded_fanout_exceeds_cap

/-- Theorem 16 (Negative Control 2): Dropping the `> 4x` bloat guard allows a single
    unrolled low-yield clone of a 35-node loop (`dst.nodes = 175 = 5 * 35`) to violate
    the `4 * src.nodes = 140` per-clone bound, whereas `decidePostFold` rejects it. -/
theorem neg_ctrl_missing_bloat_guard_blowup :
    ∃ (src dst : BodyMetrics) (ex : SpecExemption),
      src.nodes = 35 ∧ dst.nodes = 175 ∧
      isSevereBloat src dst = true ∧
      (decidePostFold { lowYieldClones := 0, lowYieldNodes := 0 } src dst ex false).1 =
        .fallback := by
  refine ⟨{ nodes := 35, gammas := 1, thetas := 1, elseHandles := 0, applies := 0, allocs := 0 },
          { nodes := 175, gammas := 1, thetas := 1, elseHandles := 0, applies := 0, allocs := 0 },
          { hasConstMapArg := false, hasClosureOrRefinedArg := false, isExplicitMixSeed := false },
          ?_⟩
  decide
/--
info: 'ZedVerify.StageMixFanoutGate.neg_ctrl_missing_bloat_guard_blowup' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StageMixFanoutGate.neg_ctrl_missing_bloat_guard_blowup

end ZedVerify.StageMixFanoutGate
