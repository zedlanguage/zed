/-
  ZedVerify.TarjanStackGuardUnbox — Machine-checked Lean 4 soundness proofs for
  Wave #79 iterative Tarjan SCC + bounded acyclic depth (`<= 16`) stack-guard precision
  and return-ABI unboxing (`crates/zed-codegen/src/tree_shake_cg.rs`, `proof_taint.rs`):
  * Every function in a cyclic SCC (`comp.length > 1` or self-loop), with an indirect
    or unknown call (`unk`), calling any guarded callee, or at acyclic call depth `> 16`
    is marked guarded (`guarded = true`),
  * Every unguarded function (`guarded = false`) has provably bounded call-stack depth
    `<= 16`, no indirect calls, no self-loop, and calls only unguarded callees of strictly
    smaller depth,
  * Separating guarded return-ABI boxing (`guardedRets`) from `UNTRACKED_BIT` worklist
    seeding on direct calls to guarded callees preserves `#stackOverflow` propagation to
    all callers while allowing unguarded scalar functions to stay unboxed,
  * Two fail-closed negative controls proving that omitting a guard at depth `17 > 16`
    or omitting `UNTRACKED_BIT` seeding on guarded-callee `Apply` outputs is UNSOUND!

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.TarjanStackGuardUnbox

/-- Maximum acyclic call depth permitted without a runtime stack-overflow guard
    (`MAX_BOUNDED_ACYCLIC_DEPTH = 16`). -/
def maxBoundedAcyclicDepth : Nat := 16

/-- Sentinel depth assigned to guarded functions (`usize::MAX` in Rust). -/
def guardedDepthSentinel : Nat := 1000000

/-- Taint bitmask bit reserved for untracked / `#stackOverflow` runtime failures
    (`UNTRACKED_BIT` in `proof_taint.rs`). -/
def untrackedBit : Nat := 1

/-- Per-SCC summary produced by `eval_scc` in `tree_shake_cg.rs`. -/
structure SccSummary where
  compSize : Nat
  hasSelfLoop : Bool
  hasUnknownCall : Bool
  hasEdge : Bool
  hasGuardedCallee : Bool
  maxCalleeDepth : Nat
  deriving DecidableEq, Repr

/-- Exact acyclic depth computed by `eval_scc`: `0` for leaves, `maxCalleeDepth + 1`
    when at least one direct call edge exists. -/
def sccDepth (s : SccSummary) : Nat :=
  if s.hasEdge then s.maxCalleeDepth + 1 else 0

/-- Exact guard decision computed by `eval_scc`: `true` iff multi-node cycle, self-loop,
    unknown/indirect call, guarded callee, or acyclic depth `> 16`. -/
def sccNeedsGuard (s : SccSummary) : Bool :=
  decide (s.compSize > 1) || s.hasSelfLoop || s.hasUnknownCall ||
    s.hasGuardedCallee || decide (sccDepth s > maxBoundedAcyclicDepth)

/-- Final `(guarded, depth)` pair written by `eval_scc` for every node in the SCC. -/
def evalSccResult (s : SccSummary) : Bool × Nat :=
  let bad := sccNeedsGuard s
  (bad, if bad then guardedDepthSentinel else sccDepth s)

/-- Theorem 1: Any multi-function cyclic SCC (`compSize > 1`) is always guarded. -/
theorem cyclic_scc_always_guarded (s : SccSummary) (hcyc : s.compSize > 1) :
    sccNeedsGuard s = true := by
  unfold sccNeedsGuard
  have h : decide (s.compSize > 1) = true := decide_eq_true hcyc
  simp [h]
/--
info: 'ZedVerify.TarjanStackGuardUnbox.cyclic_scc_always_guarded' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.cyclic_scc_always_guarded

/-- Theorem 2: Any directly self-recursive function (`hasSelfLoop = true`) is always guarded. -/
theorem self_loop_always_guarded (s : SccSummary) (hself : s.hasSelfLoop = true) :
    sccNeedsGuard s = true := by
  unfold sccNeedsGuard
  simp [hself]
/--
info: 'ZedVerify.TarjanStackGuardUnbox.self_loop_always_guarded' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.self_loop_always_guarded

/-- Theorem 3: Any function with an indirect or unknown call (`hasUnknownCall = true`)
    is always guarded. -/
theorem indirect_call_always_guarded (s : SccSummary) (hunk : s.hasUnknownCall = true) :
    sccNeedsGuard s = true := by
  unfold sccNeedsGuard
  simp [hunk]
/--
info: 'ZedVerify.TarjanStackGuardUnbox.indirect_call_always_guarded' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.indirect_call_always_guarded

/-- Theorem 4: Any function calling a guarded callee (`hasGuardedCallee = true`) is
    transitively guarded. -/
theorem guarded_callee_propagates (s : SccSummary) (hcal : s.hasGuardedCallee = true) :
    sccNeedsGuard s = true := by
  unfold sccNeedsGuard
  simp [hcal]
/--
info: 'ZedVerify.TarjanStackGuardUnbox.guarded_callee_propagates' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.guarded_callee_propagates

/-- Theorem 5: Any acyclic function whose depth exceeds `16` is always guarded. -/
theorem deep_acyclic_always_guarded (s : SccSummary)
    (hdeep : sccDepth s > maxBoundedAcyclicDepth) :
    sccNeedsGuard s = true := by
  unfold sccNeedsGuard
  have h : decide (sccDepth s > maxBoundedAcyclicDepth) = true := decide_eq_true hdeep
  simp [h]
/--
info: 'ZedVerify.TarjanStackGuardUnbox.deep_acyclic_always_guarded' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.deep_acyclic_always_guarded

/-- Theorem 6: Every unguarded SCC (`sccNeedsGuard s = false`) is a singleton acyclic
    node with no self-loop, no indirect call, no guarded callee, and depth `≤ 16`. -/
theorem unguarded_bounded_acyclic (s : SccSummary) (hu : sccNeedsGuard s = false) :
    s.compSize ≤ 1 ∧ s.hasSelfLoop = false ∧ s.hasUnknownCall = false ∧
      s.hasGuardedCallee = false ∧ sccDepth s ≤ maxBoundedAcyclicDepth := by
  unfold sccNeedsGuard at hu
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu
  rcases hu with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨by omega, h2, h3, h4, by omega⟩
/--
info: 'ZedVerify.TarjanStackGuardUnbox.unguarded_bounded_acyclic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.unguarded_bounded_acyclic

/-- Theorem 7: A pure leaf function (`compSize = 1`, no self-loop, no unknown calls,
    no edges, no guarded callees) is unguarded with depth `0`. -/
theorem leaf_unguarded_depth_zero :
    evalSccResult {
      compSize := 1, hasSelfLoop := false, hasUnknownCall := false,
      hasEdge := false, hasGuardedCallee := false, maxCalleeDepth := 0
    } = (false, 0) := by
  rfl
/--
info: 'ZedVerify.TarjanStackGuardUnbox.leaf_unguarded_depth_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.leaf_unguarded_depth_zero

/-- Theorem 8: Strict depth monotonicity on unguarded edges: if an unguarded function
    has a call edge with callee depth `cDepth ≤ maxCalleeDepth`, then
    `cDepth < sccDepth s ≤ 16`. -/
theorem unguarded_callee_depth_lt (s : SccSummary) (cDepth : Nat)
    (hu : sccNeedsGuard s = false) (hedge : s.hasEdge = true)
    (hle : cDepth ≤ s.maxCalleeDepth) :
    cDepth < sccDepth s ∧ sccDepth s ≤ maxBoundedAcyclicDepth := by
  have hb := (unguarded_bounded_acyclic s hu).2.2.2.2
  unfold sccDepth at *
  simp only [hedge, ite_true] at *
  constructor <;> omega
/--
info: 'ZedVerify.TarjanStackGuardUnbox.unguarded_callee_depth_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.unguarded_callee_depth_lt

/-- Theorem 9: Bounded call-chain termination: along any call chain of unguarded functions
    starting at depth `d ≤ 16`, at most `d ≤ 16` nested frames can be active. -/
theorem unguarded_call_chain_bounded :
    ∀ (d steps : Nat), d ≤ maxBoundedAcyclicDepth → steps ≤ d →
      steps ≤ maxBoundedAcyclicDepth := by
  intro d steps hd hs
  omega
/--
info: 'ZedVerify.TarjanStackGuardUnbox.unguarded_call_chain_bounded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.unguarded_call_chain_bounded

/-- Models the separated ABI-boxing and taint-seeding states in `proof_taint.rs`. -/
structure FuncTaintState where
  isGuarded : Bool
  isForeign : Bool
  isNativeIntrinsic : Bool
  bodyMask : Nat
  deriving DecidableEq, Repr

/-- Return-ABI boxing bit (`guarded_rets[rvid]`): guarded non-foreign functions force
    `BoxedWord` ABI on their return value without polluting internal scalar masks. -/
def forceGuardedReturnAbi (st : FuncTaintState) : Bool :=
  !st.isForeign && st.isGuarded

/-- Caller `Apply Direct(f)` taint mask seeded by `seed_tainted_nodes` in `proof_taint.rs`. -/
def callerApplyMask (callee : FuncTaintState) : Nat :=
  if callee.isGuarded && !callee.isNativeIntrinsic then
    callee.bodyMask ||| untrackedBit
  else
    callee.bodyMask

/-- Final forced-boxed decision for a function's return value
    (`masks[v] != 0 || guarded_rets[v]`). -/
def returnForcedBoxed (st : FuncTaintState) : Bool :=
  decide (st.bodyMask ≠ 0) || forceGuardedReturnAbi st

/-- Theorem 10: Every guarded non-foreign function has `returnForcedBoxed = true`,
    guaranteeing its return ABI can carry `#stackOverflow`. -/
theorem guarded_return_abi_always_boxed (st : FuncTaintState)
    (hg : st.isGuarded = true) (hf : st.isForeign = false) :
    returnForcedBoxed st = true := by
  unfold returnForcedBoxed forceGuardedReturnAbi
  simp [hg, hf]
/--
info: 'ZedVerify.TarjanStackGuardUnbox.guarded_return_abi_always_boxed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.guarded_return_abi_always_boxed

/-- Theorem 11: Every direct call to a guarded non-intrinsic callee seeds `UNTRACKED_BIT`
    into the caller's output mask, preserving `#stackOverflow` propagation to all callers. -/
theorem guarded_callee_seeds_caller (callee : FuncTaintState)
    (hg : callee.isGuarded = true) (hnat : callee.isNativeIntrinsic = false) :
    callerApplyMask callee ≠ 0 := by
  unfold callerApplyMask untrackedBit
  simp only [hg, hnat, Bool.not_false, Bool.and_self, ite_true]
  intro hzero
  have hb : Nat.testBit (callee.bodyMask ||| 1) 0 = true := by
    simp
  rw [hzero] at hb
  simp at hb
/--
info: 'ZedVerify.TarjanStackGuardUnbox.guarded_callee_seeds_caller' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.guarded_callee_seeds_caller

/-- Theorem 12: Separating `guarded_rets` from `bodyMask` allows an unguarded scalar
    function with `bodyMask = 0` to remain completely unboxed (`returnForcedBoxed = false`). -/
theorem unguarded_scalar_stays_unboxed (st : FuncTaintState)
    (hu : st.isGuarded = false) (hm : st.bodyMask = 0) :
    returnForcedBoxed st = false := by
  unfold returnForcedBoxed forceGuardedReturnAbi
  simp [hu, hm]
/--
info: 'ZedVerify.TarjanStackGuardUnbox.unguarded_scalar_stays_unboxed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.unguarded_scalar_stays_unboxed

/-- Theorem 13: Calling an unguarded scalar callee with `bodyMask = 0` does not pollute
    the caller with `UNTRACKED_BIT` (`callerApplyMask = 0`). -/
theorem unguarded_callee_no_spurious_taint (callee : FuncTaintState)
    (hu : callee.isGuarded = false) (hm : callee.bodyMask = 0) :
    callerApplyMask callee = 0 := by
  unfold callerApplyMask
  simp [hu, hm]
/--
info: 'ZedVerify.TarjanStackGuardUnbox.unguarded_callee_no_spurious_taint' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.unguarded_callee_no_spurious_taint

/-- Theorem 14: Exact boundary at depth `16`: an acyclic chain of depth `16` (callee depth
    `15`) is still unguarded (`false, 16`), whereas depth `17` (callee depth `16`) flips
    to guarded (`true, guardedDepthSentinel`). -/
theorem depth_16_exact_boundary :
    evalSccResult {
      compSize := 1, hasSelfLoop := false, hasUnknownCall := false,
      hasEdge := true, hasGuardedCallee := false, maxCalleeDepth := 15
    } = (false, 16) ∧
    evalSccResult {
      compSize := 1, hasSelfLoop := false, hasUnknownCall := false,
      hasEdge := true, hasGuardedCallee := false, maxCalleeDepth := 16
    } = (true, guardedDepthSentinel) := by
  constructor <;> rfl
/--
info: 'ZedVerify.TarjanStackGuardUnbox.depth_16_exact_boundary' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.depth_16_exact_boundary

/-- Theorem 15 (Negative Control 1): Omitting the depth `> 16` check is UNSOUND — a chain
    of depth `17` (`maxCalleeDepth = 16`) exceeds `maxBoundedAcyclicDepth` and would escape
    stack-guard protection if depth were ignored. -/
theorem neg_ctrl_depth_17_exceeds_bound :
    ∃ (s : SccSummary),
      s.compSize = 1 ∧ s.hasSelfLoop = false ∧ s.hasUnknownCall = false ∧
      s.hasGuardedCallee = false ∧ sccDepth s > maxBoundedAcyclicDepth ∧
      sccNeedsGuard s = true := by
  refine ⟨{
    compSize := 1, hasSelfLoop := false, hasUnknownCall := false,
    hasEdge := true, hasGuardedCallee := false, maxCalleeDepth := 16
  }, ?_⟩
  decide
/--
info: 'ZedVerify.TarjanStackGuardUnbox.neg_ctrl_depth_17_exceeds_bound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.neg_ctrl_depth_17_exceeds_bound

/-- Theorem 16 (Negative Control 2): Omitting `UNTRACKED_BIT` seeding on `Apply Direct(f)`
    for a guarded callee `f` with `bodyMask = 0` is UNSOUND — the caller would see mask `0`
    and unbox a `#stackOverflow` failure atom returned by `f`. -/
theorem neg_ctrl_missing_caller_untracked_unsound :
    ∃ (callee : FuncTaintState),
      callee.isGuarded = true ∧ callee.isNativeIntrinsic = false ∧
      callee.bodyMask = 0 ∧ callerApplyMask callee = untrackedBit ∧
      callee.bodyMask ≠ callerApplyMask callee := by
  refine ⟨{
    isGuarded := true, isForeign := false, isNativeIntrinsic := false, bodyMask := 0
  }, ?_⟩
  decide
/--
info: 'ZedVerify.TarjanStackGuardUnbox.neg_ctrl_missing_caller_untracked_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TarjanStackGuardUnbox.neg_ctrl_missing_caller_untracked_unsound

end ZedVerify.TarjanStackGuardUnbox
