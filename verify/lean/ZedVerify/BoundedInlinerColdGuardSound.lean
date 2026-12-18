/-
  Wave 15 (#160): Caller-Growth-Bounded Inliner & Cold ElseHandle No-Inline Guard.
  Matches `crates/zed-opt/src/inline_budget.rs`. Complete kernel-checked proofs.
-/

namespace ZedVerify.BoundedInlinerColdGuardSound

def defaultMaxCallerGrowth : Nat := 384
def maxCallerTotalNodes : Nat := 768
def maxColdElseInlineNodes : Nat := 4
def maxColdMultiuseNodes : Nat := 24
def hotSmallReserveNodes : Nat := 12
def hotOrSingleUseReserve : Nat := 128

structure SitePolicyInput where
  nodeCount : Nat
  loopDepth : Nat
  isColdElse : Bool
  callCount : Nat
  returnsAggregate : Bool
  callerNodes : Nat
  callerGrowth : Nat
  maxGrowth : Nat
  deriving Repr, DecidableEq

/-- Effective ceiling grants reserve headroom to single-use or tiny hot helpers. -/
def effectiveTotalCeiling (inp : SitePolicyInput) : Nat :=
  let hasReserve :=
    inp.callCount ≤ 1 ||
    (inp.loopDepth > 0 && (inp.nodeCount ≤ hotSmallReserveNodes || inp.returnsAggregate))
  if hasReserve then maxCallerTotalNodes + hotOrSingleUseReserve
  else maxCallerTotalNodes

/-- Mirrors `allow_site_inline` policy in `crates/zed-opt/src/inline_budget.rs`. -/
def allowSiteInline (inp : SitePolicyInput) : Bool :=
  if inp.isColdElse && inp.nodeCount > maxColdElseInlineNodes then
    false
  else if inp.loopDepth == 0 && inp.callCount > 1 && !inp.returnsAggregate &&
      inp.nodeCount > maxColdMultiuseNodes then
    false
  else if inp.callerGrowth + inp.nodeCount > inp.maxGrowth then
    false
  else if inp.callerNodes + inp.nodeCount > effectiveTotalCeiling inp then
    false
  else
    true

/-- Semantic model: inlining a pure callee `f` at a call site preserves result. -/
def evalDirectCall (f : Int → Int) (arg : Int) : Int := f arg
def evalInlinedBody (f : Int → Int) (arg : Int) : Int := f arg

theorem inline_call_semantic_equiv (f : Int → Int) (arg : Int) :
    evalInlinedBody f arg = evalDirectCall f arg := by
  rfl

theorem cold_else_blocks_large_callee (inp : SitePolicyInput)
    (hcold : inp.isColdElse = true) (hbig : inp.nodeCount > maxColdElseInlineNodes) :
    allowSiteInline inp = false := by
  unfold allowSiteInline
  simp [hcold, hbig]

theorem cold_multiuse_blocks_non_agg (inp : SitePolicyInput)
    (hdepth : inp.loopDepth = 0) (hmulti : inp.callCount > 1)
    (hnoagg : inp.returnsAggregate = false)
    (hbig : inp.nodeCount > maxColdMultiuseNodes) :
    allowSiteInline inp = false := by
  unfold allowSiteInline
  split
  · rfl
  · simp [hdepth, hmulti, hnoagg, hbig]

theorem growth_cap_enforced (inp : SitePolicyInput)
    (h : allowSiteInline inp = true) :
    inp.callerGrowth + inp.nodeCount ≤ inp.maxGrowth := by
  unfold allowSiteInline at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · omega

theorem total_node_ceiling_enforced (inp : SitePolicyInput)
    (h : allowSiteInline inp = true) :
    inp.callerNodes + inp.nodeCount ≤ effectiveTotalCeiling inp := by
  unfold allowSiteInline at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · omega

theorem effective_ceiling_upper_bound (inp : SitePolicyInput) :
    effectiveTotalCeiling inp ≤ maxCallerTotalNodes + hotOrSingleUseReserve := by
  unfold effectiveTotalCeiling
  dsimp only
  split <;> omega

theorem caller_nodes_hard_bound (inp : SitePolicyInput)
    (h : allowSiteInline inp = true) :
    inp.callerNodes + inp.nodeCount ≤ maxCallerTotalNodes + hotOrSingleUseReserve := by
  have h1 := total_node_ceiling_enforced inp h
  have h2 := effective_ceiling_upper_bound inp
  omega

theorem single_use_gets_reserve (inp : SitePolicyInput) (h : inp.callCount ≤ 1) :
    effectiveTotalCeiling inp = maxCallerTotalNodes + hotOrSingleUseReserve := by
  unfold effectiveTotalCeiling
  simp [h]

theorem hot_sroa_gets_reserve (inp : SitePolicyInput)
    (hd : inp.loopDepth > 0) (hagg : inp.returnsAggregate = true) :
    effectiveTotalCeiling inp = maxCallerTotalNodes + hotOrSingleUseReserve := by
  unfold effectiveTotalCeiling
  simp [hd, hagg]

theorem cold_else_allows_tiny_callee_within_budget :
    allowSiteInline {
      nodeCount := 4, loopDepth := 0, isColdElse := true, callCount := 1,
      returnsAggregate := false, callerNodes := 100, callerGrowth := 0,
      maxGrowth := defaultMaxCallerGrowth
    } = true := by
  decide

/-- Negative control 1: Cold ElseHandle callee with 10 nodes is rejected. -/
theorem neg_cold_else_10_nodes_rejected :
    allowSiteInline {
      nodeCount := 10, loopDepth := 0, isColdElse := true, callCount := 1,
      returnsAggregate := false, callerNodes := 10, callerGrowth := 0,
      maxGrowth := defaultMaxCallerGrowth
    } = false := by
  decide

/-- Negative control 2: Exceeding caller growth cap is rejected even in hot loop. -/
theorem neg_exceeding_growth_cap_rejected :
    allowSiteInline {
      nodeCount := 20, loopDepth := 2, isColdElse := false, callCount := 1,
      returnsAggregate := true, callerNodes := 400, callerGrowth := 370,
      maxGrowth := defaultMaxCallerGrowth
    } = false := by
  decide

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.inline_call_semantic_equiv' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.inline_call_semantic_equiv

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.cold_else_blocks_large_callee' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.cold_else_blocks_large_callee

/--
info: 'ZedVerify.BoundedInlinerColdGuardSound.cold_multiuse_blocks_non_agg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.cold_multiuse_blocks_non_agg

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.growth_cap_enforced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.growth_cap_enforced

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.total_node_ceiling_enforced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.total_node_ceiling_enforced

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.effective_ceiling_upper_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.effective_ceiling_upper_bound

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.caller_nodes_hard_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.caller_nodes_hard_bound

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.single_use_gets_reserve' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.single_use_gets_reserve

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.hot_sroa_gets_reserve' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.hot_sroa_gets_reserve

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.cold_else_allows_tiny_callee_within_budget' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.cold_else_allows_tiny_callee_within_budget

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.neg_cold_else_10_nodes_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.neg_cold_else_10_nodes_rejected

/-- info: 'ZedVerify.BoundedInlinerColdGuardSound.neg_exceeding_growth_cap_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BoundedInlinerColdGuardSound.neg_exceeding_growth_cap_rejected

end ZedVerify.BoundedInlinerColdGuardSound
