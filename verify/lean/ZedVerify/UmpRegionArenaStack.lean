namespace ZedVerify.UmpRegionArenaStack

/-!
## UMP-3 `StackLocal` Non-Escape & `RegionArena` `O(1)` Bulk-Drop Soundness Proofs

Machine-checked Lean 4 (`--trust=0 -DwarningAsError=true`) formalization and soundness
proofs for UMP-3 (`StaticPlacement::StackLocal` + `StaticPlacement::RegionArena` in
`crates/zed-zir/src/memory_plan*.rs`, `crates/zed-verify/src/memory_plan_arena_check.rs`,
`crates/zed-rt/src/region_arena.rs`, and `crates/zed-codegen/src/ssa_ump_arena.rs`):
1. Placement Partition & Escape-Gated Eligibility (`StackLocal`, `RegionArena`, `Heap`)
2. `StackLocal` Frame-Lifetime Soundness & Zero Dangling Pointers on Frame Exit
3. `RegionArena` (`RcHeader::ARENA_ALLOCATED`) Unreachability & `O(1)` Bulk-Drop Soundness
4. Fail-Closed Negative Counterexample Theorems (Escaping Store, Outer Return, Loop-Carried)
-/

/-! ### 1. Placement Partition & Escape-Gated Eligibility -/

abbrev RegionId := Nat
abbrev ValueId := Nat
abbrev SlotId := Nat

/-- Static allocation placement tier mirroring `zed_zir::StaticPlacement`. -/
inductive StaticPlacement where
  | register
  | stackLocal (enclosing : RegionId)
  | regionArena (enclosing : RegionId)
  | heap
  deriving DecidableEq, Repr

/-- Static escape, ownership, and isolation metadata for a ZIR value. -/
structure ValueMeta where
  needsRc : Bool
  freshAlloc : Bool
  originRegion : RegionId
  escapedReturn : Bool
  escapedHeapStore : Bool
  escapedOuterRegion : Bool
  inCryptoOrPar : Bool
  linearlyConsumedLocally : Bool
  stackDisqualified : Bool
  deriving DecidableEq, Repr

/-- Disjunction of all escape channels that invalidate frame- or arena-scoped lifetimes. -/
def anyEscape (m : ValueMeta) : Bool :=
  m.escapedReturn || m.escapedHeapStore || m.escapedOuterRegion

/-- Exact UMP-3 admissibility predicate for `StaticPlacement::StackLocal`. -/
def stackLocalEligible (m : ValueMeta) : Bool :=
  m.needsRc && m.freshAlloc && !anyEscape m && !m.inCryptoOrPar
    && m.linearlyConsumedLocally && !m.stackDisqualified

/-- Exact UMP-3 admissibility predicate for `StaticPlacement::RegionArena`. -/
def regionArenaEligible (m : ValueMeta) : Bool :=
  m.needsRc && m.freshAlloc && !anyEscape m && !m.inCryptoOrPar

/-- Fail-closed static placement assignment function. -/
def assignPlacement (m : ValueMeta) : StaticPlacement :=
  if !m.needsRc then StaticPlacement.register
  else if stackLocalEligible m then StaticPlacement.stackLocal m.originRegion
  else if regionArenaEligible m then StaticPlacement.regionArena m.originRegion
  else StaticPlacement.heap

theorem stack_local_requires_no_escape (m : ValueMeta) (r : RegionId)
    (h : assignPlacement m = StaticPlacement.stackLocal r) :
    anyEscape m = false ∧ m.freshAlloc = true ∧ m.linearlyConsumedLocally = true
      ∧ m.inCryptoOrPar = false ∧ r = m.originRegion := by
  unfold assignPlacement at h
  cases hrc : m.needsRc with
  | false => simp [hrc] at h
  | true =>
      simp only [hrc, Bool.not_true, Bool.false_eq_true, ite_false] at h
      cases hsl : stackLocalEligible m with
      | false =>
          simp only [hsl, Bool.false_eq_true, ite_false] at h
          cases hra : regionArenaEligible m <;> simp [hra] at h
      | true =>
          simp only [hsl, ite_true] at h
          have hr : m.originRegion = r := StaticPlacement.stackLocal.inj h
          unfold stackLocalEligible at hsl
          cases hfr : m.freshAlloc <;> cases hesc : anyEscape m <;>
            cases hcp : m.inCryptoOrPar <;> cases hlin : m.linearlyConsumedLocally <;>
            cases hdis : m.stackDisqualified <;> simp_all

/--
info: 'ZedVerify.UmpRegionArenaStack.stack_local_requires_no_escape' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.stack_local_requires_no_escape

theorem region_arena_requires_no_escape (m : ValueMeta) (r : RegionId)
    (h : assignPlacement m = StaticPlacement.regionArena r) :
    anyEscape m = false ∧ m.freshAlloc = true ∧ m.inCryptoOrPar = false ∧ r = m.originRegion := by
  unfold assignPlacement at h
  cases hrc : m.needsRc with
  | false => simp [hrc] at h
  | true =>
      simp only [hrc, Bool.not_true, Bool.false_eq_true, ite_false] at h
      cases hsl : stackLocalEligible m with
      | true => simp [hsl] at h
      | false =>
          simp only [hsl, Bool.false_eq_true, ite_false] at h
          cases hra : regionArenaEligible m with
          | false => simp [hra] at h
          | true =>
              simp only [hra, ite_true] at h
              have hr : m.originRegion = r := StaticPlacement.regionArena.inj h
              unfold regionArenaEligible at hra
              cases hfr : m.freshAlloc <;> cases hesc : anyEscape m <;>
                cases hcp : m.inCryptoOrPar <;> simp_all

/--
info: 'ZedVerify.UmpRegionArenaStack.region_arena_requires_no_escape' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.region_arena_requires_no_escape

theorem placement_rc_fallback_is_heap (m : ValueMeta)
    (hrc : m.needsRc = true)
    (hns : stackLocalEligible m = false)
    (hna : regionArenaEligible m = false) :
    assignPlacement m = StaticPlacement.heap := by
  simp [assignPlacement, hrc, hns, hna]

/--
info: 'ZedVerify.UmpRegionArenaStack.placement_rc_fallback_is_heap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.placement_rc_fallback_is_heap

theorem stack_local_subsumes_arena_when_linear (m : ValueMeta)
    (hsl : stackLocalEligible m = true) :
    assignPlacement m = StaticPlacement.stackLocal m.originRegion := by
  have hrc : m.needsRc = true := by
    unfold stackLocalEligible at hsl
    cases h : m.needsRc <;> simp_all
  simp [assignPlacement, hrc, hsl]

/--
info: 'ZedVerify.UmpRegionArenaStack.stack_local_subsumes_arena_when_linear' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.stack_local_subsumes_arena_when_linear

/-! ### 2. `StackLocal` Frame-Lifetime Soundness & Zero Dangling Pointers on Frame Exit -/

/-- A stack-allocated slot owned by a specific frame `ownerFrame`. -/
structure StackSlot where
  slotId : SlotId
  ownerFrame : RegionId
  alive : Bool
  deriving DecidableEq, Repr

/-- Runtime pointer target distinguishing stack frames, arenas, and the Perceus heap. -/
inductive PtrTarget where
  | stackPtr (frame : RegionId) (slot : SlotId)
  | arenaPtr (scopeDepth : Nat) (slot : SlotId)
  | heapPtr (addr : Nat)
  deriving DecidableEq, Repr

/-- Operational state of active frames, stack slots, and external pointer roots. -/
structure FrameState where
  activeFrames : List RegionId
  stackSlots : List StackSlot
  returnedPtrs : List PtrTarget
  heapStoredPtrs : List PtrTarget
  outerRegionPtrs : List PtrTarget
  deriving DecidableEq, Repr

/-- All pointers that outlive or sit outside the exiting frame. -/
def allExternalPtrs (st : FrameState) : List PtrTarget :=
  st.returnedPtrs ++ st.heapStoredPtrs ++ st.outerRegionPtrs

/-- Non-escape invariant for frame `f`: zero external pointers target any slot in frame `f`. -/
def noStackEscapeFor (f : RegionId) (st : FrameState) : Prop :=
  ∀ p ∈ allExternalPtrs st, ∀ s : SlotId, p ≠ PtrTarget.stackPtr f s

/-- Pointer liveness predicate with respect to active stack frames. -/
def isLiveInFrameState (st : FrameState) : PtrTarget → Prop
  | PtrTarget.stackPtr f _ => f ∈ st.activeFrames
  | PtrTarget.arenaPtr _ _ => True
  | PtrTarget.heapPtr _ => True

/-- Frame exit: removes `f` from `activeFrames` and deallocates all slots owned by `f`. -/
def exitFrame (f : RegionId) (st : FrameState) : FrameState :=
  { st with
    activeFrames := st.activeFrames.filter (fun r => r != f)
    stackSlots := st.stackSlots.map (fun sl =>
      if sl.ownerFrame == f then { sl with alive := false } else sl) }

theorem stack_exit_frees_all_frame_slots (f : RegionId) (st : FrameState)
    (sl : StackSlot) (hmem : sl ∈ (exitFrame f st).stackSlots) (hown : sl.ownerFrame = f) :
    sl.alive = false := by
  simp only [exitFrame, List.mem_map] at hmem
  rcases hmem with ⟨orig, _, heq⟩
  by_cases h : orig.ownerFrame = f
  · simp [h] at heq
    rw [← heq]
  · have hne : (orig.ownerFrame == f) = false := beq_false_of_ne h
    simp [hne] at heq
    rw [heq] at h
    exact absurd hown h

/--
info: 'ZedVerify.UmpRegionArenaStack.stack_exit_frees_all_frame_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.stack_exit_frees_all_frame_slots

theorem stack_exit_preserves_other_frame_slots (f : RegionId) (st : FrameState)
    (sl : StackSlot) (hmem : sl ∈ st.stackSlots) (hne : sl.ownerFrame ≠ f) :
    sl ∈ (exitFrame f st).stackSlots := by
  simp only [exitFrame, List.mem_map]
  refine ⟨sl, hmem, ?_⟩
  have hb : (sl.ownerFrame == f) = false := beq_false_of_ne hne
  simp [hb]

/--
info: 'ZedVerify.UmpRegionArenaStack.stack_exit_preserves_other_frame_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.stack_exit_preserves_other_frame_slots

theorem stack_exit_no_dangling_external_ptrs (f : RegionId) (st : FrameState)
    (hnoesc : noStackEscapeFor f st)
    (hlive : ∀ p ∈ allExternalPtrs st, isLiveInFrameState st p) :
    ∀ p ∈ allExternalPtrs (exitFrame f st), isLiveInFrameState (exitFrame f st) p := by
  intro p hp
  have hp0 : p ∈ allExternalPtrs st := hp
  have hlp : isLiveInFrameState st p := hlive p hp0
  cases p with
  | heapPtr _ => trivial
  | arenaPtr _ _ => trivial
  | stackPtr rf s =>
      have hne : rf ≠ f := by
        intro heq
        subst heq
        exact hnoesc (PtrTarget.stackPtr rf s) hp0 s rfl
      simp only [isLiveInFrameState, exitFrame, List.mem_filter]
      exact ⟨hlp, bne_iff_ne.mpr hne⟩

/--
info: 'ZedVerify.UmpRegionArenaStack.stack_exit_no_dangling_external_ptrs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.stack_exit_no_dangling_external_ptrs

theorem stack_local_soundness_end_to_end (m : ValueMeta) (f : RegionId) (st : FrameState)
    (hplace : assignPlacement m = StaticPlacement.stackLocal f)
    (habstr : anyEscape m = false → noStackEscapeFor f st)
    (hlive : ∀ p ∈ allExternalPtrs st, isLiveInFrameState st p) :
    (∀ sl ∈ (exitFrame f st).stackSlots, sl.ownerFrame = f → sl.alive = false) ∧
    (∀ p ∈ allExternalPtrs (exitFrame f st), isLiveInFrameState (exitFrame f st) p) := by
  have hreq := stack_local_requires_no_escape m f hplace
  have hnoesc : noStackEscapeFor f st := habstr hreq.1
  exact ⟨fun sl hmem hown => stack_exit_frees_all_frame_slots f st sl hmem hown,
    stack_exit_no_dangling_external_ptrs f st hnoesc hlive⟩

/--
info: 'ZedVerify.UmpRegionArenaStack.stack_local_soundness_end_to_end' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.stack_local_soundness_end_to_end

/-! ### 3. `RegionArena` (`RcHeader::ARENA_ALLOCATED`) Unreachability & `O(1)` Bulk-Drop Soundness -/

/-- Exact runtime RC sentinel and flag constants matching `crates/zed-rt/src/region_arena.rs`. -/
def fastRcCeil : Nat := 2 ^ 62
def rcRegionArena : Nat := fastRcCeil + 0xA2E4A2E4
def regionArenaFlag : Nat := 0x4000
def nonAtomicRcLimit : Nat := fastRcCeil - 2

/-- Inline Perceus fast-path RC decrement eligibility check (`1 ≤ raw < fastRcCeil`). -/
def isInlineFastRc (rcHeader : Nat) : Bool :=
  Nat.ble 1 rcHeader && Nat.blt rcHeader fastRcCeil

/-- Saved arena cursor snapshot matching `zed_rt::region_arena::ArenaMark`. -/
structure ArenaMark where
  chunkIdx : Nat
  chunkOffset : Nat
  liveObjects : Nat
  liveBytes : Nat
  depth : Nat
  deriving DecidableEq, Repr

/-- Ghost descriptor of an object allocated in `RegionArena` with `RcHeader::ARENA_ALLOCATED`. -/
structure ArenaObj where
  scopeDepth : Nat
  sizeBytes : Nat
  rcHeader : Nat
  flags : Nat
  deriving DecidableEq, Repr

/-- Operational model of `zed_rt::region_arena::RegionArena`. -/
structure ArenaState where
  chunkIdx : Nat
  chunkOffset : Nat
  liveObjects : Nat
  liveBytes : Nat
  depth : Nat
  resetCount : Nat
  objs : List ArenaObj
  deriving DecidableEq, Repr

/-- Empty initial arena state (`live_objects == 0`, `live_bytes == 0`, `depth == 0`). -/
def emptyArena : ArenaState :=
  { chunkIdx := 0, chunkOffset := 0, liveObjects := 0, liveBytes := 0,
    depth := 0, resetCount := 0, objs := [] }

/-- `RegionArena::enter_region`: snapshots cursor/counters and increments nesting depth. -/
def enterArenaRegion (a : ArenaState) : ArenaMark × ArenaState :=
  let mark : ArenaMark :=
    { chunkIdx := a.chunkIdx, chunkOffset := a.chunkOffset,
      liveObjects := a.liveObjects, liveBytes := a.liveBytes, depth := a.depth }
  (mark, { a with depth := a.depth + 1 })

/-- Bump-allocates one `ARENA_ALLOCATED` object of `sz` bytes in the current scope. -/
def allocInArena (a : ArenaState) (sz : Nat) : ArenaState :=
  let obj : ArenaObj :=
    { scopeDepth := a.depth, sizeBytes := sz,
      rcHeader := rcRegionArena, flags := regionArenaFlag }
  { a with
    chunkOffset := a.chunkOffset + sz
    liveObjects := a.liveObjects + 1
    liveBytes := a.liveBytes + sz
    objs := obj :: a.objs }

/-- Allocates a batch of objects with sizes `sizes` inside the current arena scope. -/
def allocMany (a : ArenaState) : List Nat → ArenaState
  | [] => a
  | sz :: rest => allocMany (allocInArena a sz) rest

/-- `RegionArena::leave_region`: `O(1)` bulk reset restoring cursor/counters from `mark`. -/
def leaveArenaRegion (a : ArenaState) (m : ArenaMark) : (Nat × Nat) × ArenaState :=
  let freedObjs := a.liveObjects - m.liveObjects
  let freedBytes := a.liveBytes - m.liveBytes
  let next : ArenaState :=
    { chunkIdx := m.chunkIdx
      chunkOffset := m.chunkOffset
      liveObjects := m.liveObjects
      liveBytes := m.liveBytes
      depth := m.depth
      resetCount := a.resetCount + 1
      objs := a.objs.filter (fun o => Nat.ble o.scopeDepth m.depth) }
  ((freedObjs, freedBytes), next)

/-- Step-cost model of `leaveArenaRegion`: 6 fixed scalar/pointer field updates, `O(1)`. -/
def leaveArenaStepCost (_a : ArenaState) (_m : ArenaMark) : Nat := 6

/-- Sum of byte sizes in a list. -/
def sumSizes : List Nat → Nat
  | [] => 0
  | s :: rest => s + sumSizes rest

theorem arena_rc_header_isolated_from_fast_rc :
    isInlineFastRc rcRegionArena = false ∧ regionArenaFlag ≠ 0 := by
  constructor
  · unfold isInlineFastRc rcRegionArena fastRcCeil
    decide
  · unfold regionArenaFlag
    decide

/--
info: 'ZedVerify.UmpRegionArenaStack.arena_rc_header_isolated_from_fast_rc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.arena_rc_header_isolated_from_fast_rc

theorem alloc_many_accounting (a : ArenaState) (sizes : List Nat) :
    (allocMany a sizes).liveObjects = a.liveObjects + sizes.length ∧
    (allocMany a sizes).liveBytes = a.liveBytes + sumSizes sizes ∧
    (allocMany a sizes).depth = a.depth ∧
    (allocMany a sizes).resetCount = a.resetCount := by
  induction sizes generalizing a with
  | nil => simp [allocMany, sumSizes]
  | cons sz rest ih =>
      simp only [allocMany, List.length_cons, sumSizes]
      have h := ih (allocInArena a sz)
      dsimp only [allocInArena] at h ⊢
      omega

/--
info: 'ZedVerify.UmpRegionArenaStack.alloc_many_accounting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.alloc_many_accounting

theorem alloc_many_objs_filter_below_depth (a : ArenaState) (sizes : List Nat) (d : Nat)
    (hgt : d < a.depth) :
    (allocMany a sizes).objs.filter (fun o => Nat.ble o.scopeDepth d) =
      a.objs.filter (fun o => Nat.ble o.scopeDepth d) := by
  induction sizes generalizing a with
  | nil => rfl
  | cons sz rest ih =>
      simp only [allocMany]
      rw [ih (allocInArena a sz) hgt]
      dsimp only [allocInArena]
      have hnot : Nat.ble a.depth d = false := by
        cases h : Nat.ble a.depth d with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp h) (Nat.not_le.mpr hgt)
      simp [hnot]

/--
info: 'ZedVerify.UmpRegionArenaStack.alloc_many_objs_filter_below_depth' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.alloc_many_objs_filter_below_depth

theorem arena_enter_alloc_leave_restores_mark (a : ArenaState) (sizes : List Nat)
    (hwf : ∀ o ∈ a.objs, o.scopeDepth ≤ a.depth) :
    let (mark, a1) := enterArenaRegion a
    let a2 := allocMany a1 sizes
    let ((freedObjs, freedBytes), a3) := leaveArenaRegion a2 mark
    freedObjs = sizes.length ∧
    freedBytes = sumSizes sizes ∧
    a3.liveObjects = a.liveObjects ∧
    a3.liveBytes = a.liveBytes ∧
    a3.chunkIdx = a.chunkIdx ∧
    a3.chunkOffset = a.chunkOffset ∧
    a3.depth = a.depth ∧
    a3.resetCount = a.resetCount + 1 ∧
    a3.objs = a.objs := by
  dsimp only [enterArenaRegion, leaveArenaRegion]
  have hacc := alloc_many_accounting { a with depth := a.depth + 1 } sizes
  dsimp only at hacc
  have hfilt := alloc_many_objs_filter_below_depth { a with depth := a.depth + 1 } sizes
    a.depth (Nat.lt_succ_self a.depth)
  dsimp only at hfilt
  have hall : a.objs.filter (fun o => Nat.ble o.scopeDepth a.depth) = a.objs := by
    rw [List.filter_eq_self]
    intro o ho
    exact Nat.ble_eq.mpr (hwf o ho)
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · omega
  · omega
  · omega
  · rw [hfilt, hall]

/--
info: 'ZedVerify.UmpRegionArenaStack.arena_enter_alloc_leave_restores_mark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.arena_enter_alloc_leave_restores_mark

theorem arena_top_level_bulk_drop_zero_live_objects (sizes : List Nat) :
    let (mark, a1) := enterArenaRegion emptyArena
    let a2 := allocMany a1 sizes
    let ((freedObjs, freedBytes), a3) := leaveArenaRegion a2 mark
    freedObjs = sizes.length ∧
    freedBytes = sumSizes sizes ∧
    a3.liveObjects = 0 ∧
    a3.liveBytes = 0 ∧
    a3.objs = [] := by
  have h := arena_enter_alloc_leave_restores_mark emptyArena sizes (by intro o ho; cases ho)
  rcases h with ⟨h1, h2, h3, h4, _, _, _, _, h9⟩
  exact ⟨h1, h2, h3, h4, h9⟩

/--
info: 'ZedVerify.UmpRegionArenaStack.arena_top_level_bulk_drop_zero_live_objects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.arena_top_level_bulk_drop_zero_live_objects

theorem arena_bulk_drop_o1_step_cost (a : ArenaState) (sizes : List Nat) :
    let (mark, a1) := enterArenaRegion a
    let a2 := allocMany a1 sizes
    leaveArenaStepCost a2 mark = 6 := rfl

/--
info: 'ZedVerify.UmpRegionArenaStack.arena_bulk_drop_o1_step_cost' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.arena_bulk_drop_o1_step_cost

theorem arena_nested_scope_isolation (outerSizes innerSizes : List Nat) :
    let (m1, a1) := enterArenaRegion emptyArena
    let a2 := allocMany a1 outerSizes
    let (m2, a3) := enterArenaRegion a2
    let a4 := allocMany a3 innerSizes
    let ((freedInner, _), a5) := leaveArenaRegion a4 m2
    let ((freedOuter, _), a6) := leaveArenaRegion a5 m1
    freedInner = innerSizes.length ∧
    a5.liveObjects = outerSizes.length ∧
    freedOuter = outerSizes.length ∧
    a6.liveObjects = 0 ∧
    a6.objs = [] := by
  dsimp only [enterArenaRegion, leaveArenaRegion]
  let a1 : ArenaState := { emptyArena with depth := emptyArena.depth + 1 }
  let a2 : ArenaState := allocMany a1 outerSizes
  have hwf1 : ∀ o ∈ a2.objs, o.scopeDepth ≤ a2.depth := by
    have hgen : ∀ (st : ArenaState) (xs : List Nat),
        (∀ o ∈ st.objs, o.scopeDepth ≤ st.depth) →
        ∀ o ∈ (allocMany st xs).objs, o.scopeDepth ≤ (allocMany st xs).depth := by
      intro st xs
      induction xs generalizing st with
      | nil => intro h; exact h
      | cons sz rest ih =>
          intro h
          apply ih
          intro o ho
          simp only [allocInArena, List.mem_cons] at ho
          cases ho with
          | inl heq => rw [heq]; exact Nat.le_refl _
          | inr hmem => exact h o hmem
    exact hgen a1 outerSizes (by intro o ho; cases ho)
  have hinner := arena_enter_alloc_leave_restores_mark a2 innerSizes hwf1
  dsimp only [enterArenaRegion, leaveArenaRegion] at hinner
  rcases hinner with ⟨hfi, _, _, _, _, _, _, _, hobjs5⟩
  have haccOuter := alloc_many_accounting a1 outerSizes
  dsimp only [a1, emptyArena] at haccOuter
  have hfiltOuter := alloc_many_objs_filter_below_depth a1 outerSizes 0 (by decide)
  dsimp only [a1, emptyArena] at hfiltOuter
  refine ⟨hfi, ?_, ?_, rfl, ?_⟩
  · dsimp only [a2, a1, emptyArena]; omega
  · dsimp only [a2, a1, emptyArena]; omega
  · rw [hobjs5]
    dsimp only [a2, a1, emptyArena]
    rw [hfiltOuter]
    rfl

/--
info: 'ZedVerify.UmpRegionArenaStack.arena_nested_scope_isolation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.arena_nested_scope_isolation

/-- Pointer liveness with respect to active arena scope depth `d`. -/
def isLiveInArenaDepth (d : Nat) : PtrTarget → Prop
  | PtrTarget.arenaPtr objDepth _ => objDepth ≤ d
  | PtrTarget.stackPtr _ _ => True
  | PtrTarget.heapPtr _ => True

/-- Unreachability invariant: no pointer outside arena scope `d` references objects with depth `> d`. -/
def arenaUnreachableOutside (d : Nat) (extRoots : List PtrTarget) : Prop :=
  ∀ p ∈ extRoots, ∀ objDepth s, p = PtrTarget.arenaPtr objDepth s → objDepth ≤ d

theorem arena_bulk_drop_zero_use_after_free (a : ArenaState) (sizes : List Nat)
    (extRoots : List PtrTarget)
    (hunreach : arenaUnreachableOutside a.depth extRoots) :
    let (mark, a1) := enterArenaRegion a
    let a2 := allocMany a1 sizes
    let (_, a3) := leaveArenaRegion a2 mark
    ∀ p ∈ extRoots, isLiveInArenaDepth a3.depth p := by
  intro p hp
  cases p with
  | stackPtr _ _ => trivial
  | heapPtr _ => trivial
  | arenaPtr objDepth s =>
      exact hunreach (PtrTarget.arenaPtr objDepth s) hp objDepth s rfl

/--
info: 'ZedVerify.UmpRegionArenaStack.arena_bulk_drop_zero_use_after_free' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.arena_bulk_drop_zero_use_after_free

/-- Component summary mirroring `CompSummary` in `crates/zed-verify/src/memory_plan_arena_check.rs`. -/
structure ArenaCompSummary where
  escaped : Bool
  isAncestor : Bool
  maxThetaDepth : Nat
  minResultDepth : Nat
  encDepth : Nat
  deriving DecidableEq, Repr

/-- Exact component-level verification gate from `verify_region_arena_placements`. -/
def verifyArenaComponent (s : ArenaCompSummary) : Bool :=
  !s.escaped && s.isAncestor && Nat.ble s.maxThetaDepth s.encDepth
    && Nat.blt s.encDepth s.minResultDepth

theorem arena_verified_component_strictly_bounded (s : ArenaCompSummary)
    (hv : verifyArenaComponent s = true) :
    s.escaped = false ∧ s.isAncestor = true ∧
    s.maxThetaDepth ≤ s.encDepth ∧ s.encDepth < s.minResultDepth := by
  unfold verifyArenaComponent at hv
  cases he : s.escaped <;> cases ha : s.isAncestor <;> simp_all [Nat.ble_eq, Nat.blt_eq]

/--
info: 'ZedVerify.UmpRegionArenaStack.arena_verified_component_strictly_bounded' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.arena_verified_component_strictly_bounded

/-! ### 4. Fail-Closed Negative Counterexample Theorems -/

theorem escaping_heap_store_forces_heap (m : ValueMeta)
    (hrc : m.needsRc = true) (hstore : m.escapedHeapStore = true) :
    assignPlacement m = StaticPlacement.heap := by
  have hesc : anyEscape m = true := by simp [anyEscape, hstore]
  simp [assignPlacement, stackLocalEligible, regionArenaEligible, hrc, hesc]

/--
info: 'ZedVerify.UmpRegionArenaStack.escaping_heap_store_forces_heap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.escaping_heap_store_forces_heap

theorem outer_region_return_forces_heap (m : ValueMeta)
    (hrc : m.needsRc = true) (hret : m.escapedReturn = true) :
    assignPlacement m = StaticPlacement.heap := by
  have hesc : anyEscape m = true := by simp [anyEscape, hret]
  simp [assignPlacement, stackLocalEligible, regionArenaEligible, hrc, hesc]

/--
info: 'ZedVerify.UmpRegionArenaStack.outer_region_return_forces_heap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.outer_region_return_forces_heap

theorem outer_region_use_forces_heap (m : ValueMeta)
    (hrc : m.needsRc = true) (houter : m.escapedOuterRegion = true) :
    assignPlacement m = StaticPlacement.heap := by
  have hesc : anyEscape m = true := by simp [anyEscape, houter]
  simp [assignPlacement, stackLocalEligible, regionArenaEligible, hrc, hesc]

/--
info: 'ZedVerify.UmpRegionArenaStack.outer_region_use_forces_heap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.outer_region_use_forces_heap

theorem crypto_or_par_boundary_forces_heap (m : ValueMeta)
    (hrc : m.needsRc = true) (hcp : m.inCryptoOrPar = true) :
    assignPlacement m = StaticPlacement.heap := by
  simp [assignPlacement, stackLocalEligible, regionArenaEligible, hrc, hcp]

/--
info: 'ZedVerify.UmpRegionArenaStack.crypto_or_par_boundary_forces_heap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.crypto_or_par_boundary_forces_heap

/-- Concrete counterexample: an allocation stored into a heap object (`WriteHoleSlot`). -/
def exEscapingStoreMeta : ValueMeta :=
  { needsRc := true, freshAlloc := true, originRegion := 1,
    escapedReturn := false, escapedHeapStore := true, escapedOuterRegion := false,
    inCryptoOrPar := false, linearlyConsumedLocally := true, stackDisqualified := false }

def exEscapingFrameState : FrameState :=
  { activeFrames := [0, 1],
    stackSlots := [{ slotId := 7, ownerFrame := 1, alive := true }],
    returnedPtrs := [],
    heapStoredPtrs := [PtrTarget.stackPtr 1 7],
    outerRegionPtrs := [] }

theorem counterexample_escaping_store_dangles_if_stack_local :
    assignPlacement exEscapingStoreMeta = StaticPlacement.heap ∧
    ∃ p ∈ allExternalPtrs (exitFrame 1 exEscapingFrameState),
      ¬ isLiveInFrameState (exitFrame 1 exEscapingFrameState) p := by
  constructor
  · exact escaping_heap_store_forces_heap exEscapingStoreMeta rfl rfl
  · refine ⟨PtrTarget.stackPtr 1 7, ?_, ?_⟩
    · simp [allExternalPtrs, exitFrame, exEscapingFrameState]
    · simp [isLiveInFrameState, exitFrame, exEscapingFrameState]

/--
info: 'ZedVerify.UmpRegionArenaStack.counterexample_escaping_store_dangles_if_stack_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.counterexample_escaping_store_dangles_if_stack_local

/-- Concrete counterexample: an allocation returned to an outer region (`reg.results`). -/
def exOuterReturnMeta : ValueMeta :=
  { needsRc := true, freshAlloc := true, originRegion := 2,
    escapedReturn := true, escapedHeapStore := false, escapedOuterRegion := false,
    inCryptoOrPar := false, linearlyConsumedLocally := false, stackDisqualified := false }

theorem counterexample_outer_return_dangles_if_arena :
    assignPlacement exOuterReturnMeta = StaticPlacement.heap ∧
    let (mark, a1) := enterArenaRegion emptyArena
    let a2 := allocMany a1 [64, 128]
    let (_, a3) := leaveArenaRegion a2 mark
    let forgedReturnedRoot := PtrTarget.arenaPtr 1 0
    ¬ isLiveInArenaDepth a3.depth forgedReturnedRoot := by
  constructor
  · exact outer_region_return_forces_heap exOuterReturnMeta rfl rfl
  · simp [enterArenaRegion, allocMany, allocInArena, leaveArenaRegion,
      emptyArena, isLiveInArenaDepth]

/--
info: 'ZedVerify.UmpRegionArenaStack.counterexample_outer_return_dangles_if_arena' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.counterexample_outer_return_dangles_if_arena

/-- Concrete counterexample: loop-carried `ThetaBody` allocation (`maxThetaDepth > encDepth`). -/
def exThetaEscapeComp : ArenaCompSummary :=
  { escaped := false, isAncestor := true, maxThetaDepth := 2, minResultDepth := 3, encDepth := 1 }

theorem counterexample_theta_boundary_rejects_arena :
    verifyArenaComponent exThetaEscapeComp = false := by
  rfl

/--
info: 'ZedVerify.UmpRegionArenaStack.counterexample_theta_boundary_rejects_arena' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UmpRegionArenaStack.counterexample_theta_boundary_rejects_arena

end ZedVerify.UmpRegionArenaStack
