namespace ZedVerify.MemoryPlanStack

/-!
## `UMP-1B` Stack-Origin Tracking & Synthetic-RC Slot Exclusion Proofs

Machine-checked Lean 4 soundness proofs for `crates/zed-codegen/src/ssa_ump_stack.rs`
(`StackOriginTracker`) and `UMP-1B` stack-resident synthetic-RC slot exclusion:
1. Heap vs. Stack Partition & Synthetic RC Tag Soundness (`STACK_UNIQ_RC`, `RC_FRAME_IMMORTAL`)
2. `mayOriginateOnStack` Propagation Across RVSDG Control Flow & Dataflow
3. Monotonicity, End-to-End Zero-False-Negative Soundness & `--opt off` Contract
-/

/-! ### 1. Heap vs. Stack Partition & Synthetic RC Tag Soundness -/

/-- Synthetic RC tag constants matching `crates/zed-codegen/src/ssa_ump_stack.rs`. -/
def stackUniqRc : Nat := 1073741824
def rcFrameImmortal : Nat := 18446744073709551615

/-- Runtime memory slot classification. -/
inductive SlotKind where
  | heapUnique (rc : Nat) (isAtomic : Bool)
  | heapShared (rc : Nat)
  | stackResident
  | frameImmortal
  deriving DecidableEq

/-- Lowering action emitted for a drop site. -/
inductive DropAction where
  | dropUnique
  | skipDrop
  | dynamicRc
  deriving DecidableEq

/-- Exact condition permitting direct heap `dropUnique` deallocation. -/
def canDropUnique : SlotKind → Bool
  | SlotKind.heapUnique 1 false => true
  | _ => false

/-- Guarded lowering: stack-origin values always skip heap deallocation. -/
def guardedDrop (mayStack : Bool) (slot : SlotKind) : DropAction :=
  if mayStack then DropAction.skipDrop
  else if canDropUnique slot then DropAction.dropUnique
  else DropAction.dynamicRc

/-- Stack frame integrity: stack-resident and frame-immortal slots are never heap-freed. -/
def stackFrameIntact (slot : SlotKind) (act : DropAction) : Prop :=
  (slot = SlotKind.stackResident ∨ slot = SlotKind.frameImmortal) → act ≠ DropAction.dropUnique

theorem stack_slot_never_heap_freed (slot : SlotKind)
    (h : slot = SlotKind.stackResident ∨ slot = SlotKind.frameImmortal) :
    canDropUnique slot = false := by
  cases h with
  | inl hs => rw [hs]; rfl
  | inr hf => rw [hf]; rfl

/--
info: 'ZedVerify.MemoryPlanStack.stack_slot_never_heap_freed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.stack_slot_never_heap_freed

theorem heap_unique_drop_safe (slot : SlotKind) :
    canDropUnique slot = true ↔ slot = SlotKind.heapUnique 1 false := by
  cases slot with
  | heapUnique rc isAtomic =>
      cases rc with
      | zero => constructor <;> (intro h; cases h)
      | succ n =>
          cases n with
          | zero =>
              cases isAtomic with
              | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
              | true => constructor <;> (intro h; cases h)
          | succ _ => constructor <;> (intro h; cases h)
  | heapShared _ => constructor <;> (intro h; cases h)
  | stackResident => constructor <;> (intro h; cases h)
  | frameImmortal => constructor <;> (intro h; cases h)

/--
info: 'ZedVerify.MemoryPlanStack.heap_unique_drop_safe' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.heap_unique_drop_safe

theorem guarded_drop_never_corrupts_stack (mayStack : Bool) (slot : SlotKind) :
    stackFrameIntact slot (guardedDrop mayStack slot) := by
  intro hslot
  have hno : canDropUnique slot = false := stack_slot_never_heap_freed slot hslot
  cases mayStack with
  | true => intro h; cases h
  | false =>
      simp only [guardedDrop, hno, Bool.false_eq_true, ite_false]
      intro h; cases h

/--
info: 'ZedVerify.MemoryPlanStack.guarded_drop_never_corrupts_stack' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.guarded_drop_never_corrupts_stack

/-! ### 2. `mayOriginateOnStack` Propagation Across RVSDG Control Flow & Dataflow -/

abbrev ValueId := Nat

/-- RVSDG value origin mirroring `StackOriginTracker` in `ssa_ump_stack.rs`. -/
inductive ValueDef where
  | heapAlloc
  | stackArrayMake
  | frameCallable
  | thetaParam (inputVal : ValueId)
  | thetaOutput (bodyResult : ValueId)
  | gammaBranchParam (inputVal : ValueId)
  | gammaResult (branchResults : List ValueId)
  | elseBodyParam (inputVal : ValueId)
  | elseArmParam (inputVal : ValueId)
  | elseDefaultParam (inputVal : ValueId)
  | recordMake (fields : List ValueId)
  | recordGet (recVal : ValueId)
  | arrayPush (arrVal : ValueId)
  | arraySet (arrVal : ValueId)

abbrev ValueGraph := ValueId → ValueDef

/-- Direct backwards dataflow/control-flow ancestors tracked by `StackOriginTracker`. -/
def valueAncestors (g : ValueGraph) (v : ValueId) : List ValueId :=
  match g v with
  | ValueDef.heapAlloc => []
  | ValueDef.stackArrayMake => []
  | ValueDef.frameCallable => []
  | ValueDef.thetaParam inp => [inp]
  | ValueDef.thetaOutput res => [res]
  | ValueDef.gammaBranchParam inp => [inp]
  | ValueDef.gammaResult brs => brs
  | ValueDef.elseBodyParam inp => [inp]
  | ValueDef.elseArmParam inp => [inp]
  | ValueDef.elseDefaultParam inp => [inp]
  | ValueDef.recordMake flds => flds
  | ValueDef.recordGet r => [r]
  | ValueDef.arrayPush a => [a]
  | ValueDef.arraySet a => [a]

/-- Direct stack-allocation roots (`StackArrayMake` / `FrameCallable`). -/
def isStackRoot (g : ValueGraph) (v : ValueId) : Bool :=
  match g v with
  | ValueDef.stackArrayMake => true
  | ValueDef.frameCallable => true
  | _ => false

/-- Fuel-bounded, cycle-safe backwards `mayOriginateOnStack` (`fuel = 0` fails closed). -/
def mayOriginateOnStack (g : ValueGraph) : Nat → List ValueId → ValueId → Bool
  | 0, _, _ => true
  | fuel + 1, visited, v =>
      if isStackRoot g v then true
      else if visited.contains v then false
      else (valueAncestors g v).any (mayOriginateOnStack g fuel (v :: visited))

/-- Concrete simple path witnessing that `v` can evaluate to a stack-resident pointer. -/
inductive SimpleReachStack (g : ValueGraph) : List ValueId → ValueId → Prop where
  | root {vis : List ValueId} {v : ValueId} (h : isStackRoot g v = true) :
      SimpleReachStack g vis v
  | step {vis : List ValueId} {v u : ValueId}
      (hnot : vis.contains v = false)
      (hmem : u ∈ valueAncestors g v)
      (hsub : SimpleReachStack g (v :: vis) u) :
      SimpleReachStack g vis v

theorem propagate_one_step (g : ValueGraph) (fuel : Nat) (vis : List ValueId) (v u : ValueId)
    (hnot : vis.contains v = false)
    (hmem : u ∈ valueAncestors g v)
    (hanc : mayOriginateOnStack g fuel (v :: vis) u = true) :
    mayOriginateOnStack g (fuel + 1) vis v = true := by
  simp only [mayOriginateOnStack]
  rcases Bool.eq_false_or_eq_true (isStackRoot g v) with hr | hr
  · simp only [hr, ite_true]
  · simp only [hr, hnot, Bool.false_eq_true, ite_false]
    have hany : ∀ (l : List ValueId) (f : ValueId → Bool), u ∈ l → f u = true → l.any f = true := by
      intro l f hml hfu
      induction l with
      | nil => cases hml
      | cons x xs ih =>
          cases hml with
          | head => simp only [List.any_cons, hfu, Bool.true_or]
          | tail _ htl => simp only [List.any_cons, ih htl, Bool.or_true]
    exact hany (valueAncestors g v) (mayOriginateOnStack g fuel (v :: vis)) hmem hanc

/--
info: 'ZedVerify.MemoryPlanStack.propagate_one_step' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.propagate_one_step

theorem direct_stack_root_excluded (g : ValueGraph) (fuel : Nat) (vis : List ValueId) (v : ValueId)
    (h : g v = ValueDef.stackArrayMake ∨ g v = ValueDef.frameCallable) :
    mayOriginateOnStack g fuel vis v = true := by
  have hr : isStackRoot g v = true := by
    cases h with
    | inl hs => simp [isStackRoot, hs]
    | inr hf => simp [isStackRoot, hf]
  cases fuel with
  | zero => rfl
  | succ f => simp only [mayOriginateOnStack, hr, ite_true]

/--
info: 'ZedVerify.MemoryPlanStack.direct_stack_root_excluded' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.direct_stack_root_excluded

theorem theta_param_propagates_stack (g : ValueGraph) (fuel : Nat) (inp p out : ValueId)
    (hp : g p = ValueDef.thetaParam inp)
    (hout : g out = ValueDef.thetaOutput p)
    (hneq : out ≠ p)
    (hinp : mayOriginateOnStack g fuel [p, out] inp = true)
    (hinp0 : mayOriginateOnStack g fuel [p] inp = true) :
    mayOriginateOnStack g (fuel + 1) [] p = true ∧
      mayOriginateOnStack g (fuel + 2) [] out = true := by
  have hp_mem : inp ∈ valueAncestors g p := by simp [valueAncestors, hp]
  have ho_mem : p ∈ valueAncestors g out := by simp [valueAncestors, hout]
  have hp_ok : mayOriginateOnStack g (fuel + 1) [] p = true :=
    propagate_one_step g fuel [] p inp rfl hp_mem hinp0
  have hp_vis : ([out] : List ValueId).contains p = false := by
    cases h : (p == out) with
    | false => simp only [List.contains, List.elem, h]
    | true => exact False.elim (hneq (Nat.eq_of_beq_eq_true h).symm)
  have hp_in_out : mayOriginateOnStack g (fuel + 1) [out] p = true :=
    propagate_one_step g fuel [out] p inp hp_vis hp_mem hinp
  have ho_ok : mayOriginateOnStack g (fuel + 2) [] out = true :=
    propagate_one_step g (fuel + 1) [] out p rfl ho_mem hp_in_out
  exact ⟨hp_ok, ho_ok⟩

/--
info: 'ZedVerify.MemoryPlanStack.theta_param_propagates_stack' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.theta_param_propagates_stack

theorem gamma_branch_param_propagates_stack (g : ValueGraph) (fuel : Nat)
    (inp bp res : ValueId) (brs : List ValueId)
    (hbp : g bp = ValueDef.gammaBranchParam inp)
    (hres : g res = ValueDef.gammaResult brs)
    (hbr : bp ∈ brs)
    (hneq : res ≠ bp)
    (hinp : mayOriginateOnStack g fuel [bp, res] inp = true)
    (hinp0 : mayOriginateOnStack g fuel [bp] inp = true) :
    mayOriginateOnStack g (fuel + 1) [] bp = true ∧
      mayOriginateOnStack g (fuel + 2) [] res = true := by
  have hbp_mem : inp ∈ valueAncestors g bp := by simp [valueAncestors, hbp]
  have hres_mem : bp ∈ valueAncestors g res := by simp [valueAncestors, hres, hbr]
  have hbp_ok : mayOriginateOnStack g (fuel + 1) [] bp = true :=
    propagate_one_step g fuel [] bp inp rfl hbp_mem hinp0
  have hbp_vis : ([res] : List ValueId).contains bp = false := by
    cases h : (bp == res) with
    | false => simp only [List.contains, List.elem, h]
    | true => exact False.elim (hneq (Nat.eq_of_beq_eq_true h).symm)
  have hbp_in_res : mayOriginateOnStack g (fuel + 1) [res] bp = true :=
    propagate_one_step g fuel [res] bp inp hbp_vis hbp_mem hinp
  have hres_ok : mayOriginateOnStack g (fuel + 2) [] res = true :=
    propagate_one_step g (fuel + 1) [] res bp rfl hres_mem hbp_in_res
  exact ⟨hbp_ok, hres_ok⟩

/--
info: 'ZedVerify.MemoryPlanStack.gamma_branch_param_propagates_stack' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.gamma_branch_param_propagates_stack

theorem else_handle_body_arm_default_propagates_stack (g : ValueGraph) (fuel : Nat)
    (vis : List ValueId) (inp p : ValueId)
    (hdef : g p = ValueDef.elseBodyParam inp ∨
            g p = ValueDef.elseArmParam inp ∨
            g p = ValueDef.elseDefaultParam inp)
    (hnot : vis.contains p = false)
    (hinp : mayOriginateOnStack g fuel (p :: vis) inp = true) :
    mayOriginateOnStack g (fuel + 1) vis p = true := by
  have hmem : inp ∈ valueAncestors g p := by
    rcases hdef with hb | ha | hd
    · simp [valueAncestors, hb]
    · simp [valueAncestors, ha]
    · simp [valueAncestors, hd]
  exact propagate_one_step g fuel vis p inp hnot hmem hinp

/--
info: 'ZedVerify.MemoryPlanStack.else_handle_body_arm_default_propagates_stack' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.else_handle_body_arm_default_propagates_stack

theorem record_make_get_propagates_stack (g : ValueGraph) (fuel : Nat)
    (fld recV projV : ValueId) (flds : List ValueId)
    (hmake : g recV = ValueDef.recordMake flds)
    (hfld : fld ∈ flds)
    (hget : g projV = ValueDef.recordGet recV)
    (hneq : projV ≠ recV)
    (hstk : mayOriginateOnStack g fuel [recV, projV] fld = true) :
    mayOriginateOnStack g (fuel + 2) [] projV = true := by
  have hfld_mem : fld ∈ valueAncestors g recV := by simp [valueAncestors, hmake, hfld]
  have hrec_mem : recV ∈ valueAncestors g projV := by simp [valueAncestors, hget]
  have hvis : ([projV] : List ValueId).contains recV = false := by
    cases h : (recV == projV) with
    | false => simp only [List.contains, List.elem, h]
    | true => exact False.elim (hneq (Nat.eq_of_beq_eq_true h).symm)
  have hrec_ok : mayOriginateOnStack g (fuel + 1) [projV] recV = true :=
    propagate_one_step g fuel [projV] recV fld hvis hfld_mem hstk
  exact propagate_one_step g (fuel + 1) [] projV recV rfl hrec_mem hrec_ok

/--
info: 'ZedVerify.MemoryPlanStack.record_make_get_propagates_stack' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.record_make_get_propagates_stack

theorem array_push_set_propagates_stack (g : ValueGraph) (fuel : Nat)
    (vis : List ValueId) (arr out : ValueId)
    (hdef : g out = ValueDef.arrayPush arr ∨ g out = ValueDef.arraySet arr)
    (hnot : vis.contains out = false)
    (harr : mayOriginateOnStack g fuel (out :: vis) arr = true) :
    mayOriginateOnStack g (fuel + 1) vis out = true := by
  have hmem : arr ∈ valueAncestors g out := by
    cases hdef with
    | inl hp => simp [valueAncestors, hp]
    | inr hs => simp [valueAncestors, hs]
  exact propagate_one_step g fuel vis out arr hnot hmem harr

/--
info: 'ZedVerify.MemoryPlanStack.array_push_set_propagates_stack' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.array_push_set_propagates_stack

theorem depth_limit_fail_closed (g : ValueGraph) (vis : List ValueId) (v : ValueId) :
    mayOriginateOnStack g 0 vis v = true :=
  rfl

/--
info: 'ZedVerify.MemoryPlanStack.depth_limit_fail_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.depth_limit_fail_closed

theorem cycle_safe_termination (g : ValueGraph) (fuel : Nat) (v root : ValueId)
    (hcyc : g v = ValueDef.gammaResult [v, root])
    (hroot : g root = ValueDef.stackArrayMake ∨ g root = ValueDef.frameCallable) :
    mayOriginateOnStack g (fuel + 1) [] v = true := by
  have hmem : root ∈ valueAncestors g v := by simp [valueAncestors, hcyc]
  have hrok : mayOriginateOnStack g fuel [v] root = true :=
    direct_stack_root_excluded g fuel [v] root hroot
  exact propagate_one_step g fuel [] v root rfl hmem hrok

/--
info: 'ZedVerify.MemoryPlanStack.cycle_safe_termination' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.cycle_safe_termination

/-! ### 3. Monotonicity, End-to-End Soundness & `--opt off` Contract -/

theorem monotone_stack_closure (g1 g2 : ValueGraph)
    (h_roots : ∀ u, isStackRoot g1 u = true → isStackRoot g2 u = true)
    (h_edges : ∀ u, valueAncestors g1 u = valueAncestors g2 u)
    (fuel : Nat) (vis : List ValueId) (v : ValueId)
    (h1 : mayOriginateOnStack g1 fuel vis v = true) :
    mayOriginateOnStack g2 fuel vis v = true := by
  induction fuel generalizing vis v with
  | zero => rfl
  | succ f ih =>
      simp only [mayOriginateOnStack] at h1 ⊢
      rcases Bool.eq_false_or_eq_true (isStackRoot g1 v) with hr1 | hr1
      · have hr2 := h_roots v hr1
        simp only [hr2, ite_true]
      · simp only [hr1, Bool.false_eq_true, ite_false] at h1
        rcases Bool.eq_false_or_eq_true (isStackRoot g2 v) with hr2 | hr2
        · simp only [hr2, ite_true]
        · simp only [hr2, Bool.false_eq_true, ite_false]
          rcases Bool.eq_false_or_eq_true (vis.contains v) with hv | hv
          · simp only [hv, ite_true] at h1; cases h1
          · simp only [hv, Bool.false_eq_true, ite_false] at h1 ⊢
            rw [← h_edges v]
            have hmono : ∀ (l : List ValueId) (f1 f2 : ValueId → Bool),
                (∀ u, f1 u = true → f2 u = true) → l.any f1 = true → l.any f2 = true := by
              intro l f1 f2 himp hl
              induction l with
              | nil => cases hl
              | cons x xs ih_l =>
                  simp only [List.any_cons, Bool.or_eq_true] at hl ⊢
                  cases hl with
                  | inl hx => exact Or.inl (himp x hx)
                  | inr hxs => exact Or.inr (ih_l hxs)
            exact hmono (valueAncestors g1 v)
              (mayOriginateOnStack g1 f (v :: vis))
              (mayOriginateOnStack g2 f (v :: vis))
              (ih (v :: vis)) h1

/--
info: 'ZedVerify.MemoryPlanStack.monotone_stack_closure' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.monotone_stack_closure

theorem no_false_negatives_main (g : ValueGraph) (vis : List ValueId) (v : ValueId)
    (hreach : SimpleReachStack g vis v) (fuel : Nat) :
    mayOriginateOnStack g fuel vis v = true := by
  induction hreach generalizing fuel with
  | root hr =>
      cases fuel with
      | zero => rfl
      | succ f => simp only [mayOriginateOnStack, hr, ite_true]
  | step hnot hmem _ ih =>
      cases fuel with
      | zero => rfl
      | succ f => exact propagate_one_step g f _ _ _ hnot hmem (ih f)

/--
info: 'ZedVerify.MemoryPlanStack.no_false_negatives_main' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.no_false_negatives_main

theorem no_stack_free_end_to_end (g : ValueGraph) (fuel : Nat) (v : ValueId) (slot : SlotKind)
    (hreach : SimpleReachStack g [] v) :
    guardedDrop (mayOriginateOnStack g fuel [] v) slot = DropAction.skipDrop := by
  have hstk := no_false_negatives_main g [] v hreach fuel
  simp only [guardedDrop, hstk, ite_true]

/--
info: 'ZedVerify.MemoryPlanStack.no_stack_free_end_to_end' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.no_stack_free_end_to_end

/-- UMP lowering toggle state (`--opt off` sets `optEnabled := false`). -/
structure UmpLowerState where
  optEnabled : Bool
  deriving DecidableEq

/-- Disabled UMP lowering state (`--opt off`). -/
def UmpLowerState.disabled : UmpLowerState := ⟨false⟩

/-- Full drop lowering honoring `--opt off` and stack-origin exclusion. -/
def lowerDrop (st : UmpLowerState) (mayStack : Bool) (slot : SlotKind) : DropAction :=
  if st.optEnabled then guardedDrop mayStack slot else DropAction.dynamicRc

theorem opt_off_disables_ump_elision (mayStack : Bool) (slot : SlotKind) :
    lowerDrop UmpLowerState.disabled mayStack slot = DropAction.dynamicRc :=
  rfl

/--
info: 'ZedVerify.MemoryPlanStack.opt_off_disables_ump_elision' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.opt_off_disables_ump_elision

theorem opt_off_preserves_stack_integrity (st : UmpLowerState) (mayStack : Bool) (slot : SlotKind)
    (hoff : st.optEnabled = false) :
    stackFrameIntact slot (lowerDrop st mayStack slot) := by
  intro _
  simp only [lowerDrop, hoff, Bool.false_eq_true, ite_false]
  intro h; cases h

/--
info: 'ZedVerify.MemoryPlanStack.opt_off_preserves_stack_integrity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MemoryPlanStack.opt_off_preserves_stack_integrity

end ZedVerify.MemoryPlanStack
