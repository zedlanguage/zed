/-
  Zero-Trust Lean 4 Soundness Proof for Vertical Fusion Certificate Replay
  Ordering, Keypath Source-Use Accounting, Orphan/Alias Rejection, and
  Keypath Lineage Bijections under Law M1/M5 (`zed-verify::fuse_check::replay_vert`).
  Covers Wave 4 Bug #4 (high-consumer `1 + keypath_source_uses`) and Bug #7 (`Range` carrier).
-/
namespace ZedVerify.VerticalFusionReplayOrder

/-! ## 1. Keypath Source-Use Accounting (Wave 4 Bug #4) -/
structure KeyPathEntry where
  outVal : Nat
  srcVal : Option Nat
  tag : Nat
  deriving DecidableEq, Repr

def keypathSourceUses (kps : List KeyPathEntry) (outVal src : Nat) : Nat :=
  (kps.filter (fun kp => kp.outVal == outVal && kp.srcVal == some src)).length

def totalKeypathSrcUses (kps : List KeyPathEntry) (src : Nat) : Nat :=
  (kps.filter (fun kp => kp.srcVal == some src)).length

def expectedHighConsumerUses (kps : List KeyPathEntry) (outVal src : Nat) : Nat :=
  1 + keypathSourceUses kps outVal src

/-- Theorem 1: Keypath source uses owned by `outVal` never exceed total keypath uses of `src`. -/
theorem keypath_source_uses_le_total (kps : List KeyPathEntry) (outVal src : Nat) :
    keypathSourceUses kps outVal src ≤ totalKeypathSrcUses kps src := by
  induction kps with
  | nil => exact Nat.le_refl 0
  | cons kp rest ih =>
    simp only [keypathSourceUses, totalKeypathSrcUses, List.filter_cons]
    cases hs : (kp.srcVal == some src)
    · simp only [Bool.and_false]; exact ih
    · cases ho : (kp.outVal == outVal)
      · simp only [Bool.false_and, ↓reduceIte, List.length_cons]
        exact Nat.le_trans ih (Nat.le_succ _)
      · simp only [Bool.and_self, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ ih
/--
info: 'ZedVerify.VerticalFusionReplayOrder.keypath_source_uses_le_total' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.keypath_source_uses_le_total
/-- Theorem 2 (Wave 4 Bug #4): When `src` has 1 direct operand use and all keypaths
    referencing `src` belong to `outVal`, `VerifyIndex::use_count` equals `1 + keypathSourceUses`. -/
theorem high_consumer_use_budget_exact (kps : List KeyPathEntry) (outVal src : Nat)
    (hOwn : ∀ kp ∈ kps, kp.srcVal = some src → kp.outVal = outVal) :
    1 + totalKeypathSrcUses kps src = expectedHighConsumerUses kps outVal src := by
  simp only [expectedHighConsumerUses]; congr 1
  induction kps with
  | nil => rfl
  | cons kp rest ih =>
    have ih' := ih (fun k hk => hOwn k (List.mem_cons_of_mem kp hk))
    simp only [totalKeypathSrcUses, keypathSourceUses, List.filter_cons]
    cases hs : (kp.srcVal == some src)
    · simp only [Bool.and_false]; exact ih'
    · have ho : (kp.outVal == outVal) = true :=
        beq_iff_eq.mpr (hOwn kp (List.mem_cons_self ..) (beq_iff_eq.mp hs))
      simp only [ho, Bool.and_self, ↓reduceIte, List.length_cons]; exact congrArg Nat.succ ih'
/--
info: 'ZedVerify.VerticalFusionReplayOrder.high_consumer_use_budget_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.high_consumer_use_budget_exact
/-- Theorem 3: Any external keypath referencing `src` with `kp.outVal ≠ outVal` strictly
    exceeds the high-consumer use budget and is rejected as `EscapingIntermediate`. -/
theorem escaping_external_keypath_detected (kps : List KeyPathEntry) (outVal src : Nat)
    (hExt : ∃ kp ∈ kps, kp.srcVal = some src ∧ kp.outVal ≠ outVal) :
    expectedHighConsumerUses kps outVal src < 1 + totalKeypathSrcUses kps src := by
  simp only [expectedHighConsumerUses]; apply Nat.add_lt_add_left
  induction kps with
  | nil => rcases hExt with ⟨_, hmem, _⟩; cases hmem
  | cons kp rest ih =>
    simp only [keypathSourceUses, totalKeypathSrcUses, List.filter_cons]
    rcases hExt with ⟨k, hmem, hsrc, hout⟩
    cases hmem with
    | head =>
      have hsf : (kp.srcVal == some src) = true := beq_iff_eq.mpr hsrc
      have hof : (kp.outVal == outVal) = false := beq_false_of_ne hout
      simp only [hsf, hof, Bool.false_and, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (keypath_source_uses_le_total rest outVal src)
    | tail _ hmem' =>
      have hlt := ih ⟨k, hmem', hsrc, hout⟩
      cases hs : (kp.srcVal == some src)
      · simp only [Bool.and_false]; exact hlt
      · cases ho : (kp.outVal == outVal)
        · simp only [Bool.false_and, ↓reduceIte, List.length_cons]
          exact Nat.lt_trans hlt (Nat.lt_succ_self _)
        · simp only [Bool.and_self, ↓reduceIte, List.length_cons]
          exact Nat.succ_lt_succ hlt
/--
info: 'ZedVerify.VerticalFusionReplayOrder.escaping_external_keypath_detected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.escaping_external_keypath_detected
/-- Theorem 4: Any extra direct operand use (`directUses ≥ 2`) strictly exceeds the budget. -/
theorem escaping_extra_operand_use_detected (kps : List KeyPathEntry) (outVal src directUses : Nat)
    (hDirect : 2 ≤ directUses) :
    expectedHighConsumerUses kps outVal src < directUses + totalKeypathSrcUses kps src := by
  have hle := keypath_source_uses_le_total kps outVal src
  simp only [expectedHighConsumerUses]; omega
/--
info: 'ZedVerify.VerticalFusionReplayOrder.escaping_extra_operand_use_detected' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.escaping_extra_operand_use_detected
/-- Theorem 5 (Negative Control): Pre-fix hardcoded budget `1` falsely rejects a valid
    high-consumer carrying one self-keypath entry, whereas `expectedHighConsumerUses` accepts. -/
theorem neg_bug4_hardcoded_one_false_reject :
    let kps : List KeyPathEntry := [{ outVal := 20, srcVal := some 10, tag := 1 }]
    1 ≠ 1 + totalKeypathSrcUses kps 10 ∧
      expectedHighConsumerUses kps 20 10 = 1 + totalKeypathSrcUses kps 10 := by decide
/--
info: 'ZedVerify.VerticalFusionReplayOrder.neg_bug4_hardcoded_one_false_reject' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.neg_bug4_hardcoded_one_false_reject
/-! ## 2. Consumer-Before-Producer Order & Orphan/Alias Rejection -/
structure StageNode where
  nid : Nat
  reg : Nat
  pos : Nat
  srcVal : Nat
  outVal : Nat
  expectedUses : Nat
  deriving DecidableEq, Repr

def findProducer (prods : List StageNode) (val : Nat) : Option StageNode :=
  prods.find? (fun p => p.outVal == val)

def walkStep (prods : List StageNode) (useCount : Nat → Nat) (consReg : Nat)
    (curVal curUses prevPos : Nat) (claimed seenVals : List Nat) :
    Option (StageNode × List Nat × List Nat) :=
  if seenVals.contains curVal then none
  else match findProducer prods curVal with
  | none => none
  | some p =>
    if claimed.contains p.nid then none
    else if useCount curVal != curUses then none
    else if p.reg != consReg || !(p.pos < prevPos) then none
    else some (p, p.nid :: claimed, curVal :: seenVals)

def walkChain (prods : List StageNode) (useCount : Nat → Nat) (consReg : Nat) :
    Nat → Nat → Nat → Nat → List Nat → List Nat → List Nat → Option (Nat × List Nat × List Nat)
  | 0, curVal, _, _, claimed, _, chain =>
    if chain.isEmpty then none else some (curVal, claimed, chain)
  | fuel + 1, curVal, curUses, prevPos, claimed, seenVals, chain =>
    if seenVals.contains curVal then
      if chain.isEmpty then none else some (curVal, claimed, chain)
    else match findProducer prods curVal with
    | none => if chain.isEmpty then none else some (curVal, claimed, chain)
    | some p =>
      if claimed.contains p.nid then none
      else if useCount curVal != curUses then none
      else if p.reg != consReg || !(p.pos < prevPos) then none
      else walkChain prods useCount consReg fuel p.srcVal p.expectedUses p.pos
        (p.nid :: claimed) (curVal :: seenVals) (p.nid :: chain)

/-- Theorem 6: `walkChain` monotonically extends the claimed producer set. -/
theorem walk_chain_preserves_claimed_subset (prods : List StageNode) (useCount : Nat → Nat)
    (consReg fuel curVal curUses prevPos : Nat) (claimed seenVals chain : List Nat)
    (root : Nat) (claimed' chain' : List Nat)
    (h : walkChain prods useCount consReg fuel curVal curUses prevPos claimed seenVals chain =
      some (root, claimed', chain')) :
    ∀ x ∈ claimed, x ∈ claimed' := by
  induction fuel generalizing curVal curUses prevPos claimed seenVals chain with
  | zero =>
    simp only [walkChain] at h; split at h
    · cases h
    · injection h with h'; cases h'; exact fun _ hx => hx
  | succ f ih =>
    simp only [walkChain] at h; split at h
    · split at h
      · cases h
      · injection h with h'; cases h'; exact fun _ hx => hx
    · cases hf : findProducer prods curVal with
      | none =>
        rw [hf] at h; simp only at h; split at h
        · cases h
        · injection h with h'; cases h'; exact fun _ hx => hx
      | some p =>
        rw [hf] at h; simp only at h
        split at h; · cases h
        · split at h; · cases h
          · split at h; · cases h
            · intro x hx
              exact ih p.srcVal p.expectedUses p.pos (p.nid :: claimed) (curVal :: seenVals)
                (p.nid :: chain) h x (List.mem_cons_of_mem p.nid hx)
/--
info: 'ZedVerify.VerticalFusionReplayOrder.walk_chain_preserves_claimed_subset' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.walk_chain_preserves_claimed_subset
/-- Theorem 7: `walkChain` preserves `Nodup` on `claimed`, preventing double-claiming. -/
theorem walk_chain_claimed_nodup (prods : List StageNode) (useCount : Nat → Nat)
    (consReg fuel curVal curUses prevPos : Nat) (claimed seenVals chain : List Nat)
    (root : Nat) (claimed' chain' : List Nat) (hnd : claimed.Nodup)
    (h : walkChain prods useCount consReg fuel curVal curUses prevPos claimed seenVals chain =
      some (root, claimed', chain')) :
    claimed'.Nodup := by
  induction fuel generalizing curVal curUses prevPos claimed seenVals chain with
  | zero =>
    simp only [walkChain] at h; split at h
    · cases h
    · injection h with h'; cases h'; exact hnd
  | succ f ih =>
    simp only [walkChain] at h; split at h
    · split at h
      · cases h
      · injection h with h'; cases h'; exact hnd
    · cases hf : findProducer prods curVal with
      | none =>
        rw [hf] at h; simp only at h; split at h
        · cases h
        · injection h with h'; cases h'; exact hnd
      | some p =>
        rw [hf] at h; simp only at h
        split at h; · cases h
        · rename_i hnotc; split at h; · cases h
          · split at h; · cases h
            · have hnotmem : p.nid ∉ claimed := fun hm => hnotc (List.contains_iff_mem.mpr hm)
              exact ih p.srcVal p.expectedUses p.pos (p.nid :: claimed) (curVal :: seenVals)
                (p.nid :: chain) (List.nodup_cons.mpr ⟨hnotmem, hnd⟩) h
/--
info: 'ZedVerify.VerticalFusionReplayOrder.walk_chain_claimed_nodup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.walk_chain_claimed_nodup
/-- Theorem 8: Every `walkStep` enforces same-region strict consumer-before-producer order. -/
theorem walk_step_enforces_dep_order (prods : List StageNode) (useCount : Nat → Nat)
    (consReg curVal curUses prevPos : Nat) (claimed seenVals : List Nat)
    (p : StageNode) (claimed' seen' : List Nat)
    (h : walkStep prods useCount consReg curVal curUses prevPos claimed seenVals =
      some (p, claimed', seen')) :
    p.reg = consReg ∧ p.pos < prevPos ∧ p.nid ∉ claimed ∧ useCount curVal = curUses := by
  simp only [walkStep] at h; split at h; · cases h
  · cases hf : findProducer prods curVal with
    | none => rw [hf] at h; cases h
    | some q =>
      rw [hf] at h; simp only at h
      split at h; · cases h
      · rename_i hnotc; split at h; · cases h
        · rename_i huc; split at h; · cases h
          · rename_i hord
            injection h with h'; cases h'
            have hnotmem : p.nid ∉ claimed := fun hm => hnotc (List.contains_iff_mem.mpr hm)
            have hueq : useCount curVal = curUses := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at huc; exact huc
            simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
              decide_eq_false_iff_not, not_or, Decidable.not_not] at hord
            exact ⟨hord.1, hord.2, hnotmem, hueq⟩
/--
info: 'ZedVerify.VerticalFusionReplayOrder.walk_step_enforces_dep_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.walk_step_enforces_dep_order
/-- Theorem 9: An already-claimed (aliased) intermediate producer is rejected by `walkStep`. -/
theorem aliased_producer_rejected (prods : List StageNode) (useCount : Nat → Nat)
    (consReg curVal curUses prevPos : Nat) (claimed seenVals : List Nat) (p : StageNode)
    (hfind : findProducer prods curVal = some p) (hclaimed : p.nid ∈ claimed) :
    walkStep prods useCount consReg curVal curUses prevPos claimed seenVals = none := by
  have hc : claimed.contains p.nid = true := List.contains_iff_mem.mpr hclaimed
  simp only [walkStep]; split
  · rfl
  · rw [hfind]; simp only [hc, ↓reduceIte]
/--
info: 'ZedVerify.VerticalFusionReplayOrder.aliased_producer_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.aliased_producer_rejected
/-- Theorem 10: Out-of-order producer (`prevPos ≤ p.pos`) is rejected by `walkStep`. -/
theorem out_of_order_producer_rejected (prods : List StageNode) (useCount : Nat → Nat)
    (consReg curVal curUses prevPos : Nat) (claimed seenVals : List Nat) (p : StageNode)
    (hfind : findProducer prods curVal = some p) (hbad : prevPos ≤ p.pos) :
    walkStep prods useCount consReg curVal curUses prevPos claimed seenVals = none := by
  simp only [walkStep]; split
  · rfl
  · rw [hfind]; simp only
    split; · rfl
    · split; · rfl
      · have hnotlt : ¬ (p.pos < prevPos) := Nat.not_lt.mpr hbad
        simp [hnotlt]
/--
info: 'ZedVerify.VerticalFusionReplayOrder.out_of_order_producer_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.out_of_order_producer_rejected
/-- Theorem 11: Cross-region producer (`p.reg ≠ consReg`) is rejected by `walkStep`. -/
theorem cross_region_producer_rejected (prods : List StageNode) (useCount : Nat → Nat)
    (consReg curVal curUses prevPos : Nat) (claimed seenVals : List Nat) (p : StageNode)
    (hfind : findProducer prods curVal = some p) (hreg : p.reg ≠ consReg) :
    walkStep prods useCount consReg curVal curUses prevPos claimed seenVals = none := by
  simp only [walkStep]; split
  · rfl
  · rw [hfind]; simp only
    split; · rfl
    · split; · rfl
      · simp [bne_iff_ne.mpr hreg]
/--
info: 'ZedVerify.VerticalFusionReplayOrder.cross_region_producer_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.cross_region_producer_rejected
/-- Helper theorem: A duplicate-free proper subset of `l₂` has strictly smaller length. -/
theorem nodup_strict_sublist_length {α : Type} [DecidableEq α]
    (l₁ l₂ : List α) (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂)
    (hmiss : ∃ y ∈ l₂, y ∉ l₁) : l₁.length < l₂.length := by
  induction l₁ generalizing l₂ with
  | nil =>
    rcases hmiss with ⟨y, hy, _⟩
    cases l₂ with | nil => cases hy | cons _ _ => exact Nat.zero_lt_succ _
  | cons a t ih =>
    have ha_in : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_not_t (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    rcases hmiss with ⟨y, hy_in, hy_not⟩
    have hy_ne : y ≠ a := fun heq => hy_not (heq ▸ List.mem_cons_self ..)
    have hy_not_t : y ∉ t := fun ht => hy_not (List.mem_cons_of_mem a ht)
    have hlt := ih (l₂.erase a) hnd_t hsub' ⟨y, (List.mem_erase_of_ne hy_ne).mpr hy_in, hy_not_t⟩
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha_in]
      exact Nat.sub_add_cancel (List.length_pos_of_mem ha_in)
    simp only [List.length_cons]; omega
/--
info: 'ZedVerify.VerticalFusionReplayOrder.nodup_strict_sublist_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.nodup_strict_sublist_length
/-- Theorem 12 (Orphaned Producer Rejection): Any unconsumed producer causes
    `claimed.length ≠ prodIds.length`, rejecting the certificate. -/
theorem orphaned_producer_rejected (claimed prodIds : List Nat)
    (hnd : claimed.Nodup) (hsub : ∀ x ∈ claimed, x ∈ prodIds)
    (horphan : ∃ p ∈ prodIds, p ∉ claimed) :
    claimed.length ≠ prodIds.length :=
  Nat.ne_of_lt (nodup_strict_sublist_length claimed prodIds hnd hsub horphan)
/--
info: 'ZedVerify.VerticalFusionReplayOrder.orphaned_producer_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.orphaned_producer_rejected
/-- Theorem 13: An empty vertical chain (consumer with no matching producer) is rejected. -/
theorem empty_chain_rejected (prods : List StageNode) (useCount : Nat → Nat)
    (consReg curVal curUses prevPos : Nat) (claimed seenVals : List Nat)
    (hnone : findProducer prods curVal = none) :
    walkChain prods useCount consReg 1 curVal curUses prevPos claimed seenVals [] = none := by
  simp only [walkChain]; split
  · rfl
  · rw [hnone]; rfl
/--
info: 'ZedVerify.VerticalFusionReplayOrder.empty_chain_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.empty_chain_rejected
/-! ## 3. Keypath Lineage Bijection Preservation under Law M1/M5 -/
def remapKeyPath (f : Nat → Nat) (kp : KeyPathEntry) : KeyPathEntry :=
  { outVal := f kp.outVal, srcVal := kp.srcVal.map f, tag := kp.tag }

/-- Theorem 14: Bijective keypath remapping is left-invertible (`remap g (remap f kp) = kp`). -/
theorem remap_keypath_involution (f g : Nat → Nat) (hinv : ∀ v, g (f v) = v)
    (kp : KeyPathEntry) : remapKeyPath g (remapKeyPath f kp) = kp := by
  cases kp with
  | mk o s t =>
    simp only [remapKeyPath, hinv]
    cases s with | none => rfl | some v => simp [hinv]
/--
info: 'ZedVerify.VerticalFusionReplayOrder.remap_keypath_involution' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.remap_keypath_involution
/-- Theorem 15: Remapping keypaths preserves total keypath table cardinality. -/
theorem remap_keypaths_preserves_length (f : Nat → Nat) (kps : List KeyPathEntry) :
    (kps.map (remapKeyPath f)).length = kps.length := List.length_map _
/--
info: 'ZedVerify.VerticalFusionReplayOrder.remap_keypaths_preserves_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.remap_keypaths_preserves_length
/-- Theorem 16: Any injective value remapping preserves `keypathSourceUses` identically. -/
theorem remap_keypaths_preserves_source_uses (f : Nat → Nat)
    (hinj : ∀ x y, f x = f y → x = y) (kps : List KeyPathEntry) (outVal src : Nat) :
    keypathSourceUses (kps.map (remapKeyPath f)) (f outVal) (f src) =
      keypathSourceUses kps outVal src := by
  induction kps with
  | nil => rfl
  | cons kp rest ih =>
    simp only [keypathSourceUses, List.map_cons, List.filter_cons, remapKeyPath]
    have hpred : (f kp.outVal == f outVal && kp.srcVal.map f == some (f src)) =
        (kp.outVal == outVal && kp.srcVal == some src) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq]; constructor
      · rintro ⟨ho, hs⟩
        refine ⟨hinj _ _ ho, ?_⟩
        cases hkp : kp.srcVal with
        | none => rw [hkp] at hs; cases hs
        | some v =>
          rw [hkp] at hs; simp only [Option.map_some, Option.some.injEq] at hs
          exact congrArg some (hinj _ _ hs)
      · rintro ⟨ho, hs⟩; exact ⟨congrArg f ho, by rw [hs]; rfl⟩
    rw [hpred]; cases (kp.outVal == outVal && kp.srcVal == some src)
    · exact ih
    · exact congrArg Nat.succ ih
/--
info: 'ZedVerify.VerticalFusionReplayOrder.remap_keypaths_preserves_source_uses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.remap_keypaths_preserves_source_uses
/-- Theorem 17: Any injective value remapping preserves `totalKeypathSrcUses` identically. -/
theorem remap_keypaths_preserves_total_uses (f : Nat → Nat)
    (hinj : ∀ x y, f x = f y → x = y) (kps : List KeyPathEntry) (src : Nat) :
    totalKeypathSrcUses (kps.map (remapKeyPath f)) (f src) = totalKeypathSrcUses kps src := by
  induction kps with
  | nil => rfl
  | cons kp rest ih =>
    simp only [totalKeypathSrcUses, List.map_cons, List.filter_cons, remapKeyPath]
    have hpred : (kp.srcVal.map f == some (f src)) = (kp.srcVal == some src) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor
      · intro hs
        cases hkp : kp.srcVal with
        | none => rw [hkp] at hs; cases hs
        | some v =>
          rw [hkp] at hs; simp only [Option.map_some, Option.some.injEq] at hs
          exact congrArg some (hinj _ _ hs)
      · intro hs; rw [hs]; rfl
    rw [hpred]; cases (kp.srcVal == some src)
    · exact ih
    · exact congrArg Nat.succ ih
/--
info: 'ZedVerify.VerticalFusionReplayOrder.remap_keypaths_preserves_total_uses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.remap_keypaths_preserves_total_uses
/-- Theorem 18: Keypath lineage remapping composes functorially across fusion steps. -/
theorem remap_keypaths_bijection_composition (f₁ f₂ : Nat → Nat) (kp : KeyPathEntry) :
    remapKeyPath f₂ (remapKeyPath f₁ kp) = remapKeyPath (fun v => f₂ (f₁ v)) kp := by
  cases kp with | mk o s t => simp only [remapKeyPath]; cases s with | none => rfl | some _ => rfl
/--
info: 'ZedVerify.VerticalFusionReplayOrder.remap_keypaths_bijection_composition' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.remap_keypaths_bijection_composition
/-- Theorem 19 (Negative Control): Non-injective remapping collides sources and inflates uses. -/
theorem neg_non_injective_remap_aliases_uses :
    let kps : List KeyPathEntry := [
      { outVal := 5, srcVal := some 1, tag := 0 },
      { outVal := 5, srcVal := some 2, tag := 0 }
    ]
    let collapse : Nat → Nat := fun _ => 0
    keypathSourceUses (kps.map (remapKeyPath collapse)) (collapse 5) (collapse 1) ≠
      keypathSourceUses kps 5 1 := by decide
/--
info: 'ZedVerify.VerticalFusionReplayOrder.neg_non_injective_remap_aliases_uses' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.neg_non_injective_remap_aliases_uses
/-! ## 4. Law M1/M5 Vertical Fusion Semantics & Range Carrier Preservation (Wave 4 Bug #7) -/
/-- Theorem 20 (Law M5): Single-pass vertical fusion of `filter |> map |> foldl`. -/
theorem law_m5_where_map_fold_fusion {α β γ : Type} (p : α → Bool) (f : α → β)
    (step : γ → β → γ) (init : γ) (xs : List α) :
    ((xs.filter p).map f).foldl step init =
      xs.foldl (fun acc x => if p x then step acc (f x) else acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih init
    · simp only [↓reduceIte, List.map_cons, List.foldl_cons]; exact ih (step init (f x))
/--
info: 'ZedVerify.VerticalFusionReplayOrder.law_m5_where_map_fold_fusion' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.law_m5_where_map_fold_fusion
/-- Theorem 21 (Law M5): Single-pass vertical fusion of `whereMap |> foldl`. -/
theorem law_m5_wheremap_fold_fusion {α β γ : Type} (g : α → Option β)
    (step : γ → β → γ) (init : γ) (xs : List α) :
    (xs.filterMap g).foldl step init =
      xs.foldl (fun acc x => match g x with | none => acc | some y => step acc y) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filterMap_cons, List.foldl_cons]
    cases g x with
    | none => exact ih init
    | some y => simp only [List.foldl_cons]; exact ih (step init y)
/--
info: 'ZedVerify.VerticalFusionReplayOrder.law_m5_wheremap_fold_fusion' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.law_m5_wheremap_fold_fusion
/-- Theorem 22 (Law M1): Reindexing key-value pairs followed by consumer fold fuses identically. -/
theorem law_m1_distinct_key_reindex_fold {K₁ K₂ V₁ V₂ γ : Type}
    (kFn : K₁ → K₂) (vFn : V₁ → V₂) (step : γ → (K₂ × V₂) → γ)
    (init : γ) (xs : List (K₁ × V₁)) :
    (xs.map (fun kv => (kFn kv.1, vFn kv.2))).foldl step init =
      xs.foldl (fun acc kv => step acc (kFn kv.1, vFn kv.2)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons kv rest ih =>
    simp only [List.map_cons, List.foldl_cons]; exact ih (step init (kFn kv.1, vFn kv.2))
/--
info: 'ZedVerify.VerticalFusionReplayOrder.law_m1_distinct_key_reindex_fold' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.law_m1_distinct_key_reindex_fold
/-- Theorem 23 (Law M5): Two-stage `whereMap` vertical fusion composes into one pass. -/
theorem law_m5_vertical_chain_compose {α β γ δ : Type}
    (g₁ : α → Option β) (g₂ : β → Option γ) (step : δ → γ → δ) (init : δ) (xs : List α) :
    ((xs.filterMap g₁).filterMap g₂).foldl step init =
      xs.foldl (fun acc x => match g₁ x with
        | none => acc
        | some y => match g₂ y with | none => acc | some z => step acc z) init := by
  rw [law_m5_wheremap_fold_fusion, law_m5_wheremap_fold_fusion]
/--
info: 'ZedVerify.VerticalFusionReplayOrder.law_m5_vertical_chain_compose' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.law_m5_vertical_chain_compose
structure RangeSlice where
  start : Nat
  len : Nat
  deriving DecidableEq, Repr

def evalRangeAux : Nat → Nat → List Nat
  | _, 0 => []
  | s, n + 1 => s :: evalRangeAux (s + 1) n

def evalRange (r : RangeSlice) : List Nat := evalRangeAux r.start r.len
def rangeTake (r : RangeSlice) (k : Nat) : RangeSlice := ⟨r.start, min r.len k⟩
def rangeDrop (r : RangeSlice) (k : Nat) : RangeSlice := ⟨r.start + min r.len k, r.len - k⟩

/-- Theorem 24 (Wave 4 Bug #7): `Range.take(k)` preserves the `Range` carrier semantics. -/
theorem bug7_range_take_preserves_carrier (s n k : Nat) :
    evalRange (rangeTake ⟨s, n⟩ k) = (evalRange ⟨s, n⟩).take k := by
  induction n generalizing s k with
  | zero => simp [rangeTake, evalRange, evalRangeAux]
  | succ n ih =>
    cases k with
    | zero => simp [rangeTake, evalRange, evalRangeAux]
    | succ k =>
      have hmin : min (n + 1) (k + 1) = min n k + 1 := by omega
      simp only [rangeTake, evalRange, hmin, evalRangeAux, List.take_succ_cons]
      exact congrArg (s :: ·) (ih (s + 1) k)
/--
info: 'ZedVerify.VerticalFusionReplayOrder.bug7_range_take_preserves_carrier' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.bug7_range_take_preserves_carrier
/-- Theorem 25 (Wave 4 Bug #7): `Range.drop(k)` preserves the `Range` carrier semantics. -/
theorem bug7_range_drop_preserves_carrier (s n k : Nat) :
    evalRange (rangeDrop ⟨s, n⟩ k) = (evalRange ⟨s, n⟩).drop k := by
  induction n generalizing s k with
  | zero => simp [rangeDrop, evalRange, evalRangeAux]
  | succ n ih =>
    cases k with
    | zero => simp [rangeDrop, evalRange, evalRangeAux]
    | succ k =>
      have hmin : min (n + 1) (k + 1) = min n k + 1 := by omega
      have hstart : s + (min n k + 1) = (s + 1) + min n k := by omega
      simp only [rangeDrop, evalRange, hmin, hstart, Nat.succ_sub_succ_eq_sub, evalRangeAux,
        List.drop_succ_cons]
      exact ih (s + 1) k
/--
info: 'ZedVerify.VerticalFusionReplayOrder.bug7_range_drop_preserves_carrier' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.bug7_range_drop_preserves_carrier
/-- Theorem 26 (Negative Control): Swapping `drop`/`take` order breaks carrier equivalence. -/
theorem neg_bug7_range_drop_take_noncomm :
    evalRange (rangeDrop (rangeTake ⟨0, 10⟩ 4) 2) ≠
      evalRange (rangeTake (rangeDrop ⟨0, 10⟩ 2) 4) := by decide
/--
info: 'ZedVerify.VerticalFusionReplayOrder.neg_bug7_range_drop_take_noncomm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.VerticalFusionReplayOrder.neg_bug7_range_drop_take_noncomm
end ZedVerify.VerticalFusionReplayOrder
