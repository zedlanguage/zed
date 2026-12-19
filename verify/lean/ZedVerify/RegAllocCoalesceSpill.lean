/-
  Zero-Trust Lean 4 Proofs (`--trust=0`, `-DwarningAsError=true`):
  Soundness of `zed/backend/abi/regalloc.zed` & `zed/backend/abi/regalloc_heap.zed`:
  (1) Interference-graph coloring & linear-scan liveness non-interference
  (2) SSA move coalescing validity preservation & interfering counterexample
  (3) Spill store / reload / rematerialization state preservation & stack-frame slot disjointness
-/
namespace ZedVerify.RegAllocCoalesceSpill

abbrev VReg := Nat
abbrev Val := Int
abbrev Env := VReg → Val

inductive Loc where
  | reg (r : Nat)
  | spill (s : Nat)
deriving DecidableEq, Repr

abbrev MState := Loc → Val

structure Interval where
  start : Nat
  endPos : Nat
  isVec : Bool := false
deriving DecidableEq, Repr

/-! ## 1. Interference-Graph Coloring & Linear-Scan Liveness Soundness -/

def liveAt (iv : Interval) (p : Nat) : Prop := iv.start ≤ p ∧ p ≤ iv.endPos
def overlaps (a b : Interval) : Prop := a.start ≤ b.endPos ∧ b.start ≤ a.endPos
def interferes (ivs : VReg → Interval) (u v : VReg) : Prop :=
  u ≠ v ∧ (ivs u).isVec = (ivs v).isVec ∧ overlaps (ivs u) (ivs v)
def validColoring (interf : VReg → VReg → Prop) (col : VReg → Loc) : Prop :=
  ∀ u v, interf u v → col u ≠ col v
def callSafe (crossesCall : VReg → Bool) (isCallerSaved : Loc → Bool) (col : VReg → Loc) : Prop :=
  ∀ v, crossesCall v = true → isCallerSaved (col v) = false
def stepMove (st : MState) (dst src : Loc) : MState := fun l => if l = dst then st src else st l
def stepWrite (st : MState) (dst : Loc) (val : Val) : MState := fun l => if l = dst then val else st l
def stepCall (isCallerSaved : Loc → Bool) (junk st : MState) : MState :=
  fun l => if isCallerSaved l then junk l else st l

/-- Theorem 1: Interval overlap is equivalent to simultaneous liveness at some program point. -/
theorem overlaps_iff_exists_liveAt (a b : Interval) (ha : a.start ≤ a.endPos)
    (hb : b.start ≤ b.endPos) :
    overlaps a b ↔ ∃ p, liveAt a p ∧ liveAt b p := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨max a.start b.start, ⟨Nat.le_max_left _ _, by omega⟩, ⟨Nat.le_max_right _ _, by omega⟩⟩
  · intro ⟨p, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨Nat.le_trans h1 h4, Nat.le_trans h3 h2⟩
/--
info: 'ZedVerify.RegAllocCoalesceSpill.overlaps_iff_exists_liveAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.overlaps_iff_exists_liveAt

/-- Theorem 2: Interval interference is symmetric. -/
theorem interferes_symm (ivs : VReg → Interval) (u v : VReg) :
    interferes ivs u v → interferes ivs v u := by
  intro ⟨hne, hbank, ⟨h1, h2⟩⟩; exact ⟨hne.symm, hbank.symm, ⟨h2, h1⟩⟩
/--
info: 'ZedVerify.RegAllocCoalesceSpill.interferes_symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.interferes_symm

/-- Theorem 3: Interval interference is irreflexive. -/
theorem interferes_irrefl (ivs : VReg → Interval) (u : VReg) : ¬ interferes ivs u u := by
  intro ⟨hne, _, _⟩; exact hne rfl
/--
info: 'ZedVerify.RegAllocCoalesceSpill.interferes_irrefl' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.interferes_irrefl

/-- Theorem 4: Valid coloring assigns distinct locations to all simultaneously live same-bank vregs. -/
theorem validColoring_distinct_live (ivs : VReg → Interval) (col : VReg → Loc)
    (hcol : validColoring (interferes ivs) col)
    (u v : VReg) (p : Nat) (hne : u ≠ v) (hbank : (ivs u).isVec = (ivs v).isVec)
    (hu : liveAt (ivs u) p) (hv : liveAt (ivs v) p) :
    col u ≠ col v := by
  apply hcol u v
  exact ⟨hne, hbank, ⟨Nat.le_trans hu.1 hv.2, Nat.le_trans hv.1 hu.2⟩⟩
/--
info: 'ZedVerify.RegAllocCoalesceSpill.validColoring_distinct_live' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.validColoring_distinct_live

/-- Theorem 5: Simultaneously live vregs receive distinct physical register IDs and spill slot IDs. -/
theorem validColoring_distinct_reg_and_spill (ivs : VReg → Interval) (col : VReg → Loc)
    (hcol : validColoring (interferes ivs) col)
    (u v : VReg) (p : Nat) (hne : u ≠ v) (hbank : (ivs u).isVec = (ivs v).isVec)
    (hu : liveAt (ivs u) p) (hv : liveAt (ivs v) p) :
    (∀ r1 r2, col u = Loc.reg r1 → col v = Loc.reg r2 → r1 ≠ r2) ∧
    (∀ s1 s2, col u = Loc.spill s1 → col v = Loc.spill s2 → s1 ≠ s2) := by
  have hdiff := validColoring_distinct_live ivs col hcol u v p hne hbank hu hv
  constructor
  · intro r1 r2 h1 h2 heq; subst heq; exact hdiff (h1.trans h2.symm)
  · intro s1 s2 h1 h2 heq; subst heq; exact hdiff (h1.trans h2.symm)
/--
info: 'ZedVerify.RegAllocCoalesceSpill.validColoring_distinct_reg_and_spill' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.validColoring_distinct_reg_and_spill

/-- Theorem 6: `verify_ra_result` non-overlap check implies a valid interference-graph coloring. -/
theorem linear_scan_nonoverlap_valid (ivs : VReg → Interval) (col : VReg → Loc)
    (hsep : ∀ u v, u ≠ v → (ivs u).isVec = (ivs v).isVec → col u = col v →
      (ivs u).endPos < (ivs v).start ∨ (ivs v).endPos < (ivs u).start) :
    validColoring (interferes ivs) col := by
  intro u v ⟨hne, hbank, ⟨h1, h2⟩⟩ hcol
  rcases hsep u v hne hbank hcol with hlt | hlt <;> omega
/--
info: 'ZedVerify.RegAllocCoalesceSpill.linear_scan_nonoverlap_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.linear_scan_nonoverlap_valid

/-- Theorem 7: Writing `col u` preserves `st (col v)` for any simultaneously live `v ≠ u`. -/
theorem validColoring_write_noninterference (ivs : VReg → Interval) (col : VReg → Loc)
    (hcol : validColoring (interferes ivs) col) (st : MState) (val : Val)
    (u v : VReg) (p : Nat) (hne : u ≠ v) (hbank : (ivs u).isVec = (ivs v).isVec)
    (hu : liveAt (ivs u) p) (hv : liveAt (ivs v) p) :
    stepWrite st (col u) val (col v) = st (col v) := by
  have hdiff : col v ≠ col u :=
    (validColoring_distinct_live ivs col hcol u v p hne hbank hu hv).symm
  simp [stepWrite, hdiff]
/--
info: 'ZedVerify.RegAllocCoalesceSpill.validColoring_write_noninterference' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.validColoring_write_noninterference

/-- Theorem 8: Call-safe coloring preserves every call-crossing live vreg across clobbers. -/
theorem call_clobber_preserves_callee_saved (crossesCall : VReg → Bool)
    (isCallerSaved : Loc → Bool) (col : VReg → Loc) (junk st : MState)
    (hsafe : callSafe crossesCall isCallerSaved col) (v : VReg) (hc : crossesCall v = true) :
    stepCall isCallerSaved junk st (col v) = st (col v) := by
  have hnc := hsafe v hc; simp [stepCall, hnc]
/--
info: 'ZedVerify.RegAllocCoalesceSpill.call_clobber_preserves_callee_saved' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.call_clobber_preserves_callee_saved

/-- Theorem 9 (Negative Counterexample): Overlapping intervals assigned the same register fail coloring. -/
theorem overlapping_same_reg_invalid :
    let ivs : VReg → Interval := fun v => if v = 0 then ⟨0, 5, false⟩ else ⟨3, 8, false⟩
    let col : VReg → Loc := fun _ => Loc.reg 0
    ¬ validColoring (interferes ivs) col := by
  intro ivs col hvalid
  exact hvalid 0 1 ⟨by decide, rfl, ⟨by decide, by decide⟩⟩ rfl
/--
info: 'ZedVerify.RegAllocCoalesceSpill.overlapping_same_reg_invalid' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.overlapping_same_reg_invalid

/-! ## 2. SSA Move Coalescing Soundness & Interfering Counterexample -/

def mergeRep (dst src v : VReg) : VReg := if v = dst then src else v
def coalesceGraph (interf : VReg → VReg → Prop) (dst src : VReg) (u v : VReg) : Prop :=
  u ≠ v ∧ ∃ u' v', mergeRep dst src u' = u ∧ mergeRep dst src v' = v ∧ interf u' v'
def liftColor (col' : VReg → Loc) (dst src : VReg) : VReg → Loc := fun v => col' (mergeRep dst src v)
def recolorToSrc (col : VReg → Loc) (dst src : VReg) : VReg → Loc :=
  fun v => if v = dst then col src else col v

/-- Theorem 10: Coalescing preserves symmetry of the interference graph. -/
theorem coalesceGraph_symm (interf : VReg → VReg → Prop)
    (hsym : ∀ a b, interf a b → interf b a) (dst src u v : VReg) :
    coalesceGraph interf dst src u v → coalesceGraph interf dst src v u := by
  intro ⟨hne, u', v', hu, hv, hint⟩
  exact ⟨hne.symm, v', u', hv, hu, hsym u' v' hint⟩
/--
info: 'ZedVerify.RegAllocCoalesceSpill.coalesceGraph_symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.coalesceGraph_symm

/-- Theorem 11: Coalesced interference graph is irreflexive. -/
theorem coalesceGraph_irrefl (interf : VReg → VReg → Prop) (dst src u : VReg) :
    ¬ coalesceGraph interf dst src u u := by
  intro ⟨hne, _⟩; exact hne rfl
/--
info: 'ZedVerify.RegAllocCoalesceSpill.coalesceGraph_irrefl' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.coalesceGraph_irrefl

/-- Theorem 12: Coalescing non-interfering `mov dst, src` preserves coloring validity and merges colors. -/
theorem coalesce_preserves_validColoring (interf : VReg → VReg → Prop)
    (hsym : ∀ a b, interf a b → interf b a) (hirrefl : ∀ a, ¬ interf a a)
    (dst src : VReg) (hno : ¬ interf dst src) (col' : VReg → Loc)
    (hcol' : validColoring (coalesceGraph interf dst src) col') :
    validColoring interf (liftColor col' dst src) ∧
      liftColor col' dst src dst = liftColor col' dst src src := by
  constructor
  · intro u v hint
    have hrep_ne : mergeRep dst src u ≠ mergeRep dst src v := by
      intro heq; unfold mergeRep at heq
      by_cases hu : u = dst <;> by_cases hv : v = dst
      · rw [hu, hv] at hint; exact hirrefl dst hint
      · simp only [hu, hv, ↓reduceIte] at heq; rw [hu, ← heq] at hint; exact hno hint
      · simp only [hu, hv, ↓reduceIte] at heq; rw [hv, heq] at hint; exact hno (hsym src dst hint)
      · simp only [hu, hv, ↓reduceIte] at heq; rw [heq] at hint; exact hirrefl v hint
    exact hcol' (mergeRep dst src u) (mergeRep dst src v) ⟨hrep_ne, u, v, rfl, rfl, hint⟩
  · simp [liftColor, mergeRep]
/--
info: 'ZedVerify.RegAllocCoalesceSpill.coalesce_preserves_validColoring' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.coalesce_preserves_validColoring

/-- Theorem 13: Recoloring `dst` to `col src` preserves validity when no neighbor of `dst` uses `col src`. -/
theorem recolorToSrc_preserves_validColoring (interf : VReg → VReg → Prop)
    (hsym : ∀ a b, interf a b → interf b a) (col : VReg → Loc)
    (hcol : validColoring interf col) (dst src : VReg)
    (hfree : ∀ w, interf dst w → col w ≠ col src) :
    validColoring interf (recolorToSrc col dst src) ∧
      recolorToSrc col dst src dst = recolorToSrc col dst src src := by
  constructor
  · intro u v hint; unfold recolorToSrc
    by_cases hu : u = dst <;> by_cases hv : v = dst
    · rw [hu, hv] at hint; exact False.elim (hcol dst dst hint rfl)
    · simp only [hu, hv, ↓reduceIte]; rw [hu] at hint; exact (hfree v hint).symm
    · simp only [hu, hv, ↓reduceIte]; rw [hv] at hint; exact hfree u (hsym u dst hint)
    · simp only [hu, hv, ↓reduceIte]; exact hcol u v hint
  · unfold recolorToSrc; by_cases hds : src = dst <;> simp [hds]
/--
info: 'ZedVerify.RegAllocCoalesceSpill.recolorToSrc_preserves_validColoring' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.recolorToSrc_preserves_validColoring

/-- Theorem 14: Once `col dst = col src`, executing `mov (col dst), (col src)` is a semantic no-op. -/
theorem coalesced_move_is_noop (col : VReg → Loc) (st : MState) (dst src : VReg)
    (hcoal : col dst = col src) :
    stepMove st (col dst) (col src) = st := by
  funext l; unfold stepMove
  by_cases hl : l = col dst
  · simp [hl, hcoal]
  · simp [hl]
/--
info: 'ZedVerify.RegAllocCoalesceSpill.coalesced_move_is_noop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.coalesced_move_is_noop

/-- Theorem 15: Sequential intervals `(ivs src).endPos < (ivs dst).start` never interfere (two-addr hint). -/
theorem two_addr_nonoverlap_coalesce_safe (ivs : VReg → Interval) (dst src : VReg)
    (hsep : (ivs src).endPos < (ivs dst).start) :
    ¬ interferes ivs dst src := by
  intro ⟨_, _, ⟨h1, _⟩⟩; omega
/--
info: 'ZedVerify.RegAllocCoalesceSpill.two_addr_nonoverlap_coalesce_safe' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.two_addr_nonoverlap_coalesce_safe

/-- Theorem 16 (Negative General): Coalescing interfering `dst` and `src` destroys any valid coloring. -/
theorem coalesce_interfering_unsound (interf : VReg → VReg → Prop) (dst src : VReg)
    (hint : interf dst src) (col : VReg → Loc) (hcoal : col dst = col src) :
    ¬ validColoring interf col := by
  intro hvalid; exact hvalid dst src hint hcoal
/--
info: 'ZedVerify.RegAllocCoalesceSpill.coalesce_interfering_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.coalesce_interfering_unsound

/-- Theorem 17 (Negative Concrete Witness): Coalescing overlapping `mov v1, v0` yields no valid coloring. -/
theorem coalesce_interfering_counterexample :
    let ivs : VReg → Interval := fun v => if v = 0 then ⟨0, 4, false⟩ else ⟨2, 6, false⟩
    interferes ivs 1 0 ∧ ∀ col : VReg → Loc, col 1 = col 0 → ¬ validColoring (interferes ivs) col := by
  intro ivs
  have hint : interferes ivs 1 0 := ⟨by decide, rfl, ⟨by decide, by decide⟩⟩
  exact ⟨hint, fun col hcoal => coalesce_interfering_unsound (interferes ivs) 1 0 hint col hcoal⟩
/--
info: 'ZedVerify.RegAllocCoalesceSpill.coalesce_interfering_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.coalesce_interfering_counterexample

/-! ## 3. Spill Store, Reload & Rematerialization Soundness + Stack-Frame Slot Disjointness -/

def stateAgrees (live : VReg → Prop) (home : VReg → Loc) (env : Env) (st : MState) : Prop :=
  ∀ v, live v → st (home v) = env v

def spillClobberReload (st : MState) (r s : Nat) (tmpVal : Val) : MState :=
  let st1 := stepMove st (Loc.spill s) (Loc.reg r)
  let st2 := stepWrite st1 (Loc.reg r) tmpVal
  stepMove st2 (Loc.reg r) (Loc.spill s)

def clobberRemat (st : MState) (r : Nat) (tmpVal c : Val) : MState :=
  stepWrite (stepWrite st (Loc.reg r) tmpVal) (Loc.reg r) c

/-- Theorem 18: Spill store + pressure-point use + reload preserves exact observable state for all live vregs. -/
theorem spill_reload_preserves_state (live : VReg → Prop) (home : VReg → Loc)
    (env : Env) (st : MState) (v : VReg) (r s : Nat) (tmpVal : Val)
    (hag : stateAgrees live home env st) (hhome : home v = Loc.reg r)
    (huniq : ∀ w, live w → w ≠ v → home w ≠ Loc.reg r)
    (hfresh : ∀ w, live w → home w ≠ Loc.spill s) :
    stateAgrees live home env (spillClobberReload st r s tmpVal) := by
  intro w hlw; unfold spillClobberReload stepMove stepWrite
  by_cases hwv : w = v
  · subst hwv; simp only [hhome, ↓reduceIte, reduceCtorEq]; rw [← hhome]; exact hag w hlw
  · have hnr := huniq w hlw hwv; have hns := hfresh w hlw; simp [hnr, hns, hag w hlw]
/--
info: 'ZedVerify.RegAllocCoalesceSpill.spill_reload_preserves_state' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.spill_reload_preserves_state

/-- Theorem 19: Rematerializing a constant vreg preserves observable state without touching any spill slot. -/
theorem remat_preserves_state (live : VReg → Prop) (home : VReg → Loc)
    (env : Env) (st : MState) (v : VReg) (r : Nat) (tmpVal c : Val)
    (hag : stateAgrees live home env st) (hhome : home v = Loc.reg r) (hconst : env v = c)
    (huniq : ∀ w, live w → w ≠ v → home w ≠ Loc.reg r) :
    stateAgrees live home env (clobberRemat st r tmpVal c) ∧
      ∀ s, clobberRemat st r tmpVal c (Loc.spill s) = st (Loc.spill s) := by
  constructor
  · intro w hlw; unfold clobberRemat stepWrite
    by_cases hwv : w = v
    · subst hwv; simp [hhome, hconst]
    · have hnr := huniq w hlw hwv; simp [hnr, hag w hlw]
  · intro s; simp [clobberRemat, stepWrite]
/--
info: 'ZedVerify.RegAllocCoalesceSpill.remat_preserves_state' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.remat_preserves_state

def spillWeight (isRemat : Bool) (depth : Nat) : Nat :=
  if isRemat then 0 else 2 ^ (3 * min depth 5)

/-- Theorem 20: Rematerializable intervals strictly prefer eviction (`0 < spillWeight false d`). -/
theorem remat_strictly_cheaper_than_spill (d : Nat) :
    spillWeight true d < spillWeight false d := by
  simp only [spillWeight, ↓reduceIte, Bool.false_eq_true]
  exact Nat.two_pow_pos (3 * min d 5)
/--
info: 'ZedVerify.RegAllocCoalesceSpill.remat_strictly_cheaper_than_spill' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.remat_strictly_cheaper_than_spill

def alignUp (x align : Nat) : Nat :=
  if align = 0 then x else ((x + align - 1) / align) * align

structure SpillLayout where
  shadowSpace : Nat
  outArea : Nat
  vecBase : Nat
  vecCount : Nat
  gprBase : Nat
  gprCount : Nat
  frameBytes : Nat
deriving DecidableEq, Repr

def computeSpillLayout (shadow outArg gprCount vecCount : Nat) : SpillLayout :=
  let outArea := alignUp (max outArg shadow) 16
  let vecBase := outArea
  let gprBase := vecBase + vecCount * 16
  let frameBytes := alignUp (gprBase + gprCount * 8) 16
  { shadowSpace := shadow, outArea := outArea, vecBase := vecBase,
    vecCount := vecCount, gprBase := gprBase, gprCount := gprCount, frameBytes := frameBytes }

def vecSlotOff (lay : SpillLayout) (s : Nat) : Nat := lay.vecBase + s * 16
def gprSlotOff (lay : SpillLayout) (s : Nat) : Nat := lay.gprBase + s * 8
def byteRangeDisjoint (a wa b wb : Nat) : Prop := a + wa ≤ b ∨ b + wb ≤ a

/-- Theorem 21: `alignUp` never shrinks its input and produces a multiple of `align`. -/
theorem alignUp_spec (x align : Nat) (ha : 0 < align) :
    x ≤ alignUp x align ∧ align ∣ alignUp x align := by
  have hne : align ≠ 0 := Nat.ne_of_gt ha
  simp only [alignUp, hne, ↓reduceIte]
  constructor
  · have hmod := Nat.div_add_mod (x + align - 1) align
    have hlt := Nat.mod_lt (x + align - 1) ha
    have hmul : (x + align - 1) / align * align = align * ((x + align - 1) / align) := Nat.mul_comm _ _
    omega
  · exact ⟨(x + align - 1) / align, Nat.mul_comm _ _⟩
/--
info: 'ZedVerify.RegAllocCoalesceSpill.alignUp_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.alignUp_spec

/-- Theorem 22: Computed stack frame is `16 B`-aligned, vec slots `16 B`-aligned, GPR slots `8 B`-aligned. -/
theorem spill_layout_alignments (shadow outArg gprCount vecCount sv sg : Nat) :
    let lay := computeSpillLayout shadow outArg gprCount vecCount
    16 ∣ lay.frameBytes ∧ 16 ∣ vecSlotOff lay sv ∧ 8 ∣ gprSlotOff lay sg := by
  intro lay
  have h16 : (0 : Nat) < 16 := by decide
  have h_out := (alignUp_spec (max outArg shadow) 16 h16).2
  have h_fr := (alignUp_spec (lay.gprBase + gprCount * 8) 16 h16).2
  refine ⟨h_fr, ?_, ?_⟩
  · dsimp only [lay, vecSlotOff, computeSpillLayout]; rcases h_out with ⟨k, hk⟩; exact ⟨k + sv, by omega⟩
  · dsimp only [lay, gprSlotOff, computeSpillLayout]
    rcases h_out with ⟨k, hk⟩; exact ⟨2 * k + 2 * vecCount + sg, by omega⟩
/--
info: 'ZedVerify.RegAllocCoalesceSpill.spill_layout_alignments' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.spill_layout_alignments

/-- Theorem 23: Distinct vector spill slots (`16 B`) and distinct GPR spill slots (`8 B`) are byte-disjoint. -/
theorem same_bank_spill_slots_disjoint (lay : SpillLayout) (s1 s2 : Nat) (hne : s1 ≠ s2) :
    byteRangeDisjoint (vecSlotOff lay s1) 16 (vecSlotOff lay s2) 16 ∧
      byteRangeDisjoint (gprSlotOff lay s1) 8 (gprSlotOff lay s2) 8 := by
  unfold byteRangeDisjoint vecSlotOff gprSlotOff; constructor <;> omega
/--
info: 'ZedVerify.RegAllocCoalesceSpill.same_bank_spill_slots_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.same_bank_spill_slots_disjoint

/-- Theorem 24: Every vector spill slot is strictly below every GPR spill slot (cross-bank disjointness). -/
theorem cross_bank_spill_slots_disjoint (shadow outArg gprCount vecCount sv sg : Nat)
    (hsv : sv < vecCount) :
    let lay := computeSpillLayout shadow outArg gprCount vecCount
    byteRangeDisjoint (vecSlotOff lay sv) 16 (gprSlotOff lay sg) 8 := by
  intro lay; left; dsimp only [lay, vecSlotOff, gprSlotOff, computeSpillLayout]; omega
/--
info: 'ZedVerify.RegAllocCoalesceSpill.cross_bank_spill_slots_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.cross_bank_spill_slots_disjoint

/-- Theorem 25: All allocated vector and GPR spill slots lie strictly above shadow space and within frame. -/
theorem spill_slots_within_frame_bounds (shadow outArg gprCount vecCount sv sg : Nat)
    (hsv : sv < vecCount) (hsg : sg < gprCount) :
    let lay := computeSpillLayout shadow outArg gprCount vecCount
    shadow ≤ vecSlotOff lay sv ∧ vecSlotOff lay sv + 16 ≤ lay.frameBytes ∧
      shadow ≤ gprSlotOff lay sg ∧ gprSlotOff lay sg + 8 ≤ lay.frameBytes := by
  intro lay
  have h16 : (0 : Nat) < 16 := by decide
  have h_out := (alignUp_spec (max outArg shadow) 16 h16).1
  have h_fr := (alignUp_spec (lay.gprBase + gprCount * 8) 16 h16).1
  have h_sh : shadow ≤ max outArg shadow := Nat.le_max_right _ _
  dsimp only [lay, vecSlotOff, gprSlotOff, computeSpillLayout] at h_fr ⊢
  omega
/--
info: 'ZedVerify.RegAllocCoalesceSpill.spill_slots_within_frame_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.spill_slots_within_frame_bounds

/-- Theorem 26 (Negative Counterexample): Aliasing a spill slot with another live vreg corrupts its value. -/
theorem spill_slot_alias_corrupts_live :
    let st : MState := fun l => if l = Loc.reg 0 then 42 else if l = Loc.spill 0 then 99 else 0
    let st' := spillClobberReload st 0 0 7
    st' (Loc.reg 0) = 42 ∧ st' (Loc.spill 0) = 42 ∧ st' (Loc.spill 0) ≠ st (Loc.spill 0) := by
  decide
/--
info: 'ZedVerify.RegAllocCoalesceSpill.spill_slot_alias_corrupts_live' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCoalesceSpill.spill_slot_alias_corrupts_live

end ZedVerify.RegAllocCoalesceSpill
