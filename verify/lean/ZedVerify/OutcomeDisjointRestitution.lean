/-
  ZedVerify.OutcomeDisjointRestitution — Machine-checked Lean 4 soundness proofs
  for Outcome-Disjoint Ownership Restitution in fallible collection primitives:
  * Ownership/RC transition system (`rc = 1` -> `Ok(v')` in-place reuse vs
    `Err(tag)` for `tag ∈ untouched` retaining `rc = 1` and exact value),
  * `ElseHandle` with explicit error arms + optional wildcard `default_arm`
    gated by static outcome summary `(possibleAtoms, mayReturnUnknown)`,
  * Soundness of `canRestituteDefault` for Ok, explicit Err, and default arms
    (live `rc = 1`, exact value preserved, net RC delta = 0, no UAF/double-free),
  * Fail-closed negative controls dropping `!mayReturnUnknown` or dropping
    `(possibleAtoms \ covered) ⊆ untouched`,
  * Monotone outcome summary join and multi-stage pipeline chain composition.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.OutcomeDisjointRestitution

/-- Abstract heap slot state for a uniquely-owned collection value. -/
inductive SlotState where
  | live (val : Nat) (rc : Nat)
  | freed
  | corrupted
  deriving DecidableEq, Repr

/-- Outcome of a fallible collection primitive (`Ok(newVal)` or `Err(tag)`). -/
inductive PrimOutcome where
  | ok (newVal : Nat)
  | err (tag : Nat)
  deriving DecidableEq, Repr

/-- Static outcome summary of a fallible primitive or stage. -/
structure OutcomeSummary where
  possibleAtoms : List Nat
  mayReturnUnknown : Bool
  deriving DecidableEq, Repr

/-- `else` handler structure with explicit covered error tags and optional default arm. -/
structure ElseHandle where
  coveredTags : List Nat
  hasDefaultArm : Bool
  deriving DecidableEq, Repr

/-- Soundness predicate: every runtime error tag is accounted for by the summary. -/
def summarySound (s : OutcomeSummary) (tag : Nat) : Prop :=
  s.mayReturnUnknown = true ∨ tag ∈ s.possibleAtoms

/-- Executable static gate authorizing ownership restitution on the wildcard `default_arm`. -/
def canRestituteDefault (s : OutcomeSummary) (covered untouched : List Nat) : Bool :=
  !s.mayReturnUnknown &&
  s.possibleAtoms.all (fun t => covered.contains t || untouched.contains t)

/-- Primitive execution transition from a uniquely-owned `rc = 1` input slot. -/
def execFalliblePrim (untouched : List Nat) (slot : SlotState) (out : PrimOutcome) : SlotState :=
  match slot, out with
  | SlotState.live _ 1, PrimOutcome.ok v' => SlotState.live v' 1
  | SlotState.live v 1, PrimOutcome.err tag =>
      if untouched.contains tag then SlotState.live v 1 else SlotState.freed
  | _, _ => SlotState.corrupted

/-- Attempting ownership restitution of a slot after primitive execution.
    Restituting a `freed` slot causes use-after-free (`corrupted`). -/
def restituteSlot (slot : SlotState) : SlotState :=
  match slot with
  | SlotState.live v rc => if rc ≥ 1 then SlotState.live v rc else SlotState.corrupted
  | SlotState.freed => SlotState.corrupted
  | SlotState.corrupted => SlotState.corrupted

/-- Net RC delta relative to an initial `rc = 1` slot (`some 0` when live with `rc = 1`). -/
def netRcDeltaFromOne (slot : SlotState) : Option Int :=
  match slot with
  | SlotState.live _ rc => some ((rc : Int) - 1)
  | SlotState.freed => none
  | SlotState.corrupted => none

/-- Full `ElseHandle` transition with gated `default_arm` restitution. -/
def execElseHandle
    (s : OutcomeSummary) (h : ElseHandle) (untouched : List Nat)
    (v : Nat) (out : PrimOutcome) : SlotState :=
  let post := execFalliblePrim untouched (SlotState.live v 1) out
  match out with
  | PrimOutcome.ok _ => post
  | PrimOutcome.err tag =>
      if h.coveredTags.contains tag then
        if untouched.contains tag then restituteSlot post else post
      else if h.hasDefaultArm && canRestituteDefault s h.coveredTags untouched then
        restituteSlot post
      else
        post

/-- Monotone join of two outcome summaries. -/
def joinSummary (a b : OutcomeSummary) : OutcomeSummary :=
  { possibleAtoms := a.possibleAtoms ++ b.possibleAtoms
    mayReturnUnknown := a.mayReturnUnknown || b.mayReturnUnknown }

/-- Empty identity summary (no error atoms, no unknown atoms). -/
def emptySummary : OutcomeSummary :=
  { possibleAtoms := [], mayReturnUnknown := false }

/-- Fold a list of stage summaries into a combined pipeline summary. -/
def foldSummary (stages : List OutcomeSummary) : OutcomeSummary :=
  stages.foldl joinSummary emptySummary

/-- Theorem 1: On `Ok(v')`, a uniquely-owned `rc = 1` slot is reused in-place with
    `rc = 1`, net RC delta = 0, and no UAF or double-free. -/
theorem ok_path_inplace_reuse
    (s : OutcomeSummary) (h : ElseHandle) (untouched : List Nat) (v v' : Nat) :
    let st := execElseHandle s h untouched v (PrimOutcome.ok v')
    st = SlotState.live v' 1 ∧
    st ≠ SlotState.freed ∧
    st ≠ SlotState.corrupted ∧
    netRcDeltaFromOne st = some 0 := by
  simp [execElseHandle, execFalliblePrim, netRcDeltaFromOne]
/--
info: 'ZedVerify.OutcomeDisjointRestitution.ok_path_inplace_reuse' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.ok_path_inplace_reuse

/-- Theorem 2: On an explicit `Err(tag)` arm where `tag ∈ covered` and `tag ∈ untouched`,
    the original `rc = 1` slot and exact value `v` are preserved with net RC delta = 0. -/
theorem explicit_err_arm_preserves_live
    (s : OutcomeSummary) (h : ElseHandle) (untouched : List Nat) (v tag : Nat)
    (hcov : h.coveredTags.contains tag = true)
    (hunt : untouched.contains tag = true) :
    let st := execElseHandle s h untouched v (PrimOutcome.err tag)
    st = SlotState.live v 1 ∧ netRcDeltaFromOne st = some 0 := by
  simp only [execElseHandle, execFalliblePrim, hcov, hunt, ↓reduceIte, restituteSlot,
             netRcDeltaFromOne, Nat.le_refl, Int.natCast_one, Int.sub_self, and_self]
/--
info: 'ZedVerify.OutcomeDisjointRestitution.explicit_err_arm_preserves_live' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.explicit_err_arm_preserves_live

/-- Theorem 3: Core static-to-dynamic bridge: if `canRestituteDefault` holds,
    `summarySound s tag`, and `tag` is not in `covered`, then `tag` is in `untouched`. -/
theorem canRestituteDefault_implies_untouched
    (s : OutcomeSummary) (covered untouched : List Nat) (tag : Nat)
    (hgate : canRestituteDefault s covered untouched = true)
    (hsound : summarySound s tag)
    (huncov : covered.contains tag = false) :
    untouched.contains tag = true := by
  unfold canRestituteDefault at hgate
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at hgate
  obtain ⟨hnoUnk, hall⟩ := hgate
  rcases hsound with hunk | hmem
  · rw [hunk] at hnoUnk
    contradiction
  · have htag := hall tag hmem
    rcases htag with hcov | hunt
    · rw [hcov] at huncov
      contradiction
    · exact hunt
/--
info: 'ZedVerify.OutcomeDisjointRestitution.canRestituteDefault_implies_untouched' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.canRestituteDefault_implies_untouched

/-- Theorem 4: Default-arm restitution soundness: whenever `canRestituteDefault` holds,
    the summary is sound, and an unhandled error `tag ∉ covered` reaches `default_arm`,
    the slot remains `live v 1` with exact value `v` and net RC delta = 0. -/
theorem default_arm_restitution_sound
    (s : OutcomeSummary) (h : ElseHandle) (untouched : List Nat) (v tag : Nat)
    (hdef : h.hasDefaultArm = true)
    (hgate : canRestituteDefault s h.coveredTags untouched = true)
    (hsound : summarySound s tag)
    (huncov : h.coveredTags.contains tag = false) :
    let st := execElseHandle s h untouched v (PrimOutcome.err tag)
    st = SlotState.live v 1 ∧
    st ≠ SlotState.freed ∧
    st ≠ SlotState.corrupted ∧
    netRcDeltaFromOne st = some 0 := by
  have hunt : untouched.contains tag = true :=
    canRestituteDefault_implies_untouched s h.coveredTags untouched tag hgate hsound huncov
  simp only [execElseHandle, execFalliblePrim, huncov, hunt, hdef, hgate, Bool.and_self,
             Bool.false_eq_true, ↓reduceIte, restituteSlot, netRcDeltaFromOne, Nat.le_refl,
             Int.natCast_one, Int.sub_self, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
/--
info: 'ZedVerify.OutcomeDisjointRestitution.default_arm_restitution_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.default_arm_restitution_sound

/-- Theorem 5 (Negative control): Dropping `!mayReturnUnknown` allows an unmodeled
    runtime error tag `99 ∉ untouched` to free the slot; forcing restitution causes UAF
    (`SlotState.corrupted`). `canRestituteDefault` rejects this fail-closed. -/
theorem neg_ctrl_unknown_atom_uaf :
    let s : OutcomeSummary := { possibleAtoms := [1], mayReturnUnknown := true }
    let covered : List Nat := []
    let untouched : List Nat := [1]
    let tag : Nat := 99
    summarySound s tag ∧
    canRestituteDefault s covered untouched = false ∧
    restituteSlot (execFalliblePrim untouched (SlotState.live 42 1) (PrimOutcome.err tag)) =
      SlotState.corrupted := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · decide
  · decide
/--
info: 'ZedVerify.OutcomeDisjointRestitution.neg_ctrl_unknown_atom_uaf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.neg_ctrl_unknown_atom_uaf

/-- Theorem 6 (Negative control): Dropping `(possibleAtoms \ covered) ⊆ untouched`
    allows uncovered consuming error tag `2` to free the slot; forcing restitution causes
    UAF (`SlotState.corrupted`). `canRestituteDefault` rejects this fail-closed. -/
theorem neg_ctrl_uncovered_non_untouched_uaf :
    let s : OutcomeSummary := { possibleAtoms := [1, 2], mayReturnUnknown := false }
    let covered : List Nat := [1]
    let untouched : List Nat := [1]
    let tag : Nat := 2
    summarySound s tag ∧
    covered.contains tag = false ∧
    canRestituteDefault s covered untouched = false ∧
    restituteSlot (execFalliblePrim untouched (SlotState.live 42 1) (PrimOutcome.err tag)) =
      SlotState.corrupted := by
  refine ⟨Or.inr (by decide), ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
/--
info: 'ZedVerify.OutcomeDisjointRestitution.neg_ctrl_uncovered_non_untouched_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.neg_ctrl_uncovered_non_untouched_uaf

/-- Theorem 7: `joinSummary` is monotone with respect to `summarySound` on the left. -/
theorem joinSummary_preserves_sound_left (a b : OutcomeSummary) (tag : Nat)
    (ha : summarySound a tag) :
    summarySound (joinSummary a b) tag := by
  unfold summarySound joinSummary at *
  rcases ha with hunk | hmem
  · left
    simp [hunk]
  · right
    exact List.mem_append_left b.possibleAtoms hmem
/--
info: 'ZedVerify.OutcomeDisjointRestitution.joinSummary_preserves_sound_left' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.joinSummary_preserves_sound_left

/-- Theorem 8: `joinSummary` is monotone with respect to `summarySound` on the right. -/
theorem joinSummary_preserves_sound_right (a b : OutcomeSummary) (tag : Nat)
    (hb : summarySound b tag) :
    summarySound (joinSummary a b) tag := by
  unfold summarySound joinSummary at *
  rcases hb with hunk | hmem
  · left
    simp [hunk]
  · right
    exact List.mem_append_right a.possibleAtoms hmem
/--
info: 'ZedVerify.OutcomeDisjointRestitution.joinSummary_preserves_sound_right' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.joinSummary_preserves_sound_right

/-- Theorem 9: `canRestituteDefault` is closed under monotone `joinSummary`. -/
theorem joinSummary_canRestitute_mono
    (a b : OutcomeSummary) (covered untouched : List Nat)
    (ha : canRestituteDefault a covered untouched = true)
    (hb : canRestituteDefault b covered untouched = true) :
    canRestituteDefault (joinSummary a b) covered untouched = true := by
  unfold canRestituteDefault joinSummary at *
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
             Bool.or_eq_false_iff, List.mem_append] at *
  refine ⟨⟨ha.1, hb.1⟩, ?_⟩
  intro t ht
  rcases ht with hta | htb
  · exact ha.2 t hta
  · exact hb.2 t htb
/--
info: 'ZedVerify.OutcomeDisjointRestitution.joinSummary_canRestitute_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.joinSummary_canRestitute_mono

/-- Theorem 10: Unknown-atom taint is absorbing under `joinSummary` (fail-closed). -/
theorem joinSummary_unknown_absorbs
    (a b : OutcomeSummary) (covered untouched : List Nat)
    (hunk : a.mayReturnUnknown = true ∨ b.mayReturnUnknown = true) :
    canRestituteDefault (joinSummary a b) covered untouched = false := by
  unfold canRestituteDefault joinSummary
  rcases hunk with ha | hb
  · simp [ha]
  · simp [hb]
/--
info: 'ZedVerify.OutcomeDisjointRestitution.joinSummary_unknown_absorbs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.joinSummary_unknown_absorbs

/-- Theorem 11: Two-stage fallible pipeline composition: if both stages satisfy
    `canRestituteDefault` and their summaries are sound, then either stage failing
    with an uncovered tag preserves a live `rc = 1` value on `default_arm`. -/
theorem two_stage_chain_restitution_sound
    (s1 s2 : OutcomeSummary) (h : ElseHandle) (untouched : List Nat)
    (v0 v1 : Nat) (o1 o2 : PrimOutcome)
    (hdef : h.hasDefaultArm = true)
    (hg1 : canRestituteDefault s1 h.coveredTags untouched = true)
    (hg2 : canRestituteDefault s2 h.coveredTags untouched = true)
    (hs1 : ∀ t, o1 = PrimOutcome.err t → summarySound s1 t ∧ h.coveredTags.contains t = false)
    (hs2 : ∀ t, o2 = PrimOutcome.err t → summarySound s2 t ∧ h.coveredTags.contains t = false) :
    let st1 := execElseHandle s1 h untouched v0 o1
    match o1 with
    | PrimOutcome.err _ => st1 = SlotState.live v0 1 ∧ netRcDeltaFromOne st1 = some 0
    | PrimOutcome.ok _ =>
        let st2 := execElseHandle s2 h untouched v1 o2
        match o2 with
        | PrimOutcome.err _ => st2 = SlotState.live v1 1 ∧ netRcDeltaFromOne st2 = some 0
        | PrimOutcome.ok v2 => st2 = SlotState.live v2 1 ∧ netRcDeltaFromOne st2 = some 0 := by
  cases o1 with
  | err t1 =>
      obtain ⟨hsound1, huncov1⟩ := hs1 t1 rfl
      have hres := default_arm_restitution_sound s1 h untouched v0 t1 hdef hg1 hsound1 huncov1
      exact ⟨hres.1, hres.2.2.2⟩
  | ok _ =>
      cases o2 with
      | err t2 =>
          obtain ⟨hsound2, huncov2⟩ := hs2 t2 rfl
          have hres := default_arm_restitution_sound s2 h untouched v1 t2 hdef hg2 hsound2 huncov2
          exact ⟨hres.1, hres.2.2.2⟩
      | ok v2 =>
          have hres := ok_path_inplace_reuse s2 h untouched v1 v2
          exact ⟨hres.1, hres.2.2.2⟩
/--
info: 'ZedVerify.OutcomeDisjointRestitution.two_stage_chain_restitution_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.two_stage_chain_restitution_sound

/-- Helper lemma: `foldl joinSummary` preserves `canRestituteDefault` from any valid accumulator. -/
theorem foldl_joinSummary_canRestitute
    (stages : List OutcomeSummary) (acc : OutcomeSummary) (covered untouched : List Nat)
    (hacc : canRestituteDefault acc covered untouched = true)
    (hall : ∀ s ∈ stages, canRestituteDefault s covered untouched = true) :
    canRestituteDefault (stages.foldl joinSummary acc) covered untouched = true := by
  induction stages generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact joinSummary_canRestitute_mono acc hd covered untouched hacc
          (hall hd (List.mem_cons_self ..))
      · intro s hs
        exact hall s (List.mem_cons_of_mem hd hs)
/--
info: 'ZedVerify.OutcomeDisjointRestitution.foldl_joinSummary_canRestitute' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.foldl_joinSummary_canRestitute

/-- Theorem 12: Multi-stage chain composition: if every stage in an arbitrary-length
    pipeline satisfies `canRestituteDefault`, then `foldSummary stages` satisfies it too. -/
theorem chain_fold_canRestitute_sound
    (stages : List OutcomeSummary) (covered untouched : List Nat)
    (hall : ∀ s ∈ stages, canRestituteDefault s covered untouched = true) :
    canRestituteDefault (foldSummary stages) covered untouched = true := by
  unfold foldSummary
  apply foldl_joinSummary_canRestitute stages emptySummary covered untouched
  · rfl
  · exact hall
/--
info: 'ZedVerify.OutcomeDisjointRestitution.chain_fold_canRestitute_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OutcomeDisjointRestitution.chain_fold_canRestitute_sound

end ZedVerify.OutcomeDisjointRestitution
