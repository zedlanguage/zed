/-
  ZedVerify.DropResidualMask — Machine-checked Lean 4 soundness proofs for
  `direct_field_drop_mask` (`crates/zed-codegen/src/ssa_ump_reuse.rs`) and
  flattened ownership-slot layouts (`crates/zed-zir/src/rc_dismantle_layout.rs`).

  Proves:
  * Exact bit-level equivalence between flattened ownership masks and direct
    runtime field-index masks under `WellFormedTupleLayout`.
  * Zero-Leak & Zero-Double-Free soundness for unique (`rc == 1`) aggregates
    across `DismantleTake` (overwriting taken slots with `Unit`) followed by
    `DropResidual` (`zed_jit_drop_residual_unique_owned`).
  * Fail-closed `U64_MAX` fallback soundness on `Record` and erased layouts.
  * Concrete `reactor_test` `(State, Inner | #empty)` witness ruling out the
    `0b100 >> 1 == 0` flattened-vs-direct bitspace mismatch bug.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.DropResidualMask

/-- 64-bit all-ones mask matching `u64::MAX`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- Bitmask covering `[offset .. offset + count)` matching `bitmask_range` in `rc_dismantle_layout.rs`. -/
def bitmaskRange (offset count : Nat) : Nat :=
  if count == 0 || offset ≥ 64 then
    0
  else
    let widthMask := if count ≥ 64 then U64_MAX else (1 <<< count) - 1
    widthMask <<< offset

/-- Runtime slot payload inside a heap aggregate. -/
inductive SlotVal where
  | scalarUnit
  | heapObj (id : Nat)
  deriving Repr, DecidableEq

/-- Returns `true` iff a runtime slot holds a refcounted heap object. -/
def SlotVal.isHeap : SlotVal → Bool
  | .scalarUnit => false
  | .heapObj _ => true

/-- Flattened ownership-slot descriptor mirroring `FieldSlotInfo`. -/
structure FieldLayout where
  fieldIndex : Nat
  slotOffset : Nat
  slotCount : Nat
  mask : Nat
  deriving Repr, DecidableEq

/-- Aggregate ownership layout mirroring `AggregateOwnershipLayout`. -/
structure AggLayout where
  isRecord : Bool
  fields : List FieldLayout
  deriving Repr, DecidableEq

/-- Accumulator step of `direct_field_drop_mask` over `layout.fields`. -/
def foldDirectMask (remainingMask : Nat) : List FieldLayout → Nat
  | [] => 0
  | f :: fs =>
    let rest := foldDirectMask remainingMask fs
    if f.fieldIndex < 64 && (remainingMask &&& f.mask) != 0 then
      rest ||| (1 <<< f.fieldIndex)
    else
      rest

/-- Exact model of `direct_field_drop_mask(zir, agg, remaining_mask)`. -/
def directFieldDropMask (layoutOpt : Option AggLayout) (remainingMask : Nat) : Nat :=
  if remainingMask == 0 then
    0
  else
    match layoutOpt with
    | none => U64_MAX
    | some layout =>
      if layout.isRecord || layout.fields.length > 64 then
        U64_MAX
      else
        foldDirectMask remainingMask layout.fields

/-- Overwriting a taken slot with `SlotVal.scalarUnit` during `DismantleTake` (`rc == 1`). -/
def afterDismantleTake {n : Nat} (vals : Fin n → SlotVal) (taken : Fin n → Bool) :
    Fin n → SlotVal :=
  fun i => if taken i then .scalarUnit else vals i

/-- Drop count performed by `zed_jit_drop_residual_unique_owned` on direct field `i`. -/
def dropResidualCount {n : Nat} (vals' : Fin n → SlotVal) (fieldMask : Nat) (i : Fin n) : Nat :=
  if fieldMask.testBit i.val && (vals' i).isHeap then 1 else 0

/-- Total ownership release/transfer count for field `i`:
    1 if transferred via `DismantleTake` (when heap) plus `dropResidualCount`. -/
def totalOwnershipCount {n : Nat} (vals : Fin n → SlotVal) (taken : Fin n → Bool)
    (fieldMask : Nat) (i : Fin n) : Nat :=
  (if taken i && (vals i).isHeap then 1 else 0) +
    dropResidualCount (afterDismantleTake vals taken) fieldMask i

/-- Well-formedness invariant for a `Tuple` `AggLayout` matching `vals : Fin n → SlotVal`. -/
structure WellFormedTupleLayout {n : Nat} (layout : AggLayout) (vals : Fin n → SlotVal) : Prop where
  notRecord : layout.isRecord = false
  lenEq : layout.fields.length = n
  lenLe : n ≤ 64
  idxMatch : ∀ (i : Fin n) (f : FieldLayout),
    layout.fields[i.val]'(by omega) = f → f.fieldIndex = i.val
  heapMaskNonzero : ∀ (i : Fin n) (f : FieldLayout),
    layout.fields[i.val]'(by omega) = f →
    ((vals i).isHeap = true ↔ f.mask ≠ 0)
  disjointMasks : ∀ (i j : Fin n) (fi fj : FieldLayout),
    layout.fields[i.val]'(by omega) = fi →
    layout.fields[j.val]'(by omega) = fj →
    i ≠ j → (fi.mask &&& fj.mask) = 0

/-- Bitwise OR of remaining (non-taken) flattened field masks. -/
def remainingMaskOf {n : Nat} (layout : AggLayout) (hlen : layout.fields.length = n)
    (taken : Fin n → Bool) : Nat :=
  (List.finRange n).foldl
    (fun acc i => if taken i then acc else acc ||| (layout.fields[i.val]'(by omega)).mask)
    0

theorem directFieldDropMask_zero (layoutOpt : Option AggLayout) :
    directFieldDropMask layoutOpt 0 = 0 := by
  simp [directFieldDropMask]
/-- info: 'ZedVerify.DropResidualMask.directFieldDropMask_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.DropResidualMask.directFieldDropMask_zero

theorem foldDirectMask_testBit_iff (rem : Nat) (fs : List FieldLayout) (k : Nat) :
    (foldDirectMask rem fs).testBit k = true ↔
      ∃ f ∈ fs, f.fieldIndex = k ∧ f.fieldIndex < 64 ∧ (rem &&& f.mask) ≠ 0 := by
  induction fs with
  | nil =>
    simp [foldDirectMask]
  | cons f fs ih =>
    unfold foldDirectMask
    cases hcond : (f.fieldIndex < 64 && (rem &&& f.mask) != 0) with
    | true =>
      simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcond
      have hbit : (1 <<< f.fieldIndex).testBit k = decide (f.fieldIndex = k) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      rw [hbit, decide_eq_true_eq, ih]
      constructor
      · intro h
        rcases h with ⟨g, hg, hidx, hlt, hnz⟩ | heq
        · exact ⟨g, List.mem_cons_of_mem f hg, hidx, hlt, hnz⟩
        · exact ⟨f, List.mem_cons_self, heq, hcond.1, hcond.2⟩
      · rintro ⟨g, hg, hidx, hlt, hnz⟩
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact Or.inr hidx
        · exact Or.inl ⟨g, hmem, hidx, hlt, hnz⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      have hnotc : ¬ (f.fieldIndex < 64 ∧ (rem &&& f.mask) ≠ 0) := by
        intro ⟨hlt, hnz⟩
        have ht : (f.fieldIndex < 64 && (rem &&& f.mask) != 0) = true := by
          simp [hlt, hnz]
        rw [hcond] at ht
        contradiction
      constructor
      · rintro ⟨g, hg, hidx, hlt, hnz⟩
        exact ⟨g, List.mem_cons_of_mem f hg, hidx, hlt, hnz⟩
      · rintro ⟨g, hg, hidx, hlt, hnz⟩
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact False.elim (hnotc ⟨hlt, hnz⟩)
        · exact ⟨g, hmem, hidx, hlt, hnz⟩
/-- info: 'ZedVerify.DropResidualMask.foldDirectMask_testBit_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.DropResidualMask.foldDirectMask_testBit_iff

theorem foldl_or_and_eq_zero {α : Type} (l : List α) (f : α → Nat) (m : Nat) (init : Nat)
    (hinit : (init &&& m) = 0) (hall : ∀ x ∈ l, (f x &&& m) = 0) :
    (l.foldl (fun acc x => acc ||| f x) init &&& m) = 0 := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    apply ih
    · apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
      have h1 : (init &&& m).testBit b = false := by rw [hinit]; simp
      have h2 : (f x &&& m).testBit b = false := by
        rw [hall x List.mem_cons_self]; simp
      simp only [Nat.testBit_and] at h1 h2
      cases hi : init.testBit b <;> cases hf : (f x).testBit b <;> cases hm : m.testBit b <;>
        simp_all
    · intro y hy
      exact hall y (List.mem_cons_of_mem x hy)
/-- info: 'ZedVerify.DropResidualMask.foldl_or_and_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DropResidualMask.foldl_or_and_eq_zero

theorem foldl_or_submask {α : Type} (l : List α) (f : α → Nat) (x : α) (hx : x ∈ l)
    (init : Nat) (b : Nat) (hb : (f x).testBit b = true) :
    (l.foldl (fun acc y => acc ||| f y) init).testBit b = true := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hstep : (init ||| f x).testBit b = true := by
        rw [Nat.testBit_or, hb, Bool.or_true]
      clear hx hb
      induction ys generalizing init with
      | nil => exact hstep
      | cons z zs ihz =>
        simp only [List.foldl_cons]
        have hstep' : ((init ||| f x) ||| f z).testBit b = true := by
          rw [Nat.testBit_or, hstep, Bool.true_or]
        have hacc : ∀ (a : Nat) (zs' : List α), a.testBit b = true →
            (zs'.foldl (fun acc w => acc ||| f w) a).testBit b = true := by
          intro a zs' ha
          induction zs' generalizing a with
          | nil => exact ha
          | cons w ws ihw =>
            apply ihw
            rw [Nat.testBit_or, ha, Bool.true_or]
        exact hacc ((init ||| f x) ||| f z) zs hstep'
    · exact ih hmem (init ||| f y)
/-- info: 'ZedVerify.DropResidualMask.foldl_or_submask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DropResidualMask.foldl_or_submask

theorem remainingMask_and_field_nonzero {n : Nat} (layout : AggLayout)
    (vals : Fin n → SlotVal) (wf : WellFormedTupleLayout layout vals)
    (taken : Fin n → Bool) (i : Fin n) (hheap : (vals i).isHeap = true) (hnot : taken i = false) :
    (remainingMaskOf layout wf.lenEq taken &&&
      (layout.fields[i.val]'(by have := wf.lenEq; omega)).mask) ≠ 0 := by
  have hlen := wf.lenEq
  let fi := layout.fields[i.val]'(by omega)
  have hnz : fi.mask ≠ 0 := (wf.heapMaskNonzero i fi rfl).mp hheap
  have hex : ∃ b, fi.mask.testBit b = true := Classical.byContradiction fun hnone => by
    apply hnz
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.zero_testBit]
    cases hb : fi.mask.testBit b with
    | false => rfl
    | true => exact False.elim (hnone ⟨b, hb⟩)
  rcases hex with ⟨b, hb⟩
  intro hzero
  have hbit := congrArg (fun x => x.testBit b) hzero
  simp only [Nat.testBit_and, Nat.zero_testBit] at hbit
  change ((remainingMaskOf layout hlen taken).testBit b && fi.mask.testBit b) = false at hbit
  rw [hb, Bool.and_true] at hbit
  have hrem_bit : (remainingMaskOf layout hlen taken).testBit b = true := by
    unfold remainingMaskOf
    have hmem : i ∈ List.finRange n := List.mem_finRange i
    let g : Fin n → Nat := fun j => if taken j then 0 else (layout.fields[j.val]'(by omega)).mask
    have hfold :
        (List.finRange n).foldl
          (fun acc j => if taken j then acc else acc ||| (layout.fields[j.val]'(by omega)).mask) 0 =
        (List.finRange n).foldl (fun acc j => acc ||| g j) 0 := by
      have hgen : ∀ (l : List (Fin n)) (init : Nat),
          l.foldl
            (fun acc j => if taken j then acc else acc ||| (layout.fields[j.val]'(by omega)).mask) init =
          l.foldl (fun acc j => acc ||| g j) init := by
        intro l
        induction l with
        | nil => intro init; rfl
        | cons x xs ih =>
          intro init
          simp only [List.foldl_cons, g]
          cases taken x <;> simp [ih, g]
      exact hgen (List.finRange n) 0
    rw [hfold]
    apply foldl_or_submask (List.finRange n) g i hmem 0 b
    simp only [g, hnot, Bool.false_eq_true, ↓reduceIte]
    exact hb
  rw [hrem_bit] at hbit
  contradiction
/-- info: 'ZedVerify.DropResidualMask.remainingMask_and_field_nonzero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.DropResidualMask.remainingMask_and_field_nonzero

/-- Zero-Leak & Zero-Double-Free Soundness for `directFieldDropMask` on unique (`rc == 1`)
    tuple aggregates after `DismantleTake` + `DropResidual`. -/
theorem drop_residual_zero_leak_and_no_double_free {n : Nat} (layout : AggLayout)
    (vals : Fin n → SlotVal) (wf : WellFormedTupleLayout layout vals)
    (taken : Fin n → Bool) (i : Fin n) :
    let rem := remainingMaskOf layout wf.lenEq taken
    let fmask := directFieldDropMask (some layout) rem
    let vals' := afterDismantleTake vals taken
    (if (vals i).isHeap && !taken i then dropResidualCount vals' fmask i = 1
     else dropResidualCount vals' fmask i = 0) ∧
    (if (vals i).isHeap then totalOwnershipCount vals taken fmask i = 1
     else totalOwnershipCount vals taken fmask i = 0) := by
  intro rem fmask vals'
  have hlen := wf.lenEq
  have hle := wf.lenLe
  cases hheap : (vals i).isHeap with
  | false =>
    have hval' : (afterDismantleTake vals taken i).isHeap = false := by
      unfold afterDismantleTake
      cases taken i with
      | true => rfl
      | false => exact hheap
    simp [vals', dropResidualCount, totalOwnershipCount, hheap, hval']
  | true =>
    cases htak : taken i with
    | true =>
      have hval' : (afterDismantleTake vals taken i).isHeap = false := by
        simp [afterDismantleTake, htak, SlotVal.isHeap]
      simp [vals', dropResidualCount, totalOwnershipCount, hheap, htak, hval']
    | false =>
      have hval' : (afterDismantleTake vals taken i).isHeap = true := by
        simp [afterDismantleTake, htak, hheap]
      have hnz : (rem &&& (layout.fields[i.val]'(by omega)).mask) ≠ 0 :=
        remainingMask_and_field_nonzero layout vals wf taken i hheap htak
      have hrem_nz : rem ≠ 0 := by
        intro h0
        rw [h0] at hnz
        simp at hnz
      have hfmask_bit : fmask.testBit i.val = true := by
        have hnotrec : layout.isRecord = false := wf.notRecord
        have hnotgt : ¬ (layout.fields.length > 64) := by omega
        have hfmask_eq : fmask = foldDirectMask rem layout.fields := by
          unfold fmask directFieldDropMask
          have hbeq : (rem == 0) = false := beq_false_of_ne hrem_nz
          simp [hbeq, hnotrec, hnotgt]
        rw [hfmask_eq, foldDirectMask_testBit_iff]
        refine ⟨layout.fields[i.val]'(by omega), List.getElem_mem (by omega), ?_, ?_, hnz⟩
        · exact wf.idxMatch i _ rfl
        · have hidx := wf.idxMatch i _ rfl
          omega
      simp [vals', dropResidualCount, totalOwnershipCount, hheap, htak, hval', hfmask_bit]
/--
info: 'ZedVerify.DropResidualMask.drop_residual_zero_leak_and_no_double_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DropResidualMask.drop_residual_zero_leak_and_no_double_free

/-- Fail-closed `U64_MAX` fallback soundness: on `Record` layouts, >64-field layouts,
    or erased (`none`) layouts, `directFieldDropMask` returns `U64_MAX` (for `rem != 0`),
    which still drops every non-taken heap field exactly once and never double-drops
    any taken field (because `DismantleTake` overwrote taken slots with `Unit`). -/
theorem drop_residual_fail_closed_sound {n : Nat} (hn : n ≤ 64)
    (layoutOpt : Option AggLayout) (rem : Nat) (hrem : rem ≠ 0)
    (hfail : layoutOpt = none ∨ ∃ l, layoutOpt = some l ∧ (l.isRecord = true ∨ l.fields.length > 64))
    (vals : Fin n → SlotVal) (taken : Fin n → Bool) (i : Fin n) :
    let fmask := directFieldDropMask layoutOpt rem
    let vals' := afterDismantleTake vals taken
    fmask = U64_MAX ∧
    (if (vals i).isHeap && !taken i then dropResidualCount vals' fmask i = 1
     else dropResidualCount vals' fmask i = 0) ∧
    (if (vals i).isHeap then totalOwnershipCount vals taken fmask i = 1
     else totalOwnershipCount vals taken fmask i = 0) := by
  intro fmask vals'
  have hfmask : fmask = U64_MAX := by
    unfold fmask directFieldDropMask
    have hbeq : (rem == 0) = false := beq_false_of_ne hrem
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hfail with rfl | ⟨l, rfl, hl⟩
    · rfl
    · rcases hl with hr | hlen
      · simp [hr]
      · simp [hlen]
  have hbit : fmask.testBit i.val = true := by
    rw [hfmask]
    unfold U64_MAX
    have hi : i.val < 64 := by omega
    rw [Nat.testBit_two_pow_sub_one]
    simp [hi]
  refine ⟨hfmask, ?_⟩
  cases hheap : (vals i).isHeap with
  | false =>
    have hval' : (afterDismantleTake vals taken i).isHeap = false := by
      unfold afterDismantleTake
      cases taken i with
      | true => rfl
      | false => exact hheap
    simp [vals', dropResidualCount, totalOwnershipCount, hheap, hval']
  | true =>
    cases htak : taken i with
    | true =>
      have hval' : (afterDismantleTake vals taken i).isHeap = false := by
        simp [afterDismantleTake, htak, SlotVal.isHeap]
      simp [vals', dropResidualCount, totalOwnershipCount, hheap, htak, hval']
    | false =>
      have hval' : (afterDismantleTake vals taken i).isHeap = true := by
        simp [afterDismantleTake, htak, hheap]
      simp [vals', dropResidualCount, totalOwnershipCount, hheap, htak, hval', hbit]
/-- info: 'ZedVerify.DropResidualMask.drop_residual_fail_closed_sound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.DropResidualMask.drop_residual_fail_closed_sound

/-- Concrete `reactor_test` `(State, Inner | #empty)` layout:
    field 0 (`State`, 2 flattened RC slots) -> `mask = 0b011`,
    field 1 (`Inner | #empty`, 1 flattened RC slot) -> `mask = 0b100`. -/
def reactorTupleLayout : AggLayout :=
  { isRecord := false
    fields :=
      [ { fieldIndex := 0, slotOffset := 0, slotCount := 2, mask := bitmaskRange 0 2 }
      , { fieldIndex := 1, slotOffset := 2, slotCount := 1, mask := bitmaskRange 2 1 } ] }

/-- Concrete leading-scalar `(Bool, Array Int)` layout:
    field 0 (`Bool`, 0 RC slots) -> `mask = 0`,
    field 1 (`Array Int`, 1 RC slot) -> `mask = 0b1`. -/
def leadingScalarTupleLayout : AggLayout :=
  { isRecord := false
    fields :=
      [ { fieldIndex := 0, slotOffset := 0, slotCount := 0, mask := bitmaskRange 0 0 }
      , { fieldIndex := 1, slotOffset := 0, slotCount := 1, mask := bitmaskRange 0 1 } ] }

/-- Concrete witness formally ruling out the `reactor_test` `0b100 >> 1 == 0` leak bug
    and matching all test assertions in `ssa_ump_reuse.rs::direct_field_drop_mask_maps_...`. -/
theorem reactor_test_nested_mask_sound :
    ((0b100 : Nat).testBit 1 = false) ∧
    (directFieldDropMask (some reactorTupleLayout) 0b100 = 0b10) ∧
    ((directFieldDropMask (some reactorTupleLayout) 0b100).testBit 1 = true) ∧
    (directFieldDropMask (some reactorTupleLayout) 0b011 = 0b01) ∧
    (directFieldDropMask (some leadingScalarTupleLayout) 0b1 = 0b10) ∧
    (directFieldDropMask (some { reactorTupleLayout with isRecord := true }) 0b10 = U64_MAX) ∧
    (directFieldDropMask none 0b1 = U64_MAX) := by
  decide
/-- info: 'ZedVerify.DropResidualMask.reactor_test_nested_mask_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DropResidualMask.reactor_test_nested_mask_sound

end ZedVerify.DropResidualMask
