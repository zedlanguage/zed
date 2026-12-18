/-
  Wave 15 (#159): Loop Bounds-Check & #outOfBounds ElseHandle Elimination
  across Form-2 and Form-3 Loops.
  Matches `crates/zed-opt/src/bounds_elim.rs`. Complete kernel-checked proofs.
-/

namespace ZedVerify.LoopBoundsElimForm23Sound

inductive ArrResult (α : Type) where
  | ok (v : α)
  | outOfBounds
  deriving Repr, DecidableEq

def checkedGet (arr : List Int) (idx : Nat) : ArrResult Int :=
  match arr[idx]? with
  | some v => .ok v
  | none => .outOfBounds

def uncheckedGet (arr : List Int) (idx : Nat) (h : idx < arr.length) : Int :=
  arr[idx]

def elseHandleOob (res : ArrResult Int) (fallback : Int) : Int :=
  match res with
  | .ok v => v
  | .outOfBounds => fallback

def arraySet (arr : List Int) (idx : Nat) (val : Int) : List Int :=
  arr.set idx val

/-- Guard policy for eliding `#outOfBounds` ElseHandle wrappers. -/
def canElideBounds (isCryptosafe : Bool) (idxBound : Nat) (arrLen : Nat) : Bool :=
  !isCryptosafe && decide (idxBound < arrLen)

/-- Form-2 loop invariant: `i < n` with `n <= arr.length`. -/
theorem form2_in_bounds (i n len : Nat) (hi : i < n) (hn : n ≤ len) :
    i < len := by
  omega

/-- Form-3 loop invariant: `lo <= i < hi` with `hi <= arr.length`. -/
theorem form3_in_bounds (lo i hi len : Nat) (_hlo : lo ≤ i) (hhi : i < hi)
    (hlen : hi ≤ len) :
    i < len := by
  omega

/-- `min(a.len, b.len)` loop upper bound implies both arrays are in bounds. -/
theorem min_len_bounds_both (i aLen bLen : Nat) (hi : i < min aLen bLen) :
    i < aLen ∧ i < bLen := by
  omega

/-- Affine offset `i + c` stays in bounds when `i + c < arr.length`. -/
theorem affine_offset_in_bounds (i c hi len : Nat) (h1 : i < hi)
    (h2 : hi + c ≤ len) :
    i + c < len := by
  omega

/-- Length-preserving `ArraySet` recurrence keeps `arr.length` invariant. -/
theorem array_set_preserves_length (arr : List Int) (idx : Nat) (v : Int) :
    (arraySet arr idx v).length = arr.length := by
  simp [arraySet]

/-- Iterated `ArraySet` across `k` loop steps preserves `arr.length`. -/
def arraySetLoop (arr : List Int) (f : Nat → Nat × Int) : Nat → List Int
  | 0 => arr
  | k + 1 =>
      let prev := arraySetLoop arr f k
      let (idx, v) := f k
      arraySet prev idx v

theorem array_set_loop_preserves_length (arr : List Int) (f : Nat → Nat × Int)
    (k : Nat) :
    (arraySetLoop arr f k).length = arr.length := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp [arraySetLoop, arraySet, ih]

/-- Core soundness: proved in-bounds `checkedGet` never returns `outOfBounds`. -/
theorem checked_get_eq_ok_when_in_bounds (arr : List Int) (idx : Nat)
    (h : idx < arr.length) :
    checkedGet arr idx = .ok (uncheckedGet arr idx h) := by
  simp [checkedGet, uncheckedGet, h]

/-- Eliminating `#outOfBounds` ElseHandle preserves exact value when in bounds. -/
theorem else_handle_oob_elision_sound (arr : List Int) (idx : Nat) (fb : Int)
    (h : idx < arr.length) :
    elseHandleOob (checkedGet arr idx) fb = uncheckedGet arr idx h := by
  rw [checked_get_eq_ok_when_in_bounds arr idx h]
  rfl

/-- `@cryptosafe` regions fail closed and never elide bounds checks. -/
theorem cryptosafe_blocks_bounds_elision (idx len : Nat) :
    canElideBounds true idx len = false := by
  rfl

/-- Elision predicate implies strict in-bounds guarantee. -/
theorem can_elide_implies_in_bounds (cs : Bool) (idx len : Nat)
    (h : canElideBounds cs idx len = true) :
    idx < len := by
  unfold canElideBounds at h
  simp at h
  exact h.2

/-- Negative control 1: Boundary index `idx = arr.length` hits `#outOfBounds`. -/
theorem neg_oob_at_exact_length :
    checkedGet [10, 20, 30] 3 = .outOfBounds := by
  decide

/-- Negative control 2: `ArrayPop` (`dropLast`) shrinks length and breaks invariance. -/
theorem neg_array_pop_breaks_length_invariance :
    let arr : List Int := [10, 20, 30]
    arr.dropLast.length ≠ arr.length := by
  decide

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.form2_in_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.form2_in_bounds

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.form3_in_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.form3_in_bounds

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.min_len_bounds_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.min_len_bounds_both

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.affine_offset_in_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.affine_offset_in_bounds

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.array_set_preserves_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.array_set_preserves_length

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.array_set_loop_preserves_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.array_set_loop_preserves_length

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.checked_get_eq_ok_when_in_bounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.checked_get_eq_ok_when_in_bounds

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.else_handle_oob_elision_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.else_handle_oob_elision_sound

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.cryptosafe_blocks_bounds_elision' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.cryptosafe_blocks_bounds_elision

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.can_elide_implies_in_bounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.can_elide_implies_in_bounds

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.neg_oob_at_exact_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.neg_oob_at_exact_length

/-- info: 'ZedVerify.LoopBoundsElimForm23Sound.neg_array_pop_breaks_length_invariance' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LoopBoundsElimForm23Sound.neg_array_pop_breaks_length_invariance

end ZedVerify.LoopBoundsElimForm23Sound
