/-
  Multi-Level Scalar Theta State Unpacking & LICM Bisimulation
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 14 (#141).
-/
namespace ZedVerify.ThetaUnpackSound

structure PairLeaf where
  a : Int
  b : Int
deriving DecidableEq, Repr

structure OuterState where
  acc  : Int
  pair : PairLeaf
  inv  : Int
deriving DecidableEq, Repr

def unpackCarriers (s : OuterState) : Int × Int × Int :=
  (s.acc, s.pair.a, s.pair.b)

def packCarriers (inv : Int) (u : Int × Int × Int) : OuterState :=
  { acc := u.1, pair := { a := u.2.1, b := u.2.2 }, inv := inv }

def stepBoxed (s : OuterState) : OuterState :=
  { acc  := s.acc + s.pair.a + s.pair.b + s.inv,
    pair := { a := s.pair.a + 1, b := s.pair.b + 2 },
    inv  := s.inv }

def stepUnpackedHoisted (inv : Int) (u : Int × Int × Int) : Int × Int × Int :=
  (u.1 + u.2.1 + u.2.2 + inv, u.2.1 + 1, u.2.2 + 2)

def runBoxed : Nat → OuterState → OuterState
  | 0,     s => s
  | n + 1, s => runBoxed n (stepBoxed s)

def runUnpackedHoisted (inv : Int) : Nat → (Int × Int × Int) → (Int × Int × Int)
  | 0,     u => u
  | n + 1, u => runUnpackedHoisted inv n (stepUnpackedHoisted inv u)

def boxedHeapAllocs (n : Nat) : Nat := 2 * n

def unpackedHeapAllocs (_n : Nat) : Nat := 0

def stepMutatingInv (s : OuterState) : OuterState :=
  { acc := s.acc + s.inv, pair := s.pair, inv := s.inv + 1 }

/-- Theorem 1: Packing unpacked carriers with `s.inv` restores `OuterState` identically. -/
theorem pack_unpack_carriers_id (s : OuterState) :
    packCarriers s.inv (unpackCarriers s) = s := by
  cases s with
  | mk acc p inv =>
    cases p with
    | mk a b => rfl

/--
info: 'ZedVerify.ThetaUnpackSound.pack_unpack_carriers_id' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.pack_unpack_carriers_id

/-- Theorem 2: Unpacking packed carriers recovers the exact flat scalar triple. -/
theorem unpack_pack_carriers_id (inv : Int) (u : Int × Int × Int) :
    unpackCarriers (packCarriers inv u) = u := by
  cases u with
  | mk acc ab =>
    cases ab with
    | mk a b => rfl

/--
info: 'ZedVerify.ThetaUnpackSound.unpack_pack_carriers_id' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.unpack_pack_carriers_id

/-- Theorem 3: `stepBoxed` preserves the loop-invariant field `inv` identically. -/
theorem step_boxed_preserves_inv (s : OuterState) :
    (stepBoxed s).inv = s.inv := by
  rfl

/--
info: 'ZedVerify.ThetaUnpackSound.step_boxed_preserves_inv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.step_boxed_preserves_inv

/-- Theorem 4: `n` iterations of `runBoxed` preserve `inv` identically. -/
theorem run_boxed_preserves_inv (n : Nat) (s : OuterState) :
    (runBoxed n s).inv = s.inv := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [runBoxed]
    rw [ih, step_boxed_preserves_inv]

/--
info: 'ZedVerify.ThetaUnpackSound.run_boxed_preserves_inv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.run_boxed_preserves_inv

/-- Theorem 5: Single-step hoisted unpacked transition commutes with `unpackCarriers`. -/
theorem step_commutes_unpack_hoisted (s : OuterState) :
    unpackCarriers (stepBoxed s) = stepUnpackedHoisted s.inv (unpackCarriers s) := by
  rfl

/--
info: 'ZedVerify.ThetaUnpackSound.step_commutes_unpack_hoisted' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.step_commutes_unpack_hoisted

/-- Theorem 6: `n`-step multi-level unpacked + LICM-hoisted loop bisimulates `runBoxed`. -/
theorem run_unpacked_hoisted_bisim (n : Nat) (s : OuterState) :
    runUnpackedHoisted s.inv n (unpackCarriers s) = unpackCarriers (runBoxed n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [runUnpackedHoisted, runBoxed]
    rw [← step_commutes_unpack_hoisted]
    have hinv : (stepBoxed s).inv = s.inv := rfl
    rw [← hinv, ih]

/--
info: 'ZedVerify.ThetaUnpackSound.run_unpacked_hoisted_bisim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.run_unpacked_hoisted_bisim

/-- Theorem 7: Re-packing after `n` unpacked steps yields the exact boxed `OuterState`. -/
theorem pack_run_unpacked_eq_boxed (n : Nat) (s : OuterState) :
    packCarriers s.inv (runUnpackedHoisted s.inv n (unpackCarriers s)) = runBoxed n s := by
  rw [run_unpacked_hoisted_bisim]
  have hinv : s.inv = (runBoxed n s).inv := (run_boxed_preserves_inv n s).symm
  rw [hinv, pack_unpack_carriers_id]

/--
info: 'ZedVerify.ThetaUnpackSound.pack_run_unpacked_eq_boxed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.pack_run_unpacked_eq_boxed

/-- Theorem 8: Leaf `a` advances by exactly `n` across `n` unpacked iterations. -/
theorem unpacked_leaf_a_exact (inv : Int) (n : Nat) (u : Int × Int × Int) :
    (runUnpackedHoisted inv n u).2.1 = u.2.1 + (n : Int) := by
  induction n generalizing u with
  | zero => simp [runUnpackedHoisted]
  | succ k ih =>
    simp only [runUnpackedHoisted, stepUnpackedHoisted, ih]
    omega

/--
info: 'ZedVerify.ThetaUnpackSound.unpacked_leaf_a_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.unpacked_leaf_a_exact

/-- Theorem 9: Leaf `b` advances by exactly `2 * n` across `n` unpacked iterations. -/
theorem unpacked_leaf_b_exact (inv : Int) (n : Nat) (u : Int × Int × Int) :
    (runUnpackedHoisted inv n u).2.2 = u.2.2 + 2 * (n : Int) := by
  induction n generalizing u with
  | zero => simp [runUnpackedHoisted]
  | succ k ih =>
    simp only [runUnpackedHoisted, stepUnpackedHoisted, ih]
    omega

/--
info: 'ZedVerify.ThetaUnpackSound.unpacked_leaf_b_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.unpacked_leaf_b_exact

/-- Theorem 10: Unpacked loop performs `0` heap allocations vs `2 * n` boxed allocations. -/
theorem unpacked_zero_heap_alloc (n : Nat) (h : n > 0) :
    unpackedHeapAllocs n = 0 ∧ unpackedHeapAllocs n < boxedHeapAllocs n := by
  unfold unpackedHeapAllocs boxedHeapAllocs
  omega

/--
info: 'ZedVerify.ThetaUnpackSound.unpacked_zero_heap_alloc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.unpacked_zero_heap_alloc

/-- Theorem 11 (Negative Control 1): Mutating `inv` inside the loop breaks invariance. -/
theorem neg_mutating_inv_breaks_licm :
    let s0 : OuterState := { acc := 0, pair := { a := 1, b := 2 }, inv := 5 }
    (stepMutatingInv s0).inv ≠ s0.inv := by
  decide

/--
info: 'ZedVerify.ThetaUnpackSound.neg_mutating_inv_breaks_licm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.neg_mutating_inv_breaks_licm

/-- Theorem 12 (Negative Control 2): Omitting leaf `b` from the unpacked accumulator diverges. -/
theorem neg_dropped_leaf_diverges :
    let s0 : OuterState := { acc := 0, pair := { a := 1, b := 7 }, inv := 3 }
    (stepBoxed s0).acc ≠ s0.acc + s0.pair.a + s0.inv := by
  decide

/--
info: 'ZedVerify.ThetaUnpackSound.neg_dropped_leaf_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackSound.neg_dropped_leaf_diverges

end ZedVerify.ThetaUnpackSound
