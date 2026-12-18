/-
  Multi-Level Scalar Theta State Unpacking & Barrier Preservation
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 13.
-/
namespace ZedVerify.ThetaUnpackMultiLevel

structure InnerRec where
  x : Int
  y : Int
deriving DecidableEq, Repr

structure GenFrame where
  gen  : Int
  body : InnerRec
deriving DecidableEq, Repr

structure BarrierFlags where
  inCryptosafe : Bool
  hasFuel      : Bool
  allScalar    : Bool
deriving DecidableEq, Repr

def unpackFrame (f : GenFrame) : Int × Int × Int :=
  (f.gen, f.body.x, f.body.y)

def packFrame (s : Int × Int × Int) : GenFrame :=
  { gen := s.1, body := { x := s.2.1, y := s.2.2 } }

def stepBoxed (dx dy : Int) (f : GenFrame) : GenFrame :=
  { gen := f.gen + 1, body := { x := f.body.x + dx, y := f.body.y + dy } }

def stepUnpacked (dx dy : Int) (s : Int × Int × Int) : Int × Int × Int :=
  (s.1 + 1, s.2.1 + dx, s.2.2 + dy)

def iterBoxed (dx dy : Int) : Nat → GenFrame → GenFrame
  | 0,     f => f
  | n + 1, f => iterBoxed dx dy n (stepBoxed dx dy f)

def iterUnpacked (dx dy : Int) : Nat → (Int × Int × Int) → (Int × Int × Int)
  | 0,     s => s
  | n + 1, s => iterUnpacked dx dy n (stepUnpacked dx dy s)

def canUnpack (b : BarrierFlags) : Bool :=
  b.allScalar && !b.inCryptosafe && !b.hasFuel

def buggySwappedUnpack (f : GenFrame) : Int × Int × Int :=
  (f.gen, f.body.y, f.body.x)

/-- Theorem 1: `packFrame ∘ unpackFrame` is the exact identity on nested `GenFrame`. -/
theorem pack_unpack_id (f : GenFrame) :
    packFrame (unpackFrame f) = f := by
  cases f with
  | mk g b =>
    cases b with
    | mk x y => rfl

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.pack_unpack_id' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.pack_unpack_id

/-- Theorem 2: `unpackFrame ∘ packFrame` is the exact identity on flat leaf slots. -/
theorem unpack_pack_id (s : Int × Int × Int) :
    unpackFrame (packFrame s) = s := by
  cases s with
  | mk g xy =>
    cases xy with
    | mk x y => rfl

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.unpack_pack_id' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.unpack_pack_id

/-- Theorem 3: Single-step boxed and unpacked `Theta` transitions commute with `unpackFrame`. -/
theorem step_commutes_unpack (dx dy : Int) (f : GenFrame) :
    unpackFrame (stepBoxed dx dy f) = stepUnpacked dx dy (unpackFrame f) := by
  rfl

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.step_commutes_unpack' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.step_commutes_unpack

/-- Theorem 4: `n`-iteration multi-level unpacked `Theta` bisimulates boxed `Theta` exactly. -/
theorem iter_unpacked_bisim (dx dy : Int) (n : Nat) (f : GenFrame) :
    iterUnpacked dx dy n (unpackFrame f) = unpackFrame (iterBoxed dx dy n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [iterUnpacked, iterBoxed]
    rw [← step_commutes_unpack, ih]

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.iter_unpacked_bisim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.iter_unpacked_bisim

/-- Theorem 5: Re-packing after `n` unpacked iterations yields the exact boxed `GenFrame`. -/
theorem pack_iter_unpacked_eq_boxed (dx dy : Int) (n : Nat) (f : GenFrame) :
    packFrame (iterUnpacked dx dy n (unpackFrame f)) = iterBoxed dx dy n f := by
  rw [iter_unpacked_bisim, pack_unpack_id]

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.pack_iter_unpacked_eq_boxed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.pack_iter_unpacked_eq_boxed

/-- Theorem 6: Generation counter advances by exactly `n` across `n` unpacked iterations. -/
theorem iter_unpacked_gen_exact (dx dy : Int) (n : Nat) (s : Int × Int × Int) :
    (iterUnpacked dx dy n s).1 = s.1 + (n : Int) := by
  induction n generalizing s with
  | zero => simp [iterUnpacked]
  | succ k ih =>
    simp only [iterUnpacked, stepUnpacked, ih]
    omega

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.iter_unpacked_gen_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.iter_unpacked_gen_exact

/-- Theorem 7: Zero-delta iterations leave inner `x` and `y` leaves invariant. -/
theorem iter_zero_delta_preserves_leaves (n : Nat) (f : GenFrame) :
    (iterBoxed 0 0 n f).body = f.body := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [iterBoxed, stepBoxed]
    rw [ih]
    simp

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.iter_zero_delta_preserves_leaves' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.iter_zero_delta_preserves_leaves

/-- Theorem 8: Unpacking requires `allScalar = true`. -/
theorem can_unpack_requires_scalar (b : BarrierFlags) (h : canUnpack b = true) :
    b.allScalar = true := by
  cases b with
  | mk cs fu sc =>
    cases cs <;> cases fu <;> cases sc <;> simp [canUnpack] at h ⊢

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.can_unpack_requires_scalar' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.can_unpack_requires_scalar

/-- Theorem 9: `@cryptosafe` barrier blocks multi-level `Theta` unpacking fail-closed. -/
theorem can_unpack_blocks_cryptosafe (fu sc : Bool) :
    canUnpack { inCryptosafe := true, hasFuel := fu, allScalar := sc } = false := by
  cases fu <;> cases sc <;> rfl

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.can_unpack_blocks_cryptosafe' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.can_unpack_blocks_cryptosafe

/-- Theorem 10: `@fuel` barrier blocks multi-level `Theta` unpacking fail-closed. -/
theorem can_unpack_blocks_fuel (cs sc : Bool) :
    canUnpack { inCryptosafe := cs, hasFuel := true, allScalar := sc } = false := by
  cases cs <;> cases sc <;> rfl

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.can_unpack_blocks_fuel' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.can_unpack_blocks_fuel

/-- Theorem 11 (Negative Control 1): Swapping leaf slots breaks `pack ∘ unpack = id`. -/
theorem neg_swapped_slots_break_roundtrip :
    let f : GenFrame := { gen := 0, body := { x := 10, y := 20 } }
    packFrame (buggySwappedUnpack f) ≠ f := by
  decide

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.neg_swapped_slots_break_roundtrip' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.neg_swapped_slots_break_roundtrip

/-- Theorem 12 (Negative Control 2): Non-scalar or barrier-guarded frames fail `canUnpack`. -/
theorem neg_barrier_or_nonscalar_rejected :
    canUnpack { inCryptosafe := false, hasFuel := false, allScalar := false } = false ∧
    canUnpack { inCryptosafe := true, hasFuel := true, allScalar := true } = false := by
  decide

/--
info: 'ZedVerify.ThetaUnpackMultiLevel.neg_barrier_or_nonscalar_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ThetaUnpackMultiLevel.neg_barrier_or_nonscalar_rejected

end ZedVerify.ThetaUnpackMultiLevel
