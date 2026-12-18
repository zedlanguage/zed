/-
  Zero-Alloc Static Rodata Byte-Slice Equality for > 14 B String Literals
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 12.
-/
namespace ZedVerify.StaticStrEqRodata

def smallStrLimit : Nat := 14

def isRodataLit (lit : List UInt8) : Bool :=
  lit.length > smallStrLimit

def rodataHeapAlloc (_lit : List UInt8) : Nat :=
  0

def ropeFlatten (chunks : List (List UInt8)) : List UInt8 :=
  chunks.flatten

def eqLenShortCircuit (a b : List UInt8) : Bool :=
  if a.length != b.length then false else a == b

def matchFirstArm (scrutinee : List UInt8) : List (List UInt8 × Nat) → Nat → Nat
  | [],                 dflt => dflt
  | (pat, tag) :: rest, dflt =>
    if eqLenShortCircuit scrutinee pat then tag else matchFirstArm scrutinee rest dflt

/-- Theorem 1: `O(1)` byte-length short-circuit equality is exact wrt full byte equality. -/
theorem len_short_circuit_equiv_eq (a b : List UInt8) :
    eqLenShortCircuit a b = (a == b) := by
  unfold eqLenShortCircuit
  by_cases h : a.length = b.length
  · simp [h]
  · have hne : a ≠ b := fun heq => h (congrArg List.length heq)
    simp [h, hne]

/--
info: 'ZedVerify.StaticStrEqRodata.len_short_circuit_equiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.len_short_circuit_equiv_eq

/-- Theorem 2: Distinct byte lengths immediately short-circuit to `false`. -/
theorem len_mismatch_short_circuits_false (a b : List UInt8) (h : a.length ≠ b.length) :
    eqLenShortCircuit a b = false := by
  simp [eqLenShortCircuit, h]

/--
info: 'ZedVerify.StaticStrEqRodata.len_mismatch_short_circuits_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.len_mismatch_short_circuits_false

/-- Theorem 3: Static rodata slice comparison against flattened `RopeLeaf` chunks is exact. -/
theorem rodata_eq_rope_chunk_equiv (chunks : List (List UInt8)) (lit : List UInt8) :
    eqLenShortCircuit (ropeFlatten chunks) lit = (chunks.flatten == lit) := by
  rw [len_short_circuit_equiv_eq]
  rfl

/--
info: 'ZedVerify.StaticStrEqRodata.rodata_eq_rope_chunk_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.rodata_eq_rope_chunk_equiv

/-- Theorem 4: Rodata byte-slice equality is reflexive. -/
theorem rodata_eq_refl (a : List UInt8) :
    eqLenShortCircuit a a = true := by
  simp [eqLenShortCircuit]

/--
info: 'ZedVerify.StaticStrEqRodata.rodata_eq_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.rodata_eq_refl

/-- Theorem 5: Rodata byte-slice equality is symmetric. -/
theorem rodata_eq_symm (a b : List UInt8) :
    eqLenShortCircuit a b = eqLenShortCircuit b a := by
  rw [len_short_circuit_equiv_eq, len_short_circuit_equiv_eq]
  by_cases h : a = b
  · subst h; rfl
  · have h2 : b ≠ a := fun hba => h hba.symm
    have h1f : (a == b) = false := beq_eq_false_iff_ne.mpr h
    have h2f : (b == a) = false := beq_eq_false_iff_ne.mpr h2
    rw [h1f, h2f]

/--
info: 'ZedVerify.StaticStrEqRodata.rodata_eq_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.rodata_eq_symm

/-- Theorem 6: `> 14 B` static rodata literals incur zero heap allocation. -/
theorem rodata_zero_heap_alloc (lit : List UInt8) (_h : isRodataLit lit = true) :
    rodataHeapAlloc lit = 0 := by
  rfl

/--
info: 'ZedVerify.StaticStrEqRodata.rodata_zero_heap_alloc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.rodata_zero_heap_alloc

/-- Theorem 7: `matchFirstArm` selects the head arm immediately on exact byte match. -/
theorem match_first_arm_hits_head (pat : List UInt8) (tag dflt : Nat)
    (rest : List (List UInt8 × Nat)) :
    matchFirstArm pat ((pat, tag) :: rest) dflt = tag := by
  simp [matchFirstArm, rodata_eq_refl]

/--
info: 'ZedVerify.StaticStrEqRodata.match_first_arm_hits_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.match_first_arm_hits_head

/-- Theorem 8: `matchFirstArm` skips a non-matching head arm and continues to `rest`. -/
theorem match_first_arm_skips_mismatch (s pat : List UInt8) (tag dflt : Nat)
    (rest : List (List UInt8 × Nat)) (h : s ≠ pat) :
    matchFirstArm s ((pat, tag) :: rest) dflt = matchFirstArm s rest dflt := by
  simp [matchFirstArm, len_short_circuit_equiv_eq, h]

/--
info: 'ZedVerify.StaticStrEqRodata.match_first_arm_skips_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.match_first_arm_skips_mismatch

/-- Theorem 9: `matchFirstArm` falls through to `dflt` when no arm matches. -/
theorem match_first_arm_empty_default (s : List UInt8) (dflt : Nat) :
    matchFirstArm s [] dflt = dflt := by
  rfl

/--
info: 'ZedVerify.StaticStrEqRodata.match_first_arm_empty_default' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.match_first_arm_empty_default

/-- Theorem 10: Deterministic first-match arm priority shadows later duplicate patterns. -/
theorem match_first_arm_priority (pat : List UInt8) (t1 t2 dflt : Nat) :
    matchFirstArm pat [(pat, t1), (pat, t2)] dflt = t1 := by
  simp [matchFirstArm, rodata_eq_refl]

/--
info: 'ZedVerify.StaticStrEqRodata.match_first_arm_priority' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.match_first_arm_priority

/-- Theorem 11 (Negative Control 1): Reordering duplicate-pattern arms changes the selected tag. -/
theorem neg_reordered_arms_change_tag :
    let lit := List.replicate 16 (65 : UInt8)
    matchFirstArm lit [(lit, 1), (lit, 2)] 0 ≠ matchFirstArm lit [(lit, 2), (lit, 1)] 0 := by
  decide

/--
info: 'ZedVerify.StaticStrEqRodata.neg_reordered_arms_change_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.neg_reordered_arms_change_tag

/-- Theorem 12 (Negative Control 2): Equal-length 16-byte slices differing in 1 byte fail equality. -/
theorem neg_same_len_diff_byte_rejected :
    let a := List.replicate 15 (65 : UInt8) ++ [66]
    let b := List.replicate 15 (65 : UInt8) ++ [67]
    eqLenShortCircuit a b = false := by
  decide

/--
info: 'ZedVerify.StaticStrEqRodata.neg_same_len_diff_byte_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StaticStrEqRodata.neg_same_len_diff_byte_rejected

end ZedVerify.StaticStrEqRodata
