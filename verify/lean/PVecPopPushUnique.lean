/-
  Persistent Radix-32 PVec Unique-Tail Push/Pop & Trie Uniqueness Tracking
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 13.
-/
namespace ZedVerify.PVecPopPushUnique

def radix : Nat := 32

structure PVecModel where
  trie : List Int
  tail : List Int
deriving DecidableEq, Repr

def toList (v : PVecModel) : List Int :=
  v.trie ++ v.tail

def tailLenValid (v : PVecModel) : Prop :=
  (v.trie = [] ∧ v.tail = []) ∨ (1 <= v.tail.length ∧ v.tail.length <= radix)

def pushUniqueTail (v : PVecModel) (x : Int) : PVecModel :=
  if v.tail.length < radix then
    { v with tail := v.tail ++ [x] }
  else
    { trie := v.trie ++ v.tail, tail := [x] }

def popUniqueTail (v : PVecModel) : PVecModel :=
  if v.tail.length > 1 then
    { v with tail := v.tail.dropLast }
  else
    { trie := [], tail := (v.trie ++ v.tail).dropLast }

def pathAllUnique (rcs : List Nat) : Bool :=
  rcs.all (fun rc => rc == 1)

def setInTrieMutates (rcs : List Nat) : Bool :=
  pathAllUnique rcs

/-- Theorem 1: Unique-tail push equals functional snoc (`toList v ++ [x]`). -/
theorem push_equiv_snoc (v : PVecModel) (x : Int) :
    toList (pushUniqueTail v x) = toList v ++ [x] := by
  unfold pushUniqueTail toList
  split <;> simp [List.append_assoc]

/--
info: 'ZedVerify.PVecPopPushUnique.push_equiv_snoc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.push_equiv_snoc

/-- Theorem 2: Unique-tail push increases total length by exactly `1`. -/
theorem push_length_succ (v : PVecModel) (x : Int) :
    (toList (pushUniqueTail v x)).length = (toList v).length + 1 := by
  rw [push_equiv_snoc]
  simp

/--
info: 'ZedVerify.PVecPopPushUnique.push_length_succ' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.push_length_succ

/-- Theorem 3: Unique-tail push preserves the radix-32 `tail.len ∈ [1..=32]` invariant. -/
theorem push_preserves_tail_inv (v : PVecModel) (x : Int) :
    tailLenValid (pushUniqueTail v x) := by
  unfold pushUniqueTail tailLenValid
  split
  · next h =>
    right
    simp only [List.length_append, List.length_singleton]
    omega
  · right
    simp [radix]

/--
info: 'ZedVerify.PVecPopPushUnique.push_preserves_tail_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.push_preserves_tail_inv

/-- Theorem 4: Unique-tail pop equals functional unsnoc (`(toList v).dropLast`). -/
theorem pop_equiv_unsnoc (v : PVecModel) :
    toList (popUniqueTail v) = (toList v).dropLast := by
  unfold popUniqueTail toList
  split
  · next h =>
    have hne : v.tail ≠ [] := by
      intro hemp
      simp [hemp] at h
    rw [List.dropLast_append_of_ne_nil hne]
  · simp

/--
info: 'ZedVerify.PVecPopPushUnique.pop_equiv_unsnoc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.pop_equiv_unsnoc

/-- Theorem 5: Popping immediately after pushing restores the exact sequence. -/
theorem pop_push_roundtrip (v : PVecModel) (x : Int) :
    toList (popUniqueTail (pushUniqueTail v x)) = toList v := by
  rw [pop_equiv_unsnoc, push_equiv_snoc, List.dropLast_concat]

/--
info: 'ZedVerify.PVecPopPushUnique.pop_push_roundtrip' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.pop_push_roundtrip

/-- Theorem 6: Empty `PVecModel` satisfies `tailLenValid`. -/
theorem empty_pvec_valid :
    tailLenValid { trie := [], tail := [] } := by
  left
  exact ⟨rfl, rfl⟩

/--
info: 'ZedVerify.PVecPopPushUnique.empty_pvec_valid' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.empty_pvec_valid

/-- Theorem 7: When `tail.length = 32`, push flushes tail into trie and starts fresh 1-elem tail. -/
theorem push_full_tail_flushes (v : PVecModel) (x : Int) (h : v.tail.length = radix) :
    (pushUniqueTail v x).tail = [x] := by
  unfold pushUniqueTail
  have hnot : ¬(v.tail.length < radix) := by omega
  simp [hnot]

/--
info: 'ZedVerify.PVecPopPushUnique.push_full_tail_flushes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.push_full_tail_flushes

/-- Theorem 8: Single-pass uniqueness tracking along an all-`1` path permits in-place mutation. -/
theorem all_rc1_path_mutates (depth : Nat) :
    setInTrieMutates (List.replicate depth 1) = true := by
  induction depth with
  | zero => rfl
  | succ k ih =>
    simp [setInTrieMutates, pathAllUnique, List.replicate_succ] at ih ⊢

/--
info: 'ZedVerify.PVecPopPushUnique.all_rc1_path_mutates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.all_rc1_path_mutates

/-- Theorem 9: Uniqueness tracking composes conjunctively across prefix and suffix paths. -/
theorem path_unique_append (p1 p2 : List Nat) :
    pathAllUnique (p1 ++ p2) = (pathAllUnique p1 && pathAllUnique p2) := by
  simp [pathAllUnique, List.all_append]

/--
info: 'ZedVerify.PVecPopPushUnique.path_unique_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.path_unique_append

/-- Theorem 10: Any shared ancestor (`rc >= 2`) along the trie path disables in-place mutation. -/
theorem shared_ancestor_blocks_mutation (pre suf : List Nat) (rc : Nat) (h : rc >= 2) :
    setInTrieMutates (pre ++ rc :: suf) = false := by
  have hne : rc ≠ 1 := by omega
  simp [setInTrieMutates, pathAllUnique, List.all_append, hne]

/--
info: 'ZedVerify.PVecPopPushUnique.shared_ancestor_blocks_mutation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.shared_ancestor_blocks_mutation

/-- Theorem 11 (Negative Control 1): Tail length `33 > 32` violates `tailLenValid`. -/
theorem neg_oversize_tail_invalid :
    ¬ tailLenValid { trie := [], tail := List.replicate 33 0 } := by
  intro h
  rcases h with ⟨_, hnil⟩ | ⟨_, hle⟩
  · simp at hnil
  · simp [radix] at hle

/--
info: 'ZedVerify.PVecPopPushUnique.neg_oversize_tail_invalid' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.neg_oversize_tail_invalid

/-- Theorem 12 (Negative Control 2): Shared root `rc = 2` forces path copy despite unique children. -/
theorem neg_shared_root_forces_copy :
    setInTrieMutates [2, 1, 1] = false := by
  decide

/--
info: 'ZedVerify.PVecPopPushUnique.neg_shared_root_forces_copy' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PVecPopPushUnique.neg_shared_root_forces_copy

end ZedVerify.PVecPopPushUnique
