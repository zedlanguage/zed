/-
  Wave 14 (#142): Unique-Owner (RC == 1) vs Shared (RC >= 2) Copy-on-Write
  Equivalence for FlatMap / PMap / PVec / PAM Fast Paths.
  Zero-trust Lean 4 formalization: complete kernel-checked proofs.
-/

namespace ZedVerify.FlatMapPvecReuseSound

structure Cell (α : Type) where
  rc : Nat
  val : α
  deriving Repr, DecidableEq

/-- Functional update on an association list (models FlatMap/PMap/PAM). -/
def mapInsert (k v : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k = k' then (k, v) :: rest else (k', v') :: mapInsert k v rest

def mapLookup (k : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (k', v') :: rest => if k = k' then some v' else mapLookup k rest

/-- Functional update on a dense vector (models PVec/Array). -/
def vecSet : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: vecSet xs i v

def vecGet : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => vecGet xs i

/-- CoW map update: unique owner (rc == 1) mutates in place; shared clones. -/
def cowMapUpdate (c : Cell (List (Nat × Nat))) (k v : Nat) :
    Cell (List (Nat × Nat)) × Cell (List (Nat × Nat)) :=
  if c.rc = 1 then
    ({ rc := 1, val := mapInsert k v c.val }, { rc := 0, val := mapInsert k v c.val })
  else
    ({ rc := 1, val := mapInsert k v c.val }, { rc := c.rc - 1, val := c.val })

/-- CoW vector update: unique owner (rc == 1) mutates in place; shared clones. -/
def cowVecUpdate (c : Cell (List Nat)) (idx v : Nat) :
    Cell (List Nat) × Cell (List Nat) :=
  if c.rc = 1 then
    ({ rc := 1, val := vecSet c.val idx v }, { rc := 0, val := vecSet c.val idx v })
  else
    ({ rc := 1, val := vecSet c.val idx v }, { rc := c.rc - 1, val := c.val })

/-- Total live reference count conserved across shared CoW split. -/
def totalRc {α : Type} (p : Cell α × Cell α) : Nat :=
  p.1.rc + p.2.rc

theorem cow_map_result_eq_spec (c : Cell (List (Nat × Nat))) (k v : Nat) :
    (cowMapUpdate c k v).1.val = mapInsert k v c.val := by
  unfold cowMapUpdate
  split <;> rfl

theorem cow_map_unique_rc_one (c : Cell (List (Nat × Nat))) (k v : Nat)
    (h : c.rc = 1) :
    (cowMapUpdate c k v).1.rc = 1 ∧ (cowMapUpdate c k v).2.rc = 0 := by
  unfold cowMapUpdate
  simp [h]

theorem cow_map_shared_preserves_old (c : Cell (List (Nat × Nat))) (k v : Nat)
    (h : c.rc ≥ 2) :
    (cowMapUpdate c k v).2.val = c.val := by
  have hne : c.rc ≠ 1 := by omega
  unfold cowMapUpdate
  simp [hne]

theorem cow_map_shared_conserves_rc (c : Cell (List (Nat × Nat))) (k v : Nat)
    (h : c.rc ≥ 2) :
    totalRc (cowMapUpdate c k v) = c.rc := by
  have hne : c.rc ≠ 1 := by omega
  unfold totalRc cowMapUpdate
  simp [hne]
  omega

theorem cow_vec_result_eq_spec (c : Cell (List Nat)) (idx v : Nat) :
    (cowVecUpdate c idx v).1.val = vecSet c.val idx v := by
  unfold cowVecUpdate
  split <;> rfl

theorem cow_vec_shared_preserves_old (c : Cell (List Nat)) (idx v : Nat)
    (h : c.rc ≥ 2) :
    (cowVecUpdate c idx v).2.val = c.val := by
  have hne : c.rc ≠ 1 := by omega
  unfold cowVecUpdate
  simp [hne]

theorem cow_vec_shared_conserves_rc (c : Cell (List Nat)) (idx v : Nat)
    (h : c.rc ≥ 2) :
    totalRc (cowVecUpdate c idx v) = c.rc := by
  have hne : c.rc ≠ 1 := by omega
  unfold totalRc cowVecUpdate
  simp [hne]
  omega

theorem map_lookup_insert_same (m : List (Nat × Nat)) (k v : Nat) :
    mapLookup k (mapInsert k v m) = some v := by
  induction m with
  | nil => simp [mapInsert, mapLookup]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases h : k = k'
      · simp [mapInsert, mapLookup, h]
      · simp [mapInsert, mapLookup, h, ih]

theorem map_lookup_insert_other (m : List (Nat × Nat)) (k1 k2 v : Nat)
    (hne : k1 ≠ k2) :
    mapLookup k1 (mapInsert k2 v m) = mapLookup k1 m := by
  induction m with
  | nil => simp [mapInsert, mapLookup, hne]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases h2 : k2 = k'
      · have h1 : k1 ≠ k' := by intro heq; exact hne (heq.trans h2.symm)
        simp [mapInsert, mapLookup, h2, h1]
      · by_cases h1 : k1 = k'
        · simp [mapInsert, mapLookup, h2, h1]
        · simp [mapInsert, mapLookup, h2, h1, ih]

theorem vec_get_set_same (xs : List Nat) (i v : Nat) (h : i < xs.length) :
    vecGet (vecSet xs i v) i = some v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x tl ih =>
      cases i with
      | zero => rfl
      | succ j =>
          simp only [vecSet, vecGet]
          apply ih
          simp only [List.length_cons] at h
          omega

/-- Negative control 1: In-place mutation when rc >= 2 corrupts shared alias. -/
theorem neg_inplace_mut_corrupts_shared :
    ∃ (c : Cell (List Nat)) (i v : Nat),
      c.rc ≥ 2 ∧ vecSet c.val i v ≠ c.val := by
  refine ⟨{ rc := 2, val := [10, 20] }, 0, 99, by decide, ?_⟩
  decide

/-- Negative control 2: Dropping shared CoW clone breaks rc conservation if rc=0. -/
theorem neg_rc_zero_not_conserved :
    ∃ (c : Cell (List (Nat × Nat))) (k v : Nat),
      c.rc = 0 ∧ totalRc (cowMapUpdate c k v) ≠ c.rc := by
  refine ⟨{ rc := 0, val := [] }, 1, 2, rfl, ?_⟩
  decide

/-- info: 'ZedVerify.FlatMapPvecReuseSound.cow_map_result_eq_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.cow_map_result_eq_spec

/-- info: 'ZedVerify.FlatMapPvecReuseSound.cow_map_unique_rc_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.cow_map_unique_rc_one

/-- info: 'ZedVerify.FlatMapPvecReuseSound.cow_map_shared_preserves_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.cow_map_shared_preserves_old

/-- info: 'ZedVerify.FlatMapPvecReuseSound.cow_map_shared_conserves_rc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.cow_map_shared_conserves_rc

/-- info: 'ZedVerify.FlatMapPvecReuseSound.cow_vec_result_eq_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.cow_vec_result_eq_spec

/-- info: 'ZedVerify.FlatMapPvecReuseSound.cow_vec_shared_preserves_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.cow_vec_shared_preserves_old

/-- info: 'ZedVerify.FlatMapPvecReuseSound.cow_vec_shared_conserves_rc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.cow_vec_shared_conserves_rc

/-- info: 'ZedVerify.FlatMapPvecReuseSound.map_lookup_insert_same' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.map_lookup_insert_same

/-- info: 'ZedVerify.FlatMapPvecReuseSound.map_lookup_insert_other' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.map_lookup_insert_other

/-- info: 'ZedVerify.FlatMapPvecReuseSound.vec_get_set_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.vec_get_set_same

/-- info: 'ZedVerify.FlatMapPvecReuseSound.neg_inplace_mut_corrupts_shared' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.neg_inplace_mut_corrupts_shared

/-- info: 'ZedVerify.FlatMapPvecReuseSound.neg_rc_zero_not_conserved' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FlatMapPvecReuseSound.neg_rc_zero_not_conserved

end ZedVerify.FlatMapPvecReuseSound
