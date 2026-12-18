/-
  FlatMap Single-Pass Robin-Hood Upsert & RC Uniqueness Soundness
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 13.
-/
namespace ZedVerify.FlatMapRobinHoodFast

def probeDist (cap home idx : Nat) : Nat :=
  (idx + cap - home) % cap

def shouldSwapRobinHood (dNew dCur : Nat) : Bool :=
  dNew > dCur

def scalarKeyEq (k1 k2 : UInt64) : Bool :=
  k1 == k2

def canOverwriteInPlace (rc : Nat) : Bool :=
  rc == 1

def cowClonesMap (rc : Nat) : Bool :=
  !(canOverwriteInPlace rc)

def assocLookup : List (UInt64 × Int) → UInt64 → Option Int
  | [], _ => none
  | (k, v) :: rest, q => if scalarKeyEq k q then some v else assocLookup rest q

def assocUpsert : List (UInt64 × Int) → UInt64 → Int → List (UInt64 × Int)
  | [], k, v => [(k, v)]
  | (k0, v0) :: rest, k, v =>
    if scalarKeyEq k0 k then (k, v) :: rest else (k0, v0) :: assocUpsert rest k v

/-- Theorem 1: Probe distance at the home bucket (`idx = home`) is always `0`. -/
theorem probe_dist_at_home (cap home : Nat) (h : home < cap) :
    probeDist cap home home = 0 := by
  unfold probeDist
  have h1 : home + cap - home = cap := by omega
  rw [h1, Nat.mod_self]

/--
info: 'ZedVerify.FlatMapRobinHoodFast.probe_dist_at_home' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.probe_dist_at_home

/-- Theorem 2: Probe distance is always strictly less than table capacity `cap > 0`. -/
theorem probe_dist_lt_cap (cap home idx : Nat) (hcap : cap > 0) :
    probeDist cap home idx < cap := by
  unfold probeDist
  exact Nat.mod_lt _ hcap

/--
info: 'ZedVerify.FlatMapRobinHoodFast.probe_dist_lt_cap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.probe_dist_lt_cap

/-- Theorem 3: Non-wrapping probe (`home <= idx < cap`) equals `idx - home`. -/
theorem probe_dist_no_wrap (cap home idx : Nat) (h1 : home <= idx) (h2 : idx < cap) :
    probeDist cap home idx = idx - home := by
  unfold probeDist
  have h3 : idx + cap - home = (idx - home) + cap := by omega
  rw [h3, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/--
info: 'ZedVerify.FlatMapRobinHoodFast.probe_dist_no_wrap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.probe_dist_no_wrap

/-- Theorem 4: Robin-Hood swap triggers strictly when `dNew > dCur`. -/
theorem robin_hood_swap_iff (dNew dCur : Nat) :
    shouldSwapRobinHood dNew dCur = true ↔ dNew > dCur := by
  simp [shouldSwapRobinHood]

/--
info: 'ZedVerify.FlatMapRobinHoodFast.robin_hood_swap_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.robin_hood_swap_iff

/-- Theorem 5: Scalar key equality is reflexive. -/
theorem scalar_key_eq_refl (k : UInt64) :
    scalarKeyEq k k = true := by
  simp [scalarKeyEq]

/--
info: 'ZedVerify.FlatMapRobinHoodFast.scalar_key_eq_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.scalar_key_eq_refl

/-- Theorem 6: Single-pass upsert always returns the newly inserted value on lookup. -/
theorem upsert_lookup_self (m : List (UInt64 × Int)) (k : UInt64) (v : Int) :
    assocLookup (assocUpsert m k v) k = some v := by
  induction m with
  | nil => simp [assocUpsert, assocLookup, scalarKeyEq]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    unfold assocUpsert
    by_cases h : k0 = k
    · subst h
      simp [scalarKeyEq, assocLookup]
    · have hf : scalarKeyEq k0 k = false := by
        simp [scalarKeyEq, beq_eq_false_iff_ne, h]
      simp [hf, assocLookup, ih]

/--
info: 'ZedVerify.FlatMapRobinHoodFast.upsert_lookup_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.upsert_lookup_self

/-- Theorem 7: Single-pass upsert preserves lookups for all distinct keys `q ≠ k`. -/
theorem upsert_lookup_other (m : List (UInt64 × Int)) (k q : UInt64) (v : Int) (hne : k ≠ q) :
    assocLookup (assocUpsert m k v) q = assocLookup m q := by
  induction m with
  | nil =>
    have hf : scalarKeyEq k q = false := by simp [scalarKeyEq, beq_eq_false_iff_ne, hne]
    simp [assocUpsert, assocLookup, hf]
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    unfold assocUpsert
    by_cases h : k0 = k
    · subst h
      simp [scalarKeyEq, assocLookup, hne]
    · have hfk : scalarKeyEq k0 k = false := by simp [scalarKeyEq, beq_eq_false_iff_ne, h]
      simp only [hfk, Bool.false_eq_true, ↓reduceIte, assocLookup]
      by_cases hq : k0 = q
      · subst hq; simp [scalarKeyEq]
      · have hfq : scalarKeyEq k0 q = false := by simp [scalarKeyEq, beq_eq_false_iff_ne, hq]
        simp [hfq, ih]

/--
info: 'ZedVerify.FlatMapRobinHoodFast.upsert_lookup_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.upsert_lookup_other

/-- Theorem 8: In-place overwrite requires `rc = 1` strictly. -/
theorem in_place_requires_unique_rc (rc : Nat) (h : canOverwriteInPlace rc = true) :
    rc = 1 := by
  simpa [canOverwriteInPlace] using h

/--
info: 'ZedVerify.FlatMapRobinHoodFast.in_place_requires_unique_rc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.in_place_requires_unique_rc

/-- Theorem 9: Shared `rc >= 2` maps always trigger copy-on-write snapshot preservation. -/
theorem shared_rc_forces_cow (rc : Nat) (h : rc >= 2) :
    cowClonesMap rc = true := by
  have hne : rc ≠ 1 := by omega
  simp [cowClonesMap, canOverwriteInPlace, hne]

/--
info: 'ZedVerify.FlatMapRobinHoodFast.shared_rc_forces_cow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.shared_rc_forces_cow

/-- Theorem 10: Upserting an existing key does not grow the entry count. -/
theorem upsert_existing_preserves_length (m : List (UInt64 × Int)) (k : UInt64) (v : Int)
    (h : (assocLookup m k).isSome = true) :
    (assocUpsert m k v).length = m.length := by
  induction m with
  | nil => simp [assocLookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    unfold assocUpsert
    by_cases heq : k0 = k
    · subst heq; simp [scalarKeyEq]
    · have hf : scalarKeyEq k0 k = false := by simp [scalarKeyEq, beq_eq_false_iff_ne, heq]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      simp [assocLookup, hf] at h
      rw [ih h]

/--
info: 'ZedVerify.FlatMapRobinHoodFast.upsert_existing_preserves_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.upsert_existing_preserves_length

/-- Theorem 11 (Negative Control 1): Shared `rc = 2` map forbids in-place overwrite. -/
theorem neg_shared_rc_forbids_overwrite :
    canOverwriteInPlace 2 = false ∧ cowClonesMap 2 = true := by
  decide

/--
info: 'ZedVerify.FlatMapRobinHoodFast.neg_shared_rc_forbids_overwrite' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.neg_shared_rc_forbids_overwrite

/-- Theorem 12 (Negative Control 2): Wrapping probe (`cap=8, home=6, idx=1`) has distance `3 ≠ 0`. -/
theorem neg_wrapped_probe_dist_nonzero :
    probeDist 8 6 1 = 3 ∧ shouldSwapRobinHood 2 3 = false := by
  decide

/--
info: 'ZedVerify.FlatMapRobinHoodFast.neg_wrapped_probe_dist_nonzero' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.FlatMapRobinHoodFast.neg_wrapped_probe_dist_nonzero

end ZedVerify.FlatMapRobinHoodFast
