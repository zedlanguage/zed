/-
  Perceus RC == 1 Amortized 2x Geometric Capacity Growth for bytes_concat
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 12.
-/
namespace ZedVerify.BytesConcatPerceusGrowth

def canMutateInPlace (rc : Nat) : Bool :=
  rc == 1

def snapshotPreserved (rc : Nat) : Bool :=
  !(canMutateInPlace rc)

def nextCap (cap needed : Nat) : Nat :=
  if needed <= cap then cap else max needed (2 * cap)

def geomCopySum : Nat → Nat
  | 0     => 0
  | k + 1 => geomCopySum k + 2 ^ k

def linearCopySum : Nat → Nat
  | 0     => 0
  | n + 1 => linearCopySum n + n

structure BufState where
  rc     : Nat
  len    : Nat
  cap    : Nat
  copied : Nat
deriving DecidableEq, Repr

def concatStep (s : BufState) (add : Nat) : BufState :=
  let needed := s.len + add
  if canMutateInPlace s.rc then
    if needed <= s.cap then
      { s with len := needed }
    else
      { rc := 1, len := needed, cap := nextCap s.cap needed, copied := s.copied + s.len }
  else
    { rc := 1, len := needed, cap := nextCap 0 needed, copied := s.copied + s.len }

/-- Theorem 1: Geometric doubling copy sum satisfies `geomCopySum k + 1 = 2 ^ k`. -/
theorem geom_copy_sum_closed_form (k : Nat) :
    geomCopySum k + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [geomCopySum, Nat.pow_succ]
    omega

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.geom_copy_sum_closed_form' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.geom_copy_sum_closed_form

/-- Theorem 2: Total copied bytes across `k` doublings is strictly less than `2 ^ k`. -/
theorem geom_copy_sum_lt_cap (k : Nat) :
    geomCopySum k < 2 ^ k := by
  have h := geom_copy_sum_closed_form k
  omega

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.geom_copy_sum_lt_cap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.geom_copy_sum_lt_cap

/-- Theorem 3: Amortized aggregate copied bytes is `<= 2 * n` when final cap `2 ^ k <= 2 * n`. -/
theorem geom_copy_amortized_le_2n (k n : Nat) (h : 2 ^ k <= 2 * n) :
    geomCopySum k <= 2 * n := by
  have hlt := geom_copy_sum_lt_cap k
  omega

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.geom_copy_amortized_le_2n' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.geom_copy_amortized_le_2n

/-- Theorem 4: `nextCap` always provides at least `needed` bytes. -/
theorem next_cap_satisfies_needed (cap needed : Nat) :
    needed <= nextCap cap needed := by
  unfold nextCap
  split <;> omega

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.next_cap_satisfies_needed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.next_cap_satisfies_needed

/-- Theorem 5: `nextCap` performs zero growth when `needed <= cap`. -/
theorem next_cap_no_realloc_when_fits (cap needed : Nat) (h : needed <= cap) :
    nextCap cap needed = cap := by
  simp [nextCap, h]

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.next_cap_no_realloc_when_fits' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.next_cap_no_realloc_when_fits

/-- Theorem 6: `nextCap` at least doubles capacity whenever reallocation is required. -/
theorem next_cap_doubles_when_grows (cap needed : Nat) (h : cap < needed) :
    2 * cap <= nextCap cap needed := by
  have hnot : ¬(needed <= cap) := by omega
  simp [nextCap, hnot]
  omega

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.next_cap_doubles_when_grows' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.next_cap_doubles_when_grows

/-- Theorem 7: In-place mutation is permitted strictly when `rc = 1`. -/
theorem in_place_requires_rc_eq_1 (rc : Nat) (h : canMutateInPlace rc = true) :
    rc = 1 := by
  simpa [canMutateInPlace] using h

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.in_place_requires_rc_eq_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.in_place_requires_rc_eq_1

/-- Theorem 8: Shared buffers (`rc >= 2`) always preserve persistent snapshots. -/
theorem persistent_rc_ge_2_preserves_snapshot (rc : Nat) (h : rc >= 2) :
    snapshotPreserved rc = true := by
  have hne : rc ≠ 1 := by omega
  simp [snapshotPreserved, canMutateInPlace, hne]

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.persistent_rc_ge_2_preserves_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.persistent_rc_ge_2_preserves_snapshot

/-- Theorem 9: Unique (`rc = 1`) concat that fits in capacity copies `0` existing bytes. -/
theorem concat_in_place_fits_zero_copy (s : BufState) (add : Nat)
    (hrc : s.rc = 1) (hfit : s.len + add <= s.cap) :
    (concatStep s add).copied = s.copied := by
  simp [concatStep, canMutateInPlace, hrc, hfit]

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.concat_in_place_fits_zero_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.concat_in_place_fits_zero_copy

/-- Theorem 10: `concatStep` always produces exact length `s.len + add`. -/
theorem concat_step_len_exact (s : BufState) (add : Nat) :
    (concatStep s add).len = s.len + add := by
  unfold concatStep
  dsimp only
  split
  · split <;> rfl
  · rfl

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.concat_step_len_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.concat_step_len_exact

/-- Theorem 11 (Negative Control 1): Shared `rc = 2` buffer forbids in-place aliasing mutation. -/
theorem neg_rc_ge_2_forbids_in_place :
    canMutateInPlace 2 = false ∧ snapshotPreserved 2 = true := by
  decide

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.neg_rc_ge_2_forbids_in_place' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.neg_rc_ge_2_forbids_in_place

/-- Theorem 12 (Negative Control 2): Linear `+1` realloc blows past `2 * N` (`28 > 16` at `N = 8`). -/
theorem neg_linear_plus1_realloc_quadratic :
    linearCopySum 8 > 2 * 8 := by
  decide

/--
info: 'ZedVerify.BytesConcatPerceusGrowth.neg_linear_plus1_realloc_quadratic' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BytesConcatPerceusGrowth.neg_linear_plus1_realloc_quadratic

end ZedVerify.BytesConcatPerceusGrowth
