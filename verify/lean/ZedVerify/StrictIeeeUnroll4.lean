/-
  ZedVerify.StrictIeeeUnroll4 — Machine-checked Lean 4 soundness proofs for
  strict IEEE-754 bit-exact 4x counted-loop unrolling:
  * Counted scalar loop `foldScalar step init i0 limit` for ARBITRARY
    non-associative, non-commutative `step : α → Nat → α`,
  * 4x-unrolled transformation (`limit > 3 ∧ i0 + 3 < limit` guard, main loop
    executing 4 sequential left-to-right steps per iteration with `i' = i + 4`,
    followed by scalar tail loop of `0..3` iterations),
  * Exact bit-for-bit equivalence `foldUnroll4 step init i0 limit = foldScalar step init i0 limit`
    for all `i0, limit : Nat` (including `limit ≤ i0` and `limit - i0 ∈ {0,1,2,3,4,5,7,8}`),
  * Exact main-loop trip count `(limit - i0) / 4`, tail count `(limit - i0) % 4 < 4`,
    and total step conservation `4 * main + tail = limit - i0`,
  * Non-associative witness & negative control showing 4-way tree reassociation
    diverges under rounding while strict sequential 4x unrolling is bit-exact.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.StrictIeeeUnroll4

/-- Structural helper for counted scalar loop executing `n` iterations starting at `i`. -/
def foldScalarAux {α : Type} (step : α → Nat → α) (acc : α) (i : Nat) : Nat → α
  | 0 => acc
  | n + 1 => foldScalarAux step (step acc i) (i + 1) n

/-- Counted scalar loop over `[i0, limit)` in strict left-to-right order. -/
def foldScalar {α : Type} (step : α → Nat → α) (init : α) (i0 limit : Nat) : α :=
  foldScalarAux step init i0 (limit - i0)

/-- 4x-unrolled main loop: while `i + 3 < limit`, executes 4 sequential left-to-right
    steps and advances `i` by 4, returning `(finalAcc, finalIndex, mainTrips)`. -/
def foldUnroll4Main {α : Type} (step : α → Nat → α) (acc : α) (i limit : Nat) :
    α × Nat × Nat :=
  if h : i + 3 < limit then
    let acc1 := step acc i
    let acc2 := step acc1 (i + 1)
    let acc3 := step acc2 (i + 2)
    let acc4 := step acc3 (i + 3)
    let res := foldUnroll4Main step acc4 (i + 4) limit
    (res.1, res.2.1, res.2.2 + 1)
  else
    (acc, i, 0)
termination_by limit - i
decreasing_by omega

/-- Full 4x-unrolled loop: guarded main loop + scalar tail loop. -/
def foldUnroll4 {α : Type} (step : α → Nat → α) (init : α) (i0 limit : Nat) : α :=
  if limit > 3 ∧ i0 + 3 < limit then
    let res := foldUnroll4Main step init i0 limit
    foldScalar step res.1 res.2.1 limit
  else
    foldScalar step init i0 limit

/-- Number of 4x-unrolled main-loop iterations executed for `[i0, limit)`. -/
def unroll4MainTrips (i0 limit : Nat) : Nat :=
  if limit > 3 ∧ i0 + 3 < limit then
    (foldUnroll4Main (fun (_ : Unit) _ => ()) () i0 limit).2.2
  else
    0

/-- Number of scalar tail-loop iterations executed after the main loop for `[i0, limit)`. -/
def unroll4TailTrips (i0 limit : Nat) : Nat :=
  if limit > 3 ∧ i0 + 3 < limit then
    limit - (foldUnroll4Main (fun (_ : Unit) _ => ()) () i0 limit).2.1
  else
    limit - i0

/-- Theorem 1: Splitting `foldScalarAux` across `a + b` consecutive iterations. -/
theorem foldScalarAux_add {α : Type} (step : α → Nat → α) (acc : α) (i a b : Nat) :
    foldScalarAux step acc i (a + b) =
      foldScalarAux step (foldScalarAux step acc i a) (i + a) b := by
  induction a generalizing acc i with
  | zero =>
      simp [foldScalarAux]
  | succ k ih =>
      have hsucc : k + 1 + b = (k + b) + 1 := by omega
      rw [hsucc]
      simp only [foldScalarAux]
      rw [ih (step acc i) (i + 1)]
      have hidx : i + 1 + k = i + (k + 1) := by omega
      rw [hidx]
/--
info: 'ZedVerify.StrictIeeeUnroll4.foldScalarAux_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.foldScalarAux_add

/-- Theorem 2: Unrolling 4 strict sequential steps off the front of `foldScalarAux`. -/
theorem foldScalarAux_four {α : Type} (step : α → Nat → α) (acc : α) (i n : Nat) :
    foldScalarAux step acc i (n + 4) =
      foldScalarAux step
        (step (step (step (step acc i) (i + 1)) (i + 2)) (i + 3))
        (i + 4) n := by
  rfl
/--
info: 'ZedVerify.StrictIeeeUnroll4.foldScalarAux_four' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.foldScalarAux_four

/-- Theorem 3: Main-loop invariant: running `foldUnroll4Main` followed by the scalar tail
    from its exit index equals `foldScalar` from the entry index, for ANY `step`. -/
theorem foldUnroll4Main_spec {α : Type} (step : α → Nat → α) (acc : α) (i limit : Nat) :
    let res := foldUnroll4Main step acc i limit
    foldScalar step res.1 res.2.1 limit = foldScalar step acc i limit := by
  generalize hd : limit - i = d
  induction d using Nat.strongRecOn generalizing acc i with
  | ind d ih =>
      unfold foldUnroll4Main
      split
      · rename_i hlt
        dsimp only
        have hstep : limit - (i + 4) < d := by omega
        have hrec := ih (limit - (i + 4)) hstep
          (step (step (step (step acc i) (i + 1)) (i + 2)) (i + 3)) (i + 4) rfl
        rw [hrec]
        unfold foldScalar
        have hsub : limit - i = (limit - (i + 4)) + 4 := by omega
        rw [hsub]
        rfl
      · rfl
/--
info: 'ZedVerify.StrictIeeeUnroll4.foldUnroll4Main_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.foldUnroll4Main_spec

/-- Theorem 4 (Master Equivalence): For ALL types `α`, ALL arbitrary (non-associative,
    non-commutative) `step : α → Nat → α`, ALL `init`, and ALL `i0, limit : Nat`,
    `foldUnroll4` is bit-for-bit identical to `foldScalar`. -/
theorem foldUnroll4_eq_foldScalar {α : Type} (step : α → Nat → α) (init : α) (i0 limit : Nat) :
    foldUnroll4 step init i0 limit = foldScalar step init i0 limit := by
  unfold foldUnroll4
  split
  · exact foldUnroll4Main_spec step init i0 limit
  · rfl
/--
info: 'ZedVerify.StrictIeeeUnroll4.foldUnroll4_eq_foldScalar' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.foldUnroll4_eq_foldScalar

/-- Theorem 5: Degenerate empty range (`limit ≤ i0`) returns `init` unchanged. -/
theorem foldUnroll4_empty_when_le {α : Type} (step : α → Nat → α) (init : α) (i0 limit : Nat)
    (hle : limit ≤ i0) :
    foldUnroll4 step init i0 limit = init := by
  rw [foldUnroll4_eq_foldScalar]
  unfold foldScalar
  have hzero : limit - i0 = 0 := Nat.sub_eq_zero_of_le hle
  rw [hzero]
  rfl
/--
info: 'ZedVerify.StrictIeeeUnroll4.foldUnroll4_empty_when_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.foldUnroll4_empty_when_le

/-- Theorem 6: Explicit boundary lengths `limit - i0 ∈ {0, 1, 2, 3, 4, 5, 7, 8}` all match
    `foldScalar` identically for arbitrary `step`. -/
theorem foldUnroll4_boundary_lengths {α : Type} (step : α → Nat → α) (init : α) (i0 : Nat) :
    foldUnroll4 step init i0 (i0 + 0) = foldScalar step init i0 (i0 + 0) ∧
    foldUnroll4 step init i0 (i0 + 1) = foldScalar step init i0 (i0 + 1) ∧
    foldUnroll4 step init i0 (i0 + 2) = foldScalar step init i0 (i0 + 2) ∧
    foldUnroll4 step init i0 (i0 + 3) = foldScalar step init i0 (i0 + 3) ∧
    foldUnroll4 step init i0 (i0 + 4) = foldScalar step init i0 (i0 + 4) ∧
    foldUnroll4 step init i0 (i0 + 5) = foldScalar step init i0 (i0 + 5) ∧
    foldUnroll4 step init i0 (i0 + 7) = foldScalar step init i0 (i0 + 7) ∧
    foldUnroll4 step init i0 (i0 + 8) = foldScalar step init i0 (i0 + 8) := by
  refine ⟨foldUnroll4_eq_foldScalar .., foldUnroll4_eq_foldScalar ..,
          foldUnroll4_eq_foldScalar .., foldUnroll4_eq_foldScalar ..,
          foldUnroll4_eq_foldScalar .., foldUnroll4_eq_foldScalar ..,
          foldUnroll4_eq_foldScalar .., foldUnroll4_eq_foldScalar ..⟩
/--
info: 'ZedVerify.StrictIeeeUnroll4.foldUnroll4_boundary_lengths' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.foldUnroll4_boundary_lengths

/-- Theorem 7: Main-loop exit state characterizes exact trip count `(limit - i) / 4`
    and exact exit index `i + 4 * ((limit - i) / 4)`. -/
theorem foldUnroll4Main_counts {α : Type} (step : α → Nat → α) (acc : α) (i limit : Nat) :
    let res := foldUnroll4Main step acc i limit
    res.2.2 = (limit - i) / 4 ∧
    res.2.1 = i + 4 * ((limit - i) / 4) ∧
    limit - res.2.1 = (limit - i) % 4 := by
  generalize hd : limit - i = d
  induction d using Nat.strongRecOn generalizing acc i with
  | ind d ih =>
      unfold foldUnroll4Main
      split
      · rename_i hlt
        dsimp only
        have hstep : limit - (i + 4) < d := by omega
        have hrec := ih (limit - (i + 4)) hstep
          (step (step (step (step acc i) (i + 1)) (i + 2)) (i + 3)) (i + 4) rfl
        omega
      · rename_i hge
        dsimp only
        omega
/--
info: 'ZedVerify.StrictIeeeUnroll4.foldUnroll4Main_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.foldUnroll4Main_counts

/-- Theorem 8: Main-loop trip count is always exactly `(limit - i0) / 4`. -/
theorem unroll4Main_trip_count (i0 limit : Nat) :
    unroll4MainTrips i0 limit = (limit - i0) / 4 := by
  unfold unroll4MainTrips
  split
  · exact (foldUnroll4Main_counts (fun (_ : Unit) _ => ()) () i0 limit).1
  · rename_i hneg
    omega
/--
info: 'ZedVerify.StrictIeeeUnroll4.unroll4Main_trip_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.unroll4Main_trip_count

/-- Theorem 9: Tail-loop iteration count is `(limit - i0) % 4` and strictly `< 4`. -/
theorem unroll4Tail_trip_count_lt_four (i0 limit : Nat) :
    unroll4TailTrips i0 limit = (limit - i0) % 4 ∧ unroll4TailTrips i0 limit < 4 := by
  unfold unroll4TailTrips
  split
  · have hc := (foldUnroll4Main_counts (fun (_ : Unit) _ => ()) () i0 limit).2.2
    omega
  · rename_i hneg
    omega
/--
info: 'ZedVerify.StrictIeeeUnroll4.unroll4Tail_trip_count_lt_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.unroll4Tail_trip_count_lt_four

/-- Theorem 10: Total iteration conservation: `4 * mainTrips + tailTrips = limit - i0`. -/
theorem unroll4_total_steps_conserved (i0 limit : Nat) :
    4 * unroll4MainTrips i0 limit + unroll4TailTrips i0 limit = limit - i0 := by
  have hm := unroll4Main_trip_count i0 limit
  have ht := (unroll4Tail_trip_count_lt_four i0 limit).1
  omega
/--
info: 'ZedVerify.StrictIeeeUnroll4.unroll4_total_steps_conserved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.unroll4_total_steps_conserved

/-- Non-associative rounding-style operator (models IEEE-754 rounding truncation). -/
def roundAdd (a b : Nat) : Nat := (a + b) / 2

/-- Theorem 11 (Negative control): Pairwise tree reassociation `roundAdd (roundAdd x0 x1)
    (roundAdd x2 x3)` diverges from strict left-to-right `foldScalar`, whereas `foldUnroll4`
    remains bit-for-bit identical to `foldScalar`. -/
theorem neg_ctrl_reassoc_diverges_unroll4_exact :
    let step : Nat → Nat → Nat := fun acc k => roundAdd acc (k * 3 + 1)
    let scalar := foldScalar step 10 0 4
    let unrolled := foldUnroll4 step 10 0 4
    let treeReassoc := roundAdd (roundAdd (roundAdd 10 1) 4) (roundAdd 7 10)
    unrolled = scalar ∧ treeReassoc ≠ scalar := by
  refine ⟨foldUnroll4_eq_foldScalar .., ?_⟩
  decide
/--
info: 'ZedVerify.StrictIeeeUnroll4.neg_ctrl_reassoc_diverges_unroll4_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrictIeeeUnroll4.neg_ctrl_reassoc_diverges_unroll4_exact

end ZedVerify.StrictIeeeUnroll4
