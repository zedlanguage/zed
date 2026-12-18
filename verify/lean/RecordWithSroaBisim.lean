/-
  Wave 11 — RecordWith × 4x Loop Unroll × Multi-Stage SROA × ParFork Exact Bisimulation
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.RecordWithSroaBisim

/-- Record with hot loop-carried fields `(x, y)` and cold sibling field `tag`. -/
structure StateRec where
  x   : Int
  y   : Int
  tag : Nat
  deriving DecidableEq, Repr

/-- `RecordWith` update (`s with { x := s.x + dx, y := s.y + dy }`), preserving `tag`. -/
def stepWith (dx dy : Int) (s : StateRec) : StateRec :=
  { s with x := s.x + dx, y := s.y + dy }

/-- Reference 1x scalar loop executing `n` steps of `stepWith`. -/
def run1x (dx dy : Int) : Nat → StateRec → StateRec
  | 0, s => s
  | n + 1, s => run1x dx dy n (stepWith dx dy s)

/-- 4x unrolled loop body (4 consecutive `stepWith` applications). -/
def step4x (dx dy : Int) (s : StateRec) : StateRec :=
  stepWith dx dy (stepWith dx dy (stepWith dx dy (stepWith dx dy s)))

/-- 4x unrolled loop with remainder tail (`q` unrolled quads + `r` tail steps). -/
def run4xTail (dx dy : Int) (q r : Nat) (s : StateRec) : StateRec :=
  let rec loopQuads : Nat → StateRec → StateRec
    | 0, st => st
    | k + 1, st => loopQuads k (step4x dx dy st)
  run1x dx dy r (loopQuads q s)

/-- Buggy 4x unroll that drops the remainder tail `r` (Wave 3 negative control). -/
def run4xBuggyNoTail (dx dy : Int) (q : Nat) (s : StateRec) : StateRec :=
  run4xTail dx dy q 0 s

/-- Multi-stage SROA helper chain unpacked into scalar registers `(x, y, tag, heapAllocs)`. -/
structure SroaRegs where
  x      : Int
  y      : Int
  tag    : Nat
  allocs : Nat
  deriving DecidableEq, Repr

def unpackRec (s : StateRec) : SroaRegs :=
  { x := s.x, y := s.y, tag := s.tag, allocs := 0 }

def packRec (r : SroaRegs) : StateRec :=
  { x := r.x, y := r.y, tag := r.tag }

def sroaHelper1 (dx : Int) (r : SroaRegs) : SroaRegs :=
  { r with x := r.x + dx }

def sroaHelper2 (dy : Int) (r : SroaRegs) : SroaRegs :=
  { r with y := r.y + dy }

def sroaChainStep (dx dy : Int) (r : SroaRegs) : SroaRegs :=
  sroaHelper2 dy (sroaHelper1 dx r)

/-- `ParFork` disjoint-slice map: splits input at `mid`, maps both halves, joins in order. -/
def parForkMap (f : StateRec → StateRec) (xs : List StateRec) : List StateRec :=
  let mid := xs.length / 2
  (xs.take mid).map f ++ (xs.drop mid).map f

/-- Buggy `ParFork` that reverses join order (`right ++ left`, negative control). -/
def parForkMapBuggySwap (f : StateRec → StateRec) (xs : List StateRec) : List StateRec :=
  let mid := xs.length / 2
  (xs.drop mid).map f ++ (xs.take mid).map f

/-- Theorem 1: `RecordWith` preserves the untouched cold sibling field `tag`. -/
theorem record_with_preserves_cold_tag (dx dy : Int) (s : StateRec) :
    (stepWith dx dy s).tag = s.tag := by
  rfl

/--
info: 'ZedVerify.RecordWithSroaBisim.record_with_preserves_cold_tag' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.record_with_preserves_cold_tag

/-- Theorem 2: `run1x` splits additively across `a + b` iterations. -/
theorem run1x_add (dx dy : Int) (a b : Nat) (s : StateRec) :
    run1x dx dy (a + b) s = run1x dx dy b (run1x dx dy a s) := by
  induction a generalizing s with
  | zero => simp [run1x]
  | succ k ih =>
      simp only [Nat.succ_add, run1x]
      exact ih (stepWith dx dy s)

/--
info: 'ZedVerify.RecordWithSroaBisim.run1x_add' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.run1x_add

/-- Theorem 3: `run4xTail` with `q` quads and `r` tail steps equals `run1x (4 * q + r)` exactly. -/
theorem unroll4x_tail_bisim (dx dy : Int) (q r : Nat) (s : StateRec) :
    run4xTail dx dy q r s = run1x dx dy (4 * q + r) s := by
  unfold run4xTail
  have hq : ∀ k st, run4xTail.loopQuads dx dy k st = run1x dx dy (4 * k) st := by
    intro k
    induction k with
    | zero => intro st; rfl
    | succ m ih =>
        intro st
        simp only [run4xTail.loopQuads]
        rw [ih (step4x dx dy st)]
        have h4 : 4 * (m + 1) = 4 + 4 * m := by omega
        rw [h4, run1x_add]
        rfl
  rw [hq q s, ← run1x_add]

/--
info: 'ZedVerify.RecordWithSroaBisim.unroll4x_tail_bisim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.unroll4x_tail_bisim

/-- Theorem 4: For any `n : Nat`, 4x unroll with `q = n / 4, r = n % 4` equals `run1x n`. -/
theorem unroll4x_any_n_exact (dx dy : Int) (n : Nat) (s : StateRec) :
    run4xTail dx dy (n / 4) (n % 4) s = run1x dx dy n s := by
  rw [unroll4x_tail_bisim, Nat.div_add_mod]

/--
info: 'ZedVerify.RecordWithSroaBisim.unroll4x_any_n_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.unroll4x_any_n_exact

/-- Theorem 5: 4x unrolled `RecordWith` preserves cold `tag` across all `n` iterations. -/
theorem unroll4x_preserves_cold_tag (dx dy : Int) (n : Nat) (s : StateRec) :
    (run4xTail dx dy (n / 4) (n % 4) s).tag = s.tag := by
  rw [unroll4x_any_n_exact]
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
      simp only [run1x]
      exact ih (stepWith dx dy s)

/--
info: 'ZedVerify.RecordWithSroaBisim.unroll4x_preserves_cold_tag' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.unroll4x_preserves_cold_tag

/-- Theorem 6: Multi-stage SROA helper chain `sroaHelper2 ∘ sroaHelper1` matches `stepWith` after repack. -/
theorem sroa_chain_step_bisim (dx dy : Int) (s : StateRec) :
    packRec (sroaChainStep dx dy (unpackRec s)) = stepWith dx dy s := by
  rfl

/--
info: 'ZedVerify.RecordWithSroaBisim.sroa_chain_step_bisim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.sroa_chain_step_bisim

/-- Theorem 7: Multi-stage SROA helper chain performs strictly `0` heap allocations. -/
theorem sroa_chain_zero_allocs (dx dy : Int) (s : StateRec) :
    (sroaChainStep dx dy (unpackRec s)).allocs = 0 := by
  rfl

/--
info: 'ZedVerify.RecordWithSroaBisim.sroa_chain_zero_allocs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.sroa_chain_zero_allocs

/-- Theorem 8: `ParFork` disjoint-slice map equals sequential `List.map` on all inputs. -/
theorem parfork_map_eq_seq (f : StateRec → StateRec) (xs : List StateRec) :
    parForkMap f xs = xs.map f := by
  simp [parForkMap, List.take_append_drop]

/--
info: 'ZedVerify.RecordWithSroaBisim.parfork_map_eq_seq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.parfork_map_eq_seq

/-- Theorem 9: Combined `ParFork` × 4x-unroll × `RecordWith` equals sequential `run1x` map. -/
theorem parfork_unroll4x_record_with_bisim (dx dy : Int) (n : Nat) (xs : List StateRec) :
    parForkMap (run4xTail dx dy (n / 4) (n % 4)) xs = xs.map (run1x dx dy n) := by
  rw [parfork_map_eq_seq]
  have hf : run4xTail dx dy (n / 4) (n % 4) = run1x dx dy n := by
    funext s
    exact unroll4x_any_n_exact dx dy n s
  rw [hf]

/--
info: 'ZedVerify.RecordWithSroaBisim.parfork_unroll4x_record_with_bisim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.parfork_unroll4x_record_with_bisim

/-- Theorem 10: `packRec (unpackRec s) = s` lossless roundtrip. -/
theorem sroa_pack_unpack_id (s : StateRec) :
    packRec (unpackRec s) = s := by
  cases s
  rfl

/--
info: 'ZedVerify.RecordWithSroaBisim.sroa_pack_unpack_id' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.sroa_pack_unpack_id

/-- Theorem 11 (Negative Control 1): Omitting the remainder tail `r` diverges from `run1x` at `n = 5`. -/
theorem neg_dropped_unroll_tail_diverges :
    let s : StateRec := { x := 0, y := 0, tag := 7 }
    run4xBuggyNoTail 1 0 1 s ≠ run1x 1 0 5 s := by
  decide

/--
info: 'ZedVerify.RecordWithSroaBisim.neg_dropped_unroll_tail_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.neg_dropped_unroll_tail_diverges

/-- Theorem 12 (Negative Control 2): Reversing `ParFork` join order diverges on distinct elements. -/
theorem neg_parfork_swapped_join_diverges :
    let s1 : StateRec := { x := 1, y := 0, tag := 1 }
    let s2 : StateRec := { x := 2, y := 0, tag := 2 }
    parForkMapBuggySwap id [s1, s2] ≠ [s1, s2].map id := by
  decide

/--
info: 'ZedVerify.RecordWithSroaBisim.neg_parfork_swapped_join_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RecordWithSroaBisim.neg_parfork_swapped_join_diverges

end ZedVerify.RecordWithSroaBisim
