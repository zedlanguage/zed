/-
  Wave 10 — S0 Partial-Evaluation Stdlib Pushdown Equivalence
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.StdlibPushdownEquiv

/-- Allocation-tracked result for comparing high-level stdlib combinators vs lowered `PrimOp` loops. -/
structure PushdownRes (α : Type) where
  val    : α
  allocs : Nat
  deriving DecidableEq, Repr

/-- High-level stdlib `sumSquares` (`xs.map (x => x * x)` then `foldl (+)`): 1 intermediate list. -/
def stdSumSquares (xs : List Int) : PushdownRes Int :=
  let sq := xs.map (fun x => x * x)
  { val := sq.foldl (· + ·) 0, allocs := 1 }

/-- S0 pushed-down `PrimOp` loop for `sumSquares`: 0 intermediate allocations. -/
def coreSumSquares (xs : List Int) : PushdownRes Int :=
  { val := xs.foldl (fun acc x => acc + x * x) 0, allocs := 0 }

/-- High-level stdlib `countWhere` (`(xs.filter p).length`): 1 intermediate list. -/
def stdCountWhere (p : Int → Bool) (xs : List Int) : PushdownRes Nat :=
  { val := (xs.filter p).length, allocs := 1 }

/-- S0 pushed-down `PrimOp` loop for `countWhere`: 0 intermediate allocations. -/
def coreCountWhere (p : Int → Bool) (xs : List Int) : PushdownRes Nat :=
  { val := xs.foldl (fun acc x => if p x then acc + 1 else acc) 0, allocs := 0 }

/-- High-level stdlib `clamp` (`min hi (max lo x)`). -/
def stdClamp (lo hi x : Int) : Int :=
  min hi (max lo x)

/-- S0 pushed-down branchless `PrimOp` `clamp` (`if x < lo then lo else if hi < x then hi else x`). -/
def coreClamp (lo hi x : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/-- High-level stdlib `dotProduct` (`(zip xs ys).map (p => p.1 * p.2)` then `foldl (+)`). -/
def stdDot (xs ys : List Int) : PushdownRes Int :=
  let prods := (xs.zip ys).map (fun p => p.1 * p.2)
  { val := prods.foldl (· + ·) 0, allocs := 2 }

/-- S0 pushed-down `PrimOp` loop for `dotProduct`: 0 intermediate allocations. -/
def coreDotLoop : List Int → List Int → Int → Int
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, y :: ys, acc => coreDotLoop xs ys (acc + x * y)

def coreDot (xs ys : List Int) : PushdownRes Int :=
  { val := coreDotLoop xs ys 0, allocs := 0 }

/-- High-level stdlib `allMatch` (`(xs.filter (fun x => !p x)).isEmpty`). -/
def stdAllMatch (p : Int → Bool) (xs : List Int) : PushdownRes Bool :=
  { val := (xs.filter (fun x => !p x)).isEmpty, allocs := 1 }

/-- S0 pushed-down `PrimOp` `allMatch` (`xs.all p`): 0 intermediate allocations. -/
def coreAllMatch (p : Int → Bool) (xs : List Int) : PushdownRes Bool :=
  { val := xs.all p, allocs := 0 }

/-- Helper: general accumulator equivalence for `sumSquares`. -/
theorem sum_squares_acc_equiv (xs : List Int) (init : Int) :
    xs.foldl (fun acc x => acc + x * x) init = (xs.map (fun x => x * x)).foldl (· + ·) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih (init + x * x)

/--
info: 'ZedVerify.StdlibPushdownEquiv.sum_squares_acc_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.sum_squares_acc_equiv

/-- Theorem 1: Pushed-down `coreSumSquares` is bit-exact equivalent to `stdSumSquares`. -/
theorem pushdown_sum_squares_equiv (xs : List Int) :
    (coreSumSquares xs).val = (stdSumSquares xs).val := by
  exact sum_squares_acc_equiv xs 0

/--
info: 'ZedVerify.StdlibPushdownEquiv.pushdown_sum_squares_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.pushdown_sum_squares_equiv

/-- Theorem 2: Pushed-down `coreSumSquares` performs strictly 0 intermediate allocations. -/
theorem pushdown_sum_squares_zero_allocs (xs : List Int) :
    (coreSumSquares xs).allocs = 0 := by
  rfl

/--
info: 'ZedVerify.StdlibPushdownEquiv.pushdown_sum_squares_zero_allocs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.pushdown_sum_squares_zero_allocs

/-- Theorem 3: Pushed-down `coreCountWhere` is bit-exact equivalent to `stdCountWhere`. -/
theorem pushdown_count_where_equiv (p : Int → Bool) (xs : List Int) :
    (coreCountWhere p xs).val = (stdCountWhere p xs).val := by
  have hgen : ∀ (l : List Int) (acc : Nat),
      l.foldl (fun a x => if p x then a + 1 else a) acc = acc + (l.filter p).length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x rest ih =>
        intro acc
        simp only [List.foldl_cons, List.filter_cons]
        cases hp : p x with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih acc
        | true =>
            simp only [↓reduceIte, List.length_cons]
            rw [ih (acc + 1)]
            omega
  simpa [coreCountWhere, stdCountWhere] using hgen xs 0

/--
info: 'ZedVerify.StdlibPushdownEquiv.pushdown_count_where_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.pushdown_count_where_equiv

/-- Theorem 4: Pushed-down `coreCountWhere` performs strictly 0 intermediate allocations. -/
theorem pushdown_count_where_zero_allocs (p : Int → Bool) (xs : List Int) :
    (coreCountWhere p xs).allocs = 0 := by
  rfl

/--
info: 'ZedVerify.StdlibPushdownEquiv.pushdown_count_where_zero_allocs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.pushdown_count_where_zero_allocs

/-- Theorem 5: Pushed-down `coreClamp` equals `stdClamp` whenever `lo ≤ hi`. -/
theorem pushdown_clamp_equiv (lo hi x : Int) (h : lo ≤ hi) :
    coreClamp lo hi x = stdClamp lo hi x := by
  unfold coreClamp stdClamp
  split
  · omega
  · split <;> omega

/--
info: 'ZedVerify.StdlibPushdownEquiv.pushdown_clamp_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.pushdown_clamp_equiv

/-- Theorem 6: Pushed-down `coreClamp` always lies within `[lo, hi]` when `lo ≤ hi`. -/
theorem pushdown_clamp_in_bounds (lo hi x : Int) (h : lo ≤ hi) :
    lo ≤ coreClamp lo hi x ∧ coreClamp lo hi x ≤ hi := by
  unfold coreClamp
  split
  · exact ⟨Int.le_refl lo, h⟩
  · split
    · exact ⟨h, Int.le_refl hi⟩
    · exact ⟨by omega, by omega⟩

/--
info: 'ZedVerify.StdlibPushdownEquiv.pushdown_clamp_in_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.pushdown_clamp_in_bounds

/-- Theorem 7: Pushed-down `coreDot` is bit-exact equivalent to `stdDot`. -/
theorem pushdown_dot_equiv (xs ys : List Int) :
    (coreDot xs ys).val = (stdDot xs ys).val := by
  have hgen : ∀ (a b : List Int) (acc : Int),
      coreDotLoop a b acc = ((a.zip b).map (fun p => p.1 * p.2)).foldl (· + ·) acc := by
    intro a
    induction a with
    | nil => intro b acc; rfl
    | cons x xt ih =>
        intro b acc
        cases b with
        | nil => rfl
        | cons y yt =>
            simp only [coreDotLoop, List.zip_cons_cons, List.map_cons, List.foldl_cons]
            exact ih yt (acc + x * y)
  exact hgen xs ys 0

/--
info: 'ZedVerify.StdlibPushdownEquiv.pushdown_dot_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.pushdown_dot_equiv

/-- Theorem 8: Pushed-down `coreDot` performs strictly 0 intermediate allocations. -/
theorem pushdown_dot_zero_allocs (xs ys : List Int) :
    (coreDot xs ys).allocs = 0 := by
  rfl

/--
info: 'ZedVerify.StdlibPushdownEquiv.pushdown_dot_zero_allocs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.pushdown_dot_zero_allocs

/-- Theorem 9: Pushed-down `coreAllMatch` is bit-exact equivalent to `stdAllMatch`. -/
theorem pushdown_all_match_equiv (p : Int → Bool) (xs : List Int) :
    (coreAllMatch p xs).val = (stdAllMatch p xs).val := by
  unfold coreAllMatch stdAllMatch
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.all_cons, List.filter_cons]
      cases hp : p x with
      | false => rfl
      | true =>
          simp only [Bool.not_true, Bool.true_and]
          exact ih

/--
info: 'ZedVerify.StdlibPushdownEquiv.pushdown_all_match_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.pushdown_all_match_equiv

/-- Theorem 10 (Negative Control 1): Unfused `stdDot` allocates `2` intermediate lists (`> 0`). -/
theorem neg_std_dot_allocates_two (xs ys : List Int) :
    (stdDot xs ys).allocs = 2 := by
  rfl

/--
info: 'ZedVerify.StdlibPushdownEquiv.neg_std_dot_allocates_two' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.neg_std_dot_allocates_two

/-- Theorem 11 (Negative Control 2): Inverted bounds (`lo = 10 > hi = 5`) break `coreClamp = stdClamp` at `x = 0`. -/
theorem neg_inverted_clamp_bounds_diverge :
    coreClamp 10 5 0 ≠ stdClamp 10 5 0 := by
  decide

/--
info: 'ZedVerify.StdlibPushdownEquiv.neg_inverted_clamp_bounds_diverge' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StdlibPushdownEquiv.neg_inverted_clamp_bounds_diverge

end ZedVerify.StdlibPushdownEquiv
