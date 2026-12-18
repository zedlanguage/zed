/-
  Wave 15 (Online Carrier Fusion): Welford / Sufficient-Statistics Online
  Carrier Homomorphic Fusion Equivalence.
  Matches `crates/zed-opt/src/carrier_fuse/` and `online_reduce_fuse.rs`.
  Complete kernel-checked proofs.
-/

namespace ZedVerify.OnlineCarrierFuseSound

/-- Exact integer sufficient-statistics carrier (count, sum, sum of squares). -/
structure Carrier where
  count : Nat
  sum : Int
  sumSq : Int
  deriving Repr, DecidableEq

def emptyCarrier : Carrier := { count := 0, sum := 0, sumSq := 0 }

def singletonCarrier (x : Int) : Carrier :=
  { count := 1, sum := x, sumSq := x * x }

/-- Monoid combine for parallel/tiled carrier fusion. -/
def combine (a b : Carrier) : Carrier :=
  { count := a.count + b.count,
    sum := a.sum + b.sum,
    sumSq := a.sumSq + b.sumSq }

/-- Single-pass online step (`push`). -/
def step (c : Carrier) (x : Int) : Carrier :=
  combine c (singletonCarrier x)

/-- Single-pass fused online fold. -/
def foldCarrier : List Int → Carrier
  | [] => emptyCarrier
  | x :: xs => combine (singletonCarrier x) (foldCarrier xs)

/-- Reference unfused 3-pass reductions. -/
def refCount (xs : List Int) : Nat := xs.length

def refSum : List Int → Int
  | [] => 0
  | x :: xs => x + refSum xs

def refSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + refSumSq xs

/-- Scaled numerator of Welford/population variance: `n * sumSq - sum^2`. -/
def scaledVarNum (c : Carrier) : Int :=
  (c.count : Int) * c.sumSq - c.sum * c.sum

theorem combine_empty_left (c : Carrier) :
    combine emptyCarrier c = c := by
  cases c
  simp [combine, emptyCarrier]

theorem combine_empty_right (c : Carrier) :
    combine c emptyCarrier = c := by
  cases c
  simp [combine, emptyCarrier]

theorem combine_assoc (a b c : Carrier) :
    combine (combine a b) c = combine a (combine b c) := by
  cases a; cases b; cases c
  simp only [combine]
  congr 1 <;> omega

theorem combine_comm (a b : Carrier) :
    combine a b = combine b a := by
  cases a; cases b
  simp only [combine]
  congr 1 <;> omega

theorem fold_carrier_append_homomorphism (xs ys : List Int) :
    foldCarrier (xs ++ ys) = combine (foldCarrier xs) (foldCarrier ys) := by
  induction xs with
  | nil => simp [foldCarrier, combine_empty_left]
  | cons x tl ih =>
      simp only [List.cons_append, foldCarrier, ih]
      rw [combine_assoc]

theorem fused_count_eq_ref (xs : List Int) :
    (foldCarrier xs).count = refCount xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      simp [foldCarrier, combine, singletonCarrier, refCount, ih]
      omega

theorem fused_sum_eq_ref (xs : List Int) :
    (foldCarrier xs).sum = refSum xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      simp [foldCarrier, combine, singletonCarrier, refSum, ih]

theorem fused_sum_sq_eq_ref (xs : List Int) :
    (foldCarrier xs).sumSq = refSumSq xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      simp [foldCarrier, combine, singletonCarrier, refSumSq, ih]

/-- Full 3-pass to 1-pass carrier fusion equivalence. -/
theorem fused_carrier_eq_three_pass_ref (xs : List Int) :
    foldCarrier xs = { count := refCount xs, sum := refSum xs, sumSq := refSumSq xs } := by
  cases h : foldCarrier xs with
  | mk c s q =>
      have hc := fused_count_eq_ref xs
      have hs := fused_sum_eq_ref xs
      have hq := fused_sum_sq_eq_ref xs
      rw [h] at hc hs hq
      simp only at hc hs hq
      rw [hc, hs, hq]

theorem scaled_var_singleton_zero (x : Int) :
    scaledVarNum (singletonCarrier x) = 0 := by
  simp [scaledVarNum, singletonCarrier]

/-- Negative control 1: Non-homomorphic combine (taking max count) breaks append law. -/
theorem neg_broken_combine_fails_homomorphism :
    let badCombine := fun (a b : Carrier) =>
      { count := max a.count b.count, sum := a.sum + b.sum, sumSq := a.sumSq + b.sumSq }
    badCombine (foldCarrier [1, 2]) (foldCarrier [3, 4]) ≠ foldCarrier [1, 2, 3, 4] := by
  decide

/-- Negative control 2: Dropping `sumSq` loses variance distinction on same-mean datasets. -/
theorem neg_same_sum_different_variance :
    let c1 := foldCarrier [2, 2]
    let c2 := foldCarrier [0, 4]
    c1.count = c2.count ∧ c1.sum = c2.sum ∧ scaledVarNum c1 ≠ scaledVarNum c2 := by
  decide

/-- info: 'ZedVerify.OnlineCarrierFuseSound.combine_empty_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.combine_empty_left

/-- info: 'ZedVerify.OnlineCarrierFuseSound.combine_empty_right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.combine_empty_right

/-- info: 'ZedVerify.OnlineCarrierFuseSound.combine_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.combine_assoc

/-- info: 'ZedVerify.OnlineCarrierFuseSound.combine_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.combine_comm

/-- info: 'ZedVerify.OnlineCarrierFuseSound.fold_carrier_append_homomorphism' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.fold_carrier_append_homomorphism

/-- info: 'ZedVerify.OnlineCarrierFuseSound.fused_count_eq_ref' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.fused_count_eq_ref

/-- info: 'ZedVerify.OnlineCarrierFuseSound.fused_sum_eq_ref' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.fused_sum_eq_ref

/-- info: 'ZedVerify.OnlineCarrierFuseSound.fused_sum_sq_eq_ref' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.fused_sum_sq_eq_ref

/-- info: 'ZedVerify.OnlineCarrierFuseSound.fused_carrier_eq_three_pass_ref' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.fused_carrier_eq_three_pass_ref

/-- info: 'ZedVerify.OnlineCarrierFuseSound.scaled_var_singleton_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.scaled_var_singleton_zero

/-- info: 'ZedVerify.OnlineCarrierFuseSound.neg_broken_combine_fails_homomorphism' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.neg_broken_combine_fails_homomorphism

/-- info: 'ZedVerify.OnlineCarrierFuseSound.neg_same_sum_different_variance' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.OnlineCarrierFuseSound.neg_same_sum_different_variance

end ZedVerify.OnlineCarrierFuseSound
