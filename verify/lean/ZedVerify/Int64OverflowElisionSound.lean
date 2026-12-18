/-
  Wave 15 (#161): IntDomain-Proven Overflow-Free Int64 Codegen Fast Paths.
  Matches `crates/zed-codegen/src/ssa_prim_int_fast.rs`. Complete kernel-checked proofs.
-/

namespace ZedVerify.Int64OverflowElisionSound

def i64Min : Int := -(2 ^ 63 : Int)
def i64Max : Int := (2 ^ 63 : Int) - 1

def inI64 (x : Int) : Prop := i64Min ≤ x ∧ x ≤ i64Max

structure Interval where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def contains (iv : Interval) (x : Int) : Prop := iv.lo ≤ x ∧ x ≤ iv.hi

/-- Mirrors `bounds_fit_i64` in `crates/zed-codegen/src/ssa_prim_int_fast.rs`. -/
def boundsFitI64 (iv : Interval) : Bool :=
  decide (iv.lo ≤ iv.hi ∧ i64Min ≤ iv.lo ∧ iv.hi ≤ i64Max)

def addInterval (a b : Interval) : Interval :=
  { lo := a.lo + b.lo, hi := a.hi + b.hi }

def subInterval (a b : Interval) : Interval :=
  { lo := a.lo - b.hi, hi := a.hi - b.lo }

def mulInterval (a b : Interval) : Interval :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  { lo := min (min p1 p2) (min p3 p4), hi := max (max p1 p2) (max p3 p4) }

def negInterval (a : Interval) : Interval :=
  { lo := -a.hi, hi := -a.lo }

theorem bounds_fit_implies_in_i64 (iv : Interval) (x : Int)
    (hfit : boundsFitI64 iv = true) (hx : contains iv x) :
    inI64 x := by
  unfold boundsFitI64 at hfit
  simp only [decide_eq_true_eq] at hfit
  unfold contains at hx
  unfold inI64
  omega

theorem add_interval_sound (a b : Interval) (x y : Int)
    (hx : contains a x) (hy : contains b y) :
    contains (addInterval a b) (x + y) := by
  unfold contains addInterval at *
  dsimp only
  omega

theorem add_overflow_elision_sound (a b : Interval) (x y : Int)
    (hx : contains a x) (hy : contains b y)
    (hfit : boundsFitI64 (addInterval a b) = true) :
    inI64 (x + y) :=
  bounds_fit_implies_in_i64 (addInterval a b) (x + y) hfit (add_interval_sound a b x y hx hy)

theorem sub_interval_sound (a b : Interval) (x y : Int)
    (hx : contains a x) (hy : contains b y) :
    contains (subInterval a b) (x - y) := by
  unfold contains subInterval at *
  dsimp only
  omega

theorem sub_overflow_elision_sound (a b : Interval) (x y : Int)
    (hx : contains a x) (hy : contains b y)
    (hfit : boundsFitI64 (subInterval a b) = true) :
    inI64 (x - y) :=
  bounds_fit_implies_in_i64 (subInterval a b) (x - y) hfit (sub_interval_sound a b x y hx hy)

theorem neg_interval_sound (a : Interval) (x : Int) (hx : contains a x) :
    contains (negInterval a) (-x) := by
  unfold contains negInterval at *
  dsimp only
  omega

theorem neg_overflow_elision_sound (a : Interval) (x : Int)
    (hx : contains a x) (hfit : boundsFitI64 (negInterval a) = true) :
    inI64 (-x) :=
  bounds_fit_implies_in_i64 (negInterval a) (-x) hfit (neg_interval_sound a x hx)

theorem mul_nonneg_interval_sound (a b : Interval) (x y : Int)
    (ha0 : 0 ≤ a.lo) (hb0 : 0 ≤ b.lo)
    (hx : contains a x) (hy : contains b y) :
    a.lo * b.lo ≤ x * y ∧ x * y ≤ a.hi * b.hi := by
  unfold contains at hx hy
  have h1 : a.lo * b.lo ≤ x * b.lo := Int.mul_le_mul_of_nonneg_right hx.1 hb0
  have h2 : x * b.lo ≤ x * y := Int.mul_le_mul_of_nonneg_left hy.1 (by omega)
  have h3 : x * y ≤ a.hi * y := Int.mul_le_mul_of_nonneg_right hx.2 (by omega)
  have h4 : a.hi * y ≤ a.hi * b.hi := Int.mul_le_mul_of_nonneg_left hy.2 (by omega)
  exact ⟨Int.le_trans h1 h2, Int.le_trans h3 h4⟩

theorem mul_nonneg_overflow_elision_sound (a b : Interval) (x y : Int)
    (ha0 : 0 ≤ a.lo) (hb0 : 0 ≤ b.lo)
    (hx : contains a x) (hy : contains b y)
    (hfit : boundsFitI64 { lo := a.lo * b.lo, hi := a.hi * b.hi } = true) :
    inI64 (x * y) :=
  bounds_fit_implies_in_i64 _ (x * y) hfit (mul_nonneg_interval_sound a b x y ha0 hb0 hx hy)

theorem mul_interval_corners_valid (a b : Interval) :
    (mulInterval a b).lo ≤ a.lo * b.lo ∧ a.hi * b.hi ≤ (mulInterval a b).hi := by
  unfold mulInterval
  dsimp only
  constructor <;> omega

/-- Negative control 1: `i64Max + 1` overflows signed `i64`. -/
theorem neg_i64_max_plus_one_overflows :
    boundsFitI64 (addInterval { lo := i64Max, hi := i64Max } { lo := 1, hi := 1 }) = false := by
  decide

/-- Negative control 2: Negating `i64Min` overflows signed `i64`. -/
theorem neg_negate_i64_min_overflows :
    boundsFitI64 (negInterval { lo := i64Min, hi := i64Min }) = false := by
  decide

/--
info: 'ZedVerify.Int64OverflowElisionSound.bounds_fit_implies_in_i64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.bounds_fit_implies_in_i64

/-- info: 'ZedVerify.Int64OverflowElisionSound.add_interval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.add_interval_sound

/--
info: 'ZedVerify.Int64OverflowElisionSound.add_overflow_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.add_overflow_elision_sound

/-- info: 'ZedVerify.Int64OverflowElisionSound.sub_interval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.sub_interval_sound

/--
info: 'ZedVerify.Int64OverflowElisionSound.sub_overflow_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.sub_overflow_elision_sound

/-- info: 'ZedVerify.Int64OverflowElisionSound.neg_interval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.neg_interval_sound

/--
info: 'ZedVerify.Int64OverflowElisionSound.neg_overflow_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.neg_overflow_elision_sound

/-- info: 'ZedVerify.Int64OverflowElisionSound.mul_nonneg_interval_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.mul_nonneg_interval_sound

/--
info: 'ZedVerify.Int64OverflowElisionSound.mul_nonneg_overflow_elision_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.mul_nonneg_overflow_elision_sound

/-- info: 'ZedVerify.Int64OverflowElisionSound.mul_interval_corners_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.mul_interval_corners_valid

/-- info: 'ZedVerify.Int64OverflowElisionSound.neg_i64_max_plus_one_overflows' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.neg_i64_max_plus_one_overflows

/-- info: 'ZedVerify.Int64OverflowElisionSound.neg_negate_i64_min_overflows' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Int64OverflowElisionSound.neg_negate_i64_min_overflows

end ZedVerify.Int64OverflowElisionSound
