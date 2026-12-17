/-
  ZedVerify.HwFloorCeilTrunc — Machine-checked Lean 4 soundness proofs for
  exact `floor`, `ceil`, and `trunc` lowering via integer truncation plus
  sign/fractional adjustment (Physika Gap 3):
  * Exact rational model `Rat` (`num : Int`, `den : Int`, `den > 0`),
  * Truncation toward zero `truncTowardZero(x) := Int.tdiv x.num x.den`,
  * Exact compiler ZIR lowering:
      `floorLower(x) := let t := trunc(x); if x < t then t - 1 else t`
      `ceilLower(x)  := let t := trunc(x); if x > t then t + 1 else t`
  * Universal specification & uniqueness theorems for all positive, negative,
    zero, half-integer, and exact-integer inputs:
      - `floorLower(x) ≤ x < floorLower(x) + 1` (uniqueness of floor)
      - `ceilLower(x) - 1 < x ≤ ceilLower(x)` (uniqueness of ceil)
      - `floorLower(x) ≤ truncTowardZero(x) ≤ ceilLower(x)`
      - Duality: `floorLower(-x) = -ceilLower(x)` and `ceilLower(-x) = -floorLower(x)`
      - Integer fixed-point: `floorLower(n) = ceilLower(n) = trunc(n) = n`
      - Characterization: `floorLower(x) = ceilLower(x) ↔ isInteger(x)`
      - Monotonicity: `x ≤ y → floorLower(x) ≤ floorLower(y)` and `ceilLower(x) ≤ ceilLower(y)`.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.HwFloorCeilTrunc

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure Rat where
  num : Int
  den : Int
  den_pos : 0 < den

/-- Embed an integer `n` as the exact rational `n / 1`. -/
def Rat.ofInt (n : Int) : Rat :=
  ⟨n, 1, by omega⟩

/-- Exact negation `-x = (-num) / den`. -/
def Rat.neg (x : Rat) : Rat :=
  ⟨-x.num, x.den, x.den_pos⟩

/-- Exact rational ordering `x ≤ y` via cross-multiplication (`den > 0`). -/
def Rat.le (x y : Rat) : Prop :=
  x.num * y.den ≤ y.num * x.den

/-- Exact rational strict ordering `x < y` via cross-multiplication (`den > 0`). -/
def Rat.lt (x y : Rat) : Prop :=
  x.num * y.den < y.num * x.den

/-- Exact integer predicate: `x` represents an integer iff `num = n * den` for some `n`. -/
def Rat.isInteger (x : Rat) : Prop :=
  ∃ n : Int, x.num = n * x.den

/-- Truncation toward zero (`CastToInt` on `f64`): `Int.tdiv num den`. -/
def truncTowardZero (x : Rat) : Int :=
  Int.tdiv x.num x.den

/-- Exact compiler ZIR lowering for `floor(x)`:
    `let t = trunc(x); if x < t then t - 1 else t`. -/
def floorLower (x : Rat) : Int :=
  let t := truncTowardZero x
  if x.num < t * x.den then t - 1 else t

/-- Exact compiler ZIR lowering for `ceil(x)`:
    `let t = trunc(x); if x > t then t + 1 else t`. -/
def ceilLower (x : Rat) : Int :=
  let t := truncTowardZero x
  if x.num > t * x.den then t + 1 else t

/-- Core `tdiv` remainder bounds helper for any `a : Int` and `d > 0`:
    `a = tdiv a d * d + r` with `-d < r < d`. -/
theorem tdiv_bounds (a d : Int) (hd : 0 < d) :
    -d < a - Int.tdiv a d * d ∧ a - Int.tdiv a d * d < d := by
  cases d with
  | negSucc _ => omega
  | ofNat k =>
    have hk : 0 < k := by change (0 : Int) < (k : Int) at hd; omega
    cases a with
    | ofNat n =>
      change -(k : Int) < (n : Int) - ((n / k : Nat) : Int) * (k : Int) ∧
        (n : Int) - ((n / k : Nat) : Int) * (k : Int) < (k : Int)
      have hdiv : n / k * k + n % k = n := by
        have h := Nat.div_add_mod n k
        rw [Nat.mul_comm] at h
        exact h
      have hmod : n % k < k := Nat.mod_lt n hk
      have hcast : ((n / k : Nat) : Int) * (k : Int) = ((n / k * k : Nat) : Int) := by
        rw [Int.natCast_mul]
      omega
    | negSucc n =>
      change -(k : Int) <
        -((n + 1 : Nat) : Int) - (-(((n + 1) / k : Nat) : Int)) * (k : Int) ∧
        -((n + 1 : Nat) : Int) - (-(((n + 1) / k : Nat) : Int)) * (k : Int) < (k : Int)
      have hdiv : (n + 1) / k * k + (n + 1) % k = n + 1 := by
        have h := Nat.div_add_mod (n + 1) k
        rw [Nat.mul_comm] at h
        exact h
      have hmod : (n + 1) % k < k := Nat.mod_lt (n + 1) hk
      have hcast : (-(((n + 1) / k : Nat) : Int)) * (k : Int) =
          -((((n + 1) / k * k : Nat) : Int)) := by
        rw [Int.neg_mul, Int.natCast_mul]
      omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.tdiv_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.tdiv_bounds

/-- Theorem 1: Truncation of any exact integer `n` is `n`. -/
theorem trunc_exact_int (n : Int) : truncTowardZero (Rat.ofInt n) = n := by
  simp [truncTowardZero, Rat.ofInt]
/--
info: 'ZedVerify.HwFloorCeilTrunc.trunc_exact_int' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.trunc_exact_int

/-- Theorem 2: Truncation toward zero is an odd function (`trunc(-x) = -trunc(x)`). -/
theorem trunc_neg (x : Rat) : truncTowardZero x.neg = -truncTowardZero x := by
  simp [truncTowardZero, Rat.neg, Int.neg_tdiv]
/--
info: 'ZedVerify.HwFloorCeilTrunc.trunc_neg' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.trunc_neg

/-- Theorem 3: Universal floor specification: `floorLower(x) ≤ x < floorLower(x) + 1`. -/
theorem floorLower_spec (x : Rat) :
    Rat.le (Rat.ofInt (floorLower x)) x ∧ Rat.lt x (Rat.ofInt (floorLower x + 1)) := by
  have hd := x.den_pos
  rcases tdiv_bounds x.num x.den hd with ⟨hgt, hlt⟩
  dsimp only [floorLower, truncTowardZero, Rat.le, Rat.lt, Rat.ofInt]
  simp only [Int.mul_one]
  by_cases hlt_t : x.num < Int.tdiv x.num x.den * x.den
  · simp only [hlt_t, ↓reduceIte]
    have h1 : (Int.tdiv x.num x.den - 1) * x.den = Int.tdiv x.num x.den * x.den - x.den := by
      rw [Int.sub_mul, Int.one_mul]
    have h2 : (Int.tdiv x.num x.den - 1 + 1) * x.den = Int.tdiv x.num x.den * x.den := by
      have : Int.tdiv x.num x.den - 1 + 1 = Int.tdiv x.num x.den := by omega
      rw [this]
    omega
  · simp only [hlt_t, ↓reduceIte]
    have h1 : (Int.tdiv x.num x.den + 1) * x.den = Int.tdiv x.num x.den * x.den + x.den := by
      rw [Int.add_mul, Int.one_mul]
    omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.floorLower_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.floorLower_spec

/-- Theorem 4: Uniqueness of `floorLower`: any integer `n` satisfying `n ≤ x < n + 1`
    must equal `floorLower(x)`. -/
theorem floor_unique (x : Rat) (n : Int)
    (hle : Rat.le (Rat.ofInt n) x) (hlt : Rat.lt x (Rat.ofInt (n + 1))) :
    n = floorLower x := by
  have hspec := floorLower_spec x
  have hd := x.den_pos
  dsimp only [Rat.le, Rat.lt, Rat.ofInt] at hle hlt hspec
  simp only [Int.mul_one] at hle hlt hspec
  have h1 : (n + 1) * x.den = n * x.den + x.den := by rw [Int.add_mul, Int.one_mul]
  have h2 : (floorLower x + 1) * x.den = floorLower x * x.den + x.den := by
    rw [Int.add_mul, Int.one_mul]
  have hdiff1 : (n - floorLower x) * x.den = n * x.den - floorLower x * x.den := Int.sub_mul _ _ _
  have hdiff2 : (floorLower x - n) * x.den = floorLower x * x.den - n * x.den := Int.sub_mul _ _ _
  have hlt1 : (n - floorLower x) * x.den < 1 * x.den := by omega
  have hlt2 : (floorLower x - n) * x.den < 1 * x.den := by omega
  have ha : n - floorLower x < 1 := (Int.mul_lt_mul_right hd).mp hlt1
  have hb : floorLower x - n < 1 := (Int.mul_lt_mul_right hd).mp hlt2
  omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.floor_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.floor_unique

/-- Theorem 5: Universal ceil specification: `ceilLower(x) - 1 < x ≤ ceilLower(x)`. -/
theorem ceilLower_spec (x : Rat) :
    Rat.lt (Rat.ofInt (ceilLower x - 1)) x ∧ Rat.le x (Rat.ofInt (ceilLower x)) := by
  have hd := x.den_pos
  rcases tdiv_bounds x.num x.den hd with ⟨hgt, hlt⟩
  dsimp only [ceilLower, truncTowardZero, Rat.le, Rat.lt, Rat.ofInt]
  simp only [Int.mul_one]
  by_cases hgt_t : x.num > Int.tdiv x.num x.den * x.den
  · simp only [hgt_t, ↓reduceIte]
    have h1 : (Int.tdiv x.num x.den + 1 - 1) * x.den = Int.tdiv x.num x.den * x.den := by
      have : Int.tdiv x.num x.den + 1 - 1 = Int.tdiv x.num x.den := by omega
      rw [this]
    have h2 : (Int.tdiv x.num x.den + 1) * x.den = Int.tdiv x.num x.den * x.den + x.den := by
      rw [Int.add_mul, Int.one_mul]
    omega
  · simp only [hgt_t, ↓reduceIte]
    have h1 : (Int.tdiv x.num x.den - 1) * x.den = Int.tdiv x.num x.den * x.den - x.den := by
      rw [Int.sub_mul, Int.one_mul]
    omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.ceilLower_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.ceilLower_spec

/-- Theorem 6: Uniqueness of `ceilLower`: any integer `n` satisfying `n - 1 < x ≤ n`
    must equal `ceilLower(x)`. -/
theorem ceilLower_unique (x : Rat) (n : Int)
    (hlt : Rat.lt (Rat.ofInt (n - 1)) x) (hle : Rat.le x (Rat.ofInt n)) :
    n = ceilLower x := by
  have hspec := ceilLower_spec x
  have hd := x.den_pos
  dsimp only [Rat.le, Rat.lt, Rat.ofInt] at hle hlt hspec
  simp only [Int.mul_one] at hle hlt hspec
  have h1 : (n - 1) * x.den = n * x.den - x.den := by rw [Int.sub_mul, Int.one_mul]
  have h2 : (ceilLower x - 1) * x.den = ceilLower x * x.den - x.den := by
    rw [Int.sub_mul, Int.one_mul]
  have hdiff1 : (n - ceilLower x) * x.den = n * x.den - ceilLower x * x.den := Int.sub_mul _ _ _
  have hdiff2 : (ceilLower x - n) * x.den = ceilLower x * x.den - n * x.den := Int.sub_mul _ _ _
  have hlt1 : (n - ceilLower x) * x.den < 1 * x.den := by omega
  have hlt2 : (ceilLower x - n) * x.den < 1 * x.den := by omega
  have ha : n - ceilLower x < 1 := (Int.mul_lt_mul_right hd).mp hlt1
  have hb : ceilLower x - n < 1 := (Int.mul_lt_mul_right hd).mp hlt2
  omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.ceilLower_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.ceilLower_unique

/-- Theorem 7: Sandwich inequality: `floorLower(x) ≤ truncTowardZero(x) ≤ ceilLower(x)`. -/
theorem floor_le_trunc_le_ceil (x : Rat) :
    floorLower x ≤ truncTowardZero x ∧ truncTowardZero x ≤ ceilLower x := by
  dsimp only [floorLower, ceilLower]
  constructor <;> split <;> omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.floor_le_trunc_le_ceil' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.floor_le_trunc_le_ceil

/-- Theorem 8: Exact floor-ceil duality: `floorLower(-x) = -ceilLower(x)`. -/
theorem floorLower_neg_eq_neg_ceil (x : Rat) : floorLower x.neg = -ceilLower x := by
  dsimp only [floorLower, ceilLower]
  rw [trunc_neg]
  simp only [Rat.neg]
  have hmul : (-truncTowardZero x) * x.den = -(truncTowardZero x * x.den) := Int.neg_mul _ _
  by_cases h1 : -x.num < -truncTowardZero x * x.den <;>
    by_cases h2 : x.num > truncTowardZero x * x.den <;>
    simp only [h1, h2, ↓reduceIte] <;> omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.floorLower_neg_eq_neg_ceil' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.floorLower_neg_eq_neg_ceil

/-- Theorem 9: Exact ceil-floor duality: `ceilLower(-x) = -floorLower(x)`. -/
theorem ceilLower_neg_eq_neg_floor (x : Rat) : ceilLower x.neg = -floorLower x := by
  dsimp only [floorLower, ceilLower]
  rw [trunc_neg]
  simp only [Rat.neg]
  have hmul : (-truncTowardZero x) * x.den = -(truncTowardZero x * x.den) := Int.neg_mul _ _
  by_cases h1 : -x.num > -truncTowardZero x * x.den <;>
    by_cases h2 : x.num < truncTowardZero x * x.den <;>
    simp only [h1, h2, ↓reduceIte] <;> omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.ceilLower_neg_eq_neg_floor' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.ceilLower_neg_eq_neg_floor

/-- Theorem 10: Integer fixed-point identity: `floorLower(n) = ceilLower(n) = trunc(n) = n`. -/
theorem floor_ceil_trunc_ofInt (n : Int) :
    floorLower (Rat.ofInt n) = n ∧
    ceilLower (Rat.ofInt n) = n ∧
    truncTowardZero (Rat.ofInt n) = n := by
  simp [floorLower, ceilLower, truncTowardZero, Rat.ofInt]
/--
info: 'ZedVerify.HwFloorCeilTrunc.floor_ceil_trunc_ofInt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.floor_ceil_trunc_ofInt

/-- Theorem 11: Exact characterization: `floorLower(x) = ceilLower(x) ↔ x.isInteger`. -/
theorem floor_eq_ceil (x : Rat) :
    floorLower x = ceilLower x ↔ x.isInteger := by
  constructor
  · intro heq
    have hf := floorLower_spec x
    have hc := ceilLower_spec x
    rw [← heq] at hc
    dsimp only [Rat.le, Rat.ofInt] at hf hc
    simp only [Int.mul_one] at hf hc
    exact ⟨floorLower x, by omega⟩
  · rintro ⟨n, hn⟩
    have hf : n = floorLower x := by
      apply floor_unique
      · dsimp only [Rat.le, Rat.ofInt]; simp only [Int.mul_one]; omega
      · dsimp only [Rat.lt, Rat.ofInt]; simp only [Int.mul_one]
        have h1 : (n + 1) * x.den = n * x.den + x.den := by rw [Int.add_mul, Int.one_mul]
        have hd := x.den_pos
        omega
    have hc : n = ceilLower x := by
      apply ceilLower_unique
      · dsimp only [Rat.lt, Rat.ofInt]; simp only [Int.mul_one]
        have h1 : (n - 1) * x.den = n * x.den - x.den := by rw [Int.sub_mul, Int.one_mul]
        have hd := x.den_pos
        omega
      · dsimp only [Rat.le, Rat.ofInt]; simp only [Int.mul_one]; omega
    omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.floor_eq_ceil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.floor_eq_ceil

/-- Theorem 12: Monotonicity of `floorLower`: `x ≤ y → floorLower(x) ≤ floorLower(y)`. -/
theorem floorLower_mono (x y : Rat) (hxy : Rat.le x y) :
    floorLower x ≤ floorLower y := by
  have hx := (floorLower_spec x).1
  have hy := (floorLower_spec y).2
  dsimp only [Rat.le, Rat.lt, Rat.ofInt] at hxy hx hy
  simp only [Int.mul_one] at hx hy
  have hdx := x.den_pos
  have hdy := y.den_pos
  have h1 : floorLower x * x.den * y.den ≤ x.num * y.den :=
    Int.mul_le_mul_of_nonneg_right hx (by omega)
  have h2 : y.num * x.den < (floorLower y + 1) * y.den * x.den :=
    Int.mul_lt_mul_of_pos_right hy hdx
  have h3 : floorLower x * (x.den * y.den) < (floorLower y + 1) * (x.den * y.den) := by
    have ha : floorLower x * x.den * y.den = floorLower x * (x.den * y.den) := Int.mul_assoc _ _ _
    have hb : (floorLower y + 1) * y.den * x.den = (floorLower y + 1) * (x.den * y.den) := by
      rw [Int.mul_assoc, Int.mul_comm y.den x.den]
    omega
  have hpos : 0 < x.den * y.den := Int.mul_pos hdx hdy
  have hlt : floorLower x < floorLower y + 1 := (Int.mul_lt_mul_right hpos).mp h3
  omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.floorLower_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.floorLower_mono

/-- Theorem 13: Monotonicity of `ceilLower`: `x ≤ y → ceilLower(x) ≤ ceilLower(y)`. -/
theorem ceilLower_mono (x y : Rat) (hxy : Rat.le x y) :
    ceilLower x ≤ ceilLower y := by
  have hneg : Rat.le y.neg x.neg := by
    dsimp only [Rat.le, Rat.neg] at hxy ⊢
    have h1 : (-y.num) * x.den = -(y.num * x.den) := Int.neg_mul _ _
    have h2 : (-x.num) * y.den = -(x.num * y.den) := Int.neg_mul _ _
    omega
  have hm := floorLower_mono y.neg x.neg hneg
  rw [floorLower_neg_eq_neg_ceil, floorLower_neg_eq_neg_ceil] at hm
  omega
/--
info: 'ZedVerify.HwFloorCeilTrunc.ceilLower_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.HwFloorCeilTrunc.ceilLower_mono

end ZedVerify.HwFloorCeilTrunc
