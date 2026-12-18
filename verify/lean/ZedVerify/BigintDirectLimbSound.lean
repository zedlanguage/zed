/-
  Direct `&[u64]` Sign-Magnitude BigInt Arithmetic & Tagged `i61` Boundary Soundness
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 20C.
-/
namespace ZedVerify.BigintDirectLimbSound

def BASE : Nat := 18446744073709551616
def SMALL_MIN : Int := -1152921504606846976
def SMALL_MAX : Int := 1152921504606846975
def TAG_MOD : Int := 8
def TAG_INT : Int := 1

structure BigIntVal where
  neg   : Bool
  limbs : List Nat
deriving DecidableEq, Repr

inductive WordRep where
  | small (v : Int)
  | big (b : BigIntVal)
deriving DecidableEq, Repr

def ValidLimbs : List Nat → Prop
  | [] => True
  | x :: xs => x < BASE ∧ ValidLimbs xs
def evalLimbs : List Nat → Nat
  | [] => 0
  | x :: xs => x + BASE * evalLimbs xs
def isCanonicalLimbs : List Nat → Prop
  | [] => True
  | [x] => x ≠ 0
  | _ :: rest => isCanonicalLimbs rest

def stripTrailingZeros : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match stripTrailingZeros xs with
    | [] => if x = 0 then [] else [x]
    | r => x :: r

def isCanonical (b : BigIntVal) : Prop :=
  isCanonicalLimbs b.limbs ∧ (b.limbs = [] → b.neg = false)
def normalize (b : BigIntVal) : BigIntVal :=
  match stripTrailingZeros b.limbs with
  | [] => ⟨false, []⟩
  | nl => ⟨b.neg, nl⟩
def evalSigned (b : BigIntVal) : Int :=
  if b.neg then -(evalLimbs b.limbs : Int) else (evalLimbs b.limbs : Int)
def addLimbsCarry : List Nat → List Nat → Nat → List Nat
  | [], [], c => if c = 0 then [] else [c]
  | x :: xs, [], c => let s := x + c; (s % BASE) :: addLimbsCarry xs [] (s / BASE)
  | [], y :: ys, c => let s := y + c; (s % BASE) :: addLimbsCarry [] ys (s / BASE)
  | x :: xs, y :: ys, c => let s := x + y + c; (s % BASE) :: addLimbsCarry xs ys (s / BASE)

def addLimbs (a b : List Nat) : List Nat := addLimbsCarry a b 0
def subLimbsBorrow : List Nat → List Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, [], bor =>
    if x ≥ bor then (x - bor) :: xs else (x + BASE - bor) :: subLimbsBorrow xs [] 1
  | x :: xs, y :: ys, bor =>
    if x ≥ y + bor then (x - y - bor) :: subLimbsBorrow xs ys 0
    else (x + BASE - y - bor) :: subLimbsBorrow xs ys 1

def subLimbs (a b : List Nat) : List Nat := stripTrailingZeros (subLimbsBorrow a b 0)
def mulLimb1 : List Nat → Nat → Nat → List Nat
  | [], _, c => if c = 0 then [] else [c]
  | x :: xs, d, c => let p := x * d + c; (p % BASE) :: mulLimb1 xs d (p / BASE)
def mulLimbs : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, b => addLimbs (mulLimb1 b x 0) (0 :: mulLimbs xs b)
def mulSign (negA negB : Bool) : List Nat → Bool
  | [] => false
  | _ => xor negA negB
def mulBigInt (a b : BigIntVal) : BigIntVal :=
  let r := stripTrailingZeros (mulLimbs a.limbs b.limbs)
  ⟨mulSign a.neg b.neg r, r⟩

def divRem1Aux : List Nat → Nat → List Nat × Nat
  | [], _ => ([], 0)
  | x :: xs, d =>
    let (qRest, rHi) := divRem1Aux xs d
    let cur := rHi * BASE + x
    (cur / d :: qRest, cur % d)

def divRem1 (a : List Nat) (d : Nat) : Option (List Nat × Nat) :=
  if d = 0 then none
  else let (q, r) := divRem1Aux a d; some (stripTrailingZeros q, r)

def inSmallIntRange (v : Int) : Prop := SMALL_MIN ≤ v ∧ v ≤ SMALL_MAX
def inSmallIntRangeB (v : Int) : Bool := decide (SMALL_MIN ≤ v) && decide (v ≤ SMALL_MAX)
def encodeSmall (v : Int) : Int := v * TAG_MOD + TAG_INT
def decodeSmall (w : Int) : Option Int :=
  if w % TAG_MOD = TAG_INT then some ((w - TAG_INT) / TAG_MOD) else none

def demoteCanonical (b : BigIntVal) : WordRep :=
  let nb := normalize b
  let v := evalSigned nb
  if inSmallIntRangeB v then .small v else .big nb

def evalWord : WordRep → Int
  | .small v => v
  | .big b => evalSigned b

/-! ### 1. Canonical Normalization & Unique Zero Sign -/

theorem eval_strip (xs : List Nat) : evalLimbs (stripTrailingZeros xs) = evalLimbs xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [stripTrailingZeros]
    cases h : stripTrailingZeros rest with
    | nil => rw [h] at ih; simp only [evalLimbs] at ih; by_cases hx : x = 0 <;> simp [hx, evalLimbs, ← ih]
    | cons r rs => rw [h] at ih; simp only [evalLimbs]; rw [← ih]; rfl
/-- info: 'ZedVerify.BigintDirectLimbSound.eval_strip' depends on axioms: [propext] -/
#guard_msgs in #print axioms eval_strip

theorem strip_canonical (xs : List Nat) : isCanonicalLimbs (stripTrailingZeros xs) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    simp only [stripTrailingZeros]
    cases h : stripTrailingZeros rest with
    | nil => by_cases hx : x = 0 <;> simp [hx, isCanonicalLimbs]
    | cons r rs => rw [h] at ih; simpa [isCanonicalLimbs] using ih
/-- info: 'ZedVerify.BigintDirectLimbSound.strip_canonical' depends on axioms: [propext] -/
#guard_msgs in #print axioms strip_canonical

theorem strip_valid (xs : List Nat) (hv : ValidLimbs xs) : ValidLimbs (stripTrailingZeros xs) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    rcases hv with ⟨hx, hr⟩; have ihr := ih hr; simp only [stripTrailingZeros]
    cases h : stripTrailingZeros rest with
    | nil => by_cases h0 : x = 0 <;> simp [h0, ValidLimbs, hx]
    | cons r rs => rw [h] at ihr; exact ⟨hx, ihr⟩
/-- info: 'ZedVerify.BigintDirectLimbSound.strip_valid' depends on axioms: [propext] -/
#guard_msgs in #print axioms strip_valid

theorem norm_canonical (b : BigIntVal) : isCanonical (normalize b) := by
  simp only [normalize, isCanonical]; have hc := strip_canonical b.limbs
  cases h : stripTrailingZeros b.limbs with
  | nil => simp [isCanonicalLimbs]
  | cons r rs => rw [h] at hc; exact ⟨hc, fun hne => by cases hne⟩
/-- info: 'ZedVerify.BigintDirectLimbSound.norm_canonical' depends on axioms: [propext] -/
#guard_msgs in #print axioms norm_canonical

theorem norm_eval (b : BigIntVal) : evalSigned (normalize b) = evalSigned b := by
  rcases b with ⟨neg, limbs⟩; have hev := eval_strip limbs; unfold normalize; split
  · rename_i h; rw [h] at hev; simp only [evalLimbs] at hev
    cases neg <;> simp [evalSigned, evalLimbs, ← hev]
  · cases neg <;> simp [evalSigned, hev]
/-- info: 'ZedVerify.BigintDirectLimbSound.norm_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms norm_eval

theorem canon_zero_iff (xs : List Nat) (hc : isCanonicalLimbs xs) : evalLimbs xs = 0 ↔ xs = [] := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x rest ih =>
    cases rest with
    | nil => simp only [isCanonicalLimbs] at hc; simp [evalLimbs, hc]
    | cons r rs =>
      simp only [isCanonicalLimbs] at hc
      have hne : evalLimbs (r :: rs) ≠ 0 := fun hz => by cases (ih hc).mp hz
      constructor
      · intro hz; simp only [evalLimbs] at hz
        have hmul : BASE * evalLimbs (r :: rs) = 0 := (Nat.add_eq_zero_iff.mp hz).2
        have hbase : 0 < BASE := by simp [BASE]
        rcases Nat.mul_eq_zero.mp hmul with h1 | h2
        · omega
        · exact absurd h2 hne
      · intro hnil; cases hnil
/-- info: 'ZedVerify.BigintDirectLimbSound.canon_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canon_zero_iff

theorem zero_sign (b : BigIntVal) (hc : isCanonical b) (hz : evalSigned b = 0) :
    b = ⟨false, []⟩ := by
  rcases b with ⟨neg, limbs⟩; rcases hc with ⟨hcl, hcs⟩; simp only [evalSigned] at hz
  have hev : evalLimbs limbs = 0 := by cases neg <;> simp at hz <;> omega
  have hnil : limbs = [] := (canon_zero_iff limbs hcl).mp hev
  have hneg : neg = false := hcs hnil
  subst hnil; subst hneg; rfl
/--
info: 'ZedVerify.BigintDirectLimbSound.zero_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms zero_sign

theorem neg_trailing_zero : ¬ isCanonicalLimbs [1, 0] := by simp [isCanonicalLimbs]
/-- info: 'ZedVerify.BigintDirectLimbSound.neg_trailing_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_trailing_zero

theorem neg_signed_zero : ¬ isCanonical ⟨true, []⟩ := by simp [isCanonical]
/-- info: 'ZedVerify.BigintDirectLimbSound.neg_signed_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_signed_zero

/-! ### 2. Base-`2^64` Ripple-Carry Addition & Borrow Subtraction -/

theorem eval_add_carry (a b : List Nat) (c : Nat) :
    evalLimbs (addLimbsCarry a b c) = evalLimbs a + evalLimbs b + c := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil => by_cases hc : c = 0 <;> simp [addLimbsCarry, hc, evalLimbs]
    | cons y ys ihb =>
      simp only [addLimbsCarry, evalLimbs]; rw [ihb]
      have hdm := Nat.mod_add_div (y + c) BASE; simp only [evalLimbs, Nat.mul_add]; omega
  | cons x xs iha =>
    cases b with
    | nil =>
      simp only [addLimbsCarry, evalLimbs]; rw [iha]
      have hdm := Nat.mod_add_div (x + c) BASE; simp only [evalLimbs, Nat.mul_add]; omega
    | cons y ys =>
      simp only [addLimbsCarry, evalLimbs]; rw [iha]
      have hdm := Nat.mod_add_div (x + y + c) BASE; simp only [Nat.mul_add]; omega
/-- info: 'ZedVerify.BigintDirectLimbSound.eval_add_carry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eval_add_carry

theorem eval_add (a b : List Nat) : evalLimbs (addLimbs a b) = evalLimbs a + evalLimbs b := by
  simp [addLimbs, eval_add_carry]
/-- info: 'ZedVerify.BigintDirectLimbSound.eval_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eval_add

theorem add_valid (a b : List Nat) (c : Nat)
    (ha : ValidLimbs a) (hb : ValidLimbs b) (hc : c < BASE) : ValidLimbs (addLimbsCarry a b c) := by
  have hbase : 0 < BASE := by simp [BASE]
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil => by_cases h0 : c = 0 <;> simp [addLimbsCarry, h0, ValidLimbs, hc]
    | cons y ys ihb =>
      rcases hb with ⟨hy, hys⟩; simp only [addLimbsCarry, ValidLimbs]
      exact ⟨Nat.mod_lt _ hbase,
        ihb _ hys (Nat.div_lt_of_lt_mul (by simp only [BASE] at *; omega))⟩
  | cons x xs iha =>
    rcases ha with ⟨hx, hxs⟩
    cases b with
    | nil =>
      simp only [addLimbsCarry, ValidLimbs]
      exact ⟨Nat.mod_lt _ hbase,
        iha [] _ hxs trivial (Nat.div_lt_of_lt_mul (by simp only [BASE] at *; omega))⟩
    | cons y ys =>
      rcases hb with ⟨hy, hys⟩; simp only [addLimbsCarry, ValidLimbs]
      exact ⟨Nat.mod_lt _ hbase,
        iha ys _ hxs hys (Nat.div_lt_of_lt_mul (by simp only [BASE] at *; omega))⟩
/--
info: 'ZedVerify.BigintDirectLimbSound.add_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms add_valid

theorem eval_sub_borrow (a b : List Nat) (bor : Nat)
    (ha : ValidLimbs a) (hb : ValidLimbs b) (hbor : bor ≤ 1)
    (hle : evalLimbs b + bor ≤ evalLimbs a) :
    evalLimbs (subLimbsBorrow a b bor) + evalLimbs b + bor = evalLimbs a := by
  induction a generalizing b bor with
  | nil => simp only [subLimbsBorrow, evalLimbs] at hle ⊢; omega
  | cons x xs iha =>
    rcases ha with ⟨hx, hxs⟩
    cases b with
    | nil =>
      simp only [subLimbsBorrow, evalLimbs] at hle ⊢
      split
      · simp [evalLimbs]; omega
      · have hxs_ge : 1 ≤ evalLimbs xs := by
          cases h : evalLimbs xs with
          | zero => rw [h] at hle; omega
          | succ _ => omega
        have ih := iha [] 1 hxs trivial (by omega) (by simp [evalLimbs]; omega)
        simp only [evalLimbs] at ih ⊢
        have hmul : BASE * (evalLimbs (subLimbsBorrow xs [] 1) + 0 + 1) = BASE * evalLimbs xs := by
          rw [ih]
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_zero] at hmul; omega
    | cons y ys =>
      rcases hb with ⟨hy, hys⟩; simp only [subLimbsBorrow, evalLimbs] at hle ⊢
      split
      · have hle' : evalLimbs ys + 0 ≤ evalLimbs xs := by
          rcases Nat.lt_or_ge (evalLimbs xs) (evalLimbs ys) with hgt | hok
          · have : BASE * (evalLimbs xs + 1) ≤ BASE * evalLimbs ys := Nat.mul_le_mul_left BASE hgt
            simp only [Nat.mul_add, Nat.mul_one] at this; omega
          · omega
        have ih := iha ys 0 hxs hys (by omega) hle'; simp only [evalLimbs]
        have hmul : BASE * (evalLimbs (subLimbsBorrow xs ys 0) + evalLimbs ys + 0) =
            BASE * evalLimbs xs := by rw [ih]
        simp only [Nat.mul_add, Nat.mul_zero] at hmul; omega
      · have hle' : evalLimbs ys + 1 ≤ evalLimbs xs := by
          rcases Nat.lt_or_ge (evalLimbs ys) (evalLimbs xs) with hlt | hge
          · omega
          · have : BASE * evalLimbs xs ≤ BASE * evalLimbs ys := Nat.mul_le_mul_left BASE hge
            omega
        have ih := iha ys 1 hxs hys (by omega) hle'; simp only [evalLimbs]
        have hmul : BASE * (evalLimbs (subLimbsBorrow xs ys 1) + evalLimbs ys + 1) =
            BASE * evalLimbs xs := by rw [ih]
        simp only [Nat.mul_add, Nat.mul_one] at hmul; omega
/-- info: 'ZedVerify.BigintDirectLimbSound.eval_sub_borrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eval_sub_borrow

theorem eval_sub (a b : List Nat) (ha : ValidLimbs a) (hb : ValidLimbs b)
    (hle : evalLimbs b ≤ evalLimbs a) : evalLimbs (subLimbs a b) + evalLimbs b = evalLimbs a := by
  simp only [subLimbs, eval_strip]
  have h := eval_sub_borrow a b 0 ha hb (by omega) (by omega); omega
/-- info: 'ZedVerify.BigintDirectLimbSound.eval_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eval_sub

theorem sub_canonical (a b : List Nat) : isCanonicalLimbs (subLimbs a b) := strip_canonical _
/-- info: 'ZedVerify.BigintDirectLimbSound.sub_canonical' depends on axioms: [propext] -/
#guard_msgs in #print axioms sub_canonical

theorem neg_add_trunc_carry : evalLimbs [0] ≠ evalLimbs [BASE - 1] + evalLimbs [1] := by
  simp [evalLimbs, BASE]
/-- info: 'ZedVerify.BigintDirectLimbSound.neg_add_trunc_carry' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_add_trunc_carry

theorem neg_sub_underflow : evalLimbs (subLimbs [0] [1]) + evalLimbs [1] ≠ evalLimbs [0] := by
  simp [subLimbs, subLimbsBorrow, stripTrailingZeros, evalLimbs, BASE]
/-- info: 'ZedVerify.BigintDirectLimbSound.neg_sub_underflow' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_sub_underflow

/-! ### 3. Schoolbook `u128` Limb Multiplication & `mulSign` Soundness -/

theorem eval_mul1 (a : List Nat) (d c : Nat) : evalLimbs (mulLimb1 a d c) = evalLimbs a * d + c := by
  induction a generalizing c with
  | nil => by_cases hc : c = 0 <;> simp [mulLimb1, hc, evalLimbs]
  | cons x xs ih =>
    simp only [mulLimb1, evalLimbs]; rw [ih]
    have hdm := Nat.mod_add_div (x * d + c) BASE
    have hd : (x + BASE * evalLimbs xs) * d = x * d + BASE * (evalLimbs xs * d) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    simp only [Nat.mul_add]; omega
/-- info: 'ZedVerify.BigintDirectLimbSound.eval_mul1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eval_mul1

theorem eval_mul (a b : List Nat) : evalLimbs (mulLimbs a b) = evalLimbs a * evalLimbs b := by
  induction a with
  | nil => simp [mulLimbs, evalLimbs]
  | cons x xs ih =>
    simp only [mulLimbs, eval_add, eval_mul1, evalLimbs, ih]
    have h1 : evalLimbs b * x = x * evalLimbs b := Nat.mul_comm _ _
    have h2 : (x + BASE * evalLimbs xs) * evalLimbs b =
        x * evalLimbs b + BASE * (evalLimbs xs * evalLimbs b) := by rw [Nat.add_mul, Nat.mul_assoc]
    omega
/-- info: 'ZedVerify.BigintDirectLimbSound.eval_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eval_mul

theorem mul1_u128_bound (x d c : Nat) (hx : x < BASE) (hd : d < BASE) (hc : c < BASE) :
    x * d + c < BASE * BASE := by
  have h1 : x * d ≤ (BASE - 1) * (BASE - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (BASE - 1) * (BASE - 1) + (BASE - 1) = (BASE - 1) * BASE := by
    have hb : 1 ≤ BASE := by simp [BASE]
    calc (BASE - 1) * (BASE - 1) + (BASE - 1)
        = (BASE - 1) * (BASE - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = (BASE - 1) * BASE := by rw [Nat.sub_add_cancel hb]
  have h3 : (BASE - 1) * BASE < BASE * BASE :=
    Nat.mul_lt_mul_of_pos_right (by simp [BASE]) (by simp [BASE])
  omega
/-- info: 'ZedVerify.BigintDirectLimbSound.mul1_u128_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mul1_u128_bound

theorem mulSign_zero (na nb : Bool) : mulSign na nb [] = false := rfl
/-- info: 'ZedVerify.BigintDirectLimbSound.mulSign_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms mulSign_zero

theorem mul_bigint_eval (a b : BigIntVal) :
    evalSigned (mulBigInt a b) = evalSigned a * evalSigned b := by
  rcases a with ⟨na, la⟩; rcases b with ⟨nb, lb⟩
  have hev : evalLimbs (stripTrailingZeros (mulLimbs la lb)) =
      evalLimbs la * evalLimbs lb := by rw [eval_strip, eval_mul]
  simp only [mulBigInt, mulSign]; split
  · rename_i h; rw [h] at hev ⊢; simp only [evalLimbs] at hev ⊢
    have hprod : ((evalLimbs la : Int) * (evalLimbs lb : Int)) = 0 := by exact_mod_cast hev.symm
    cases na <;> cases nb <;> simp [evalSigned, evalLimbs, Int.mul_neg, Int.neg_mul, hprod]
  · have hcast : (evalLimbs (stripTrailingZeros (mulLimbs la lb)) : Int) =
        (evalLimbs la : Int) * (evalLimbs lb : Int) := by exact_mod_cast hev
    cases na <;> cases nb <;> simp [evalSigned, Int.mul_neg, Int.neg_mul, Int.neg_neg, hcast]
/-- info: 'ZedVerify.BigintDirectLimbSound.mul_bigint_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mul_bigint_eval

theorem mul_bigint_canon (a b : BigIntVal) : isCanonical (mulBigInt a b) := by
  simp only [mulBigInt, isCanonical, mulSign]
  have hc := strip_canonical (mulLimbs a.limbs b.limbs)
  cases h : stripTrailingZeros (mulLimbs a.limbs b.limbs) with
  | nil => simp [isCanonicalLimbs]
  | cons r rs => rw [h] at hc; exact ⟨hc, fun hne => by cases hne⟩
/-- info: 'ZedVerify.BigintDirectLimbSound.mul_bigint_canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mul_bigint_canon

theorem neg_mulSign_raw_xor : ¬ isCanonical ⟨xor true false, []⟩ := by simp [isCanonical]
/-- info: 'ZedVerify.BigintDirectLimbSound.neg_mulSign_raw_xor' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_mulSign_raw_xor

/-! ### 4. Single-Limb Division/Remainder (`divRem1`) Euclidean Invariant -/

theorem divRem1_zero (a : List Nat) : divRem1 a 0 = none := by simp [divRem1]
/-- info: 'ZedVerify.BigintDirectLimbSound.divRem1_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms divRem1_zero

theorem divRem1Aux_euclid (a : List Nat) (d : Nat) (hd : d > 0) :
    let res := divRem1Aux a d; evalLimbs res.1 * d + res.2 = evalLimbs a ∧ res.2 < d := by
  induction a with
  | nil => simp [divRem1Aux, evalLimbs, hd]
  | cons x xs ih =>
    simp only [divRem1Aux]; rcases ih with ⟨heq, _⟩
    let qRest := (divRem1Aux xs d).1
    let rHi := (divRem1Aux xs d).2
    let cur := rHi * BASE + x
    refine ⟨?_, Nat.mod_lt cur hd⟩; simp only [evalLimbs]
    have hdm : cur % d + d * (cur / d) = cur := Nat.mod_add_div cur d
    have h1 : (cur / d + BASE * evalLimbs qRest) * d =
        cur / d * d + BASE * (evalLimbs qRest * d) := by rw [Nat.add_mul, Nat.mul_assoc]
    have h2 : cur / d * d = d * (cur / d) := Nat.mul_comm _ _
    have h3 : rHi * BASE = BASE * rHi := Nat.mul_comm _ _
    have h4 : BASE * (evalLimbs qRest * d) + BASE * rHi = BASE * (evalLimbs qRest * d + rHi) := by
      rw [Nat.mul_add]
    have h5 : evalLimbs qRest * d + rHi = evalLimbs xs := heq
    have h6 : BASE * (evalLimbs qRest * d + rHi) = BASE * evalLimbs xs := by rw [h5]
    change (cur / d + BASE * evalLimbs qRest) * d + cur % d = x + BASE * evalLimbs xs
    omega
/-- info: 'ZedVerify.BigintDirectLimbSound.divRem1Aux_euclid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms divRem1Aux_euclid

theorem divRem1_exact (a : List Nat) (d : Nat) (hd : d > 0) :
    ∃ q r, divRem1 a d = some (q, r) ∧ evalLimbs q * d + r = evalLimbs a ∧
      r < d ∧ isCanonicalLimbs q := by
  have hs := divRem1Aux_euclid a d hd
  refine ⟨stripTrailingZeros (divRem1Aux a d).1, (divRem1Aux a d).2, ?_, ?_, hs.2, strip_canonical _⟩
  · have hne : d ≠ 0 := by omega
    simp [divRem1, hne]
  · rw [eval_strip]; exact hs.1
/-- info: 'ZedVerify.BigintDirectLimbSound.divRem1_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms divRem1_exact

theorem divRem1_rem_lt (a : List Nat) (d : Nat) (q : List Nat) (r : Nat)
    (h : divRem1 a d = some (q, r)) : r < d := by
  by_cases hd : d = 0
  · subst hd; simp [divRem1] at h
  · have hs := divRem1Aux_euclid a d (by omega)
    simp [divRem1, hd] at h; rcases h with ⟨_, rfl⟩; exact hs.2
/-- info: 'ZedVerify.BigintDirectLimbSound.divRem1_rem_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms divRem1_rem_lt

theorem neg_divRem1_zero (a q : List Nat) (r : Nat) : divRem1 a 0 ≠ some (q, r) := by simp [divRem1]
/-- info: 'ZedVerify.BigintDirectLimbSound.neg_divRem1_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_divRem1_zero

/-! ### 5. Tagged `i61` Round-Trip & Canonical Demotion Soundness -/

theorem encode_decode_i61 (v : Int) : decodeSmall (encodeSmall v) = some v := by
  simp only [decodeSmall, encodeSmall, TAG_MOD, TAG_INT]
  have hmod : (v * 8 + 1) % 8 = 1 := by omega
  simp [hmod]
/-- info: 'ZedVerify.BigintDirectLimbSound.encode_decode_i61' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encode_decode_i61

theorem encode_i61_inj (v1 v2 : Int) (h : encodeSmall v1 = encodeSmall v2) : v1 = v2 := by
  simp only [encodeSmall, TAG_MOD, TAG_INT] at h; omega
/-- info: 'ZedVerify.BigintDirectLimbSound.encode_i61_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encode_i61_inj

theorem demote_eval (b : BigIntVal) : evalWord (demoteCanonical b) = evalSigned b := by
  simp only [demoteCanonical]; split <;> simp [evalWord, norm_eval]
/-- info: 'ZedVerify.BigintDirectLimbSound.demote_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms demote_eval

theorem demote_big_canon (b nb : BigIntVal) (h : demoteCanonical b = .big nb) :
    isCanonical nb ∧ ¬ inSmallIntRange (evalSigned nb) := by
  simp only [demoteCanonical] at h
  split at h
  · cases h
  · rename_i hnot; cases h; refine ⟨norm_canonical b, fun hin => ?_⟩
    rcases hin with ⟨hlo, hhi⟩
    exact hnot (by simp [inSmallIntRangeB, hlo, hhi])
/-- info: 'ZedVerify.BigintDirectLimbSound.demote_big_canon' depends on axioms: [propext] -/
#guard_msgs in #print axioms demote_big_canon

theorem demote_zero_small (neg : Bool) : demoteCanonical ⟨neg, []⟩ = .small 0 := by
  simp [demoteCanonical, normalize, stripTrailingZeros, evalSigned, evalLimbs,
    inSmallIntRangeB, SMALL_MIN, SMALL_MAX]
/-- info: 'ZedVerify.BigintDirectLimbSound.demote_zero_small' depends on axioms: [propext] -/
#guard_msgs in #print axioms demote_zero_small

theorem neg_i61_hi_overflow : ¬ inSmallIntRange (SMALL_MAX + 1) := by
  simp [inSmallIntRange, SMALL_MIN, SMALL_MAX]
/-- info: 'ZedVerify.BigintDirectLimbSound.neg_i61_hi_overflow' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_i61_hi_overflow

theorem neg_i61_lo_underflow : ¬ inSmallIntRange (SMALL_MIN - 1) := by
  simp [inSmallIntRange, SMALL_MIN, SMALL_MAX]
/-- info: 'ZedVerify.BigintDirectLimbSound.neg_i61_lo_underflow' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_i61_lo_underflow

theorem neg_non_int_tag (v : Int) : decodeSmall (v * TAG_MOD) = none := by
  simp only [decodeSmall, TAG_MOD, TAG_INT]
  have hmod : (v * 8) % 8 = 0 := by omega
  simp [hmod]
/-- info: 'ZedVerify.BigintDirectLimbSound.neg_non_int_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms neg_non_int_tag

end ZedVerify.BigintDirectLimbSound
