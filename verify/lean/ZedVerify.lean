/-
  ZedVerify — Lean 4 soundness audit of the 3-opcode Farkas / Gomory–Chvátal
  linear contradiction replayer implemented in `crates/zed-verify/src/farkas.rs`.

  Check with:  lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean

  Model correspondence (Rust `farkas.rs` ↔ Lean):
  * `VarDomain::{Int, Rat}` ↔ `VarDomain.{int, rat}` (missing indices fail closed to `.rat`).
  * `LinearIneq` (sparse, canonical) ↔ `Row` (dense coefficient list); both
    denote `Σ cᵢ · xᵢ ≤ bound` over exact rational assignments `σ : Nat → RatVal`
    respecting `VarDomain::Int` integrality (`Admissible p σ`).
  * `FarkasStep::{Premise, NegatedGoal, Combine}` ↔ `Step.{premise, negGoal, combine}`.
  * `verify_farkas` ↔ `verifyCert`: replay every step in order, citing only
    strictly earlier rows, enforcing integer-only nonzero variables on `negGoal`
    and `combine { divisor := some d }`, then requiring the final row `0 ≤ b`
    with `b < 0`.
  All proofs use Lean 4 core only and introduce zero custom axioms.
-/

namespace ZedVerify

/-- Variable value domain mirroring `zed_verify::VarDomain`. -/
inductive VarDomain where
  | int
  | rat
  deriving Repr, DecidableEq

/-- Exact rational value `num / den` with strictly positive denominator (Lean 4 core). -/
structure RatVal where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RatVal

/-- Exact integer embedded as `n / 1`. -/
def ofInt (n : Int) : RatVal := ⟨n, 1, by omega⟩

/-- Exact rational sum `a + b`. -/
def add (a b : RatVal) : RatVal :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Exact integer scalar multiple `k · a`. -/
def mulInt (k : Int) (a : RatVal) : RatVal :=
  ⟨k * a.num, a.den, a.den_pos⟩

/-- Order relation `a ≤ b` via cross-multiplication over positive denominators. -/
def le (a b : RatVal) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Rational equivalence `a = b` via cross-multiplication. -/
def eqv (a b : RatVal) : Prop :=
  a.num * b.den = b.num * a.den

/-- `a` denotes an exact integer value `z`. -/
def IsInt (a : RatVal) : Prop :=
  ∃ z : Int, a.eqv (ofInt z)

theorem eqv_refl (a : RatVal) : a.eqv a := rfl

theorem eqv_symm {a b : RatVal} (h : a.eqv b) : b.eqv a := h.symm

theorem eqv_trans {a b c : RatVal} (h1 : a.eqv b) (h2 : b.eqv c) : a.eqv c := by
  unfold eqv at h1 h2 ⊢
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc
      a.num * c.den * b.den = (a.num * b.den) * c.den := by
        rw [Int.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt b.den_pos) hmul

theorem add_eqv {a a' b b' : RatVal} (ha : a.eqv a') (hb : b.eqv b') :
    (add a b).eqv (add a' b') := by
  simp only [eqv, add] at ha hb ⊢
  calc
    (a.num * b.den + b.num * a.den) * (a'.den * b'.den)
        = (a.num * a'.den) * (b.den * b'.den) + (b.num * b'.den) * (a.den * a'.den) := by
            rw [Int.add_mul]
            congr 1 <;> ac_rfl
    _ = (a'.num * a.den) * (b.den * b'.den) + (b'.num * b.den) * (a.den * a'.den) := by
          rw [ha, hb]
    _ = (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den) := by
          rw [Int.add_mul]
          congr 1 <;> ac_rfl

theorem mulInt_eqv (k : Int) {a a' : RatVal} (ha : a.eqv a') :
    (mulInt k a).eqv (mulInt k a') := by
  simp only [eqv, mulInt] at ha ⊢
  rw [Int.mul_assoc, ha, ← Int.mul_assoc]

theorem add_comm_eqv (a b : RatVal) : (add a b).eqv (add b a) := by
  simp only [eqv, add]
  rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]

theorem add_assoc_eqv (a b c : RatVal) : (add (add a b) c).eqv (add a (add b c)) := by
  simp only [eqv, add]
  rw [Int.mul_assoc a.den b.den c.den]
  congr 1
  rw [Int.add_mul, Int.add_mul, Int.add_assoc]
  congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

theorem add_zero_left_eqv (a : RatVal) : (add (ofInt 0) a).eqv a := by
  simp [eqv, add, ofInt]

theorem add_zero_right_eqv (a : RatVal) : (add a (ofInt 0)).eqv a := by
  simp [eqv, add, ofInt]

theorem mulInt_zero_eqv (a : RatVal) : (mulInt 0 a).eqv (ofInt 0) := by
  simp [eqv, mulInt, ofInt]

theorem mulInt_add_eqv (k : Int) (a b : RatVal) :
    (mulInt k (add a b)).eqv (add (mulInt k a) (mulInt k b)) := by
  simp only [eqv, mulInt, add]
  rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]

theorem add_mulInt_eqv (k1 k2 : Int) (a : RatVal) :
    (mulInt (k1 + k2) a).eqv (add (mulInt k1 a) (mulInt k2 a)) := by
  simp only [eqv, mulInt, add]
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem mulInt_mulInt_eqv (k1 k2 : Int) (a : RatVal) :
    (mulInt k1 (mulInt k2 a)).eqv (mulInt (k1 * k2) a) := by
  simp only [eqv, mulInt]
  ac_rfl

theorem ofInt_add_eqv (x y : Int) : (add (ofInt x) (ofInt y)).eqv (ofInt (x + y)) := by
  simp [eqv, add, ofInt]

theorem ofInt_mul_eqv (k x : Int) : (mulInt k (ofInt x)).eqv (ofInt (k * x)) := by
  simp [eqv, mulInt, ofInt]

theorem le_iff_of_eqv {a a' b b' : RatVal} (ha : a.eqv a') (hb : b.eqv b') :
    a.le b ↔ a'.le b' := by
  simp only [eqv, le] at ha hb ⊢
  constructor <;> intro h
  · have hpos : 0 < a.den * b.den := Int.mul_pos a.den_pos b.den_pos
    have hmul : a'.num * b'.den * (a.den * b.den) ≤ b'.num * a'.den * (a.den * b.den) := by
      have hL : a'.num * b'.den * (a.den * b.den) = (a.num * b.den) * (a'.den * b'.den) := by
        calc
          a'.num * b'.den * (a.den * b.den)
              = (a'.num * a.den) * (b.den * b'.den) := by
                  rw [Int.mul_assoc, Int.mul_left_comm b'.den, ← Int.mul_assoc,
                      Int.mul_comm b'.den b.den]
          _ = (a.num * a'.den) * (b.den * b'.den) := by rw [← ha]
          _ = (a.num * b.den) * (a'.den * b'.den) := by
                rw [Int.mul_assoc, Int.mul_left_comm a'.den, ← Int.mul_assoc]
      have hR : b'.num * a'.den * (a.den * b.den) = (b.num * a.den) * (a'.den * b'.den) := by
        calc
          b'.num * a'.den * (a.den * b.den)
              = (b'.num * b.den) * (a'.den * a.den) := by
                  rw [Int.mul_assoc, Int.mul_comm a.den b.den, Int.mul_left_comm a'.den,
                      ← Int.mul_assoc]
          _ = (b.num * b'.den) * (a'.den * a.den) := by rw [← hb]
          _ = (b.num * a.den) * (a'.den * b'.den) := by
                rw [Int.mul_comm a'.den a.den, Int.mul_assoc, Int.mul_left_comm b'.den,
                    ← Int.mul_assoc, Int.mul_comm b'.den a'.den]
      rw [hL, hR]
      exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a'.den_pos b'.den_pos))
    exact Int.le_of_mul_le_mul_right hmul hpos
  · have hpos : 0 < a'.den * b'.den := Int.mul_pos a'.den_pos b'.den_pos
    have hmul : a.num * b.den * (a'.den * b'.den) ≤ b.num * a.den * (a'.den * b'.den) := by
      have hL : a.num * b.den * (a'.den * b'.den) = (a'.num * b'.den) * (a.den * b.den) := by
        calc
          a.num * b.den * (a'.den * b'.den)
              = (a.num * a'.den) * (b.den * b'.den) := by
                  rw [Int.mul_assoc, Int.mul_left_comm b.den, ← Int.mul_assoc]
          _ = (a'.num * a.den) * (b.den * b'.den) := by rw [ha]
          _ = (a'.num * b'.den) * (a.den * b.den) := by
                rw [Int.mul_comm b.den b'.den, Int.mul_assoc, Int.mul_left_comm a.den,
                    ← Int.mul_assoc]
      have hR : b.num * a.den * (a'.den * b'.den) = (b'.num * a'.den) * (a.den * b.den) := by
        calc
          b.num * a.den * (a'.den * b'.den)
              = (b.num * b'.den) * (a.den * a'.den) := by
                  rw [Int.mul_comm a'.den b'.den, Int.mul_assoc, Int.mul_left_comm a.den,
                      ← Int.mul_assoc]
          _ = (b'.num * b.den) * (a.den * a'.den) := by rw [hb]
          _ = (b'.num * a'.den) * (a.den * b.den) := by
                rw [Int.mul_comm a.den a'.den, Int.mul_assoc, Int.mul_left_comm b.den,
                    ← Int.mul_assoc, Int.mul_comm b.den a.den]
      rw [hL, hR]
      exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a.den_pos b.den_pos))
    exact Int.le_of_mul_le_mul_right hmul hpos

theorem ofInt_le_iff (x y : Int) : (ofInt x).le (ofInt y) ↔ x ≤ y := by
  simp [le, ofInt]

theorem add_le_add {a b c d : RatVal} (h1 : a.le b) (h2 : c.le d) :
    (add a c).le (add b d) := by
  simp only [le, add] at h1 h2 ⊢
  have hL : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by
    rw [Int.add_mul]
    congr 1 <;> ac_rfl
  have hR : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) := by
    rw [Int.add_mul]
    congr 1 <;> ac_rfl
  rw [hL, hR]
  exact Int.add_le_add
    (Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos c.den_pos d.den_pos)))
    (Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos a.den_pos b.den_pos)))

theorem mulInt_le_of_pos {k : Int} (hk : 0 < k) {a b : RatVal} (h : a.le b) :
    (mulInt k a).le (mulInt k b) := by
  simp only [le, mulInt] at h ⊢
  rw [Int.mul_assoc, Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hk)

end RatVal

/-- Dense linear inequality `Σ coeffs[i] · x[i] ≤ bound`. -/
structure Row where
  coeffs : List Int
  bound : Int
  deriving Repr, DecidableEq

/-- Left-hand side over integer assignments `σ : Nat → Int`. -/
def lhs (σ : Nat → Int) : List Int → Nat → Int
  | [], _ => 0
  | c :: cs, i => c * σ i + lhs σ cs (i + 1)

/-- `r` holds under integer assignment `σ`. -/
def Row.Holds (σ : Nat → Int) (r : Row) : Prop :=
  lhs σ r.coeffs 0 ≤ r.bound

/-- Left-hand side over rational assignments `σ : Nat → RatVal`. -/
def lhsRat (σ : Nat → RatVal) : List Int → Nat → RatVal
  | [], _ => RatVal.ofInt 0
  | c :: cs, i => RatVal.add (RatVal.mulInt c (σ i)) (lhsRat σ cs (i + 1))

/-- `r` holds under rational assignment `σ`. -/
def Row.HoldsRat (σ : Nat → RatVal) (r : Row) : Prop :=
  RatVal.le (lhsRat σ r.coeffs 0) (RatVal.ofInt r.bound)

/-- Pointwise sum of two dense coefficient lists (missing entries are zero). -/
def addV : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addV xs ys

/-- Scales every coefficient by `k`. -/
def scaleV (k : Int) (xs : List Int) : List Int :=
  xs.map (k * ·)

/-- Divides every coefficient by `d` (exact whenever `d` divides each entry). -/
def divV (d : Int) (xs : List Int) : List Int :=
  xs.map (· / d)

/-- One opcode of the 3-opcode certificate. -/
inductive Step where
  | premise (id : Nat)
  | negGoal
  | combine (w1 : Int) (r1 : Nat) (w2 : Int) (r2 : Nat) (divisor : Option Int)
  deriving Repr

/-- Constraint store: variable domains, premises, and an optional goal. -/
structure Problem where
  domains : List VarDomain
  premises : List Row
  goal : Option Row
  deriving Repr

/-- Domain lookup matching `farkas.rs::domain_of` (out-of-range defaults to `.rat`). -/
def domainOf (p : Problem) (i : Nat) : VarDomain :=
  p.domains[i]?.getD .rat

/-- True iff every variable with a nonzero coefficient has domain `VarDomain.int`. -/
def allNonzeroInt (p : Problem) : List Int → Nat → Bool
  | [], _ => true
  | c :: cs, i => (c == 0 || domainOf p i == .int) && allNonzeroInt p cs (i + 1)

/-- Integer negation of `a · x ≤ b`: `-a · x ≤ -b - 1` (requires all nonzero vars integer). -/
def negateGoal (p : Problem) (g : Row) : Option Row :=
  if allNonzeroInt p g.coeffs 0 then
    some ⟨scaleV (-1) g.coeffs, -(g.bound + 1)⟩
  else
    none

/-- Positive combination `w1 · a + w2 · b`. -/
def combineRows (w1 : Int) (a : Row) (w2 : Int) (b : Row) : Row :=
  ⟨addV (scaleV w1 a.coeffs) (scaleV w2 b.coeffs), w1 * a.bound + w2 * b.bound⟩

/-- Gomory–Chvátal divide-and-floor tightening by a positive common divisor
(requires every nonzero variable to be integer-valued). -/
def tighten (p : Problem) (d : Int) (r : Row) : Option Row :=
  if 0 < d ∧ allNonzeroInt p r.coeffs 0 = true ∧ r.coeffs.all (fun c => c % d == 0) = true then
    some ⟨divV d r.coeffs, r.bound / d⟩
  else
    none

/-- Applies the optional tightening divisor of a `combine` step. -/
def finishCombine (p : Problem) (s : Row) : Option Int → Option Row
  | none => some s
  | some d => tighten p d s

/-- Replays one step against the strictly earlier rows `rows`. -/
def runStep (p : Problem) (rows : List Row) : Step → Option Row
  | .premise id => p.premises[id]?
  | .negGoal => p.goal.bind (negateGoal p)
  | .combine w1 r1 w2 r2 dv =>
      if 0 < w1 ∧ 0 < w2 then
        match rows[r1]?, rows[r2]? with
        | some a, some b => finishCombine p (combineRows w1 a w2 b) dv
        | _, _ => none
      else
        none

/-- Replays a step list, appending each derived row. -/
def replay (p : Problem) : List Step → List Row → Option (List Row)
  | [], rows => some rows
  | s :: ss, rows => (runStep p rows s).bind (fun r => replay p ss (rows ++ [r]))

/-- `r` is the trivially false constant inequality `0 ≤ b` with `b < 0`. -/
def isContradiction (r : Row) : Bool :=
  r.coeffs.all (· == 0) && decide (r.bound < 0)

/-- Executable certificate checker mirroring `verify_farkas` over mixed `Int`/`Rat`. -/
def verifyCert (p : Problem) (cert : List Step) : Bool :=
  match replay p cert [] with
  | some rows =>
      match rows.getLast? with
      | some r => isContradiction r
      | none => false
  | none => false

/-! ## Rational linearity & integrality lemmas -/

theorem lhsRat_addV (σ : Nat → RatVal) :
    ∀ (xs ys : List Int) (i : Nat),
      (lhsRat σ (addV xs ys) i).eqv (RatVal.add (lhsRat σ xs i) (lhsRat σ ys i))
  | [], ys, i => by
      simp only [addV, lhsRat]
      exact RatVal.eqv_symm (RatVal.add_zero_left_eqv _)
  | x :: xs, [], i => by
      simp only [addV, lhsRat]
      exact RatVal.eqv_symm (RatVal.add_zero_right_eqv _)
  | x :: xs, y :: ys, i => by
      simp only [addV, lhsRat]
      have hhead := RatVal.add_mulInt_eqv x y (σ i)
      have htail := lhsRat_addV σ xs ys (i + 1)
      have h1 := RatVal.add_eqv hhead htail
      -- Rearrange `(a + b) + (c + d) = (a + c) + (b + d)`
      let a := RatVal.mulInt x (σ i)
      let b := RatVal.mulInt y (σ i)
      let c := lhsRat σ xs (i + 1)
      let d := lhsRat σ ys (i + 1)
      have h2 : (RatVal.add (RatVal.add a b) (RatVal.add c d)).eqv
          (RatVal.add (RatVal.add a c) (RatVal.add b d)) := by
        apply RatVal.eqv_trans (RatVal.add_assoc_eqv a b (RatVal.add c d))
        apply RatVal.eqv_trans _ (RatVal.eqv_symm (RatVal.add_assoc_eqv a c (RatVal.add b d)))
        apply RatVal.add_eqv (RatVal.eqv_refl a)
        apply RatVal.eqv_trans (RatVal.eqv_symm (RatVal.add_assoc_eqv b c d))
        apply RatVal.eqv_trans _ (RatVal.add_assoc_eqv c b d)
        exact RatVal.add_eqv (RatVal.add_comm_eqv b c) (RatVal.eqv_refl d)
      exact RatVal.eqv_trans h1 h2

theorem lhsRat_scaleV (σ : Nat → RatVal) (k : Int) :
    ∀ (xs : List Int) (i : Nat),
      (lhsRat σ (scaleV k xs) i).eqv (RatVal.mulInt k (lhsRat σ xs i))
  | [], i => by
      simp only [scaleV, List.map_nil, lhsRat]
      exact RatVal.eqv_symm (RatVal.ofInt_mul_eqv k 0 |> fun h => by simpa using h)
  | x :: xs, i => by
      have ih := lhsRat_scaleV σ k xs (i + 1)
      simp only [scaleV, List.map_cons, lhsRat] at ih ⊢
      have h1 := RatVal.add_eqv (RatVal.eqv_symm (RatVal.mulInt_mulInt_eqv k x (σ i))) ih
      exact RatVal.eqv_trans h1 (RatVal.eqv_symm (RatVal.mulInt_add_eqv k _ _))

theorem lhsRat_divV (σ : Nat → RatVal) (d : Int) :
    ∀ (xs : List Int) (i : Nat), (∀ c ∈ xs, d ∣ c) →
      (RatVal.mulInt d (lhsRat σ (divV d xs) i)).eqv (lhsRat σ xs i)
  | [], i, _ => by
      simp only [divV, List.map_nil, lhsRat]
      simpa using RatVal.ofInt_mul_eqv d 0
  | x :: xs, i, h => by
      have hx : d ∣ x := h x (List.mem_cons_self ..)
      have ih := lhsRat_divV σ d xs (i + 1) (fun c hc => h c (List.mem_cons_of_mem _ hc))
      simp only [divV, List.map_cons, lhsRat] at ih ⊢
      have hmul := RatVal.mulInt_add_eqv d (RatVal.mulInt (x / d) (σ i)) (lhsRat σ (divV d xs) (i + 1))
      have hhead : (RatVal.mulInt d (RatVal.mulInt (x / d) (σ i))).eqv (RatVal.mulInt x (σ i)) := by
        have hstep := RatVal.mulInt_mulInt_eqv d (x / d) (σ i)
        rwa [Int.mul_ediv_cancel' hx] at hstep
      exact RatVal.eqv_trans hmul (RatVal.add_eqv hhead ih)

theorem lhsRat_zero (σ : Nat → RatVal) :
    ∀ (xs : List Int) (i : Nat), (∀ c ∈ xs, c = 0) →
      (lhsRat σ xs i).eqv (RatVal.ofInt 0)
  | [], _, _ => RatVal.eqv_refl _
  | x :: xs, i, h => by
      have hx : x = 0 := h x (List.mem_cons_self ..)
      have ih := lhsRat_zero σ xs (i + 1) (fun c hc => h c (List.mem_cons_of_mem _ hc))
      simp only [lhsRat, hx]
      have h1 := RatVal.add_eqv (RatVal.mulInt_zero_eqv (σ i)) ih
      exact RatVal.eqv_trans h1 (RatVal.add_zero_left_eqv (RatVal.ofInt 0))

theorem allNonzeroInt_divV (p : Problem) (d : Int) :
    ∀ (xs : List Int) (i : Nat), allNonzeroInt p xs i = true → allNonzeroInt p (divV d xs) i = true
  | [], _, _ => rfl
  | x :: xs, i, h => by
      simp only [allNonzeroInt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      simp only [divV, List.map_cons, allNonzeroInt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      refine ⟨?_, allNonzeroInt_divV p d xs (i + 1) h.2⟩
      rcases h.1 with rfl | hdom
      · left; simp
      · right; exact hdom

/-- An assignment `σ` is admissible for `p` iff every `VarDomain.int` variable takes an integer value. -/
def Admissible (p : Problem) (σ : Nat → RatVal) : Prop :=
  ∀ i, domainOf p i = .int → (σ i).IsInt

theorem lhsRat_int_of_allNonzeroInt (p : Problem) (σ : Nat → RatVal) (hadm : Admissible p σ) :
    ∀ (xs : List Int) (i : Nat), allNonzeroInt p xs i = true → (lhsRat σ xs i).IsInt
  | [], _, _ => ⟨0, RatVal.eqv_refl _⟩
  | c :: cs, i, h => by
      simp only [allNonzeroInt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨m, hm⟩ := lhsRat_int_of_allNonzeroInt p σ hadm cs (i + 1) h.2
      simp only [lhsRat]
      rcases h.1 with rfl | hdom
      · refine ⟨m, ?_⟩
        have h1 := RatVal.add_eqv (RatVal.mulInt_zero_eqv (σ i)) hm
        exact RatVal.eqv_trans h1 (RatVal.add_zero_left_eqv (RatVal.ofInt m))
      · obtain ⟨z, hz⟩ := hadm i hdom
        refine ⟨c * z + m, ?_⟩
        have hhead := RatVal.eqv_trans (RatVal.mulInt_eqv c hz) (RatVal.ofInt_mul_eqv c z)
        have hsum := RatVal.add_eqv hhead hm
        exact RatVal.eqv_trans hsum (RatVal.ofInt_add_eqv (c * z) m)

/-! ## Per-opcode soundness over mixed `Int`/`Rat` -/

/-- Assignment `σ` satisfies every premise of `p`. -/
def SatPremisesRat (σ : Nat → RatVal) (p : Problem) : Prop :=
  ∀ r ∈ p.premises, r.HoldsRat σ

/-- Assignment `σ` violates the goal of `p` (vacuous when there is no goal). -/
def ViolatesGoalRat (σ : Nat → RatVal) (p : Problem) : Prop :=
  ∀ g, p.goal = some g → ¬ g.HoldsRat σ

theorem negateGoal_holdsRat (p : Problem) (σ : Nat → RatVal) (hadm : Admissible p σ)
    (g r : Row) (hneg : ¬ g.HoldsRat σ) (hstep : negateGoal p g = some r) : r.HoldsRat σ := by
  unfold negateGoal at hstep
  split at hstep
  · rename_i hint
    cases hstep
    obtain ⟨m, hm⟩ := lhsRat_int_of_allNonzeroInt p σ hadm g.coeffs 0 hint
    have hgt : ¬ (m ≤ g.bound) := by
      intro hle
      apply hneg
      unfold Row.HoldsRat
      exact (RatVal.le_iff_of_eqv hm (RatVal.eqv_refl _)).mpr ((RatVal.ofInt_le_iff m g.bound).mpr hle)
    have hneg_le : -m ≤ -(g.bound + 1) := by omega
    unfold Row.HoldsRat
    have hscaled : (lhsRat σ (scaleV (-1) g.coeffs) 0).eqv (RatVal.ofInt (-m)) := by
      have h1 := lhsRat_scaleV σ (-1) g.coeffs 0
      have h2 := RatVal.mulInt_eqv (-1) hm
      have h3 := RatVal.ofInt_mul_eqv (-1) m
      have h4 : (-1 : Int) * m = -m := by omega
      rw [h4] at h3
      exact RatVal.eqv_trans (RatVal.eqv_trans h1 h2) h3
    exact (RatVal.le_iff_of_eqv hscaled (RatVal.eqv_refl _)).mpr
      ((RatVal.ofInt_le_iff (-m) (-(g.bound + 1))).mpr hneg_le)
  · cases hstep

theorem combine_holdsRat (σ : Nat → RatVal) (w1 w2 : Int) (a b : Row)
    (h1 : 0 < w1) (h2 : 0 < w2) (ha : a.HoldsRat σ) (hb : b.HoldsRat σ) :
    (combineRows w1 a w2 b).HoldsRat σ := by
  unfold Row.HoldsRat at ha hb ⊢
  unfold combineRows
  have ha' := RatVal.mulInt_le_of_pos h1 ha
  have hb' := RatVal.mulInt_le_of_pos h2 hb
  have hsum := RatVal.add_le_add ha' hb'
  have hL : (lhsRat σ (addV (scaleV w1 a.coeffs) (scaleV w2 b.coeffs)) 0).eqv
      (RatVal.add (RatVal.mulInt w1 (lhsRat σ a.coeffs 0)) (RatVal.mulInt w2 (lhsRat σ b.coeffs 0))) :=
    RatVal.eqv_trans (lhsRat_addV σ _ _ 0)
      (RatVal.add_eqv (lhsRat_scaleV σ w1 a.coeffs 0) (lhsRat_scaleV σ w2 b.coeffs 0))
  have hR : (RatVal.add (RatVal.mulInt w1 (RatVal.ofInt a.bound))
      (RatVal.mulInt w2 (RatVal.ofInt b.bound))).eqv (RatVal.ofInt (w1 * a.bound + w2 * b.bound)) :=
    RatVal.eqv_trans (RatVal.add_eqv (RatVal.ofInt_mul_eqv w1 a.bound) (RatVal.ofInt_mul_eqv w2 b.bound))
      (RatVal.ofInt_add_eqv (w1 * a.bound) (w2 * b.bound))
  exact (RatVal.le_iff_of_eqv hL (RatVal.eqv_symm hR)).mpr hsum

theorem tighten_holdsRat (p : Problem) (σ : Nat → RatVal) (hadm : Admissible p σ)
    (d : Int) (s r : Row) (ht : tighten p d s = some r) (hs : s.HoldsRat σ) : r.HoldsRat σ := by
  unfold tighten at ht
  split at ht
  · rename_i hcond
    obtain ⟨hd, hint, hall⟩ := hcond
    cases ht
    have hdvd : ∀ c ∈ s.coeffs, d ∣ c := by
      intro c hc
      have hmod := List.all_eq_true.mp hall c hc
      exact Int.dvd_of_emod_eq_zero (by simpa using hmod)
    have hdiv_int := allNonzeroInt_divV p d s.coeffs 0 hint
    obtain ⟨q, hq⟩ := lhsRat_int_of_allNonzeroInt p σ hadm (divV d s.coeffs) 0 hdiv_int
    have hmul_eqv : (lhsRat σ s.coeffs 0).eqv (RatVal.ofInt (d * q)) := by
      have h1 := RatVal.eqv_symm (lhsRat_divV σ d s.coeffs 0 hdvd)
      have h2 := RatVal.mulInt_eqv d hq
      have h3 := RatVal.ofInt_mul_eqv d q
      exact RatVal.eqv_trans (RatVal.eqv_trans h1 h2) h3
    have hle_dq : d * q ≤ s.bound := by
      unfold Row.HoldsRat at hs
      exact (RatVal.ofInt_le_iff (d * q) s.bound).mp
        ((RatVal.le_iff_of_eqv hmul_eqv (RatVal.eqv_refl _)).mp hs)
    have hq_le : q ≤ s.bound / d := by
      rw [Int.le_ediv_iff_mul_le hd, Int.mul_comm]
      exact hle_dq
    unfold Row.HoldsRat
    exact (RatVal.le_iff_of_eqv hq (RatVal.eqv_refl _)).mpr
      ((RatVal.ofInt_le_iff q (s.bound / d)).mpr hq_le)
  · cases ht

theorem finishCombine_holdsRat (p : Problem) (σ : Nat → RatVal) (hadm : Admissible p σ)
    (s r : Row) (dv : Option Int) (hf : finishCombine p s dv = some r) (hs : s.HoldsRat σ) :
    r.HoldsRat σ := by
  cases dv with
  | none =>
      simp only [finishCombine, Option.some.injEq] at hf
      exact hf ▸ hs
  | some d => exact tighten_holdsRat p σ hadm d s r hf hs

theorem runStep_holdsRat (p : Problem) (σ : Nat → RatVal) (hadm : Admissible p σ)
    (rows : List Row) (s : Step) (r : Row)
    (hp : SatPremisesRat σ p) (hg : ViolatesGoalRat σ p) (hrows : ∀ x ∈ rows, x.HoldsRat σ)
    (hrun : runStep p rows s = some r) : r.HoldsRat σ := by
  cases s with
  | premise id =>
      exact hp r (List.mem_of_getElem? hrun)
  | negGoal =>
      simp only [runStep, Option.bind_eq_some_iff] at hrun
      obtain ⟨g, hgoal, hneg⟩ := hrun
      exact negateGoal_holdsRat p σ hadm g r (hg g hgoal) hneg
  | combine w1 r1 w2 r2 dv =>
      simp only [runStep] at hrun
      split at hrun
      · rename_i hw
        split at hrun
        · rename_i a b ha hb
          exact finishCombine_holdsRat p σ hadm _ r dv hrun
            (combine_holdsRat σ w1 w2 a b hw.1 hw.2
              (hrows a (List.mem_of_getElem? ha)) (hrows b (List.mem_of_getElem? hb)))
        · cases hrun
      · cases hrun

theorem replay_holdsRat (p : Problem) (σ : Nat → RatVal) (hadm : Admissible p σ)
    (hp : SatPremisesRat σ p) (hg : ViolatesGoalRat σ p) :
    ∀ (ss : List Step) (rows out : List Row),
      (∀ x ∈ rows, x.HoldsRat σ) → replay p ss rows = some out → ∀ x ∈ out, x.HoldsRat σ
  | [], rows, out, hrows, h => by
      simp only [replay, Option.some.injEq] at h
      exact h ▸ hrows
  | s :: ss, rows, out, hrows, h => by
      simp only [replay, Option.bind_eq_some_iff] at h
      obtain ⟨r, hr, hrest⟩ := h
      have hnew : r.HoldsRat σ := runStep_holdsRat p σ hadm rows s r hp hg hrows hr
      refine replay_holdsRat p σ hadm hp hg ss (rows ++ [r]) out ?_ hrest
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hrows x hx
      · simp only [List.mem_singleton] at hx
        exact hx ▸ hnew

/-! ## Main soundness theorems (mixed `Int`/`Rat` and pure-`Int` corollary) -/

/-- **Mixed `Int`/`Rat` Soundness.** If `verifyCert` accepts, no admissible
rational assignment (sending every `VarDomain.int` variable to an exact integer)
satisfies all premises while violating the goal. -/
theorem sound_farkas_cert (p : Problem) (cert : List Step) (hv : verifyCert p cert = true) :
    ¬ ∃ σ : Nat → RatVal, Admissible p σ ∧ SatPremisesRat σ p ∧ ViolatesGoalRat σ p := by
  intro ⟨σ, hadm, hp, hg⟩
  unfold verifyCert at hv
  split at hv
  · rename_i rows hrep
    split at hv
    · rename_i r hlast
      have hall := replay_holdsRat p σ hadm hp hg cert [] rows (by simp) hrep
      have hr : r.HoldsRat σ := hall r (List.mem_of_getLast? hlast)
      simp only [isContradiction, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hz, hneg⟩ := hv
      have hzero : ∀ c ∈ r.coeffs, c = 0 := by
        intro c hc
        simpa using List.all_eq_true.mp hz c hc
      have h0 : (lhsRat σ r.coeffs 0).eqv (RatVal.ofInt 0) := lhsRat_zero σ r.coeffs 0 hzero
      unfold Row.HoldsRat at hr
      have hle : (0 : Int) ≤ r.bound :=
        (RatVal.ofInt_le_iff 0 r.bound).mp ((RatVal.le_iff_of_eqv h0 (RatVal.eqv_refl _)).mp hr)
      omega
    · cases hv
  · cases hv

/-- Problems without a goal: acceptance proves the premises infeasible over
all admissible mixed `Int`/`Rat` assignments. -/
theorem sound_infeasible (domains : List VarDomain) (premises : List Row) (cert : List Step)
    (hv : verifyCert ⟨domains, premises, none⟩ cert = true) :
    ¬ ∃ σ : Nat → RatVal, Admissible ⟨domains, premises, none⟩ σ ∧
      ∀ r ∈ premises, r.HoldsRat σ := by
  intro ⟨σ, hadm, hp⟩
  exact sound_farkas_cert ⟨domains, premises, none⟩ cert hv
    ⟨σ, hadm, hp, fun _ h => by cases h⟩

theorem lhsRat_ofInt_eqv (σ : Nat → Int) :
    ∀ (xs : List Int) (i : Nat),
      (lhsRat (fun k => RatVal.ofInt (σ k)) xs i).eqv (RatVal.ofInt (lhs σ xs i))
  | [], _ => RatVal.eqv_refl _
  | c :: cs, i => by
      simp only [lhsRat, lhs]
      have h1 := RatVal.add_eqv (RatVal.ofInt_mul_eqv c (σ i)) (lhsRat_ofInt_eqv σ cs (i + 1))
      exact RatVal.eqv_trans h1 (RatVal.ofInt_add_eqv (c * σ i) (lhs σ cs (i + 1)))

theorem holds_iff_holdsRat_ofInt (σ : Nat → Int) (r : Row) :
    r.Holds σ ↔ r.HoldsRat (fun k => RatVal.ofInt (σ k)) := by
  unfold Row.Holds Row.HoldsRat
  rw [RatVal.le_iff_of_eqv (lhsRat_ofInt_eqv σ r.coeffs 0) (RatVal.eqv_refl _), RatVal.ofInt_le_iff]

/-- Pure-integer corollary: acceptance also rules out all integer solutions. -/
theorem sound_farkas_cert_int (p : Problem) (cert : List Step) (hv : verifyCert p cert = true) :
    ¬ ∃ σ : Nat → Int, (∀ r ∈ p.premises, r.Holds σ) ∧ (∀ g, p.goal = some g → ¬ g.Holds σ) := by
  intro ⟨σ, hp, hg⟩
  refine sound_farkas_cert p cert hv ⟨fun k => RatVal.ofInt (σ k), ?_, ?_, ?_⟩
  · intro i _
    exact ⟨σ i, RatVal.eqv_refl _⟩
  · intro r hr
    exact (holds_iff_holdsRat_ofInt σ r).mp (hp r hr)
  · intro g hgoal hholds
    exact hg g hgoal ((holds_iff_holdsRat_ofInt σ g).mpr hholds)

/-! ## Axiom audit -/

/-- info: 'ZedVerify.sound_farkas_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound_farkas_cert

/-- info: 'ZedVerify.sound_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound_infeasible

/-- info: 'ZedVerify.sound_farkas_cert_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound_farkas_cert_int

/-! ## Conformance vectors

Mirrored verbatim by `crates/zed-verify/tests/lean_conformance.rs`; the Rust
replayer must return the same accept/reject verdict for every vector. -/

/-- V1: difference cycle `x0 - x1 ≤ 2`, `x1 - x2 ≤ -1`, `x2 - x0 ≤ -2`. -/
def v1 : Problem :=
  ⟨[.int, .int, .int], [⟨[1, -1, 0], 2⟩, ⟨[0, 1, -1], -1⟩, ⟨[-1, 0, 1], -2⟩], none⟩
def v1cert : List Step :=
  [.premise 0, .premise 1, .combine 1 0 1 1 none, .premise 2, .combine 1 2 1 3 none]
#guard verifyCert v1 v1cert = true

/-- V2: UTVPI parity `2·x0 ≤ 1`, `-2·x0 ≤ -1` refuted by GCD-2 floor tightening. -/
def v2 : Problem := ⟨[.int], [⟨[2], 1⟩, ⟨[-2], -1⟩], none⟩
def v2cert : List Step :=
  [.premise 0, .combine 1 0 1 0 (some 4), .premise 1, .combine 1 2 1 2 (some 4),
   .combine 1 1 1 3 none]
#guard verifyCert v2 v2cert = true

/-- V3: goal entailment `x0 ≤ 3, x1 ≤ 4 ⊢ x0 + x1 ≤ 7` via `NegatedGoal`. -/
def v3 : Problem := ⟨[.int, .int], [⟨[1, 0], 3⟩, ⟨[0, 1], 4⟩], some ⟨[1, 1], 7⟩⟩
def v3cert : List Step :=
  [.premise 0, .premise 1, .combine 1 0 1 1 none, .negGoal, .combine 1 2 1 3 none]
#guard verifyCert v3 v3cert = true

/-- V4 (reject): `0 ≤ 0` is not a contradiction. -/
def v4 : Problem := ⟨[.int], [⟨[1], 0⟩, ⟨[-1], 0⟩], none⟩
def v4cert : List Step := [.premise 0, .premise 1, .combine 1 0 1 1 none]
#guard verifyCert v4 v4cert = false

/-- V5 (reject): non-positive (zero) combination weight. -/
def v5cert : List Step := [.premise 0, .premise 1, .combine 0 0 1 1 none]
#guard verifyCert v1 v5cert = false

/-- V6 (reject): forged cut whose divisor does not divide every coefficient. -/
def v6 : Problem := ⟨[.int, .int], [⟨[3, 2], 1⟩], none⟩
def v6cert : List Step := [.premise 0, .combine 1 0 1 0 (some 4)]
#guard verifyCert v6 v6cert = false

/-- V7 (reject): forward reference to a not-yet-derived row. -/
def v7cert : List Step := [.premise 0, .combine 1 0 1 1 none, .premise 1]
#guard verifyCert v1 v7cert = false

/-- V8 (reject): out-of-range premise index. -/
def v8cert : List Step := [.premise 9]
#guard verifyCert v1 v8cert = false

/-- V9 (accept): pure rational Farkas refutation (no tightening, no integer goal negation). -/
def v9 : Problem := ⟨[.rat, .rat], [⟨[2, -2], 1⟩, ⟨[-2, 2], -2⟩], none⟩
def v9cert : List Step := [.premise 0, .premise 1, .combine 1 0 1 1 none]
#guard verifyCert v9 v9cert = true

/-- V10 (accept): mixed `Int`/`Rat` — rational variable cancels to 0 before Gomory–Chvátal cut. -/
def v10 : Problem := ⟨[.int, .rat], [⟨[2, 1], 1⟩, ⟨[0, -1], 0⟩, ⟨[-2, 0], -1⟩], none⟩
def v10cert : List Step :=
  [.premise 0, .premise 1, .combine 1 0 1 1 none,
   .combine 1 2 1 2 (some 4),
   .premise 2, .combine 1 4 1 4 (some 4),
   .combine 1 3 1 5 none]
#guard verifyCert v10 v10cert = true

/-- V11 (reject): `CutOnRationalVar` — Gomory–Chvátal cut over rational variable `x0`. -/
def v11 : Problem := ⟨[.rat], [⟨[2], 1⟩, ⟨[-2], -1⟩], none⟩
def v11cert : List Step :=
  [.premise 0, .combine 1 0 1 0 (some 4), .premise 1, .combine 1 2 1 2 (some 4),
   .combine 1 1 1 3 none]
#guard verifyCert v11 v11cert = false

/-- V12 (reject): `NonIntegerGoal` — `NegatedGoal` over a goal mentioning rational variable `x1`. -/
def v12 : Problem := ⟨[.int, .rat], [⟨[1, 1], 3⟩], some ⟨[1, 1], 3⟩⟩
def v12cert : List Step := [.premise 0, .negGoal, .combine 1 0 1 1 none]
#guard verifyCert v12 v12cert = false

/-!
## Unified Algebraic DDG `TraceOrderCert` Soundness (`R5-03/ddg-trace-cert`)

Machine-checked soundness proof for the tiny-TCB `TraceOrderCert` verifier
across all three DDG stratification tiers (`design/01-01`, `design/03-01`,
`design/03-04`, `design/03-05`, `design/06-04`):

1. **Tier 1 & Tier 2 (`VersionRank`, exact snapshot reads, disjoint writes):**
   Lexicographic `(epoch, step)` strict precedence eliminates all finite cycles;
   every versioned read targets a committed snapshot (`verEpoch ≤ dstEpoch` and
   `srcEpoch = verEpoch`); strictly ascending partition keys are pairwise distinct.
2. **Tier 3A (`HyperplaneWitness`):** Exact integer dot product `n · d_k ≥ 1`
   on every dependence vector guarantees every non-empty dependence path has
   strictly positive net progress (`n · Σ d_k ≥ 1`), ruling out zero-displacement
   dependence cycles in the `d`-D iteration space.
3. **Tier 3B (`RecSccCert`):** Strict natural-number rank decrease across every
   recursive SCC edge rules out both finite recursive cycles and infinite descent.
4. **Tier 3C (`ScopedStreamCert`):** Top-down scope-peeling topological orders
   guarantee every non-empty closed stream walk `C` advances at or outside its
   outermost active wave scope `m(C)` (`Δ(C) > 0`), ruling out both zero-delay
   cycles and cross-scope cycles whose only delay is erased upon `LeaveScope`.
-/

/-- Lexicographic `(epoch, step)` version rank matching `zed_zir::VersionRank`. -/
structure VersionRank where
  epoch : Nat
  step  : Nat
  deriving DecidableEq, Repr

/-- Strict lexicographic order `a < b` on `VersionRank`. -/
def VersionRank.lt (a b : VersionRank) : Prop :=
  a.epoch < b.epoch ∨ (a.epoch = b.epoch ∧ a.step < b.step)

/-- Executable boolean strict lexicographic check matching `check_version_rank_order`. -/
def VersionRank.ltBool (a b : VersionRank) : Bool :=
  decide (a.epoch < b.epoch) || (decide (a.epoch = b.epoch) && decide (a.step < b.step))

theorem VersionRank.ltBool_eq_true_iff (a b : VersionRank) :
    a.ltBool b = true ↔ a.lt b := by
  unfold VersionRank.ltBool VersionRank.lt
  simp [Bool.or_eq_true, Bool.and_eq_true]

theorem VersionRank.lt_irrefl (a : VersionRank) : ¬ a.lt a := by
  intro h
  rcases h with hlt | ⟨_, hlt⟩
  · exact Nat.lt_irrefl _ hlt
  · exact Nat.lt_irrefl _ hlt

theorem VersionRank.lt_trans {a b c : VersionRank} (hab : a.lt b) (hbc : b.lt c) : a.lt c := by
  rcases hab with h1 | ⟨he1, hs1⟩
  · rcases hbc with h2 | ⟨he2, _⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
  · rcases hbc with h2 | ⟨he2, hs2⟩
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, Nat.lt_trans hs1 hs2⟩

/-- Directed DDG dependency edge `src -> dst` in Tier 1 / Tier 2. -/
structure RankedDdgEdge where
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr

/-- Checks that every ranked DDG edge has explicitly present `VersionRank` endpoints
    and strictly advances `VersionRank` (rejecting unranked sources/targets fail-closed). -/
def verifyRankEdges (ranks : List VersionRank) (edges : List RankedDdgEdge) : Bool :=
  edges.all fun e =>
    match ranks[e.src]?, ranks[e.dst]? with
    | some rs, some rd => rs.ltBool rd
    | _,       _       => false

/-- Non-empty directed walk in `edges` from `u` to `v`. -/
inductive IsRankedWalk (edges : List RankedDdgEdge) : Nat → Nat → List RankedDdgEdge → Prop where
  | single {e : RankedDdgEdge} :
      e ∈ edges → IsRankedWalk edges e.src e.dst [e]
  | cons {e : RankedDdgEdge} {v : Nat} {rest : List RankedDdgEdge} :
      e ∈ edges → IsRankedWalk edges e.dst v rest → IsRankedWalk edges e.src v (e :: rest)

theorem ranked_edge_strict (ranks : List VersionRank) (edges : List RankedDdgEdge)
    (hOk : verifyRankEdges ranks edges = true) {e : RankedDdgEdge} (he : e ∈ edges) :
    ∃ rs rd, ranks[e.src]? = some rs ∧ ranks[e.dst]? = some rd ∧ rs.lt rd := by
  have hb := (List.all_eq_true.mp hOk) e he
  cases hSrc : ranks[e.src]? with
  | none => simp [hSrc] at hb
  | some rs =>
      cases hDst : ranks[e.dst]? with
      | none => simp [hSrc, hDst] at hb
      | some rd =>
          simp only [hSrc, hDst] at hb
          exact ⟨rs, rd, rfl, rfl, (VersionRank.ltBool_eq_true_iff rs rd).mp hb⟩

theorem ranked_walk_strict (ranks : List VersionRank) (edges : List RankedDdgEdge)
    (hOk : verifyRankEdges ranks edges = true) :
    ∀ {u v w}, IsRankedWalk edges u v w →
      ∃ ru rv, ranks[u]? = some ru ∧ ranks[v]? = some rv ∧ ru.lt rv := by
  intro u v w hw
  induction hw with
  | single he => exact ranked_edge_strict ranks edges hOk he
  | cons he _ ih =>
      rcases ranked_edge_strict ranks edges hOk he with ⟨rs, rd, hSrc, hDst, hLt⟩
      rcases ih with ⟨rm, rv, hMid, hEnd, hTail⟩
      rw [hDst] at hMid
      cases hMid
      exact ⟨rs, rv, hSrc, hEnd, VersionRank.lt_trans hLt hTail⟩

/-- Tier 1 & Tier 2 acyclicity: no non-empty closed walk exists under verified `VersionRank`s. -/
theorem no_ranked_ddg_cycle (ranks : List VersionRank) (edges : List RankedDdgEdge)
    (hOk : verifyRankEdges ranks edges = true) (u : Nat) (w : List RankedDdgEdge)
    (hw : IsRankedWalk edges u u w) : False := by
  rcases ranked_walk_strict ranks edges hOk hw with ⟨ru, ru', h1, h2, hLt⟩
  rw [h1] at h2
  cases h2
  exact VersionRank.lt_irrefl ru hLt

/-- Tier-2 versioned snapshot read obligation bound directly to SSA value indices. -/
structure VersionedReadObs where
  src      : Nat
  dst      : Nat
  verEpoch : Nat
  deriving DecidableEq, Repr

/-- Executable check for one Tier-2 versioned read: BOTH `src` and `dst` MUST be ranked,
    `verEpoch ≤ dst.epoch`, `src.epoch = verEpoch`, and `src` strictly precedes `dst`. -/
def verifyVersionedRead (ranks : List VersionRank) (r : VersionedReadObs) : Bool :=
  match ranks[r.src]?, ranks[r.dst]? with
  | some rs, some rd =>
      decide (r.verEpoch ≤ rd.epoch) &&
      decide (rs.epoch = r.verEpoch) &&
      rs.ltBool rd
  | _, _ => false

/-- Strictly ascending partition-key sequence with at least 2 distinct keys. -/
def isStrictlyAscendingAux : List Nat → Bool
  | []           => true
  | [_]          => true
  | a :: b :: xs => decide (a < b) && isStrictlyAscendingAux (b :: xs)

/-- Checks a Tier-2 disjoint-write partition key witness (`len ≥ 2` and strictly ascending). -/
def verifyDisjointKeys (ks : List Nat) : Bool :=
  decide (2 ≤ ks.length) && isStrictlyAscendingAux ks

theorem strictly_ascending_aux_lt : ∀ (ks : List Nat), isStrictlyAscendingAux ks = true →
    ∀ (i j : Nat) (hij : i < j) (hj : j < ks.length),
    ks[i]'(Nat.lt_trans hij hj) < ks[j]'hj
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | [_], _, i, j, hij, hj => by
      simp only [List.length_singleton] at hj
      omega
  | a :: b :: rest, h, i, j, hij, hj => by
      simp only [isStrictlyAscendingAux, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hab, hrest⟩
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd hij (Nat.lt_irrefl 0)
          | succ j' =>
              cases j' with
              | zero => exact hab
              | succ j'' =>
                  have hlt := strictly_ascending_aux_lt (b :: rest) hrest 0 (j'' + 1)
                    (Nat.zero_lt_succ j'') (Nat.lt_of_succ_lt_succ hj)
                  exact Nat.lt_trans hab hlt
      | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
              exact strictly_ascending_aux_lt (b :: rest) hrest i' j'
                (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

/-- Tier-2 disjoint-write safety: distinct indices carry strictly distinct partition keys. -/
theorem disjoint_keys_pairwise_ne (ks : List Nat) (hOk : verifyDisjointKeys ks = true)
    (i j : Nat) (hi : i < ks.length) (hj : j < ks.length) (hne : i ≠ j) :
    ks[i]'hi ≠ ks[j]'hj := by
  simp only [verifyDisjointKeys, Bool.and_eq_true, decide_eq_true_eq] at hOk
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.ne_of_lt (strictly_ascending_aux_lt ks hOk.2 i j hlt hj)
  · exact Nat.ne_of_gt (strictly_ascending_aux_lt ks hOk.2 j i hgt hi)

/-- Exact integer dot product matching `i128` dot products in `trace_order_tier3.rs`. -/
def dotInt : List Int → List Int → Int
  | [],      _       => 0
  | _,       []      => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

/-- Componentwise vector addition on `List Int`. -/
def addVec : List Int → List Int → List Int
  | [],      _       => []
  | _,       []      => []
  | x :: xs, y :: ys => (x + y) :: addVec xs ys

/-- Zero displacement vector of dimension `dim`. -/
def zeroVec (dim : Nat) : List Int := List.replicate dim 0

/-- Net dependence displacement vector along a finite path `ds`. -/
def sumVec (dim : Nat) : List (List Int) → List Int
  | []      => zeroVec dim
  | d :: ds => addVec d (sumVec dim ds)

theorem dotInt_zeroVec : ∀ (n : List Int), dotInt n (zeroVec n.length) = 0
  | []      => rfl
  | x :: xs => by
      simp only [zeroVec, List.length_cons, List.replicate_succ, dotInt, Int.mul_zero, Int.zero_add]
      exact dotInt_zeroVec xs

theorem addVec_length : ∀ (u v : List Int), u.length = v.length →
    (addVec u v).length = u.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
      simp only [List.length_cons] at h ⊢
      exact congrArg Nat.succ (addVec_length xs ys (Nat.succ.inj h))

theorem sumVec_length (dim : Nat) : ∀ (ds : List (List Int)),
    (∀ d ∈ ds, d.length = dim) → (sumVec dim ds).length = dim
  | [], _ => List.length_replicate
  | d :: ds, h => by
      have hd : d.length = dim := h d (List.Mem.head _)
      have hds : (sumVec dim ds).length = dim :=
        sumVec_length dim ds (fun x hx => h x (List.Mem.tail _ hx))
      have heq : d.length = (sumVec dim ds).length := hd.trans hds.symm
      exact (addVec_length d (sumVec dim ds) heq).trans hd

theorem dotInt_addVec : ∀ (n u v : List Int),
    u.length = n.length → v.length = n.length →
    dotInt n (addVec u v) = dotInt n u + dotInt n v
  | [], [], [], _, _ => rfl
  | x :: xs, a :: as, b :: bs, hu, hv => by
      simp only [List.length_cons] at hu hv
      have ih := dotInt_addVec xs as bs (Nat.succ.inj hu) (Nat.succ.inj hv)
      simp only [addVec, dotInt, ih]
      have hdist : x * (a + b) = x * a + x * b := Int.mul_add x a b
      omega

/-- Tier-3A generalized `d`-D hyperplane wavefront schedule witness. -/
structure HyperplaneSchedule where
  normal : List Int
  deps   : List (List Int)
  deriving DecidableEq, Repr

/-- Executable hyperplane wavefront verifier matching `verify_single_hyperplane`. -/
def verifyHyperplane (hp : HyperplaneSchedule) : Bool :=
  decide (0 < hp.normal.length) &&
  decide (!hp.deps.isEmpty) &&
  hp.deps.all fun d => decide (d.length = hp.normal.length) && decide (1 ≤ dotInt hp.normal d)

theorem dotInt_sumVec_ge_len (n : List Int) : ∀ (ds : List (List Int)),
    (∀ d ∈ ds, d.length = n.length ∧ 1 ≤ dotInt n d) →
    (ds.length : Int) ≤ dotInt n (sumVec n.length ds)
  | [], _ => by
      simp [sumVec, dotInt_zeroVec]
  | d :: ds, h => by
      have hd := h d (List.Mem.head _)
      have htail : ∀ x ∈ ds, x.length = n.length ∧ 1 ≤ dotInt n x :=
        fun x hx => h x (List.Mem.tail _ hx)
      have ih := dotInt_sumVec_ge_len n ds htail
      have hsumLen : (sumVec n.length ds).length = n.length :=
        sumVec_length n.length ds (fun x hx => (htail x hx).1)
      have hlin := dotInt_addVec n d (sumVec n.length ds) hd.1 hsumLen
      simp only [sumVec, List.length_cons]
      omega

/-- Tier-3A wavefront progress: every non-empty dependence path has strictly positive
    projection `n · Σ d_k ≥ 1` and therefore non-zero net displacement. -/
theorem hyperplane_path_positive (hp : HyperplaneSchedule) (hOk : verifyHyperplane hp = true)
    (ds : List (List Int)) (hne : ds ≠ []) (hmem : ∀ d ∈ ds, d ∈ hp.deps) :
    1 ≤ dotInt hp.normal (sumVec hp.normal.length ds) ∧
    sumVec hp.normal.length ds ≠ zeroVec hp.normal.length := by
  simp only [verifyHyperplane, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hOk
  have hall : ∀ d ∈ ds, d.length = hp.normal.length ∧ 1 ≤ dotInt hp.normal d := by
    intro d hd
    have h := hOk.2 d (hmem d hd)
    exact h
  have hge := dotInt_sumVec_ge_len hp.normal ds hall
  have hlenPos : 1 ≤ (ds.length : Int) := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons _ _ => simp; omega
  have hpos : 1 ≤ dotInt hp.normal (sumVec hp.normal.length ds) := Int.le_trans hlenPos hge
  refine ⟨hpos, ?_⟩
  intro hzero
  rw [hzero, dotInt_zeroVec] at hpos
  omega

/-- Tier-3B recursive SCC call edge `caller -> callee`. -/
structure RecCallEdge where
  caller : Nat
  callee : Nat
  deriving DecidableEq, Repr

/-- Tier-3B recursive SCC rank certificate (`rank[callee] < rank[caller]`). -/
structure RecSccCert where
  rankOf : List Nat
  edges  : List RecCallEdge
  deriving DecidableEq, Repr

/-- Total lookup of a node's natural-number termination rank. -/
def getNatRank (ranks : List Nat) (u : Nat) : Nat :=
  match ranks[u]? with
  | some r => r
  | none   => 0

/-- Executable recursive SCC strict-descent verifier. -/
def verifyRecScc (rc : RecSccCert) : Bool :=
  rc.edges.all fun e => decide (getNatRank rc.rankOf e.callee < getNatRank rc.rankOf e.caller)

/-- Non-empty directed call walk in a recursive SCC. -/
inductive IsRecWalk (edges : List RecCallEdge) : Nat → Nat → List RecCallEdge → Prop where
  | single {e : RecCallEdge} :
      e ∈ edges → IsRecWalk edges e.caller e.callee [e]
  | cons {e : RecCallEdge} {v : Nat} {rest : List RecCallEdge} :
      e ∈ edges → IsRecWalk edges e.callee v rest → IsRecWalk edges e.caller v (e :: rest)

theorem rec_walk_strict_drop (rc : RecSccCert) (hOk : verifyRecScc rc = true) :
    ∀ {u v w}, IsRecWalk rc.edges u v w →
      getNatRank rc.rankOf v < getNatRank rc.rankOf u := by
  have hEdge : ∀ e ∈ rc.edges, getNatRank rc.rankOf e.callee < getNatRank rc.rankOf e.caller := by
    intro e he
    have hb := (List.all_eq_true.mp hOk) e he
    exact of_decide_eq_true hb
  intro u v w hw
  induction hw with
  | single he => exact hEdge _ he
  | cons he _ ih => exact Nat.lt_trans ih (hEdge _ he)

/-- Tier-3B recursive acyclicity: no non-empty closed recursive call walk exists. -/
theorem no_rec_scc_cycle (rc : RecSccCert) (hOk : verifyRecScc rc = true)
    (u : Nat) (w : List RecCallEdge) (hw : IsRecWalk rc.edges u u w) : False :=
  Nat.lt_irrefl _ (rec_walk_strict_drop rc hOk hw)

/-- Tier-3B well-foundedness of the induced recursive descent order (no infinite call chain). -/
theorem rec_rank_well_founded (ranks : List Nat) :
    WellFounded (fun v u => getNatRank ranks v < getNatRank ranks u) :=
  InvImage.wf (getNatRank ranks) Nat.lt_wfRel.wf

/-- Exact stage-edge transition kind in a scoped `StreamPlan`, matching
    `stream_ir_validate.rs` and `trace_order_stream.rs` 1-to-1. -/
inductive StreamEdgeKind where
  | sameScope
  | enterScope
  | leaveScope
  deriving DecidableEq, Repr

/-- Tier-3C scoped stream edge with explicit transition kind, wave-scope depths,
    and optional positive delay/feedback scope. -/
structure ScopedStreamEdge where
  src      : Nat
  dst      : Nat
  kind     : StreamEdgeKind
  srcScope : Nat
  dstScope : Nat
  delayAt  : Option Nat
  deriving DecidableEq, Repr

/-- Returns `true` iff `e` survives peeling at wave scope level `k`.
    Delays at inner scopes `s > k` are erased on `LeaveScope` and therefore survive! -/
def edgeSurvivesLevel (k : Nat) (e : ScopedStreamEdge) : Bool :=
  match e.delayAt with
  | some s => decide (k < s)
  | none   => true

/-- Tier-3C top-down scope-peeling certificate for a scoped cyclic `StreamPlan`. -/
structure ScopedStreamCert where
  maxScope   : Nat
  edges      : List ScopedStreamEdge
  layerRanks : List (List Nat)
  deriving DecidableEq, Repr

/-- Total lookup of topological rank for node `u` at scope peeling level `k`. -/
def getLayerRank (layerRanks : List (List Nat)) (k u : Nat) : Nat :=
  match layerRanks[k]? with
  | some tbl => getNatRank tbl u
  | none     => 0

/-- Checks all edges at one peeling scope level `k` (condensed-SCC topological order):
    every surviving edge at depth `≥ k` is weakly monotone (`rank src ≤ rank dst`), and
    every surviving edge leaving scope `k` (`srcScope = k`) strictly advances rank! -/
def verifyStreamLevel (sc : ScopedStreamCert) (k : Nat) : Bool :=
  sc.edges.all fun e =>
    if decide (k ≤ e.srcScope) && decide (k ≤ e.dstScope) && edgeSurvivesLevel k e then
      if decide (e.srcScope = k) then
        decide (getLayerRank sc.layerRanks k e.src < getLayerRank sc.layerRanks k e.dst)
      else
        decide (getLayerRank sc.layerRanks k e.src ≤ getLayerRank sc.layerRanks k e.dst)
    else
      true

/-- Executable verifier for exact `EnterScope`/`LeaveScope`/same-scope discipline
    (rejecting upward/downward jumps without `EnterScope`/`LeaveScope`) and top-down
    peeling at every `k ≤ maxScope`. -/
def verifyScopedStream (sc : ScopedStreamCert) : Bool :=
  let scopeValid := sc.edges.all fun e =>
    decide (e.srcScope ≤ sc.maxScope) &&
    decide (e.dstScope ≤ sc.maxScope) &&
    (match e.kind with
     | .sameScope  => decide (e.dstScope = e.srcScope)
     | .enterScope => decide (e.dstScope = e.srcScope + 1) && e.delayAt.isNone
     | .leaveScope => decide (e.srcScope = e.dstScope + 1) && e.delayAt.isNone) &&
    match e.delayAt with
    | some s => decide (s = e.srcScope) && decide (s = e.dstScope)
    | none   => true
  let levelsValid := (List.range (sc.maxScope + 1)).all fun k => verifyStreamLevel sc k
  scopeValid && levelsValid

/-- Non-empty directed walk in a scoped stream graph tracking start/end nodes and scopes. -/
inductive IsStreamWalk (edges : List ScopedStreamEdge) :
    Nat → Nat → Nat → Nat → List ScopedStreamEdge → Prop where
  | single {e : ScopedStreamEdge} :
      e ∈ edges → IsStreamWalk edges e.src e.srcScope e.dst e.dstScope [e]
  | cons {e : ScopedStreamEdge} {v sv : Nat} {rest : List ScopedStreamEdge} :
      e ∈ edges → IsStreamWalk edges e.dst e.dstScope v sv rest →
      IsStreamWalk edges e.src e.srcScope v sv (e :: rest)

/-- Outermost active wave scope `m(C)` along a non-empty stream walk. -/
def walkMinScope : List ScopedStreamEdge → Nat
  | []        => 0
  | [e]       => e.srcScope
  | e :: rest => Nat.min e.srcScope (walkMinScope rest)

/-- Strict Naiad/DBSP cycle progress `Δ(C) > 0` at the outermost active scope `m(C)`. -/
def walkHasOuterProgress (ws : List ScopedStreamEdge) : Prop :=
  ∃ e ∈ ws, ∃ s, e.delayAt = some s ∧ s ≤ walkMinScope ws

theorem walkMinScope_le_srcScope : ∀ {ws : List ScopedStreamEdge} {e : ScopedStreamEdge},
    e ∈ ws → walkMinScope ws ≤ e.srcScope
  | [], _, h => absurd h (by simp)
  | [x], e, h => by
      simp only [List.mem_singleton] at h
      subst h
      exact Nat.le_refl _
  | x :: y :: rest, e, h => by
      simp only [walkMinScope]
      cases h with
      | head => exact Nat.min_le_left _ _
      | tail _ htail =>
          exact Nat.le_trans (Nat.min_le_right _ _)
            (walkMinScope_le_srcScope (ws := y :: rest) htail)

theorem walkMinScope_le_maxScope (sc : ScopedStreamCert)
    (hScope : ∀ e ∈ sc.edges, e.srcScope ≤ sc.maxScope) :
    ∀ {u su v sv ws}, IsStreamWalk sc.edges u su v sv ws → walkMinScope ws ≤ sc.maxScope := by
  intro u su v sv ws hw
  induction hw with
  | single he => exact hScope _ he
  | cons he _ ih =>
      cases ‹List ScopedStreamEdge› with
      | nil => exact hScope _ he
      | cons _ _ => exact Nat.le_trans (Nat.min_le_left _ _) (hScope _ he)

theorem walk_start_scope_ge_min :
    ∀ {edges u su v sv ws}, IsStreamWalk edges u su v sv ws → walkMinScope ws ≤ su := by
  intro edges u su v sv ws hw
  cases hw with
  | single => exact Nat.le_refl _
  | cons he hrest =>
      exact walkMinScope_le_srcScope (List.Mem.head _)

theorem stream_walk_head_scope {edges : List ScopedStreamEdge} :
    ∀ {u su v sv ws}, IsStreamWalk edges u su v sv ws → ∃ e ∈ ws, e.srcScope = su := by
  intro u su v sv ws hw
  cases hw with
  | @single e0 _ => exact ⟨e0, List.Mem.head _, rfl⟩
  | @cons e0 _ _ _ _ _ => exact ⟨e0, List.Mem.head _, rfl⟩

theorem stream_walk_ne_nil {edges : List ScopedStreamEdge} :
    ∀ {u su v sv ws}, IsStreamWalk edges u su v sv ws → ws ≠ [] := by
  intro u su v sv ws hw
  cases hw with
  | single => simp
  | cons => simp

theorem walk_all_scopes_ge_bound {edges : List ScopedStreamEdge} {m : Nat} :
    ∀ {u su v sv ws}, IsStreamWalk edges u su v sv ws →
      m ≤ sv → (∀ e ∈ ws, m ≤ e.srcScope) →
      ∀ e ∈ ws, m ≤ e.srcScope ∧ m ≤ e.dstScope := by
  intro u su v sv ws hw hEnd hSrc
  induction hw with
  | single he =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨hSrc _ (List.Mem.head _), hEnd⟩
  | cons he hrest ih =>
      rename_i e0 v0 sv0 rest
      intro x hx
      cases hx with
      | head =>
          rcases stream_walk_head_scope hrest with ⟨e1, he1, he1s⟩
          have hNextSrc : m ≤ e0.dstScope := he1s ▸ hSrc e1 (List.Mem.tail _ he1)
          exact ⟨hSrc _ (List.Mem.head _), hNextSrc⟩
      | tail _ htail =>
          exact ih hEnd (fun y hy => hSrc y (List.Mem.tail _ hy)) x htail

theorem walkMinScope_attained : ∀ {ws : List ScopedStreamEdge},
    ws ≠ [] → ∃ e ∈ ws, e.srcScope = walkMinScope ws
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.Mem.head _, rfl⟩
  | x :: y :: rest, _ => by
      simp only [walkMinScope]
      cases Nat.le_total x.srcScope (walkMinScope (y :: rest)) with
      | inl hle =>
          refine ⟨x, List.Mem.head _, ?_⟩
          exact (Nat.min_eq_left hle).symm
      | inr hle =>
          rcases walkMinScope_attained (ws := y :: rest) (by simp) with ⟨e, he, hEq⟩
          refine ⟨e, List.Mem.tail _ he, ?_⟩
          exact hEq.trans (Nat.min_eq_right hle).symm

theorem stream_walk_layer_rank_le (sc : ScopedStreamCert) (k : Nat)
    (hLvl : verifyStreamLevel sc k = true) :
    ∀ {u su v sv ws}, IsStreamWalk sc.edges u su v sv ws →
      (∀ e ∈ ws, k ≤ e.srcScope ∧ k ≤ e.dstScope ∧ edgeSurvivesLevel k e = true) →
      getLayerRank sc.layerRanks k u ≤ getLayerRank sc.layerRanks k v := by
  intro u su v sv ws hw hSurv
  induction hw with
  | single he =>
      rename_i e0
      have h1 := hSurv e0 (List.Mem.head _)
      have hall := (List.all_eq_true.mp hLvl) e0 he
      have hcond : (decide (k ≤ e0.srcScope) && decide (k ≤ e0.dstScope) && edgeSurvivesLevel k e0) = true := by
        simp [h1.1, h1.2.1, h1.2.2]
      simp only [hcond, ↓reduceIte] at hall
      by_cases heq : e0.srcScope = k
      · simp only [heq, decide_true, ↓reduceIte, decide_eq_true_eq] at hall
        exact Nat.le_of_lt hall
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hall
        exact hall
  | cons he hrest ih =>
      rename_i e0 v0 sv0 rest
      have h1 := hSurv e0 (List.Mem.head _)
      have hall := (List.all_eq_true.mp hLvl) e0 he
      have hcond : (decide (k ≤ e0.srcScope) && decide (k ≤ e0.dstScope) && edgeSurvivesLevel k e0) = true := by
        simp [h1.1, h1.2.1, h1.2.2]
      simp only [hcond, ↓reduceIte] at hall
      have hstep : getLayerRank sc.layerRanks k e0.src ≤ getLayerRank sc.layerRanks k e0.dst := by
        by_cases heq : e0.srcScope = k
        · simp only [heq, decide_true, ↓reduceIte, decide_eq_true_eq] at hall
          exact Nat.le_of_lt hall
        · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hall
          exact hall
      exact Nat.le_trans hstep (ih (fun y hy => hSurv y (List.Mem.tail _ hy)))

theorem stream_walk_layer_rank_strict (sc : ScopedStreamCert) (k : Nat)
    (hLvl : verifyStreamLevel sc k = true) :
    ∀ {u su v sv ws}, IsStreamWalk sc.edges u su v sv ws →
      (∀ e ∈ ws, k ≤ e.srcScope ∧ k ≤ e.dstScope ∧ edgeSurvivesLevel k e = true) →
      (∃ e ∈ ws, e.srcScope = k) →
      getLayerRank sc.layerRanks k u < getLayerRank sc.layerRanks k v := by
  intro u su v sv ws hw hSurv hAtt
  induction hw with
  | single he =>
      rcases hAtt with ⟨x, hx, hxk⟩
      simp only [List.mem_singleton] at hx
      subst hx
      have h1 := hSurv x (List.Mem.head _)
      have hall := (List.all_eq_true.mp hLvl) x he
      have hcond : (decide (k ≤ x.srcScope) && decide (k ≤ x.dstScope) && edgeSurvivesLevel k x) = true := by
        simp [h1.1, h1.2.1, h1.2.2]
      simp only [hcond, ↓reduceIte] at hall
      simp only [hxk, decide_true, ↓reduceIte, decide_eq_true_eq] at hall
      exact hall
  | cons he hrest ih =>
      rename_i e0 v0 sv0 rest
      have h1 := hSurv e0 (List.Mem.head _)
      have hTailSurv : ∀ y ∈ rest, k ≤ y.srcScope ∧ k ≤ y.dstScope ∧ edgeSurvivesLevel k y = true :=
        fun y hy => hSurv y (List.Mem.tail _ hy)
      have hall := (List.all_eq_true.mp hLvl) e0 he
      have hcond : (decide (k ≤ e0.srcScope) && decide (k ≤ e0.dstScope) && edgeSurvivesLevel k e0) = true := by
        simp [h1.1, h1.2.1, h1.2.2]
      simp only [hcond, ↓reduceIte] at hall
      rcases hAtt with ⟨x, hx, hxk⟩
      cases hx with
      | head =>
          simp only [hxk, decide_true, ↓reduceIte, decide_eq_true_eq] at hall
          have hle := stream_walk_layer_rank_le sc k hLvl hrest hTailSurv
          exact Nat.lt_of_lt_of_le hall hle
      | tail _ htail =>
          have hstep : getLayerRank sc.layerRanks k e0.src ≤ getLayerRank sc.layerRanks k e0.dst := by
            by_cases heq : e0.srcScope = k
            · simp only [heq, decide_true, ↓reduceIte, decide_eq_true_eq] at hall
              exact Nat.le_of_lt hall
            · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hall
              exact hall
          exact Nat.lt_of_le_of_lt hstep (ih hTailSurv ⟨x, htail, hxk⟩)

/-- Tier-3C scoped wave cycle progress theorem: every non-empty closed walk `C` in a
    verified `ScopedStreamCert` satisfies `Δ(C) > 0` at its outermost active scope `m(C)`. -/
theorem scoped_stream_cycle_progress (sc : ScopedStreamCert)
    (hOk : verifyScopedStream sc = true)
    (u su : Nat) (ws : List ScopedStreamEdge)
    (hw : IsStreamWalk sc.edges u su u su ws) :
    walkHasOuterProgress ws := by
  simp only [verifyScopedStream, Bool.and_eq_true, List.all_eq_true] at hOk
  rcases hOk with ⟨hScopeAll, hLevelsAll⟩
  have hMaxScope : ∀ e ∈ sc.edges, e.srcScope ≤ sc.maxScope := by
    intro e he
    have h := hScopeAll e he
    simp only [decide_eq_true_eq] at h
    exact h.1.1.1
  let m := walkMinScope ws
  have hmLeMax : m ≤ sc.maxScope := walkMinScope_le_maxScope sc hMaxScope hw
  have hmInRange : m ∈ List.range (sc.maxScope + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le hmLeMax)
  have hLvl : verifyStreamLevel sc m = true := hLevelsAll m hmInRange
  have hStartGe : m ≤ su := walk_start_scope_ge_min hw
  have hAllScopes : ∀ e ∈ ws, m ≤ e.srcScope ∧ m ≤ e.dstScope :=
    walk_all_scopes_ge_bound hw hStartGe (fun e he => walkMinScope_le_srcScope he)
  have hNe : ws ≠ [] := stream_walk_ne_nil hw
  have hAtt : ∃ e ∈ ws, e.srcScope = m := walkMinScope_attained hNe
  cases hCheck : ws.any (fun e => !edgeSurvivesLevel m e) with
  | true =>
      rcases List.any_eq_true.mp hCheck with ⟨e, he, hnot⟩
      cases hdel : e.delayAt with
      | none => simp [edgeSurvivesLevel, hdel] at hnot
      | some s =>
          simp only [edgeSurvivesLevel, hdel, Bool.not_eq_true', decide_eq_false_iff_not,
            Nat.not_lt] at hnot
          exact ⟨e, he, s, hdel, hnot⟩
  | false =>
      exfalso
      have hSurv : ∀ e ∈ ws, m ≤ e.srcScope ∧ m ≤ e.dstScope ∧ edgeSurvivesLevel m e = true := by
        intro e he
        refine ⟨(hAllScopes e he).1, (hAllScopes e he).2, ?_⟩
        cases hval : edgeSurvivesLevel m e with
        | true => rfl
        | false =>
            have hany : ws.any (fun x => !edgeSurvivesLevel m x) = true :=
              List.any_eq_true.mpr ⟨e, he, by simp [hval]⟩
            rw [hCheck] at hany
            exact Bool.noConfusion hany
      exact Nat.lt_irrefl _ (stream_walk_layer_rank_strict sc m hLvl hw hSurv hAtt)

/-- Global module call-graph SCC-completeness certificate: every direct call edge in
    `moduleCallEdges` either strictly drops condensed-SCC rank `sccOrder` (acyclic inter-SCC
    call) OR stays within one SCC (`sccOrder[callee] = sccOrder[caller]`) and strictly drops
    the certified termination measure `innerRank` (no uncertified recursive cycle can exist!). -/
def callPairRank (sccOrder innerRank : List Nat) (u : Nat) : VersionRank :=
  ⟨getNatRank sccOrder u, getNatRank innerRank u⟩

/-- Executable check verifying global call-graph termination & SCC completeness. -/
def verifyCallGraph (sccOrder innerRank : List Nat) (edges : List RecCallEdge) : Bool :=
  edges.all fun e =>
    (callPairRank sccOrder innerRank e.callee).ltBool (callPairRank sccOrder innerRank e.caller)

theorem call_graph_walk_strict (sccOrder innerRank : List Nat) (edges : List RecCallEdge)
    (hOk : verifyCallGraph sccOrder innerRank edges = true) :
    ∀ {u v w}, IsRecWalk edges u v w →
      (callPairRank sccOrder innerRank v).lt (callPairRank sccOrder innerRank u) := by
  have hEdge : ∀ e ∈ edges,
      (callPairRank sccOrder innerRank e.callee).lt (callPairRank sccOrder innerRank e.caller) := by
    intro e he
    exact (VersionRank.ltBool_eq_true_iff _ _).mp ((List.all_eq_true.mp hOk) e he)
  intro u v w hw
  induction hw with
  | single he => exact hEdge _ he
  | cons he _ ih => exact VersionRank.lt_trans ih (hEdge _ he)

theorem no_uncertified_call_cycle (sccOrder innerRank : List Nat) (edges : List RecCallEdge)
    (hOk : verifyCallGraph sccOrder innerRank edges = true)
    (u : Nat) (w : List RecCallEdge) (hw : IsRecWalk edges u u w) : False :=
  VersionRank.lt_irrefl _ (call_graph_walk_strict sccOrder innerRank edges hOk hw)

/-- Well-foundedness of lexicographic `(epoch, step)` `VersionRank` ordering. -/
theorem versionRank_lt_wf : WellFounded VersionRank.lt := by
  refine ⟨fun r => ?_⟩
  rcases r with ⟨ep, st⟩
  induction ep using Nat.strongRecOn generalizing st with
  | ind ep ihEp =>
      induction st using Nat.strongRecOn with
      | ind st ihSt =>
          refine Acc.intro (VersionRank.mk ep st) fun y hy => ?_
          rcases y with ⟨ye, ys⟩
          rcases hy with hEp | ⟨hEq, hSt⟩
          · exact ihEp ye hEp ys
          · cases hEq
            exact ihSt ys hSt

theorem call_graph_well_founded (sccOrder innerRank : List Nat) :
    WellFounded (fun v u =>
      (callPairRank sccOrder innerRank v).lt (callPairRank sccOrder innerRank u)) :=
  InvImage.wf (callPairRank sccOrder innerRank) versionRank_lt_wf

/-- Tier-2 grounded disjoint-write observation pairing claimed `partitionKeys`
    against the module region's sorted constant write keys `regionWriteKeys`. -/
structure DisjointWriteEntry where
  partitionKeys   : List Nat
  regionWriteKeys : List Nat
  deriving DecidableEq, Repr

/-- Executable grounded disjoint-write verifier matching `trace_order_disjoint.rs`:
    both `partitionKeys` and `regionWriteKeys` must be strictly ascending (`len >= 2`)
    and equal, rejecting colliding or mismatched region writes fail-closed. -/
def verifyGroundedDisjointWrite (dw : DisjointWriteEntry) : Bool :=
  verifyDisjointKeys dw.partitionKeys &&
  verifyDisjointKeys dw.regionWriteKeys &&
  decide (dw.partitionKeys = dw.regionWriteKeys)

/-- Unified tiny-TCB certificate model spanning DDG Tiers 1, 2, and 3, synchronized
    1-to-1 with `crates/zed-verify/src/trace_order*.rs`.
    `moduleCallEdges` spans the unified `FuncId ∪ Lambda` call graph (direct calls,
    resolved `Lambda` indirect calls, and direct self-application edges), while
    `hasUnresolvedIndirect` records whether any `ApplyTarget::Indirect` or higher-order
    primitive closure operand failed to resolve to a static `Lambda` (forbidding
    `Grade::Proved`). -/
structure TraceOrderCertModel where
  nodeCount             : Nat
  versionRanks          : List VersionRank
  rankEdges             : List RankedDdgEdge
  operandEdges          : List RankedDdgEdge
  versionedReads        : List VersionedReadObs
  disjointSets          : List DisjointWriteEntry
  hyperplanes           : List HyperplaneSchedule
  recSccs               : List RecSccCert
  callSccOrder          : List Nat
  callInnerRank         : List Nat
  moduleCallEdges       : List RecCallEdge
  hasUnresolvedIndirect : Bool
  streamPlans           : List ScopedStreamCert

/-- Executable tiny-TCB verifier for `Grade::Proved` acceptance of `TraceOrderCertModel`. -/
def verifyTraceOrderCert (m : TraceOrderCertModel) : Bool :=
  (decide (m.nodeCount = 0) || decide (!m.versionRanks.isEmpty)) &&
  verifyRankEdges m.versionRanks (m.rankEdges ++ m.operandEdges) &&
  m.versionedReads.all (verifyVersionedRead m.versionRanks) &&
  m.disjointSets.all verifyGroundedDisjointWrite &&
  m.hyperplanes.all verifyHyperplane &&
  m.recSccs.all verifyRecScc &&
  !m.hasUnresolvedIndirect &&
  verifyCallGraph m.callSccOrder m.callInnerRank m.moduleCallEdges &&
  m.streamPlans.all verifyScopedStream

/-- Combined algebraic trace-acyclicity and exact version-binding soundness property
    across all three DDG stratification tiers. -/
structure TraceOrderSound (m : TraceOrderCertModel) : Prop where
  /-- Non-vacuity: every non-empty module carries at least one certified rank annotation. -/
  non_vacuous_ranks :
    m.nodeCount = 0 ∨ m.versionRanks ≠ []
  /-- Tier 1 & Tier 2: no finite cycle in the combined declared + direct SSA operand DDG. -/
  tier12_acyclic :
    ∀ u w, IsRankedWalk (m.rankEdges ++ m.operandEdges) u u w → False
  /-- Tier 2: every versioned read binds explicitly ranked source and destination values
      at a committed snapshot epoch matching the producer and strictly advancing rank. -/
  tier2_versioned_reads :
    ∀ r ∈ m.versionedReads,
      ∃ rs rd, m.versionRanks[r.src]? = some rs ∧ m.versionRanks[r.dst]? = some rd ∧
        r.verEpoch ≤ rd.epoch ∧ rs.epoch = r.verEpoch ∧ rs.lt rd
  /-- Tier 2: every disjoint-write partition equals the region's actual write keys
      and assigns strictly distinct keys to distinct writers. -/
  tier2_disjoint_writes :
    ∀ dw ∈ m.disjointSets,
      dw.partitionKeys = dw.regionWriteKeys ∧
      ∀ i j (hi : i < dw.regionWriteKeys.length) (hj : j < dw.regionWriteKeys.length),
        i ≠ j → dw.regionWriteKeys[i]'hi ≠ dw.regionWriteKeys[j]'hj
  /-- Tier 3A: every hyperplane wavefront schedule makes strictly positive progress along
      every non-empty dependence path (ruling out zero-displacement dependence cycles). -/
  tier3_hyperplane_progress :
    ∀ hp ∈ m.hyperplanes, ∀ ds, ds ≠ [] → (∀ d ∈ ds, d ∈ hp.deps) →
      1 ≤ dotInt hp.normal (sumVec hp.normal.length ds) ∧
      sumVec hp.normal.length ds ≠ zeroVec hp.normal.length
  /-- Tier 3B: every recursive SCC and the ENTIRE unified `FuncId ∪ Lambda` module call
      graph carry zero unresolved indirect calls and admit neither a finite uncertified
      call cycle nor an infinite descending call chain. -/
  tier3_rec_well_founded :
    m.hasUnresolvedIndirect = false ∧
    (∀ rc ∈ m.recSccs,
      (∀ u w, IsRecWalk rc.edges u u w → False) ∧
      WellFounded (fun v u => getNatRank rc.rankOf v < getNatRank rc.rankOf u)) ∧
    (∀ u w, IsRecWalk m.moduleCallEdges u u w → False) ∧
    WellFounded (fun v u =>
      (callPairRank m.callSccOrder m.callInnerRank v).lt
        (callPairRank m.callSccOrder m.callInnerRank u))
  /-- Tier 3C: every non-empty closed stream walk `C` in every attached stream plan satisfies
      `Δ(C) > 0` at its outermost active wave scope `m(C)` under exact scope discipline. -/
  tier3_stream_cycle_progress :
    ∀ sc ∈ m.streamPlans, ∀ u su ws,
      IsStreamWalk sc.edges u su u su ws → walkHasOuterProgress ws

/-- **Master Soundness Theorem (`ZedVerify.sound_trace_order_cert`):**
    Any DDG certificate accepted by `verifyTraceOrderCert` is unconditionally
    non-vacuous, trace-acyclic, call-graph complete, and version-sound across Tiers 1–3. -/
theorem sound_trace_order_cert (m : TraceOrderCertModel)
    (hOk : verifyTraceOrderCert m = true) :
    TraceOrderSound m := by
  simp only [verifyTraceOrderCert, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨hNonVac, hRank⟩, hReads⟩, hDisj⟩, hHyp⟩, hRec⟩, hNoInd⟩, hCall⟩, hStream⟩
  refine
    { non_vacuous_ranks := ?_
      tier12_acyclic := no_ranked_ddg_cycle m.versionRanks (m.rankEdges ++ m.operandEdges) hRank
      tier2_versioned_reads := ?_
      tier2_disjoint_writes := ?_
      tier3_hyperplane_progress := ?_
      tier3_rec_well_founded := ?_
      tier3_stream_cycle_progress := ?_ }
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hNonVac
    exact hNonVac
  · intro r hr
    have h := (List.all_eq_true.mp hReads) r hr
    unfold verifyVersionedRead at h
    cases hSrc : m.versionRanks[r.src]? with
    | none => simp [hSrc] at h
    | some rs =>
        cases hDst : m.versionRanks[r.dst]? with
        | none => simp [hSrc, hDst] at h
        | some rd =>
            simp only [hSrc, hDst, Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨rs, rd, rfl, rfl, h.1.1, h.1.2, (VersionRank.ltBool_eq_true_iff rs rd).mp h.2⟩
  · intro dw hdw
    have h := (List.all_eq_true.mp hDisj) dw hdw
    simp only [verifyGroundedDisjointWrite, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.2, fun i j hi hj hne => disjoint_keys_pairwise_ne dw.regionWriteKeys h.1.2 i j hi hj hne⟩
  · intro hp hhp ds hne hmem
    exact hyperplane_path_positive hp ((List.all_eq_true.mp hHyp) hp hhp) ds hne hmem
  · refine ⟨by simpa using hNoInd, ?_,
      no_uncertified_call_cycle m.callSccOrder m.callInnerRank m.moduleCallEdges hCall,
      call_graph_well_founded m.callSccOrder m.callInnerRank⟩
    intro rc hrc
    have h := (List.all_eq_true.mp hRec) rc hrc
    exact ⟨no_rec_scc_cycle rc h, rec_rank_well_founded rc.rankOf⟩
  · intro sc hsc u su ws hw
    exact scoped_stream_cycle_progress sc ((List.all_eq_true.mp hStream) sc hsc) u su ws hw

-- Axiom audit: `sound_trace_order_cert` uses only standard Lean core axioms (zero `sorryAx`).
/--
info: 'ZedVerify.sound_trace_order_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sound_trace_order_cert

/-! ### Conformance Vectors for `verifyTraceOrderCert` (`T1`–`T12`) -/

/-- T1 (accept): full Tier 1 + Tier 2 + Tier 3 certificate (including cyclic Delay + nested fix). -/
def t1Cert : TraceOrderCertModel :=
  { nodeCount       := 4
    versionRanks    := [⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 2⟩]
    rankEdges       := [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩]
    operandEdges    := [⟨0, 1⟩, ⟨1, 3⟩]
    versionedReads  := [⟨0, 2, 0⟩, ⟨2, 3, 1⟩]
    disjointSets    := [⟨[1, 3, 7], [1, 3, 7]⟩]
    hyperplanes     := [⟨[1, 1], [[1, 0], [0, 1], [1, 1]]⟩]
    recSccs         := [⟨[10, 5, 1], [⟨0, 1⟩, ⟨1, 2⟩]⟩]
    callSccOrder          := [1, 0, 0]
    callInnerRank         := [0, 5, 1]
    moduleCallEdges       := [⟨0, 1⟩, ⟨1, 2⟩]
    hasUnresolvedIndirect := false
    streamPlans           :=
      [⟨1,
        [⟨0, 1, .sameScope, 0, 0, none⟩,
         ⟨1, 2, .enterScope, 0, 1, none⟩,
         ⟨2, 3, .sameScope, 1, 1, some 1⟩,
         ⟨3, 2, .sameScope, 1, 1, some 1⟩,
         ⟨3, 4, .leaveScope, 1, 0, none⟩,
         ⟨4, 1, .sameScope, 0, 0, some 0⟩],
        [[0, 1, 2, 2, 3], [0, 0, 1, 2, 0]]⟩] }
#guard verifyTraceOrderCert t1Cert = true

/-- T2 (reject): backward `VersionRank` edge in Tier 1/2. -/
def t2BadRank : TraceOrderCertModel :=
  { t1Cert with rankEdges := [⟨0, 1⟩, ⟨2, 1⟩] }
#guard verifyTraceOrderCert t2BadRank = false

/-- T3 (reject): Tier-2 future snapshot read (`verEpoch > dst.epoch`). -/
def t3FutureRead : TraceOrderCertModel :=
  { t1Cert with versionedReads := [⟨0, 1, 2⟩] }
#guard verifyTraceOrderCert t3FutureRead = false

/-- T4 (reject): Tier-2 disjoint-write witness with duplicate partition key or
    colliding/mismatched module region write keys. -/
def t4DupDisjoint : TraceOrderCertModel :=
  { t1Cert with disjointSets := [⟨[1, 3, 3], [1, 3, 3]⟩] }
#guard verifyTraceOrderCert t4DupDisjoint = false

def t4bMismatchedRegionWrites : TraceOrderCertModel :=
  { t1Cert with disjointSets := [⟨[1, 3, 7], [1, 3, 9]⟩] }
#guard verifyTraceOrderCert t4bMismatchedRegionWrites = false

def t4cCollidingRegionWrites : TraceOrderCertModel :=
  { t1Cert with disjointSets := [⟨[1, 3, 7], [1, 3, 3]⟩] }
#guard verifyTraceOrderCert t4cCollidingRegionWrites = false

/-- T5 (reject): Tier-3A hyperplane wavefront with orthogonal dependence (`n · d = 0`). -/
def t5ZeroDot : TraceOrderCertModel :=
  { t1Cert with hyperplanes := [⟨[1, -1], [[1, 1]]⟩] }
#guard verifyTraceOrderCert t5ZeroDot = false

/-- T6 (reject): Tier-3B recursive SCC edge without strict rank decrease. -/
def t6BadRec : TraceOrderCertModel :=
  { t1Cert with recSccs := [⟨[5, 5], [⟨0, 1⟩]⟩] }
#guard verifyTraceOrderCert t6BadRec = false

/-- T7 (reject): Tier-3C zero-delay stream cycle at scope 0. -/
def t7ZeroDelayCycle : TraceOrderCertModel :=
  { t1Cert with
    streamPlans := [⟨0, [⟨0, 1, .sameScope, 0, 0, none⟩, ⟨1, 0, .sameScope, 0, 0, none⟩], [[0, 1]]⟩] }
#guard verifyTraceOrderCert t7ZeroDelayCycle = false

/-- T8 (reject): Tier-3C cross-scope cycle whose only delay is an inner `NestedFixFeedback`
    at scope 1 (erased upon `LeaveScope` back to scope 0 -> `Δ(C) = 0` at `m(C) = 0`). -/
def t8ErasedInnerDelay : TraceOrderCertModel :=
  { t1Cert with
    streamPlans :=
      [⟨1,
        [⟨0, 1, .enterScope, 0, 1, none⟩,
         ⟨1, 2, .sameScope, 1, 1, some 1⟩,
         ⟨2, 0, .leaveScope, 1, 0, none⟩],
        [[0, 1, 2], [0, 1, 2]]⟩] }
#guard verifyTraceOrderCert t8ErasedInnerDelay = false

/-- T9 (reject): unranked source index on declared rank edge or versioned read (`R5-U1(c)`). -/
def t9UnrankedSource : TraceOrderCertModel :=
  { t1Cert with rankEdges := [⟨99, 1⟩] }
#guard verifyTraceOrderCert t9UnrankedSource = false

def t9bUnrankedVersionedRead : TraceOrderCertModel :=
  { t1Cert with versionedReads := [⟨99, 2, 0⟩] }
#guard verifyTraceOrderCert t9bUnrankedVersionedRead = false

/-- T10 (reject): direct SSA operand ranked after its consumer (`R5-U1(b)`). -/
def t10BadOperandOrder : TraceOrderCertModel :=
  { t1Cert with operandEdges := [⟨3, 1⟩] }
#guard verifyTraceOrderCert t10BadOperandOrder = false

/-- T11 (reject): uncertified recursive self-loop `inf_rec -> inf_rec` (`R5-U1(a)`). -/
def t11UncertifiedInfRec : TraceOrderCertModel :=
  { t1Cert with moduleCallEdges := [⟨0, 0⟩] }
#guard verifyTraceOrderCert t11UncertifiedInfRec = false

/-- T12 (reject): upward stream scope jump `0 -> 5` without `EnterScope`, and vacuous
    empty `versionRanks` on a non-empty module (`R5-U1(d,e)`). -/
def t12UpwardScopeJump : TraceOrderCertModel :=
  { t1Cert with
    streamPlans := [⟨5, [⟨0, 1, .sameScope, 0, 5, none⟩], [[0, 1]]⟩] }
#guard verifyTraceOrderCert t12UpwardScopeJump = false

def t12bVacuousEmptyRanks : TraceOrderCertModel :=
  { t1Cert with nodeCount := 2, versionRanks := [], rankEdges := [], operandEdges := [], versionedReads := [] }
#guard verifyTraceOrderCert t12bVacuousEmptyRanks = false

/-- T13 (`R5-R2-U4` + `R5-R2-U5`): strict unranked operand intermediate rejection,
    unresolved indirect omega `(λx. x x)(λx. x x)` refused `Grade::Proved`, resolved
    `FuncId -> Lambda -> FuncId` cycle rejected, and resolved non-recursive `map`-style
    lambda certified `Grade::Proved`. -/
def t13aUnrankedOperandIntermediate : TraceOrderCertModel :=
  { t1Cert with operandEdges := [⟨0, 99⟩, ⟨99, 1⟩] }
#guard verifyTraceOrderCert t13aUnrankedOperandIntermediate = false

def t13bUnresolvedIndirectOmega : TraceOrderCertModel :=
  { t1Cert with hasUnresolvedIndirect := true }
#guard verifyTraceOrderCert t13bUnresolvedIndirectOmega = false

def t13cResolvedLambdaCycle : TraceOrderCertModel :=
  { t1Cert with
    callSccOrder          := [1, 1]
    callInnerRank         := [0, 0]
    moduleCallEdges       := [⟨0, 1⟩, ⟨1, 0⟩]
    hasUnresolvedIndirect := false }
#guard verifyTraceOrderCert t13cResolvedLambdaCycle = false

def t13dResolvedNonRecLambda : TraceOrderCertModel :=
  { t1Cert with
    callSccOrder          := [1, 0]
    callInnerRank         := [0, 0]
    moduleCallEdges       := [⟨0, 1⟩]
    hasUnresolvedIndirect := false }
#guard verifyTraceOrderCert t13dResolvedNonRecLambda = true

example : verifyTraceOrderCert t13bUnresolvedIndirectOmega = false := rfl
example : verifyTraceOrderCert t13cResolvedLambdaCycle = false := rfl
example : verifyTraceOrderCert t13dResolvedNonRecLambda = true := rfl

/-!
## Exact-Integer Sparse Bilinear Contraction Certificate (`sound_bilinear_cert`)

Model correspondence (`crates/zed-verify/src/bilinear.rs` ↔ Lean):
* `TensorEntry { i, j, k, coeff }` ↔ `TensorEntry` (`coeff != 0`, strictly ascending `(i, j, k)`).
* `FactorEntry { axis, rank, coeff }` ↔ `FactorEntry` (`coeff != 0`, strictly ascending `(axis, rank)`).
* `BilinearCert` (`dimM, dimN, dimP, rankR, scale = D > 0`) ↔ `BilinearCertModel`.
* `verify_bilinear_cert` ↔ `verifyBilinearCert`: verifies exact integer identity
  `D * T[i, j, k] = Σ_{r < R} U[i, r] * V[j, r] * W[k, r]` for all `i < M, j < N, k < P`,
  proving `ExactContraction`, `D = 1` ring universality, and exact bilinear-form evaluation
  for all integer vectors `a, b, d : Nat → Int`.
-/

/-- Sparse target tensor entry `(i, j, k) ↦ coeff`. -/
structure TensorEntry where
  i : Nat
  j : Nat
  k : Nat
  coeff : Int
  deriving Repr, DecidableEq

/-- Sparse factor matrix entry `(rank, index) ↦ coeff` (canonical `(rank, index)` order). -/
structure FactorEntry where
  rank : Nat
  index : Nat
  coeff : Int
  deriving Repr, DecidableEq

/-- Exact-integer sparse bilinear contraction certificate model. -/
structure BilinearCertModel where
  dimM : Nat
  dimN : Nat
  dimP : Nat
  rankR : Nat
  scale : Int
  target : List TensorEntry
  u : List FactorEntry
  v : List FactorEntry
  w : List FactorEntry
  deriving Repr, DecidableEq

/-- Strict lexicographic ordering on `(i, j, k)` tensor coordinates. -/
def tensorLt (a b : TensorEntry) : Bool :=
  decide (a.i < b.i) ||
    (a.i == b.i && (decide (a.j < b.j) || (a.j == b.j && decide (a.k < b.k))))

/-- Structural validator for canonical strictly ascending nonzero target entries. -/
def validTensorList (m n p : Nat) : List TensorEntry → Bool
  | [] => true
  | [e] => decide (e.i < m) && decide (e.j < n) && decide (e.k < p) && decide (e.coeff ≠ 0)
  | e1 :: e2 :: rest =>
      decide (e1.i < m) && decide (e1.j < n) && decide (e1.k < p) && decide (e1.coeff ≠ 0) &&
      tensorLt e1 e2 && validTensorList m n p (e2 :: rest)

/-- Strict lexicographic ordering on `(rank, index)` factor coordinates,
    mirroring `zed_verify::FactorEntry` canonical order. -/
def factorLt (a b : FactorEntry) : Bool :=
  decide (a.rank < b.rank) || (a.rank == b.rank && decide (a.index < b.index))

/-- Structural validator for canonical strictly ascending nonzero factor entries. -/
def validFactorList (dim rankR : Nat) : List FactorEntry → Bool
  | [] => true
  | [e] => decide (e.rank < rankR) && decide (e.index < dim) && decide (e.coeff ≠ 0)
  | e1 :: e2 :: rest =>
      decide (e1.rank < rankR) && decide (e1.index < dim) && decide (e1.coeff ≠ 0) &&
      factorLt e1 e2 && validFactorList dim rankR (e2 :: rest)

/-- Exact sparse target lookup returning `0` for absent coordinates. -/
def lookupTarget : List TensorEntry → Nat → Nat → Nat → Int
  | [], _, _, _ => 0
  | e :: es, i, j, k =>
      if e.i == i && e.j == j && e.k == k then e.coeff else lookupTarget es i j k

/-- Exact sparse factor lookup returning `0` for absent coordinates. -/
def lookupFactor : List FactorEntry → Nat → Nat → Int
  | [], _, _ => 0
  | e :: es, axis, r =>
      if e.rank == r && e.index == axis then e.coeff else lookupFactor es axis r

/-- Finite integer sum `Σ_{x < n} f x`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Exact sparse bilinear contraction `Σ_{r < R} U[i,r] * V[j,r] * W[k,r]`. -/
def contractAt (c : BilinearCertModel) (i j k : Nat) : Int :=
  sumRange c.rankR (fun r =>
    lookupFactor c.u i r * lookupFactor c.v j r * lookupFactor c.w k r)

/-- Bounded boolean universal quantifier `∀ x < n, f x = true`. -/
def forallNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => forallNat n f && f n

private theorem forallNat_eq_true :
    ∀ {n : Nat} {f : Nat → Bool}, forallNat n f = true → ∀ x, x < n → f x = true
  | 0, _, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | n + 1, f, h, x, hx => by
      simp only [forallNat, Bool.and_eq_true] at h
      by_cases hlt : x < n
      · exact forallNat_eq_true h.1 x hlt
      · have heq : x = n := by omega
        rw [heq]
        exact h.2

/-- Executable bilinear certificate verifier mirroring `zed_verify::verify_bilinear_cert`. -/
def verifyBilinearCert (c : BilinearCertModel) : Bool :=
  decide (0 < c.dimM) && decide (0 < c.dimN) && decide (0 < c.dimP) &&
  decide (0 < c.scale) &&
  validTensorList c.dimM c.dimN c.dimP c.target &&
  validFactorList c.dimM c.rankR c.u &&
  validFactorList c.dimN c.rankR c.v &&
  validFactorList c.dimP c.rankR c.w &&
  forallNat c.dimM (fun i =>
    forallNat c.dimN (fun j =>
      forallNat c.dimP (fun k =>
        c.scale * lookupTarget c.target i j k == contractAt c i j k)))

/-- Semantic specification: `D > 0` and exact integer contraction at every coordinate. -/
def ExactContraction (c : BilinearCertModel) : Prop :=
  0 < c.scale ∧
  ∀ i j k, i < c.dimM → j < c.dimN → k < c.dimP →
    c.scale * lookupTarget c.target i j k = contractAt c i j k

/-- Ring-universal exactness when `D = 1` (valid over every commutative ring with unity). -/
def RingUniversal (c : BilinearCertModel) : Prop :=
  ∀ i j k, i < c.dimM → j < c.dimN → k < c.dimP →
    lookupTarget c.target i j k = contractAt c i j k

/-- Direct trilinear evaluation of the target tensor on vectors `a, b, d`. -/
def targetForm (c : BilinearCertModel) (a b d : Nat → Int) : Int :=
  sumRange c.dimM (fun i =>
    sumRange c.dimN (fun j =>
      sumRange c.dimP (fun k =>
        lookupTarget c.target i j k * a i * b j * d k)))

/-- Factored rank-`R` evaluation `Σ_r (Σ_i U_{ir} a_i)(Σ_j V_{jr} b_j)(Σ_k W_{kr} d_k)`. -/
def factoredForm (c : BilinearCertModel) (a b d : Nat → Int) : Int :=
  sumRange c.rankR (fun r =>
    sumRange c.dimM (fun i => lookupFactor c.u i r * a i) *
    sumRange c.dimN (fun j => lookupFactor c.v j r * b j) *
    sumRange c.dimP (fun k => lookupFactor c.w k r * d k))

private theorem sumRange_congr :
    ∀ {n : Nat} {f g : Nat → Int},
      (∀ x, x < n → f x = g x) → sumRange n f = sumRange n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [sumRange]
      rw [sumRange_congr (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self n)]

private theorem sumRange_mul_left (s : Int) :
    ∀ (n : Nat) (f : Nat → Int), s * sumRange n f = sumRange n (fun x => s * f x)
  | 0, _ => by simp [sumRange]
  | n + 1, f => by
      simp only [sumRange, Int.mul_add, sumRange_mul_left s n f]

private theorem sumRange_mul_right (s : Int) :
    ∀ (n : Nat) (f : Nat → Int), sumRange n f * s = sumRange n (fun x => f x * s)
  | 0, _ => by simp [sumRange]
  | n + 1, f => by
      simp only [sumRange, Int.add_mul, sumRange_mul_right s n f]

private theorem sumRange_add :
    ∀ (n : Nat) (f g : Nat → Int),
      sumRange n (fun x => f x + g x) = sumRange n f + sumRange n g
  | 0, _, _ => by simp [sumRange]
  | n + 1, f, g => by
      simp only [sumRange, sumRange_add n f g]
      omega

private theorem sumRange_zero : ∀ (n : Nat), sumRange n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumRange, sumRange_zero n]

private theorem sumRange_swap :
    ∀ (m n : Nat) (f : Nat → Nat → Int),
      sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j))
  | 0, n, _ => by simp [sumRange, sumRange_zero n]
  | m + 1, n, f => by
      simp only [sumRange]
      rw [sumRange_swap m n f, ← sumRange_add n]

private theorem bilinear_eval_of_contraction (c : BilinearCertModel)
    (hc : ExactContraction c) (a b d : Nat → Int) :
    c.scale * targetForm c a b d = factoredForm c a b d := by
  unfold targetForm factoredForm
  rw [sumRange_mul_left]
  have h1 :
      sumRange c.dimM (fun i =>
        c.scale * sumRange c.dimN (fun j =>
          sumRange c.dimP (fun k => lookupTarget c.target i j k * a i * b j * d k))) =
      sumRange c.dimM (fun i =>
        sumRange c.dimN (fun j =>
          sumRange c.dimP (fun k =>
            sumRange c.rankR (fun r =>
              (lookupFactor c.u i r * a i) *
              (lookupFactor c.v j r * b j) *
              (lookupFactor c.w k r * d k))))) := by
    apply sumRange_congr
    intro i hi
    rw [sumRange_mul_left]
    apply sumRange_congr
    intro j hj
    rw [sumRange_mul_left]
    apply sumRange_congr
    intro k hk
    have hcoord := hc.2 i j k hi hj hk
    have hscale :
        c.scale * (lookupTarget c.target i j k * a i * b j * d k) =
        (c.scale * lookupTarget c.target i j k) * (a i * b j * d k) := by
      ac_rfl
    rw [hscale, hcoord]
    unfold contractAt
    rw [sumRange_mul_right]
    apply sumRange_congr
    intro r _
    ac_rfl
  rw [h1]
  have hswap1 :
      sumRange c.dimM (fun i =>
        sumRange c.dimN (fun j =>
          sumRange c.dimP (fun k =>
            sumRange c.rankR (fun r =>
              (lookupFactor c.u i r * a i) *
              (lookupFactor c.v j r * b j) *
              (lookupFactor c.w k r * d k))))) =
      sumRange c.rankR (fun r =>
        sumRange c.dimM (fun i =>
          sumRange c.dimN (fun j =>
            sumRange c.dimP (fun k =>
              (lookupFactor c.u i r * a i) *
              (lookupFactor c.v j r * b j) *
              (lookupFactor c.w k r * d k))))) := by
    have hinner : ∀ i,
        sumRange c.dimN (fun j =>
          sumRange c.dimP (fun k =>
            sumRange c.rankR (fun r =>
              (lookupFactor c.u i r * a i) *
              (lookupFactor c.v j r * b j) *
              (lookupFactor c.w k r * d k)))) =
        sumRange c.rankR (fun r =>
          sumRange c.dimN (fun j =>
            sumRange c.dimP (fun k =>
              (lookupFactor c.u i r * a i) *
              (lookupFactor c.v j r * b j) *
              (lookupFactor c.w k r * d k)))) := by
      intro i
      have hjk : ∀ j,
          sumRange c.dimP (fun k =>
            sumRange c.rankR (fun r =>
              (lookupFactor c.u i r * a i) *
              (lookupFactor c.v j r * b j) *
              (lookupFactor c.w k r * d k))) =
          sumRange c.rankR (fun r =>
            sumRange c.dimP (fun k =>
              (lookupFactor c.u i r * a i) *
              (lookupFactor c.v j r * b j) *
              (lookupFactor c.w k r * d k))) := by
        intro j
        exact sumRange_swap c.dimP c.rankR _
      rw [sumRange_congr (fun j _ => hjk j)]
      exact sumRange_swap c.dimN c.rankR _
    rw [sumRange_congr (fun i _ => hinner i)]
    exact sumRange_swap c.dimM c.rankR _
  rw [hswap1]
  apply sumRange_congr
  intro r _
  have hfactorP : ∀ i j,
      sumRange c.dimP (fun k =>
        (lookupFactor c.u i r * a i) *
        (lookupFactor c.v j r * b j) *
        (lookupFactor c.w k r * d k)) =
      ((lookupFactor c.u i r * a i) * (lookupFactor c.v j r * b j)) *
      sumRange c.dimP (fun k => lookupFactor c.w k r * d k) := by
    intro i j
    rw [sumRange_mul_left]
  rw [sumRange_congr (fun i _ => sumRange_congr (fun j _ => hfactorP i j))]
  have hfactorN : ∀ i,
      sumRange c.dimN (fun j =>
        ((lookupFactor c.u i r * a i) * (lookupFactor c.v j r * b j)) *
        sumRange c.dimP (fun k => lookupFactor c.w k r * d k)) =
      (lookupFactor c.u i r * a i) *
      sumRange c.dimN (fun j => lookupFactor c.v j r * b j) *
      sumRange c.dimP (fun k => lookupFactor c.w k r * d k) := by
    intro i
    rw [← sumRange_mul_right]
    rw [← sumRange_mul_left]
  rw [sumRange_congr (fun i _ => hfactorN i)]
  rw [← sumRange_mul_right, ← sumRange_mul_right]

/-- Soundness of the exact-integer sparse bilinear contraction verifier:
    acceptance implies `ExactContraction`, `D = 1` ring universality, and
    exact equivalence of target vs factored bilinear evaluation for all inputs. -/
theorem sound_bilinear_cert (c : BilinearCertModel)
    (h : verifyBilinearCert c = true) :
    ExactContraction c ∧
    (c.scale = 1 → RingUniversal c) ∧
    (∀ a b d : Nat → Int, c.scale * targetForm c a b d = factoredForm c a b d) := by
  unfold verifyBilinearCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hScale : 0 < c.scale := h.1.1.1.1.1.2
  have hAll := h.2
  have hExact : ExactContraction c := by
    refine ⟨hScale, ?_⟩
    intro i j k hi hj hk
    have hi' := forallNat_eq_true hAll i hi
    have hj' := forallNat_eq_true hi' j hj
    have hk' := forallNat_eq_true hj' k hk
    exact beq_iff_eq.mp hk'
  refine ⟨hExact, ?_, ?_⟩
  · intro hOne i j k hi hj hk
    have hEq := hExact.2 i j k hi hj hk
    rw [hOne, Int.one_mul] at hEq
    exact hEq
  · exact bilinear_eval_of_contraction c hExact

/--
info: 'ZedVerify.sound_bilinear_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sound_bilinear_cert

/-! ### Conformance Vectors for `verifyBilinearCert` (`B1`–`B6`) -/

/-- B1 (accept): full 2x2 Strassen matrix multiplication (`M=4, N=4, P=4, R=7, D=1`). -/
def b1Strassen : BilinearCertModel :=
  { dimM := 4, dimN := 4, dimP := 4, rankR := 7, scale := 1
    target :=
      [ ⟨0, 0, 0, 1⟩, ⟨0, 1, 1, 1⟩, ⟨1, 2, 0, 1⟩, ⟨1, 3, 1, 1⟩,
        ⟨2, 0, 2, 1⟩, ⟨2, 1, 3, 1⟩, ⟨3, 2, 2, 1⟩, ⟨3, 3, 3, 1⟩ ]
    u :=
      [ ⟨0, 0, 1⟩, ⟨0, 3, 1⟩,
        ⟨1, 2, 1⟩, ⟨1, 3, 1⟩,
        ⟨2, 0, 1⟩,
        ⟨3, 3, 1⟩,
        ⟨4, 0, 1⟩, ⟨4, 1, 1⟩,
        ⟨5, 0, -1⟩, ⟨5, 2, 1⟩,
        ⟨6, 1, 1⟩, ⟨6, 3, -1⟩ ]
    v :=
      [ ⟨0, 0, 1⟩, ⟨0, 3, 1⟩,
        ⟨1, 0, 1⟩,
        ⟨2, 1, 1⟩, ⟨2, 3, -1⟩,
        ⟨3, 0, -1⟩, ⟨3, 2, 1⟩,
        ⟨4, 3, 1⟩,
        ⟨5, 0, 1⟩, ⟨5, 1, 1⟩,
        ⟨6, 2, 1⟩, ⟨6, 3, 1⟩ ]
    w :=
      [ ⟨0, 0, 1⟩, ⟨0, 3, 1⟩,
        ⟨1, 2, 1⟩, ⟨1, 3, -1⟩,
        ⟨2, 1, 1⟩, ⟨2, 3, 1⟩,
        ⟨3, 0, 1⟩, ⟨3, 2, 1⟩,
        ⟨4, 0, -1⟩, ⟨4, 1, 1⟩,
        ⟨5, 3, 1⟩,
        ⟨6, 0, 1⟩ ] }
#guard verifyBilinearCert b1Strassen = true

/-- B2 (accept): scaled polynomial multiplication identity (`M=2, N=2, P=3, R=3, D=2`). -/
def b2ScaledPoly : BilinearCertModel :=
  { dimM := 2, dimN := 2, dimP := 3, rankR := 3, scale := 2
    target := [⟨0, 0, 0, 1⟩, ⟨0, 1, 1, 1⟩, ⟨1, 0, 1, 1⟩, ⟨1, 1, 2, 1⟩]
    u := [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, -1⟩]
    v := [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, -1⟩]
    w := [⟨0, 0, 2⟩, ⟨0, 2, -2⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩, ⟨2, 1, -1⟩, ⟨2, 2, 1⟩] }
#guard verifyBilinearCert b2ScaledPoly = true

/-- B3 (reject): corrupted target coefficient. -/
def b3CorruptTarget : BilinearCertModel :=
  { b2ScaledPoly with target := [⟨0, 0, 0, 2⟩, ⟨0, 1, 1, 1⟩, ⟨1, 0, 1, 1⟩, ⟨1, 1, 2, 1⟩] }
#guard verifyBilinearCert b3CorruptTarget = false

/-- B4 (reject): non-positive scale (`D = 0`). -/
def b4ZeroScale : BilinearCertModel :=
  { b2ScaledPoly with scale := 0 }
#guard verifyBilinearCert b4ZeroScale = false

/-- B5 (reject): duplicate/unsorted factor entries. -/
def b5UnsortedFactors : BilinearCertModel :=
  { b2ScaledPoly with u := [⟨1, 0, 1⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨2, 1, -1⟩] }
#guard verifyBilinearCert b5UnsortedFactors = false

/-- B6 (reject): missing target term leaving nonzero contraction residual. -/
def b6MissingTargetTerm : BilinearCertModel :=
  { b2ScaledPoly with target := [⟨0, 0, 0, 1⟩, ⟨0, 1, 1, 1⟩, ⟨1, 0, 1, 1⟩] }
#guard verifyBilinearCert b6MissingTargetTerm = false

/-!
## Canonical `zed.proof` Artifact & Interface-Pinned Reuse (`sound_proof_replay_artifact`)

Model correspondence (`crates/zed-verify/src/proof_replay/` ↔ Lean):
* `Digest` ↔ `HashVal := Nat` (exact equality and canonical `<` ordering).
* `ProofCacheKey` ↔ `ProofCacheKeyModel` keyed strictly by `(obligationHash, kernelVersion,
  decidesHashes, interfaceHashes)` — never the provider implementation digest.
* `WitnessBlock` / `ProofSubjectBinding` / `ZedProofArtifact` ↔ `WitnessBlockModel` /
  `SubjectBindingModel` / `ProofArtifactModel`.
* `verify_proof_artifact_replay_only` ↔ `verifyProofArtifact`: enforces kernel version,
  strictly ascending deduplicated witnesses and subjects, BLAKE3 witness digest binding,
  canonical cache keys, zero dangling or unreferenced witnesses, and independent per-subject
  witness replay.
-/

/-- Canonical content digest abstraction supporting equality and strict `<` ordering. -/
abbrev HashVal := Nat

/-- Interface-pinned cache key model (`design/04-06 §4.3(3)`). -/
structure ProofCacheKeyModel where
  obligationHash : HashVal
  kernelVersion : Nat
  decidesHashes : List HashVal
  interfaceHashes : List HashVal
  deriving Repr, DecidableEq

/-- Constructs an interface-pinned cache key; `_providerImplHash` is ignored by construction. -/
def mkInterfacePinnedKey
    (obligationHash : HashVal)
    (kernelVersion : Nat)
    (decidesHashes : List HashVal)
    (interfaceHashes : List HashVal)
    (_providerImplHash : HashVal) : ProofCacheKeyModel :=
  { obligationHash, kernelVersion, decidesHashes, interfaceHashes }

/-- Content-addressed witness block model inside `zed.proof`. -/
structure WitnessBlockModel where
  witnessDigest : HashVal
  kindTag : Nat
  payloadDigest : HashVal
  deriving Repr, DecidableEq

/-- Subject-to-witness binding inside `zed.proof`. -/
structure SubjectBindingModel where
  subjectDigest : HashVal
  cacheKey : ProofCacheKeyModel
  witnessDigest : HashVal
  deriving Repr, DecidableEq

/-- Canonical `zed.proof` artifact decoupling subject digests from content-addressed witnesses. -/
structure ProofArtifactModel where
  kernelVersion : Nat
  subjects : List SubjectBindingModel
  witnesses : List WitnessBlockModel
  deriving Repr, DecidableEq

/-- Checks that `xs` is strictly ascending under `key` (sorted and duplicate-free). -/
def strictlyAscBy {α : Type} (key : α → Nat) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (key x < key y) && strictlyAscBy key (y :: rest)

private theorem strictlyAscBy_head_lt {α : Type} (key : α → Nat) :
    ∀ {x : α} {xs : List α},
      strictlyAscBy key (x :: xs) = true →
      ∀ (j : Nat) (hj : j < xs.length), key x < key xs[j]
  | _, [], _, j, hj => absurd hj (Nat.not_lt_zero j)
  | x, y :: rest, h, 0, _ => by
      simp only [strictlyAscBy, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
  | x, y :: rest, h, j + 1, hj => by
      simp only [strictlyAscBy, Bool.and_eq_true, decide_eq_true_eq] at h
      have hRest := strictlyAscBy_head_lt key h.2 j (Nat.lt_of_succ_lt_succ hj)
      exact Nat.lt_trans h.1 hRest

private theorem strictlyAscBy_index_lt {α : Type} (key : α → Nat) :
    ∀ {xs : List α},
      strictlyAscBy key xs = true →
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
        i < j → key xs[i] < key xs[j]
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ :: rest, h, 0, j + 1, _, hj, _ =>
      strictlyAscBy_head_lt key h j (Nat.lt_of_succ_lt_succ hj)
  | _ :: rest, h, i + 1, j + 1, hi, hj, hij => by
      have hTail : strictlyAscBy key rest = true := by
        cases rest with
        | nil => rfl
        | cons y ys =>
            simp only [strictlyAscBy, Bool.and_eq_true] at h
            exact h.2
      exact strictlyAscBy_index_lt key hTail i j
        (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

/-- Canonical ordering predicate for `ProofCacheKeyModel` digest lists. -/
def cacheKeyCanonical (k : ProofCacheKeyModel) : Bool :=
  strictlyAscBy id k.decidesHashes && strictlyAscBy id k.interfaceHashes

/-- Lookup of a witness block by content digest. -/
def findWitness (ws : List WitnessBlockModel) (d : HashVal) : Option WitnessBlockModel :=
  ws.find? (fun w => w.witnessDigest == d)

/-- Executable `--replay-only` artifact verifier parameterized over witness hashing and replay. -/
def verifyProofArtifact
    (expectedKernel : Nat)
    (hashWitness : Nat → HashVal → HashVal)
    (replayWitness : HashVal → WitnessBlockModel → Bool)
    (a : ProofArtifactModel) : Bool :=
  (a.kernelVersion == expectedKernel) &&
  strictlyAscBy WitnessBlockModel.witnessDigest a.witnesses &&
  strictlyAscBy SubjectBindingModel.subjectDigest a.subjects &&
  a.witnesses.all (fun w => w.witnessDigest == hashWitness w.kindTag w.payloadDigest) &&
  a.subjects.all (fun s =>
    cacheKeyCanonical s.cacheKey &&
    (s.cacheKey.obligationHash == s.subjectDigest) &&
    (s.cacheKey.kernelVersion == expectedKernel) &&
    match findWitness a.witnesses s.witnessDigest with
    | none => false
    | some w => replayWitness s.subjectDigest w) &&
  a.witnesses.all (fun w => a.subjects.any (fun s => s.witnessDigest == w.witnessDigest))

/-- Soundness of canonical `zed.proof` verification and interface-pinned reuse:
    1. Kernel version matches `expectedKernel`.
    2. Subjects are strictly ascending (pairwise distinct `subjectDigest`).
    3. Every subject has a canonical cache key and binds to a digest-checked witness
       accepted by `replayWitness`.
    4. Every witness block is referenced by at least one subject (no smuggled payloads).
    5. Swapping two distinct provider implementation hashes (`impl1 ≠ impl2`) yields an
       identical `ProofCacheKeyModel` and reuses verified replay without re-checking. -/
theorem sound_proof_replay_artifact
    (expectedKernel : Nat)
    (hashWitness : Nat → HashVal → HashVal)
    (replayWitness : HashVal → WitnessBlockModel → Bool)
    (a : ProofArtifactModel)
    (h : verifyProofArtifact expectedKernel hashWitness replayWitness a = true) :
    a.kernelVersion = expectedKernel ∧
    (∀ i j (hi : i < a.subjects.length) (hj : j < a.subjects.length),
      i < j → (a.subjects[i]).subjectDigest < (a.subjects[j]).subjectDigest) ∧
    (∀ s, s ∈ a.subjects →
      cacheKeyCanonical s.cacheKey = true ∧
      s.cacheKey.obligationHash = s.subjectDigest ∧
      s.cacheKey.kernelVersion = expectedKernel ∧
      ∃ w, w ∈ a.witnesses ∧
        w.witnessDigest = s.witnessDigest ∧
        w.witnessDigest = hashWitness w.kindTag w.payloadDigest ∧
        replayWitness s.subjectDigest w = true) ∧
    (∀ w, w ∈ a.witnesses → ∃ s, s ∈ a.subjects ∧ s.witnessDigest = w.witnessDigest) ∧
    (∀ obl kv dec iface impl1 impl2,
      mkInterfacePinnedKey obl kv dec iface impl1 =
      mkInterfacePinnedKey obl kv dec iface impl2) := by
  unfold verifyProofArtifact at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hKV : a.kernelVersion = expectedKernel := h.1.1.1.1.1
  have hSubjAsc : strictlyAscBy SubjectBindingModel.subjectDigest a.subjects = true := h.1.1.1.2
  have hWitHash := List.all_eq_true.mp h.1.1.2
  have hSubjAll := List.all_eq_true.mp h.1.2
  have hWitRef := List.all_eq_true.mp h.2
  refine ⟨hKV, ?_, ?_, ?_, ?_⟩
  · exact strictlyAscBy_index_lt SubjectBindingModel.subjectDigest hSubjAsc
  · intro s hs
    have hS := hSubjAll s hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hS
    refine ⟨hS.1.1.1, hS.1.1.2, hS.1.2, ?_⟩
    cases hFind : findWitness a.witnesses s.witnessDigest with
    | none =>
        rw [hFind] at hS
        exact Bool.noConfusion hS.2
    | some w =>
        rw [hFind] at hS
        unfold findWitness at hFind
        have hwMem : w ∈ a.witnesses := List.mem_of_find?_eq_some hFind
        have hwBeq : (w.witnessDigest == s.witnessDigest) = true :=
          List.find?_some (p := fun (x : WitnessBlockModel) => x.witnessDigest == s.witnessDigest) hFind
        have hwDig : w.witnessDigest = s.witnessDigest := beq_iff_eq.mp hwBeq
        have hwHash : w.witnessDigest = hashWitness w.kindTag w.payloadDigest :=
          beq_iff_eq.mp (hWitHash w hwMem)
        exact ⟨w, hwMem, hwDig, hwHash, hS.2⟩
  · intro w hw
    have hAny := List.any_eq_true.mp (hWitRef w hw)
    rcases hAny with ⟨s, hs, hEq⟩
    exact ⟨s, hs, beq_iff_eq.mp hEq⟩
  · intro obl kv dec iface impl1 impl2
    rfl

/--
info: 'ZedVerify.sound_proof_replay_artifact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sound_proof_replay_artifact

/-! ### Conformance Vectors for `verifyProofArtifact` (`P1`–`P6`) -/

private def sampleHashWitness (kindTag : Nat) (payloadDigest : HashVal) : HashVal :=
  kindTag * 1000 + payloadDigest

private def sampleReplayWitness (_subject : HashVal) (w : WitnessBlockModel) : Bool :=
  w.payloadDigest != 999

/-- P1 (accept): 2 subjects sharing 1 deduplicated witness block + provider-swap key invariance. -/
def p1SharedWitness : ProofArtifactModel :=
  { kernelVersion := 1
    witnesses := [⟨3042, 3, 42⟩]
    subjects :=
      [ ⟨10, mkInterfacePinnedKey 10 1 [11, 22] [100, 200] 1001, 3042⟩,
        ⟨20, mkInterfacePinnedKey 20 1 [11, 22] [100, 200] 2002, 3042⟩ ] }
#guard verifyProofArtifact 1 sampleHashWitness sampleReplayWitness p1SharedWitness = true
#guard mkInterfacePinnedKey 10 1 [11, 22] [100, 200] 1001 ==
       mkInterfacePinnedKey 10 1 [11, 22] [100, 200] 2002

/-- P2 (reject): mismatched proof kernel version. -/
def p2WrongKernel : ProofArtifactModel :=
  { p1SharedWitness with kernelVersion := 2 }
#guard verifyProofArtifact 1 sampleHashWitness sampleReplayWitness p2WrongKernel = false

/-- P3 (reject): tampered witness digest (`3043 ≠ sampleHashWitness 3 42`). -/
def p3TamperedWitness : ProofArtifactModel :=
  { p1SharedWitness with witnesses := [⟨3043, 3, 42⟩] }
#guard verifyProofArtifact 1 sampleHashWitness sampleReplayWitness p3TamperedWitness = false

/-- P4 (reject): unsorted/duplicate subjects. -/
def p4UnsortedSubjects : ProofArtifactModel :=
  { p1SharedWitness with
    subjects :=
      [ ⟨20, mkInterfacePinnedKey 20 1 [11, 22] [100, 200] 1001, 3042⟩,
        ⟨10, mkInterfacePinnedKey 10 1 [11, 22] [100, 200] 2002, 3042⟩ ] }
#guard verifyProofArtifact 1 sampleHashWitness sampleReplayWitness p4UnsortedSubjects = false

/-- P5 (reject): dangling missing witness reference. -/
def p5MissingWitness : ProofArtifactModel :=
  { p1SharedWitness with
    subjects := [⟨10, mkInterfacePinnedKey 10 1 [11, 22] [100, 200] 1001, 7777⟩] }
#guard verifyProofArtifact 1 sampleHashWitness sampleReplayWitness p5MissingWitness = false

/-- P6 (reject): unreferenced witness block or rejected underlying replay. -/
def p6UnreferencedWitness : ProofArtifactModel :=
  { p1SharedWitness with witnesses := [⟨3042, 3, 42⟩, ⟨5099, 5, 99⟩] }
#guard verifyProofArtifact 1 sampleHashWitness sampleReplayWitness p6UnreferencedWitness = false

def p6bFailedReplay : ProofArtifactModel :=
  { kernelVersion := 1
    witnesses := [⟨3999, 3, 999⟩]
    subjects := [⟨10, mkInterfacePinnedKey 10 1 [11] [100] 1001, 3999⟩] }
#guard verifyProofArtifact 1 sampleHashWitness sampleReplayWitness p6bFailedReplay = false

/-- P7 (reject): cache-poisoning / obligation-substitution (`obligationHash ≠ subjectDigest`). -/
def p7CachePoisoning : ProofArtifactModel :=
  { kernelVersion := 1
    witnesses := [⟨3042, 3, 42⟩]
    subjects := [⟨10, mkInterfacePinnedKey 999 1 [11] [100] 1001, 3042⟩] }
#guard verifyProofArtifact 1 sampleHashWitness sampleReplayWitness p7CachePoisoning = false

/-!
  =============================================================================
  Scope Graph Reachability, Specificity (`D < P < I < W`), Shadowing, and
  Per-Symbol Incremental Early Cutoff Soundness (`design/02-02 §2.5`)
  =============================================================================
-/

/-- Zed's four normative Scope Graph edge labels (`design/02-02 §2.5`). -/
inductive ScopeEdgeLabel where
  | D  -- Direct declaration
  | P  -- Lexical parent
  | I  -- Explicit unit / selective import
  | W  -- Wildcard / prelude import
  deriving Repr, DecidableEq

/-- Disjoint symbol namespaces enforcing one-meaning-per-category isolation. -/
inductive ScopeNs where
  | value
  | type
  | unit
  deriving Repr, DecidableEq

/-- Canonical specificity rank encoding `D < P < I < W`. -/
def scopeEdgeRank : ScopeEdgeLabel → Nat
  | .D => 0
  | .P => 1
  | .I => 2
  | .W => 3

/-- Strict edge specificity relation `a < b` (`D < P < I < W`). -/
def scopeEdgeLt (a b : ScopeEdgeLabel) : Prop :=
  scopeEdgeRank a < scopeEdgeRank b

/-- Inductive path well-formedness matching regex `P* (I | W)? D`. -/
inductive ScopePathWF : List ScopeEdgeLabel → Prop where
  | decl : ScopePathWF [.D]
  | importDecl : ScopePathWF [.I, .D]
  | wildDecl : ScopePathWF [.W, .D]
  | parent {rest : List ScopeEdgeLabel} : ScopePathWF rest → ScopePathWF (.P :: rest)

/-- Executable boolean recognizer for path well-formedness regex `P* (I | W)? D`. -/
def scopePathWFCheck : List ScopeEdgeLabel → Bool
  | [.D] => true
  | [.I, .D] => true
  | [.W, .D] => true
  | .P :: rest => scopePathWFCheck rest
  | _ => false

theorem scopePathWF_iff_check : ∀ p : List ScopeEdgeLabel,
    ScopePathWF p ↔ scopePathWFCheck p = true
  | [] => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | [.D] => ⟨(fun _ => rfl), (fun _ => .decl)⟩
  | [.P] => ⟨(fun h => by cases h with | parent h0 => cases h0), (fun h => Bool.noConfusion h)⟩
  | [.I] => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | [.W] => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | [.I, .D] => ⟨(fun _ => rfl), (fun _ => .importDecl)⟩
  | [.W, .D] => ⟨(fun _ => rfl), (fun _ => .wildDecl)⟩
  | .P :: rest => by
      constructor
      · intro h
        cases h with
        | parent hr => exact (scopePathWF_iff_check rest).mp hr
      · intro h
        exact .parent ((scopePathWF_iff_check rest).mpr h)
  | .D :: _ :: _ => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | .I :: .D :: _ :: _ => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | .I :: .P :: _ => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | .I :: .I :: _ => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | .I :: .W :: _ => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | .W :: .D :: _ :: _ => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | .W :: .P :: _ => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | .W :: .I :: _ => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩
  | .W :: .W :: _ => ⟨(fun h => by cases h), (fun h => Bool.noConfusion h)⟩

/-- Decidability of `ScopePathWF` (`P* (I | W)? D`) witnessed directly by `scopePathWFCheck`. -/
theorem scope_path_well_formed_decidable (p : List ScopeEdgeLabel) :
    (ScopePathWF p ↔ scopePathWFCheck p = true) ∧ (ScopePathWF p ∨ ¬ ScopePathWF p) := by
  have hIff := scopePathWF_iff_check p
  refine ⟨hIff, ?_⟩
  cases h : scopePathWFCheck p
  · exact Or.inr (fun hw => by rw [hIff.mp hw] at h; exact Bool.noConfusion h)
  · exact Or.inl (hIff.mpr h)

/-- `scopeEdgeLt` is a strict total order on `{D, P, I, W}` with exact chain `D < P < I < W`. -/
theorem specificity_strict_total_order :
    (scopeEdgeLt .D .P ∧ scopeEdgeLt .P .I ∧ scopeEdgeLt .I .W) ∧
    (∀ a, ¬ scopeEdgeLt a a) ∧
    (∀ a b, scopeEdgeLt a b → ¬ scopeEdgeLt b a) ∧
    (∀ a b c, scopeEdgeLt a b → scopeEdgeLt b c → scopeEdgeLt a c) ∧
    (∀ a b, scopeEdgeLt a b ∨ a = b ∨ scopeEdgeLt b a) := by
  refine ⟨⟨by simp [scopeEdgeLt, scopeEdgeRank], by simp [scopeEdgeLt, scopeEdgeRank], by simp [scopeEdgeLt, scopeEdgeRank]⟩, ?_, ?_, ?_, ?_⟩
  · intro a h; unfold scopeEdgeLt at h; omega
  · intro a b h1 h2; unfold scopeEdgeLt at h1 h2; omega
  · intro a b c h1 h2; unfold scopeEdgeLt at h1 h2 ⊢; omega
  · intro a b
    cases a <;> cases b <;> first
      | exact Or.inl (by dsimp [scopeEdgeLt, scopeEdgeRank]; decide)
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (by dsimp [scopeEdgeLt, scopeEdgeRank]; decide))

/-- Lexicographic path specificity induced by `D < P < I < W`. -/
def pathLexLt : List ScopeEdgeLabel → List ScopeEdgeLabel → Bool
  | [], _ :: _ => true
  | _, [] => false
  | a :: xs, b :: ys =>
      if scopeEdgeRank a < scopeEdgeRank b then true
      else if scopeEdgeRank b < scopeEdgeRank a then false
      else pathLexLt xs ys

/-- Pure lexical path `P^k D` of `k` parent hops followed by declaration `D`. -/
def lexicalPath (k : Nat) : List ScopeEdgeLabel :=
  List.replicate k .P ++ [.D]

/-- Retains only specificity-minimal paths from a candidate path set. -/
def minimalPaths (cands : List (List ScopeEdgeLabel)) : List (List ScopeEdgeLabel) :=
  cands.filter (fun p => !cands.any (fun q => pathLexLt q p))

theorem lexicalPath_wf (k : Nat) : ScopePathWF (lexicalPath k) := by
  induction k with
  | zero => exact .decl
  | succ n ih => exact .parent ih

theorem lexicalPath_lt_import (k : Nat) :
    pathLexLt (lexicalPath k) [.I, .D] = true ∧ pathLexLt [.I, .D] (lexicalPath k) = false := by
  cases k with
  | zero => constructor <;> rfl
  | succ _ => constructor <;> rfl

theorem lexicalPath_lt_wild (k : Nat) :
    pathLexLt (lexicalPath k) [.W, .D] = true ∧ pathLexLt [.W, .D] (lexicalPath k) = false := by
  cases k with
  | zero => constructor <;> rfl
  | succ _ => constructor <;> rfl

/-- Any lexical binding `P^k D` strictly beats both explicit imports (`I D`) and
    wildcard/prelude imports (`W D`), and import paths never survive minimization
    when a lexical binding is present in the candidate set. -/
theorem local_shadows_import_never_ambiguous
    (k : Nat)
    (cands : List (List ScopeEdgeLabel))
    (hLoc : lexicalPath k ∈ cands) :
    ScopePathWF (lexicalPath k) ∧
    pathLexLt (lexicalPath k) [.I, .D] = true ∧
    pathLexLt (lexicalPath k) [.W, .D] = true ∧
    [.I, .D] ∉ minimalPaths cands ∧
    [.W, .D] ∉ minimalPaths cands := by
  have hI := (lexicalPath_lt_import k).1
  have hW := (lexicalPath_lt_wild k).1
  refine ⟨lexicalPath_wf k, hI, hW, ?_, ?_⟩
  · intro hMem
    unfold minimalPaths at hMem
    have hPred := (List.mem_filter.mp hMem).2
    have hAny : cands.any (fun q => pathLexLt q [.I, .D]) = true :=
      List.any_eq_true.mpr ⟨lexicalPath k, hLoc, hI⟩
    rw [hAny] at hPred
    exact Bool.noConfusion hPred
  · intro hMem
    unfold minimalPaths at hMem
    have hPred := (List.mem_filter.mp hMem).2
    have hAny : cands.any (fun q => pathLexLt q [.W, .D]) = true :=
      List.any_eq_true.mpr ⟨lexicalPath k, hLoc, hW⟩
    rw [hAny] at hPred
    exact Bool.noConfusion hPred

/-- Outgoing per-symbol dependency query `(target_unit, symbol_name, Namespace)`. -/
structure SymbolQueryModel where
  unitId : Nat
  symId : Nat
  ns : ScopeNs
  deriving Repr, DecidableEq

/-- Per-export alpha-normalized fingerprint oracle `(unit, sym, ns) ↦ DefFingerprint`. -/
abbrev ExportFingerprintTable := Nat → Nat → ScopeNs → Nat

/-- Resolved outgoing binding vector for a downstream unit's query table. -/
def resolveQueriedBindings
    (exports : ExportFingerprintTable)
    (queries : List SymbolQueryModel) : List (SymbolQueryModel × Nat) :=
  queries.map (fun q => (q, exports q.unitId q.symId q.ns))

/-- Soundness of `CutoffGranularity::PerSymbolQuery`:
    if every outgoing `(unit, sym, ns)` query recorded by a downstream unit
    has an identical `DefFingerprint` after an upstream edit (including absent
    fingerprints for wildcard/shadowing queries), the downstream unit's resolved
    binding table is bit-for-bit identical (`=`) and safely cuts off without
    recompilation. -/
theorem per_symbol_cutoff_sound
    (oldExports newExports : ExportFingerprintTable)
    (queries : List SymbolQueryModel)
    (hUnchanged : ∀ q, q ∈ queries →
      oldExports q.unitId q.symId q.ns = newExports q.unitId q.symId q.ns) :
    resolveQueriedBindings oldExports queries = resolveQueriedBindings newExports queries := by
  unfold resolveQueriedBindings
  induction queries with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.map]
      have hHead : oldExports q.unitId q.symId q.ns = newExports q.unitId q.symId q.ns :=
        hUnchanged q (List.Mem.head qs)
      have hTail :
          qs.map (fun x => (x, oldExports x.unitId x.symId x.ns)) =
          qs.map (fun x => (x, newExports x.unitId x.symId x.ns)) :=
        ih (fun x hx => hUnchanged x (List.Mem.tail q hx))
      rw [hHead, hTail]

/--
info: 'ZedVerify.scope_path_well_formed_decidable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms scope_path_well_formed_decidable

/--
info: 'ZedVerify.specificity_strict_total_order' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms specificity_strict_total_order

/--
info: 'ZedVerify.local_shadows_import_never_ambiguous' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms local_shadows_import_never_ambiguous

/--
info: 'ZedVerify.per_symbol_cutoff_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms per_symbol_cutoff_sound

/-! ### Conformance Vectors for Scope Graph & Per-Symbol Cutoff (`SG1`–`SG8`) -/

-- Positive path well-formedness (`P* (I | W)? D`)
#guard scopePathWFCheck [.D] = true
#guard scopePathWFCheck [.P, .D] = true
#guard scopePathWFCheck [.P, .P, .I, .D] = true
#guard scopePathWFCheck [.P, .W, .D] = true

-- Negative path well-formedness (rejects empty, missing `D`, transitive `I I D` / `W I D` / `I P D`)
#guard scopePathWFCheck [] = false
#guard scopePathWFCheck [.P] = false
#guard scopePathWFCheck [.I, .I, .D] = false
#guard scopePathWFCheck [.W, .I, .D] = false
#guard scopePathWFCheck [.I, .P, .D] = false
#guard scopePathWFCheck [.D, .P] = false

-- Specificity & shadowing (`D < P D < P P D < I D < W D`)
#guard pathLexLt [.D] [.P, .D] = true
#guard pathLexLt [.P, .D] [.P, .P, .D] = true
#guard pathLexLt [.P, .P, .D] [.I, .D] = true
#guard pathLexLt [.I, .D] [.W, .D] = true
#guard pathLexLt [.W, .D] [.I, .D] = false
#guard minimalPaths [[.I, .D], [.W, .D], [.P, .D]] == [[.P, .D]]
#guard minimalPaths [[.I, .D], [.W, .D]] == [[.I, .D]]

-- Per-symbol cutoff positive (editing unqueried export `sym 2` leaves `sym 1` queries identical)
private def sgOldExports : ExportFingerprintTable
  | 1, 1, .value => 101
  | 1, 2, .value => 202
  | _, _, _ => 0

private def sgNewExportsUnqueriedEdit : ExportFingerprintTable
  | 1, 1, .value => 101
  | 1, 2, .value => 999
  | _, _, _ => 0

private def sgNewExportsQueriedEdit : ExportFingerprintTable
  | 1, 1, .value => 777
  | 1, 2, .value => 202
  | _, _, _ => 0

private def sgDownstreamQueries : List SymbolQueryModel :=
  [⟨1, 1, .value⟩, ⟨1, 3, .type⟩]

#guard resolveQueriedBindings sgOldExports sgDownstreamQueries ==
       resolveQueriedBindings sgNewExportsUnqueriedEdit sgDownstreamQueries
#guard resolveQueriedBindings sgOldExports sgDownstreamQueries !=
       resolveQueriedBindings sgNewExportsQueriedEdit sgDownstreamQueries

/-! ### Reference-Closure Soundness for `compute_closed_export_summaries` (`B2` / `N5`) -/

/-- Same-unit declaration graph `(ownDigest, directRefs)` backing
    `compute_closed_export_summaries` (`crates/zed-resolve/src/export_hash_symbol.rs`). -/
structure UnitDeclGraph where
  ownDigest : Nat → Nat
  refs : Nat → List Nat

/-- Transitive reachability within `fuel` hops in a `UnitDeclGraph`. -/
inductive ReachesIn (g : UnitDeclGraph) : Nat → Nat → Nat → Prop where
  | refl (u k : Nat) : ReachesIn g k u u
  | step {u w v k : Nat} (hEdge : w ∈ g.refs u) (hTail : ReachesIn g k w v) :
      ReachesIn g (k + 1) u v

/-- Closed-export agreement at root `u`: every declaration `v` reachable from `u`
    within any hop count `k` has an identical own digest and outgoing reference list
    in both `g1` and `g2` (models collision-free SCC closure fingerprints `0xF4`/`0xF5`/`0xF6`). -/
def ClosedAgreement (g1 g2 : UnitDeclGraph) (u : Nat) : Prop :=
  ∀ k v, ReachesIn g1 k u v → g1.ownDigest v = g2.ownDigest v ∧ g1.refs v = g2.refs v

/-- Callee-first SCC induction step: if `u` matches on its own digest and direct
    references, and every direct referent `w ∈ g1.refs u` satisfies `ClosedAgreement`,
    then `u` itself satisfies `ClosedAgreement`. -/
theorem closed_agreement_of_local_and_refs
    (g1 g2 : UnitDeclGraph) (u : Nat)
    (hOwn : g1.ownDigest u = g2.ownDigest u)
    (hRefs : g1.refs u = g2.refs u)
    (hSucc : ∀ w, w ∈ g1.refs u → ClosedAgreement g1 g2 w) :
    ClosedAgreement g1 g2 u := by
  intro k v hReach
  cases hReach with
  | refl => exact ⟨hOwn, hRefs⟩
  | step hEdge hTail => exact hSucc _ hEdge _ _ hTail

/-- Transitive reference-closure soundness of `CutoffGranularity::PerSymbolQuery`:
    when every queried upstream export satisfies `ClosedAgreement` (guaranteed under
    collision-free `compute_closed_export_summaries` when its closed `DefFingerprint`
    is unchanged), EVERY same-unit declaration `v` transitively reached from any
    queried export (type alias, struct, constant, transitive callee, or receiver
    method) is guaranteed bit-for-bit unchanged across the edit. -/
theorem per_symbol_closed_cutoff_sound
    (oldUnits newUnits : Nat → UnitDeclGraph)
    (queries : List SymbolQueryModel)
    (hClosed : ∀ q, q ∈ queries → ClosedAgreement (oldUnits q.unitId) (newUnits q.unitId) q.symId) :
    ∀ q, q ∈ queries → ∀ k v, ReachesIn (oldUnits q.unitId) k q.symId v →
      (oldUnits q.unitId).ownDigest v = (newUnits q.unitId).ownDigest v ∧
      (oldUnits q.unitId).refs v = (newUnits q.unitId).refs v := by
  intro q hq k v hReach
  exact hClosed q hq k v hReach

/--
info: 'ZedVerify.closed_agreement_of_local_and_refs' does not depend on any axioms
-/
#guard_msgs in
#print axioms closed_agreement_of_local_and_refs

/--
info: 'ZedVerify.per_symbol_closed_cutoff_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms per_symbol_closed_cutoff_sound

/-- Executable bounded reference-closure summary over a `UnitDeclGraph` (for `#guard` vectors). -/
private def closedSummaryBounded (g : UnitDeclGraph) : Nat → Nat → List (Nat × Nat)
  | 0, u => [(u, g.ownDigest u)]
  | k + 1, u =>
      (u, g.ownDigest u) :: (g.refs u).flatMap (fun w => closedSummaryBounded g k w)

-- Unit `u`: `foo (1) -> mid (2) -> T (3)`, unrelated `bar (4)`.
private def refGraphBase : UnitDeclGraph :=
  { ownDigest := fun | 1 => 10 | 2 => 20 | 3 => 30 | 4 => 40 | _ => 0
    refs := fun | 1 => [2] | 2 => [3] | _ => [] }

private def refGraphEditBar : UnitDeclGraph :=
  { refGraphBase with ownDigest := fun | 1 => 10 | 2 => 20 | 3 => 30 | 4 => 999 | _ => 0 }

private def refGraphEditT : UnitDeclGraph :=
  { refGraphBase with ownDigest := fun | 1 => 10 | 2 => 20 | 3 => 777 | 4 => 40 | _ => 0 }

#guard closedSummaryBounded refGraphBase 4 1 == closedSummaryBounded refGraphEditBar 4 1
#guard closedSummaryBounded refGraphBase 4 1 != closedSummaryBounded refGraphEditT 4 1

/-! ### Closed-Fingerprint Soundness: equal collision-free unfoldings imply `ClosedAgreement` (`I2.11`) -/

/-- Collision-free closed reference-graph unfolding to depth `k` from root `u`,
    carrying each declaration's identifier and own digest along every path. -/
inductive ClosedSummary where
  | node (sym own : Nat) (succs : List ClosedSummary)

/-- Depth-`k` reference-graph unfolding rooted at declaration `u`. -/
def closedSummary (g : UnitDeclGraph) : Nat → Nat → ClosedSummary
  | 0, u => .node u (g.ownDigest u) []
  | k + 1, u => .node u (g.ownDigest u) ((g.refs u).map (closedSummary g k))

theorem closedSummary_sym_eq (g1 g2 : UnitDeclGraph) (k a b : Nat)
    (h : closedSummary g1 k a = closedSummary g2 k b) : a = b := by
  cases k with
  | zero => injection h
  | succ k => injection h

theorem refs_eq_of_map_summary_eq (g1 g2 : UnitDeclGraph) (k : Nat) :
    ∀ (l1 l2 : List Nat),
      l1.map (closedSummary g1 k) = l2.map (closedSummary g2 k) → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
      injection h with hHead hTail
      have hab : a = b := closedSummary_sym_eq g1 g2 k a b hHead
      have hRest : as = bs := refs_eq_of_map_summary_eq g1 g2 k as bs hTail
      rw [hab, hRest]

theorem mem_map_summary_eq (g1 g2 : UnitDeclGraph) (k : Nat) :
    ∀ (l : List Nat),
      l.map (closedSummary g1 k) = l.map (closedSummary g2 k) →
      ∀ w, w ∈ l → closedSummary g1 k w = closedSummary g2 k w
  | [], _, _, hMem => by cases hMem
  | _ :: as, h, w, hMem => by
      injection h with hHead hTail
      cases hMem with
      | head => exact hHead
      | tail _ hIn => exact mem_map_summary_eq g1 g2 k as hTail w hIn

theorem refs_eq_of_summary_eq (g1 g2 : UnitDeclGraph) (u : Nat)
    (hEq : ∀ k, closedSummary g1 k u = closedSummary g2 k u) :
    g1.refs u = g2.refs u := by
  have h1 := hEq 1
  injection h1 with _ _ hMap
  exact refs_eq_of_map_summary_eq g1 g2 0 (g1.refs u) (g2.refs u) hMap

theorem closed_agreement_of_summary_eq (g1 g2 : UnitDeclGraph) :
    ∀ (n u v : Nat), ReachesIn g1 n u v →
      (∀ k, closedSummary g1 k u = closedSummary g2 k u) →
      g1.ownDigest v = g2.ownDigest v ∧ g1.refs v = g2.refs v := by
  intro n u v hReach
  induction hReach with
  | refl u k =>
      intro hEq
      have h0 := hEq 0
      injection h0 with _ hOwn _
      exact ⟨hOwn, refs_eq_of_summary_eq g1 g2 u hEq⟩
  | @step u w v k hEdge _ ih =>
      intro hEq
      apply ih
      intro j
      have hj := hEq (j + 1)
      injection hj with _ _ hMap
      have hRefs := refs_eq_of_summary_eq g1 g2 u hEq
      rw [← hRefs] at hMap
      exact mem_map_summary_eq g1 g2 j (g1.refs u) hMap w hEdge

/-- Axiom-free closed-fingerprint soundness theorem: if two unit declaration
    graphs have identical depth-`k` reference-graph unfoldings at root `u` for all
    `k`, then they satisfy `ClosedAgreement` (identical `ownDigest` and `refs`
    at every transitively reachable declaration `v`). -/
theorem closed_fingerprint_sound (g1 g2 : UnitDeclGraph) (u : Nat)
    (hEq : ∀ k, closedSummary g1 k u = closedSummary g2 k u) :
    ClosedAgreement g1 g2 u := by
  intro k v hReach
  exact closed_agreement_of_summary_eq g1 g2 k u v hReach hEq

/--
info: 'ZedVerify.closed_fingerprint_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms closed_fingerprint_sound

/-!
## Boundary-Only IEEE-754 NaN Canonicalization Soundness (Track 2 Phase 1)

Proves that eliding per-op NaN canonicalization on interior unboxed `f32`/`f64`
SSA operations (`fneg`, `fabs`, `fadd`, `fsub`, `fmul`, `fdiv`, `sqrt`, `floor`,
`ceil`, `trunc`, `roundEven`, `fmin`, `fmax`, `fma`, `fpromote`, `fdemote`) while
canonicalizing ONLY at observable boundaries (`box_to_word`, `abi_dual`, SIMD
scalar returns) and on the sign-source operand (`arg1`) of `fcopysign` produces
bit-for-bit identical observable results and comparison outcomes to per-op
canonicalization — and proves by constructive counterexample that omitting
`copysign`'s 2nd-operand canonicalization is unsound.
-/

/-- Abstract IEEE-754 float carrier distinguishing finite sign/magnitude from arbitrary NaN sign/payload. -/
inductive IeeeVal where
  | finite (sign : Bool) (mag : Nat)
  | nan (sign : Bool) (payload : Nat)
  deriving Repr, DecidableEq

/-- Canonical quiet positive NaN normalization (`CANON_NAN_BITS = 0x7ff8_0000_0000_0000`). -/
def canonNan : IeeeVal → IeeeVal
  | .finite s m => .finite s m
  | .nan _ _ => .nan false 0

/-- Two IEEE-754 values are NaN-equivalent iff they have identical canonicalizations. -/
def NanEquiv (a b : IeeeVal) : Prop := canonNan a = canonNan b

theorem canonNan_idem (v : IeeeVal) : canonNan (canonNan v) = canonNan v := by
  cases v <;> rfl

/-- Raw IEEE-754 `fcopysign(x, y)`: copies `y`'s sign bit (even when `y` is NaN) onto `x`. -/
def copysignRaw (x y : IeeeVal) : IeeeVal :=
  let sy := match y with
    | .finite s _ => s
    | .nan s _ => s
  match x with
  | .finite _ m => .finite sy m
  | .nan _ p => .nan sy p

theorem copysignRaw_nan_compat (x₁ x₂ y : IeeeVal) (hx : NanEquiv x₁ x₂) :
    NanEquiv (copysignRaw x₁ (canonNan y)) (copysignRaw x₂ (canonNan y)) := by
  unfold NanEquiv at hx ⊢
  cases x₁ with
  | finite s₁ m₁ =>
      cases x₂ with
      | finite s₂ m₂ =>
          cases hx
          cases y <;> rfl
      | nan _ _ => cases hx
  | nan _ _ =>
      cases x₂ with
      | finite _ _ => cases hx
      | nan _ _ => cases y <;> rfl

/-- Interior unboxed unary float operations (`ssa_prim.rs`, `intrinsics_emit.rs`, `abi_map.rs`). -/
inductive FloatUnOp where
  | fneg | fabs | sqrt | floor | ceil | trunc | roundEven | fpromote | fdemote
  deriving Repr, DecidableEq

/-- Interior unboxed binary float operations (`ssa_prim.rs`, `intrinsics_emit.rs`). -/
inductive FloatBinOp where
  | fadd | fsub | fmul | fdiv | fmin | fmax
  deriving Repr, DecidableEq

/-- IEEE-754 scalar comparison predicates (`ssa_prim.rs::float_cmp_cc`). -/
inductive FloatCmpOp where
  | feq | fne | flt | fle | fgt | fge
  deriving Repr, DecidableEq

/-- Hardware IEEE-754 operation semantics closed under NaN equivalence. -/
structure FloatOps where
  unOp : FloatUnOp → IeeeVal → IeeeVal
  binOp : FloatBinOp → IeeeVal → IeeeVal → IeeeVal
  fmaOp : IeeeVal → IeeeVal → IeeeVal → IeeeVal
  cmpOp : FloatCmpOp → IeeeVal → IeeeVal → Bool
  unOp_compat : ∀ op a b, NanEquiv a b → NanEquiv (unOp op a) (unOp op b)
  binOp_compat : ∀ op a₁ a₂ b₁ b₂,
    NanEquiv a₁ a₂ → NanEquiv b₁ b₂ → NanEquiv (binOp op a₁ b₁) (binOp op a₂ b₂)
  fmaOp_compat : ∀ a₁ a₂ b₁ b₂ c₁ c₂,
    NanEquiv a₁ a₂ → NanEquiv b₁ b₂ → NanEquiv c₁ c₂ →
    NanEquiv (fmaOp a₁ b₁ c₁) (fmaOp a₂ b₂ c₂)
  cmpOp_compat : ∀ op a₁ a₂ b₁ b₂,
    NanEquiv a₁ a₂ → NanEquiv b₁ b₂ → cmpOp op a₁ b₁ = cmpOp op a₂ b₂

/-- Unboxed floating-point SSA expression DAG/tree. -/
inductive FloatExpr where
  | lit (v : IeeeVal)
  | un (op : FloatUnOp) (e : FloatExpr)
  | bin (op : FloatBinOp) (a b : FloatExpr)
  | fma (a b c : FloatExpr)
  | copysign (x y : FloatExpr)

/-- Reference per-op canonicalizing evaluator (`zed-kernel` / eager NaN canonicalization). -/
def evalPerOp (ops : FloatOps) : FloatExpr → IeeeVal
  | .lit v => canonNan v
  | .un op e => canonNan (ops.unOp op (evalPerOp ops e))
  | .bin op a b => canonNan (ops.binOp op (evalPerOp ops a) (evalPerOp ops b))
  | .fma a b c => canonNan (ops.fmaOp (evalPerOp ops a) (evalPerOp ops b) (evalPerOp ops c))
  | .copysign x y => canonNan (copysignRaw (evalPerOp ops x) (evalPerOp ops y))

/-- Boundary-only evaluator: interior ops stay raw; ONLY `copysign`'s 2nd operand canonicalizes. -/
def evalBoundary (ops : FloatOps) : FloatExpr → IeeeVal
  | .lit v => v
  | .un op e => ops.unOp op (evalBoundary ops e)
  | .bin op a b => ops.binOp op (evalBoundary ops a) (evalBoundary ops b)
  | .fma a b c => ops.fmaOp (evalBoundary ops a) (evalBoundary ops b) (evalBoundary ops c)
  | .copysign x y => copysignRaw (evalBoundary ops x) (canonNan (evalBoundary ops y))

theorem evalPerOp_canonical (ops : FloatOps) (e : FloatExpr) :
    canonNan (evalPerOp ops e) = evalPerOp ops e := by
  cases e <;> exact canonNan_idem _

theorem evalBoundary_nanEquiv_evalPerOp (ops : FloatOps) (e : FloatExpr) :
    NanEquiv (evalBoundary ops e) (evalPerOp ops e) := by
  induction e with
  | lit v =>
      unfold NanEquiv evalBoundary evalPerOp
      exact (canonNan_idem v).symm
  | un op a ih =>
      unfold NanEquiv evalBoundary evalPerOp
      rw [canonNan_idem]
      exact ops.unOp_compat op _ _ ih
  | bin op a b iha ihb =>
      unfold NanEquiv evalBoundary evalPerOp
      rw [canonNan_idem]
      exact ops.binOp_compat op _ _ _ _ iha ihb
  | fma a b c iha ihb ihc =>
      unfold NanEquiv evalBoundary evalPerOp
      rw [canonNan_idem]
      exact ops.fmaOp_compat _ _ _ _ _ _ iha ihb ihc
  | copysign x y ihx ihy =>
      unfold evalBoundary evalPerOp
      have hy : canonNan (evalBoundary ops y) = evalPerOp ops y := by
        unfold NanEquiv at ihy
        rw [evalPerOp_canonical] at ihy
        exact ihy
      have h1 : NanEquiv (copysignRaw (evalBoundary ops x) (canonNan (evalBoundary ops y)))
          (copysignRaw (evalPerOp ops x) (canonNan (evalBoundary ops y))) :=
        copysignRaw_nan_compat _ _ _ ihx
      unfold NanEquiv at h1 ⊢
      rw [canonNan_idem, ← hy]
      exact h1

/-- Master Track 2 Phase 1 soundness theorem: canonicalizing once at an observable boundary
    (`box_to_word`, `abi_dual`, SIMD scalar return) yields bit-for-bit identical output to
    canonicalizing after every floating-point instruction. -/
theorem boundary_only_nan_canon_sound (ops : FloatOps) (e : FloatExpr) :
    canonNan (evalBoundary ops e) = evalPerOp ops e := by
  have h := evalBoundary_nanEquiv_evalPerOp ops e
  unfold NanEquiv at h
  rw [evalPerOp_canonical] at h
  exact h

/-- Comparison soundness: every IEEE-754 `fcmp` on raw interior values produces the exact same
    `Bool` as on per-op canonicalized values, with zero interior NaN canonicalization. -/
theorem boundary_only_fcmp_sound (ops : FloatOps) (op : FloatCmpOp) (a b : FloatExpr) :
    ops.cmpOp op (evalBoundary ops a) (evalBoundary ops b) =
      ops.cmpOp op (evalPerOp ops a) (evalPerOp ops b) :=
  ops.cmpOp_compat op _ _ _ _
    (evalBoundary_nanEquiv_evalPerOp ops a)
    (evalBoundary_nanEquiv_evalPerOp ops b)

/-- Necessity counterexample: omitting 2nd-operand canonicalization on `copysign(1.0, fneg(NaN))`
    leaks `-1.0` instead of `+1.0`, proving `MathOp::Copysign`'s `args[1]` canonicalization is
    strictly required for soundness. -/
theorem copysign_without_arg2_canon_unsound :
    canonNan (copysignRaw (.finite false 1) (.nan true 0)) ≠
      canonNan (copysignRaw (.finite false 1) (canonNan (.nan true 0))) := by
  decide

/--
info: 'ZedVerify.boundary_only_nan_canon_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms boundary_only_nan_canon_sound

/--
info: 'ZedVerify.boundary_only_fcmp_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms boundary_only_fcmp_sound

/--
info: 'ZedVerify.copysign_without_arg2_canon_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms copysign_without_arg2_canon_unsound

/-!
## DBSP 2D bilinear differentiation for mutable-edge `nested_fix` (`ZedPL/zedc#8`)

Model correspondence (Rust `crates/zed-rt/src/dbsp_fix_runner.rs` ↔ Lean):
* `ZBatch` / `ZArrangement` ↔ `ZSet α := α → Int` (pointwise signed weights).
* The transition `π(X ⋈ E)` ↔ any `Bilinear` operator `J` (additive in each argument).
* `distinct` ↔ an arbitrary function `distinct : ZSet α → ZSet α` (no property needed).
* Batch reference `P[0] = S`, `P[c+1] = S + J(distinct P[c], E)` ↔ `batchP`.
* Runner scratch `A_c` (semi-naive accumulator against `E_{t-1}`), `B_c` (cross term
  `J(X_t[c-1], ΔE)`), and `D_c = A_c + B_c` ↔ `accA`, `crossB`, `incD`.

Proved (zero `sorry`, zero custom axioms):
* `bilinear_delta_three`: `Δ(J(x, y)) = J(Δx, y₀) + J(x₀, Δy) + J(Δx, Δy)`.
* `bilinear_delta_two`: `Δ(J(x, y)) = J(Δx, y₀) + J(x₁, Δy)` (the form the runner uses).
* `incremental_step_exact`: for every inner iteration `c`, the staged trace equals
  `P_{t-1}[c] + D_c`, i.e. the incremental wave reproduces batch recomputation for
  simultaneous seed and edge deltas with arbitrary signed weights.
* `stop_rule_sound` + `stable_forever`: stopping at `D_{c+1} = D_c` (given the previous
  wave's `P_{t-1}[c+1] = P_{t-1}[c]`) yields the converged batch fixpoint.
* `issue8_acceptance_*`: the four-step acceptance table of `ZedPL/zedc#8`, evaluated
  by the kernel on a concrete bilinear reachability operator.
-/
namespace DbspBilinear

/-- Z-set over keys `α` as a total signed weight function. -/
abbrev ZSet (α : Type) := α → Int

/-- Pointwise Z-set sum. -/
def zadd {α : Type} (f g : ZSet α) : ZSet α := fun x => f x + g x

/-- Pointwise Z-set difference. -/
def zsub {α : Type} (f g : ZSet α) : ZSet α := fun x => f x - g x

/-- The additive identity Z-set. -/
def zzero {α : Type} : ZSet α := fun _ => 0

/-- Operator additive in each argument separately (for example `π(X ⋈ E)`). -/
structure Bilinear (α β γ : Type) where
  app : ZSet α → ZSet β → ZSet γ
  add_left : ∀ x x' y, app (zadd x x') y = zadd (app x y) (app x' y)
  add_right : ∀ x y y', app x (zadd y y') = zadd (app x y) (app x y')

theorem zadd_sub_cancel {α : Type} (x x' : ZSet α) : zadd (zsub x x') x' = x := by
  funext k
  simp only [zadd, zsub]
  omega

theorem Bilinear.sub_left {α β γ : Type} (J : Bilinear α β γ) (x x' : ZSet α) (y : ZSet β) :
    J.app (zsub x x') y = zsub (J.app x y) (J.app x' y) := by
  have h := J.add_left (zsub x x') x' y
  rw [zadd_sub_cancel] at h
  funext k
  have hk := congrFun h k
  simp only [zadd, zsub] at hk ⊢
  omega

theorem Bilinear.sub_right {α β γ : Type} (J : Bilinear α β γ) (x : ZSet α) (y y' : ZSet β) :
    J.app x (zsub y y') = zsub (J.app x y) (J.app x y') := by
  have h := J.add_right x (zsub y y') y'
  rw [zadd_sub_cancel] at h
  funext k
  have hk := congrFun h k
  simp only [zadd, zsub] at hk ⊢
  omega

theorem Bilinear.zero_left {α β γ : Type} (J : Bilinear α β γ) (y : ZSet β) :
    J.app zzero y = zzero := by
  have hz : zadd (zzero : ZSet α) zzero = zzero := by
    funext k
    simp only [zadd, zzero]
    omega
  have h := J.add_left zzero zzero y
  rw [hz] at h
  funext k
  have hk := congrFun h k
  simp only [zadd, zzero] at hk ⊢
  omega

/-- Three-term 2D bilinear delta law `Δ(x ⊗ y) = Δx ⊗ y₀ + x₀ ⊗ Δy + Δx ⊗ Δy`. -/
theorem bilinear_delta_three {α β γ : Type} (J : Bilinear α β γ) (x0 x1 : ZSet α)
    (y0 y1 : ZSet β) :
    zsub (J.app x1 y1) (J.app x0 y0) =
      zadd (zadd (J.app (zsub x1 x0) y0) (J.app x0 (zsub y1 y0)))
        (J.app (zsub x1 x0) (zsub y1 y0)) := by
  simp only [Bilinear.sub_left, Bilinear.sub_right]
  funext k
  simp only [zadd, zsub]
  omega

/-- Two-term (`AltNeu`) form `Δ(x ⊗ y) = Δx ⊗ y₀ + x₁ ⊗ Δy` used by the runner. -/
theorem bilinear_delta_two {α β γ : Type} (J : Bilinear α β γ) (x0 x1 : ZSet α)
    (y0 y1 : ZSet β) :
    zsub (J.app x1 y1) (J.app x0 y0) =
      zadd (J.app (zsub x1 x0) y0) (J.app x1 (zsub y1 y0)) := by
  simp only [Bilinear.sub_left, Bilinear.sub_right]
  funext k
  simp only [zadd, zsub]
  omega

section NestedFix

variable {α β : Type} (distinct : ZSet α → ZSet α) (J : Bilinear α β α)

/-- Batch reference iteration `P[0] = S`, `P[c+1] = S + J(distinct P[c], E)`. -/
def batchP (S : ZSet α) (E : ZSet β) : Nat → ZSet α
  | 0 => S
  | c + 1 => zadd S (J.app (distinct (batchP S E c)) E)

variable (S0 S1 : ZSet α) (E0 E1 : ZSet β)

/-- `Δ_t X[c] = distinct(P_t[c]) - distinct(P_{t-1}[c])`. -/
def dX (c : Nat) : ZSet α :=
  zsub (distinct (batchP distinct J S1 E1 c)) (distinct (batchP distinct J S0 E0 c))

/-- `Δ_t X[c - 1]`, zero for `c = 0`. -/
def prevDX : Nat → ZSet α
  | 0 => zzero
  | c + 1 => dX distinct J S0 S1 E0 E1 c

/-- Semi-naive accumulator `A_0 = ΔS`, `A_{c+1} = A_c + J(Δ_t X[c] - Δ_t X[c-1], E_{t-1})`. -/
def accA : Nat → ZSet α
  | 0 => zsub S1 S0
  | c + 1 =>
      zadd (accA c)
        (J.app (zsub (dX distinct J S0 S1 E0 E1 c) (prevDX distinct J S0 S1 E0 E1 c)) E0)

/-- Cross term `B_0 = 0`, `B_{c+1} = J(X_t[c], ΔE)`. -/
def crossB : Nat → ZSet α
  | 0 => zzero
  | c + 1 => J.app (distinct (batchP distinct J S1 E1 c)) (zsub E1 E0)

/-- Incremental pre-distinct input delta `D_c = A_c + B_c`. -/
def incD (c : Nat) : ZSet α :=
  zadd (accA distinct J S0 S1 E0 E1 c) (crossB distinct J S1 E0 E1 c)

theorem accA_closed :
    ∀ c, accA distinct J S0 S1 E0 E1 c =
      zadd (zsub S1 S0) (J.app (prevDX distinct J S0 S1 E0 E1 c) E0)
  | 0 => by
      rw [accA, prevDX, Bilinear.zero_left]
      funext k
      simp only [zadd, zsub, zzero]
      omega
  | c + 1 => by
      rw [accA, accA_closed c, prevDX, Bilinear.sub_left]
      funext k
      simp only [zadd, zsub]
      omega

/-- Every staged inner trace equals the previous wave's trace plus `D_c`. -/
theorem incremental_step_exact :
    ∀ c, batchP distinct J S1 E1 c =
      zadd (batchP distinct J S0 E0 c) (incD distinct J S0 S1 E0 E1 c)
  | 0 => by
      funext k
      simp only [batchP, incD, accA, crossB, zadd, zsub, zzero]
      omega
  | c + 1 => by
      rw [incD, accA_closed, crossB, prevDX, dX]
      simp only [batchP, Bilinear.sub_left, Bilinear.sub_right]
      funext k
      simp only [zadd, zsub]
      omega

/-- Stopping rule: with the old wave converged at `c`, `D_{c+1} = D_c` proves convergence. -/
theorem stop_rule_sound (c : Nat)
    (hOld : batchP distinct J S0 E0 (c + 1) = batchP distinct J S0 E0 c)
    (hD : incD distinct J S0 S1 E0 E1 (c + 1) = incD distinct J S0 S1 E0 E1 c) :
    batchP distinct J S1 E1 (c + 1) = batchP distinct J S1 E1 c := by
  rw [incremental_step_exact, incremental_step_exact distinct J S0 S1 E0 E1 c, hOld, hD]

end NestedFix

/-- Once `P[c+1] = P[c]`, every deeper level equals `P[c]` (exact least fixpoint). -/
theorem stable_forever {α β : Type} (distinct : ZSet α → ZSet α) (J : Bilinear α β α)
    (S : ZSet α) (E : ZSet β) (c : Nat)
    (h : batchP distinct J S E (c + 1) = batchP distinct J S E c) :
    ∀ k, batchP distinct J S E (c + k) = batchP distinct J S E c
  | 0 => rfl
  | k + 1 => by
      have ih := stable_forever distinct J S E c h k
      calc batchP distinct J S E (c + (k + 1))
          = zadd S (J.app (distinct (batchP distinct J S E (c + k))) E) := rfl
        _ = zadd S (J.app (distinct (batchP distinct J S E c)) E) := by rw [ih]
        _ = batchP distinct J S E (c + 1) := rfl
        _ = batchP distinct J S E c := h

/-! ### Concrete reachability instance and the `ZedPL/zedc#8` acceptance table -/

/-- Finite sum `Σ_{u ∈ us} f u`. -/
def sumOver (us : List Nat) (f : Nat → Int) : Int :=
  us.foldr (fun u acc => f u + acc) 0

theorem sumOver_add (us : List Nat) (f g : Nat → Int) :
    sumOver us (fun u => f u + g u) = sumOver us f + sumOver us g := by
  induction us with
  | nil => simp only [sumOver, List.foldr]; omega
  | cons u us ih =>
      simp only [sumOver, List.foldr] at ih ⊢
      omega

/-- Nodes `0..4` (`s = 1`, `a = 2`, `b = 3`, `t = 4`). -/
def nodes : List Nat := List.range 5

/-- Reachability step `J(X, E)(v) = Σ_u X(u) · E(u, v)` (bilinear). -/
def reachJ : Bilinear Nat (Nat × Nat) Nat where
  app X E v := sumOver nodes (fun u => X u * E (u, v))
  add_left x x' y := by
    funext v
    simp only [zadd]
    rw [← sumOver_add]
    congr 1
    funext u
    exact Int.add_mul _ _ _
  add_right x y y' := by
    funext v
    simp only [zadd]
    rw [← sumOver_add]
    congr 1
    funext u
    exact Int.mul_add _ _ _

/-- Set projection `distinct(X)(k) = 1` iff `X(k) > 0`. -/
def zdistinct (X : ZSet Nat) : ZSet Nat := fun k => if X k > 0 then 1 else 0

/-- Seed set after each acceptance step (`0` = empty start). -/
def seedsAt : Nat → ZSet Nat
  | 0 => fun _ => 0
  | 1 | 2 | 3 => fun k => if k = 1 then 1 else 0
  | _ => fun k => if k = 4 then 1 else 0

/-- Edge set after each acceptance step. -/
def edgesAt : Nat → ZSet (Nat × Nat)
  | 0 => fun _ => 0
  | 1 | 3 => fun e => if e = (1, 2) ∨ e = (2, 3) ∨ e = (3, 2) then 1 else 0
  | 2 => fun e => if e = (2, 3) ∨ e = (3, 2) then 1 else 0
  | _ => fun e => if e = (2, 3) ∨ e = (3, 2) ∨ e = (4, 3) then 1 else 0

/-- Reachable set after step `i` (depth 6 suffices on 5 nodes). -/
def reachAt (i : Nat) : List Int :=
  nodes.map (zdistinct (batchP zdistinct reachJ (seedsAt i) (edgesAt i) 6))

/-- Output delta of step `i` restricted to the node universe. -/
def deltaAt (i : Nat) : List Int :=
  List.zipWith (· - ·) (reachAt i) (reachAt (i - 1))

theorem issue8_acceptance_reachable :
    reachAt 1 = [0, 1, 1, 1, 0] ∧ reachAt 2 = [0, 1, 0, 0, 0] ∧
      reachAt 3 = [0, 1, 1, 1, 0] ∧ reachAt 4 = [0, 0, 1, 1, 1] := by
  decide

theorem issue8_acceptance_deltas :
    deltaAt 1 = [0, 1, 1, 1, 0] ∧ deltaAt 2 = [0, 0, -1, -1, 0] ∧
      deltaAt 3 = [0, 0, 1, 1, 0] ∧ deltaAt 4 = [0, -1, 0, 0, 1] := by
  decide

/-- Every acceptance step has converged by depth 5 (`P[6] = P[5]` on all nodes). -/
theorem issue8_acceptance_converged :
    ∀ i ∈ [1, 2, 3, 4],
      nodes.map (batchP zdistinct reachJ (seedsAt i) (edgesAt i) 6) =
        nodes.map (batchP zdistinct reachJ (seedsAt i) (edgesAt i) 5) := by
  decide

end DbspBilinear

end ZedVerify
