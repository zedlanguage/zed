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

end ZedVerify
