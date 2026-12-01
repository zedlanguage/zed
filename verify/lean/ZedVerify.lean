/-
  ZedVerify — Lean 4 soundness audit of the 3-opcode Farkas / Gomory–Chvátal
  linear contradiction replayer implemented in `crates/zed-verify/src/farkas.rs`.

  Check with:  lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean

  Model correspondence (Rust `farkas.rs` ↔ Lean):
  * `LinearIneq` (sparse, canonical)  ↔ `Row` (dense coefficient list); both
    denote `Σ cᵢ · xᵢ ≤ bound`.
  * `FarkasStep::{Premise, NegatedGoal, Combine}` ↔ `Step.{premise, negGoal, combine}`.
  * `verify_farkas` ↔ `verifyCert`: replay every step in order, citing only
    strictly earlier rows, then require the final row to be `0 ≤ b` with `b < 0`.
  The Rust verifier additionally rejects tightening or goal negation over
  rational-domain variables; for all-integer problems both verifiers accept
  exactly the same certificates, and `sound_farkas_cert` shows acceptance
  implies that no integer assignment satisfies the premises together with the
  negated goal. All proofs are complete and introduce no custom axioms.
-/

namespace ZedVerify

/-- Dense linear inequality `Σ coeffs[i] · x[i] ≤ bound`. -/
structure Row where
  coeffs : List Int
  bound : Int
  deriving Repr, DecidableEq

/-- Left-hand side value of `cs` starting at variable index `i`. -/
def lhs (σ : Nat → Int) : List Int → Nat → Int
  | [], _ => 0
  | c :: cs, i => c * σ i + lhs σ cs (i + 1)

/-- `r` holds under assignment `σ`. -/
def Row.Holds (σ : Nat → Int) (r : Row) : Prop :=
  lhs σ r.coeffs 0 ≤ r.bound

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

/-- Constraint store: premises plus an optional goal. -/
structure Problem where
  premises : List Row
  goal : Option Row
  deriving Repr

/-- Integer negation of `a · x ≤ b`: `-a · x ≤ -b - 1`. -/
def negate (g : Row) : Row :=
  ⟨scaleV (-1) g.coeffs, -(g.bound + 1)⟩

/-- Positive combination `w1 · a + w2 · b`. -/
def combineRows (w1 : Int) (a : Row) (w2 : Int) (b : Row) : Row :=
  ⟨addV (scaleV w1 a.coeffs) (scaleV w2 b.coeffs), w1 * a.bound + w2 * b.bound⟩

/-- Gomory–Chvátal divide-and-floor tightening by a positive common divisor. -/
def tighten (d : Int) (r : Row) : Option Row :=
  if 0 < d ∧ r.coeffs.all (fun c => c % d == 0) = true then
    some ⟨divV d r.coeffs, r.bound / d⟩
  else
    none

/-- Applies the optional tightening divisor of a `combine` step. -/
def finishCombine (s : Row) : Option Int → Option Row
  | none => some s
  | some d => tighten d s

/-- Replays one step against the strictly earlier rows `rows`. -/
def runStep (p : Problem) (rows : List Row) : Step → Option Row
  | .premise id => p.premises[id]?
  | .negGoal => p.goal.map negate
  | .combine w1 r1 w2 r2 dv =>
      if 0 < w1 ∧ 0 < w2 then
        match rows[r1]?, rows[r2]? with
        | some a, some b => finishCombine (combineRows w1 a w2 b) dv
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

/-- Executable certificate checker mirroring `verify_farkas`. -/
def verifyCert (p : Problem) (cert : List Step) : Bool :=
  match replay p cert [] with
  | some rows =>
      match rows.getLast? with
      | some r => isContradiction r
      | none => false
  | none => false

/-! ## Linearity lemmas -/

theorem lhs_addV (σ : Nat → Int) :
    ∀ (xs ys : List Int) (i : Nat), lhs σ (addV xs ys) i = lhs σ xs i + lhs σ ys i
  | [], ys, i => by simp [addV, lhs]
  | x :: xs, [], i => by simp [addV, lhs]
  | x :: xs, y :: ys, i => by
      simp only [addV, lhs, lhs_addV σ xs ys (i + 1), Int.add_mul]
      omega

theorem lhs_scaleV (σ : Nat → Int) (k : Int) :
    ∀ (xs : List Int) (i : Nat), lhs σ (scaleV k xs) i = k * lhs σ xs i
  | [], i => by simp [scaleV, lhs]
  | x :: xs, i => by
      have ih := lhs_scaleV σ k xs (i + 1)
      simp only [scaleV, List.map_cons, lhs] at ih ⊢
      rw [ih, Int.mul_add, Int.mul_assoc]

theorem lhs_divV (σ : Nat → Int) (d : Int) :
    ∀ (xs : List Int) (i : Nat), (∀ c ∈ xs, d ∣ c) → d * lhs σ (divV d xs) i = lhs σ xs i
  | [], i, _ => by simp [divV, lhs]
  | x :: xs, i, h => by
      have hx : d ∣ x := h x (List.mem_cons_self ..)
      have ih := lhs_divV σ d xs (i + 1) (fun c hc => h c (List.mem_cons_of_mem _ hc))
      simp only [divV, List.map_cons, lhs] at ih ⊢
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_ediv_cancel' hx, ih]

theorem lhs_zero (σ : Nat → Int) :
    ∀ (xs : List Int) (i : Nat), (∀ c ∈ xs, c = 0) → lhs σ xs i = 0
  | [], _, _ => rfl
  | x :: xs, i, h => by
      have hx : x = 0 := h x (List.mem_cons_self ..)
      have ih := lhs_zero σ xs (i + 1) (fun c hc => h c (List.mem_cons_of_mem _ hc))
      simp [lhs, hx, ih]

/-! ## Per-opcode soundness -/

/-- Assignment `σ` satisfies every premise of `p`. -/
def SatPremises (σ : Nat → Int) (p : Problem) : Prop :=
  ∀ r ∈ p.premises, r.Holds σ

/-- Assignment `σ` violates the goal of `p` (vacuous when there is no goal). -/
def ViolatesGoal (σ : Nat → Int) (p : Problem) : Prop :=
  ∀ g, p.goal = some g → ¬ g.Holds σ

theorem negate_holds (σ : Nat → Int) (g : Row) (h : ¬ g.Holds σ) : (negate g).Holds σ := by
  simp only [Row.Holds, negate, lhs_scaleV] at h ⊢
  omega

theorem combine_holds (σ : Nat → Int) (w1 w2 : Int) (a b : Row)
    (h1 : 0 < w1) (h2 : 0 < w2) (ha : a.Holds σ) (hb : b.Holds σ) :
    (combineRows w1 a w2 b).Holds σ := by
  simp only [Row.Holds, combineRows, lhs_addV, lhs_scaleV] at ha hb ⊢
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left ha (Int.le_of_lt h1))
    (Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt h2))

theorem tighten_holds (σ : Nat → Int) (d : Int) (s r : Row)
    (ht : tighten d s = some r) (hs : s.Holds σ) : r.Holds σ := by
  unfold tighten at ht
  split at ht
  · rename_i hcond
    obtain ⟨hd, hall⟩ := hcond
    cases ht
    have hdvd : ∀ c ∈ s.coeffs, d ∣ c := by
      intro c hc
      have hmod := List.all_eq_true.mp hall c hc
      exact Int.dvd_of_emod_eq_zero (by simpa using hmod)
    have hmul := lhs_divV σ d s.coeffs 0 hdvd
    simp only [Row.Holds] at hs ⊢
    rw [Int.le_ediv_iff_mul_le hd, Int.mul_comm, hmul]
    exact hs
  · cases ht

theorem finishCombine_holds (σ : Nat → Int) (s r : Row) (dv : Option Int)
    (hf : finishCombine s dv = some r) (hs : s.Holds σ) : r.Holds σ := by
  cases dv with
  | none =>
      simp only [finishCombine, Option.some.injEq] at hf
      exact hf ▸ hs
  | some d => exact tighten_holds σ d s r hf hs

theorem runStep_holds (σ : Nat → Int) (p : Problem) (rows : List Row) (s : Step) (r : Row)
    (hp : SatPremises σ p) (hg : ViolatesGoal σ p) (hrows : ∀ x ∈ rows, x.Holds σ)
    (hrun : runStep p rows s = some r) : r.Holds σ := by
  cases s with
  | premise id =>
      exact hp r (List.mem_of_getElem? hrun)
  | negGoal =>
      simp only [runStep, Option.map_eq_some_iff] at hrun
      obtain ⟨g, hgoal, rfl⟩ := hrun
      exact negate_holds σ g (hg g hgoal)
  | combine w1 r1 w2 r2 dv =>
      simp only [runStep] at hrun
      split at hrun
      · rename_i hw
        split at hrun
        · rename_i a b ha hb
          exact finishCombine_holds σ _ r dv hrun
            (combine_holds σ w1 w2 a b hw.1 hw.2
              (hrows a (List.mem_of_getElem? ha)) (hrows b (List.mem_of_getElem? hb)))
        · cases hrun
      · cases hrun

theorem replay_holds (σ : Nat → Int) (p : Problem)
    (hp : SatPremises σ p) (hg : ViolatesGoal σ p) :
    ∀ (ss : List Step) (rows out : List Row),
      (∀ x ∈ rows, x.Holds σ) → replay p ss rows = some out → ∀ x ∈ out, x.Holds σ
  | [], rows, out, hrows, h => by
      simp only [replay, Option.some.injEq] at h
      exact h ▸ hrows
  | s :: ss, rows, out, hrows, h => by
      simp only [replay, Option.bind_eq_some_iff] at h
      obtain ⟨r, hr, hrest⟩ := h
      have hnew : r.Holds σ := runStep_holds σ p rows s r hp hg hrows hr
      refine replay_holds σ p hp hg ss (rows ++ [r]) out ?_ hrest
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hrows x hx
      · simp only [List.mem_singleton] at hx
        exact hx ▸ hnew

/-! ## Main theorem -/

/-- **Soundness.** If `verifyCert` accepts, no integer assignment satisfies all
premises while violating the goal (when the problem has no goal, no integer
assignment satisfies the premises at all). -/
theorem sound_farkas_cert (p : Problem) (cert : List Step) (hv : verifyCert p cert = true) :
    ¬ ∃ σ : Nat → Int, SatPremises σ p ∧ ViolatesGoal σ p := by
  intro ⟨σ, hp, hg⟩
  unfold verifyCert at hv
  split at hv
  · rename_i rows hrep
    split at hv
    · rename_i r hlast
      have hall := replay_holds σ p hp hg cert [] rows (by simp) hrep
      have hr : r.Holds σ := hall r (List.mem_of_getLast? hlast)
      simp only [isContradiction, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hz, hneg⟩ := hv
      have hzero : ∀ c ∈ r.coeffs, c = 0 := by
        intro c hc
        simpa using List.all_eq_true.mp hz c hc
      simp only [Row.Holds, lhs_zero σ r.coeffs 0 hzero] at hr
      omega
    · cases hv
  · cases hv

/-- Problems without a goal: acceptance proves the premises integer-infeasible. -/
theorem sound_infeasible (premises : List Row) (cert : List Step)
    (hv : verifyCert ⟨premises, none⟩ cert = true) :
    ¬ ∃ σ : Nat → Int, ∀ r ∈ premises, r.Holds σ := by
  intro ⟨σ, hp⟩
  exact sound_farkas_cert ⟨premises, none⟩ cert hv ⟨σ, hp, fun _ h => by cases h⟩

/-! ## Axiom audit -/

/-- info: 'ZedVerify.sound_farkas_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound_farkas_cert

/-- info: 'ZedVerify.sound_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound_infeasible

/-! ## Conformance vectors

Mirrored verbatim by `crates/zed-verify/tests/lean_conformance.rs`; the Rust
replayer must return the same accept/reject verdict for every vector. -/

/-- V1: difference cycle `x0 - x1 ≤ 2`, `x1 - x2 ≤ -1`, `x2 - x0 ≤ -2`. -/
def v1 : Problem := ⟨[⟨[1, -1, 0], 2⟩, ⟨[0, 1, -1], -1⟩, ⟨[-1, 0, 1], -2⟩], none⟩
def v1cert : List Step :=
  [.premise 0, .premise 1, .combine 1 0 1 1 none, .premise 2, .combine 1 2 1 3 none]
#guard verifyCert v1 v1cert = true

/-- V2: UTVPI parity `2·x0 ≤ 1`, `-2·x0 ≤ -1` refuted by GCD-2 floor tightening. -/
def v2 : Problem := ⟨[⟨[2], 1⟩, ⟨[-2], -1⟩], none⟩
def v2cert : List Step :=
  [.premise 0, .combine 1 0 1 0 (some 4), .premise 1, .combine 1 2 1 2 (some 4),
   .combine 1 1 1 3 none]
#guard verifyCert v2 v2cert = true

/-- V3: goal entailment `x0 ≤ 3, x1 ≤ 4 ⊢ x0 + x1 ≤ 7` via `NegatedGoal`. -/
def v3 : Problem := ⟨[⟨[1, 0], 3⟩, ⟨[0, 1], 4⟩], some ⟨[1, 1], 7⟩⟩
def v3cert : List Step :=
  [.premise 0, .premise 1, .combine 1 0 1 1 none, .negGoal, .combine 1 2 1 3 none]
#guard verifyCert v3 v3cert = true

/-- V4 (reject): `0 ≤ 0` is not a contradiction. -/
def v4 : Problem := ⟨[⟨[1], 0⟩, ⟨[-1], 0⟩], none⟩
def v4cert : List Step := [.premise 0, .premise 1, .combine 1 0 1 1 none]
#guard verifyCert v4 v4cert = false

/-- V5 (reject): non-positive (zero) combination weight. -/
def v5cert : List Step := [.premise 0, .premise 1, .combine 0 0 1 1 none]
#guard verifyCert v1 v5cert = false

/-- V6 (reject): forged cut whose divisor does not divide every coefficient. -/
def v6 : Problem := ⟨[⟨[3, 2], 1⟩], none⟩
def v6cert : List Step := [.premise 0, .combine 1 0 1 0 (some 4)]
#guard verifyCert v6 v6cert = false

/-- V7 (reject): forward reference to a not-yet-derived row. -/
def v7cert : List Step := [.premise 0, .combine 1 0 1 1 none, .premise 1]
#guard verifyCert v1 v7cert = false

/-- V8 (reject): out-of-range premise index. -/
def v8cert : List Step := [.premise 9]
#guard verifyCert v1 v8cert = false

end ZedVerify
