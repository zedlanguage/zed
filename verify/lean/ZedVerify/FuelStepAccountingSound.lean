/-
  Zero-Trust Lean 4 Proofs (Bug #12):
  `@fuel(n)` Back-Edge Step Accounting & Loop-Nest/Unroll Gate Soundness
  (1) Bounded-step semantics: self-recursion, mutual SCCs (`FuelSccPlan`),
      and `Theta` back-edge loops (`k` iterations = `k - 1` back-edges)
  (2) Counterexamples: unrolling (`u >= 2`) or peeling (`p >= 1`) without
      scaling fuel breaks `#fuelExhausted` parity (`fuel_loop3(5)` @ `@fuel(3)`)
  (3) Soundness: gating loop-nest/unroll/peel/fusion passes off when
      `staged_has_fuel_bounds` is true preserves exact 4-way
      (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT`) `#fuelExhausted` parity.
-/
namespace ZedVerify.FuelStepAccountingSound

/-! ## 1. Fuel Counter, Self-Recursion, Mutual SCC & Theta Semantics -/

inductive FuelOutcome (α : Type) where
  | ok (val : α) (rem : Nat)
  | exhausted
  deriving DecidableEq, Repr

structure FuelCounter where
  rem : Nat
  tripped : Bool
  deriving DecidableEq, Repr

def stepFuel (c : FuelCounter) : Option FuelCounter :=
  if c.tripped || c.rem == 0 then none
  else some { rem := c.rem - 1, tripped := false }

def markTripped (c : FuelCounter) : FuelCounter := { c with tripped := true }

def consumeSteps : Nat → FuelCounter → Option FuelCounter
  | 0, c => if c.tripped then none else some c
  | m + 1, c => match stepFuel c with | none => none | some c' => consumeSteps m c'

theorem stepFuel_tripped_sticky (r : Nat) :
    stepFuel { rem := r, tripped := true } = none := by simp [stepFuel]
/-- info: 'ZedVerify.FuelStepAccountingSound.stepFuel_tripped_sticky' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.stepFuel_tripped_sticky
theorem markTripped_idempotent (c : FuelCounter) :
    markTripped (markTripped c) = markTripped c := by rfl
/-- info: 'ZedVerify.FuelStepAccountingSound.markTripped_idempotent' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.markTripped_idempotent
theorem stepFuel_zero_exhausted (t : Bool) :
    stepFuel { rem := 0, tripped := t } = none := by cases t <;> rfl
/-- info: 'ZedVerify.FuelStepAccountingSound.stepFuel_zero_exhausted' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.stepFuel_zero_exhausted
theorem stepFuel_succ_dec (n : Nat) :
    stepFuel { rem := n + 1, tripped := false } = some { rem := n, tripped := false } := by
  simp [stepFuel]
/-- info: 'ZedVerify.FuelStepAccountingSound.stepFuel_succ_dec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.stepFuel_succ_dec
theorem consumeSteps_exact (m r : Nat) :
    consumeSteps m { rem := r, tripped := false } =
      if m ≤ r then some { rem := r - m, tripped := false } else none := by
  induction m generalizing r with
  | zero => simp [consumeSteps]
  | succ m ih =>
      cases r with
      | zero => simp [consumeSteps, stepFuel]
      | succ r =>
          simp only [consumeSteps, stepFuel_succ_dec, ih]
          by_cases hm : m ≤ r
          · have hm' : m + 1 ≤ r + 1 := Nat.succ_le_succ hm
            have h2 : (r + 1) - (m + 1) = r - m := Nat.succ_sub_succ r m
            simp [hm, hm', h2]
          · have hm' : ¬(m + 1 ≤ r + 1) := fun h => hm (Nat.le_of_succ_le_succ h)
            simp [hm, hm']
/-- info: 'ZedVerify.FuelStepAccountingSound.consumeSteps_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.consumeSteps_exact
theorem consumeSteps_add (a b r : Nat) (h : a ≤ r) :
    consumeSteps (a + b) { rem := r, tripped := false } =
      consumeSteps b { rem := r - a, tripped := false } := by
  rw [consumeSteps_exact, consumeSteps_exact]
  have hle : (a + b ≤ r) ↔ (b ≤ r - a) := by omega
  by_cases hb : b ≤ r - a
  · have hab : a + b ≤ r := hle.mpr hb
    have hsub : r - (a + b) = r - a - b := by omega
    simp [hb, hab, hsub]
  · have hab : ¬(a + b ≤ r) := fun h' => hb (hle.mp h')
    simp [hb, hab]
/-- info: 'ZedVerify.FuelStepAccountingSound.consumeSteps_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.consumeSteps_add

/-! ### 1.1 Self-Recursion Bounded-Step Semantics -/

def evalSelfRec {S α : Type} (baseVal : S → α) (step : S → S) (comb : S → α → α) :
    Nat → Nat → S → FuelOutcome α
  | 0, fuel, x => .ok (baseVal x) fuel
  | _ + 1, 0, _ => .exhausted
  | d + 1, fuel + 1, x =>
      match evalSelfRec baseVal step comb d fuel (step x) with
      | .exhausted => .exhausted
      | .ok v rem => .ok (comb x v) rem

def evalSelfRecPure {S α : Type} (baseVal : S → α) (step : S → S) (comb : S → α → α) :
    Nat → S → α
  | 0, x => baseVal x
  | d + 1, x => comb x (evalSelfRecPure baseVal step comb d (step x))

theorem selfRec_exact_threshold {S α : Type}
    (baseVal : S → α) (step : S → S) (comb : S → α → α) (d fuel : Nat) (x : S) :
    evalSelfRec baseVal step comb d fuel x =
      if d ≤ fuel then .ok (evalSelfRecPure baseVal step comb d x) (fuel - d)
      else .exhausted := by
  induction d generalizing fuel x with
  | zero => simp [evalSelfRec, evalSelfRecPure]
  | succ d ih =>
      cases fuel with
      | zero => simp [evalSelfRec]
      | succ fuel =>
          simp only [evalSelfRec, evalSelfRecPure, ih]
          by_cases hd : d ≤ fuel
          · have hd' : d + 1 ≤ fuel + 1 := Nat.succ_le_succ hd
            have hsub : (fuel + 1) - (d + 1) = fuel - d := Nat.succ_sub_succ fuel d
            simp [hd, hd', hsub]
          · have hd' : ¬(d + 1 ≤ fuel + 1) := fun h => hd (Nat.le_of_succ_le_succ h)
            simp [hd, hd']
/-- info: 'ZedVerify.FuelStepAccountingSound.selfRec_exact_threshold' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.selfRec_exact_threshold
theorem selfRec_exhausted_iff {S α : Type}
    (baseVal : S → α) (step : S → S) (comb : S → α → α) (d fuel : Nat) (x : S) :
    evalSelfRec baseVal step comb d fuel x = .exhausted ↔ fuel < d := by
  rw [selfRec_exact_threshold]
  by_cases hd : d ≤ fuel
  · have hlt : ¬(fuel < d) := Nat.not_lt.mpr hd; simp [hd, hlt]
  · have hlt : fuel < d := Nat.lt_of_not_ge hd; simp [hd, hlt]
/-- info: 'ZedVerify.FuelStepAccountingSound.selfRec_exhausted_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.selfRec_exhausted_iff
theorem selfRec_fuel_mono {S α : Type}
    (baseVal : S → α) (step : S → S) (comb : S → α → α)
    (d f1 f2 : Nat) (x : S) (v : α) (r1 : Nat) (hle : f1 ≤ f2)
    (hok : evalSelfRec baseVal step comb d f1 x = .ok v r1) :
    evalSelfRec baseVal step comb d f2 x = .ok v (r1 + (f2 - f1)) := by
  rw [selfRec_exact_threshold] at hok ⊢
  by_cases hd : d ≤ f1
  · simp only [hd, ↓reduceIte, FuelOutcome.ok.injEq] at hok
    have hd2 : d ≤ f2 := Nat.le_trans hd hle
    have hrem : f2 - d = r1 + (f2 - f1) := by omega
    simp [hd2, hok.1, hrem]
  · simp [hd] at hok
/-- info: 'ZedVerify.FuelStepAccountingSound.selfRec_fuel_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.selfRec_fuel_mono

/-! ### 1.2 Mutual-Recursion SCC (`FuelSccPlan`) Semantics -/

structure FuelSccPlan where
  sccOf : Nat → Option Nat
  limitOf : Nat → Option Nat

def inSameScc (p : FuelSccPlan) (caller callee : Nat) : Bool :=
  match p.sccOf caller, p.sccOf callee with
  | some a, some b => a == b
  | _, _ => false

def sccMinLimit : List Nat → Option Nat
  | [] => none
  | x :: xs => match sccMinLimit xs with | none => some x | some m => some (Nat.min x m)

theorem inSameScc_symm (p : FuelSccPlan) (a b : Nat) :
    inSameScc p a b = inSameScc p b a := by
  simp only [inSameScc]
  cases p.sccOf a with
  | none => cases p.sccOf b <;> rfl
  | some x =>
      cases p.sccOf b with
      | none => rfl
      | some y =>
          by_cases h : x = y
          · subst h; rfl
          · have h' : ¬(y = x) := fun he => h he.symm
            simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
/-- info: 'ZedVerify.FuelStepAccountingSound.inSameScc_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.inSameScc_symm
theorem inSameScc_trans (p : FuelSccPlan) (a b c : Nat)
    (hab : inSameScc p a b = true) (hbc : inSameScc p b c = true) :
    inSameScc p a c = true := by
  simp only [inSameScc] at hab hbc ⊢
  cases ha : p.sccOf a <;> cases hb : p.sccOf b <;> cases hc : p.sccOf c <;>
    simp_all [beq_iff_eq]
/-- info: 'ZedVerify.FuelStepAccountingSound.inSameScc_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.inSameScc_trans
theorem sccMinLimit_le_mem (xs : List Nat) (x m : Nat)
    (hmin : sccMinLimit xs = some m) (hmem : x ∈ xs) : m ≤ x := by
  induction xs generalizing m with
  | nil => cases hmem
  | cons y ys ih =>
      simp only [sccMinLimit] at hmin
      cases hys : sccMinLimit ys with
      | none =>
          rw [hys] at hmin; injection hmin with heq; subst heq
          cases hmem with
          | head => exact Nat.le_refl _
          | tail _ ht =>
              cases ys with
              | nil => cases ht
              | cons z zs =>
                  simp only [sccMinLimit] at hys
                  cases hzs : sccMinLimit zs <;> rw [hzs] at hys <;> injection hys
      | some my =>
          rw [hys] at hmin; injection hmin with heq; subst heq
          cases hmem with
          | head => exact Nat.min_le_left _ _
          | tail _ ht => exact Nat.le_trans (Nat.min_le_right _ _) (ih my hys ht)
/-- info: 'ZedVerify.FuelStepAccountingSound.sccMinLimit_le_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.sccMinLimit_le_mem
def evalMutualScc {S : Type} (stepF stepG : S → S) :
    Bool → Nat → Nat → S → FuelOutcome S
  | _, 0, fuel, s => .ok s fuel
  | _, _ + 1, 0, _ => .exhausted
  | false, d + 1, fuel + 1, s => evalMutualScc stepF stepG true d fuel (stepF s)
  | true, d + 1, fuel + 1, s => evalMutualScc stepF stepG false d fuel (stepG s)

def evalMutualPure {S : Type} (stepF stepG : S → S) : Bool → Nat → S → S
  | _, 0, s => s
  | false, d + 1, s => evalMutualPure stepF stepG true d (stepF s)
  | true, d + 1, s => evalMutualPure stepF stepG false d (stepG s)

theorem mutualScc_exact_threshold {S : Type} (stepF stepG : S → S)
    (side : Bool) (d fuel : Nat) (s : S) :
    evalMutualScc stepF stepG side d fuel s =
      if d ≤ fuel then .ok (evalMutualPure stepF stepG side d s) (fuel - d)
      else .exhausted := by
  induction d generalizing side fuel s with
  | zero => simp [evalMutualScc, evalMutualPure]
  | succ d ih =>
      cases fuel with
      | zero => simp [evalMutualScc]
      | succ fuel =>
          cases side <;> simp only [evalMutualScc, evalMutualPure, ih] <;>
          (by_cases hd : d ≤ fuel
           · have hd' : d + 1 ≤ fuel + 1 := Nat.succ_le_succ hd
             have hsub : (fuel + 1) - (d + 1) = fuel - d := Nat.succ_sub_succ fuel d
             simp [hd, hd', hsub]
           · have hd' : ¬(d + 1 ≤ fuel + 1) := fun h => hd (Nat.le_of_succ_le_succ h)
             simp [hd, hd'])
/-- info: 'ZedVerify.FuelStepAccountingSound.mutualScc_exact_threshold' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.mutualScc_exact_threshold
def evalCrossSccCall {S : Type} (callerRem : Nat) (calleeOutcome : FuelOutcome S) :
    FuelOutcome S :=
  match calleeOutcome with
  | .exhausted => .exhausted
  | .ok v _ => .ok v callerRem

theorem crossScc_preserves_caller_fuel {S : Type} (callerRem calleeRem : Nat) (v : S) :
    evalCrossSccCall callerRem (.ok v calleeRem) = .ok v callerRem := by rfl
/-- info: 'ZedVerify.FuelStepAccountingSound.crossScc_preserves_caller_fuel' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.crossScc_preserves_caller_fuel

/-! ### 1.3 `Theta` Back-Edge Loop Accounting (`k` iterations = `k - 1` back-edges) -/

def iterStep {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => iterStep step n (step s)

def evalThetaBackEdges {S : Type} (step : S → S) : Nat → Nat → S → FuelOutcome S
  | 0, fuel, s => .ok s fuel
  | 1, fuel, s => .ok (step s) fuel
  | _ + 2, 0, _ => .exhausted
  | k + 2, fuel + 1, s => evalThetaBackEdges step (k + 1) fuel (step s)

theorem theta_backedges_exact {S : Type} (step : S → S) (k fuel : Nat) (s : S) :
    evalThetaBackEdges step k fuel s =
      if k - 1 ≤ fuel then .ok (iterStep step k s) (fuel - (k - 1))
      else .exhausted := by
  induction k generalizing fuel s with
  | zero => simp [evalThetaBackEdges, iterStep]
  | succ k ih =>
      cases k with
      | zero => simp [evalThetaBackEdges, iterStep]
      | succ k =>
          cases fuel with
          | zero => simp [evalThetaBackEdges]
          | succ fuel =>
              simp only [evalThetaBackEdges, iterStep, ih]
              by_cases hk : k ≤ fuel
              · have hk' : k + 1 ≤ fuel + 1 := Nat.succ_le_succ hk
                have hsub : (fuel + 1) - (k + 1) = fuel - k := Nat.succ_sub_succ fuel k
                simp [hk, hk', hsub]
              · have hk' : ¬(k + 1 ≤ fuel + 1) := fun h => hk (Nat.le_of_succ_le_succ h)
                simp [hk, hk']
/-- info: 'ZedVerify.FuelStepAccountingSound.theta_backedges_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.theta_backedges_exact
theorem theta_exhausted_iff {S : Type} (step : S → S) (k fuel : Nat) (s : S) :
    evalThetaBackEdges step k fuel s = .exhausted ↔ fuel < k - 1 := by
  rw [theta_backedges_exact]
  by_cases hk : k - 1 ≤ fuel
  · have hlt : ¬(fuel < k - 1) := Nat.not_lt.mpr hk; simp [hk, hlt]
  · have hlt : fuel < k - 1 := Nat.lt_of_not_ge hk; simp [hk, hlt]
/-- info: 'ZedVerify.FuelStepAccountingSound.theta_exhausted_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.theta_exhausted_iff

/-! ## 2. Bug #12 Counterexamples: Unscaled Loop Unrolling & Peeling -/

def unrolledBackEdges (u k : Nat) : Nat :=
  if k ≤ u then 0 else (k - 1) / u

def evalThetaUnrolled {S : Type} (u : Nat) (step : S → S) (k fuel : Nat) (s : S) :
    FuelOutcome S :=
  let be := unrolledBackEdges u k
  if be ≤ fuel then .ok (iterStep step k s) (fuel - be) else .exhausted

def peeledBackEdges (p k : Nat) : Nat := (k - p) - 1

def evalThetaPeeled {S : Type} (p : Nat) (step : S → S) (k fuel : Nat) (s : S) :
    FuelOutcome S :=
  let be := peeledBackEdges p k
  if be ≤ fuel then .ok (iterStep step k s) (fuel - be) else .exhausted

def fuelLoop3Step (st : Nat × Nat) : Nat × Nat := (st.1 + 1, st.2 + (st.1 + 1))

theorem bug12_fuel_loop3_orig_exhausted :
    evalThetaBackEdges fuelLoop3Step 5 3 (0, 0) = .exhausted := by decide
/-- info: 'ZedVerify.FuelStepAccountingSound.bug12_fuel_loop3_orig_exhausted' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.bug12_fuel_loop3_orig_exhausted
theorem bug12_fuel_loop3_unroll2_returns_15 :
    evalThetaUnrolled 2 fuelLoop3Step 5 3 (0, 0) = .ok (5, 15) 1 := by decide
/-- info: 'ZedVerify.FuelStepAccountingSound.bug12_fuel_loop3_unroll2_returns_15' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.bug12_fuel_loop3_unroll2_returns_15
theorem bug12_fuel_loop3_peel1_returns_15 :
    evalThetaPeeled 1 fuelLoop3Step 5 3 (0, 0) = .ok (5, 15) 0 := by decide
/-- info: 'ZedVerify.FuelStepAccountingSound.bug12_fuel_loop3_peel1_returns_15' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.bug12_fuel_loop3_peel1_returns_15
theorem unroll_violates_fuel_parity_general {S : Type} (step : S → S) (s : S)
    (u : Nat) (hu : u ≥ 2) :
    evalThetaBackEdges step (u + 1) 1 s = .exhausted ∧
    evalThetaUnrolled u step (u + 1) 1 s = .ok (iterStep step (u + 1) s) 0 := by
  constructor
  · rw [theta_exhausted_iff]; omega
  · simp only [evalThetaUnrolled, unrolledBackEdges]
    have hnotle : ¬(u + 1 ≤ u) := by omega
    have hdiv : u / u = 1 := Nat.div_self (by omega)
    simp [hnotle, hdiv]
/-- info: 'ZedVerify.FuelStepAccountingSound.unroll_violates_fuel_parity_general' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.unroll_violates_fuel_parity_general
theorem peel_violates_fuel_parity_general {S : Type} (step : S → S) (s : S)
    (p : Nat) (hp : p ≥ 1) :
    evalThetaBackEdges step (p + 1) 0 s = .exhausted ∧
    evalThetaPeeled p step (p + 1) 0 s = .ok (iterStep step (p + 1) s) 0 := by
  constructor
  · rw [theta_exhausted_iff]; omega
  · simp only [evalThetaPeeled, peeledBackEdges]; simp
/-- info: 'ZedVerify.FuelStepAccountingSound.peel_violates_fuel_parity_general' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.peel_violates_fuel_parity_general
def evalThetaUnrolledScaled {S : Type} (u : Nat) (step : S → S) (k fuel : Nat) (s : S) :
    FuelOutcome S :=
  let _ := u
  if k - 1 ≤ fuel then .ok (iterStep step k s) (fuel - (k - 1)) else .exhausted

theorem unroll_scaled_preserves_parity {S : Type} (u : Nat) (step : S → S)
    (k fuel : Nat) (s : S) :
    evalThetaUnrolledScaled u step k fuel s = evalThetaBackEdges step k fuel s := by
  rw [theta_backedges_exact]; rfl
/-- info: 'ZedVerify.FuelStepAccountingSound.unroll_scaled_preserves_parity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.unroll_scaled_preserves_parity

/-! ## 3. Middle-End Pass Gate Soundness & 4-Way Differential Parity -/

inductive MiddleEndPass where
  | constFold | dce | sroa | licmPure
  | loopNest | loopUnroll (factor : Nat) | loopPeel (count : Nat)
  | loopFusion | crossFnFuse | contifyScc | recDp
  deriving DecidableEq, Repr

def isStepReshaping : MiddleEndPass → Bool
  | .constFold | .dce | .sroa | .licmPure => false
  | .loopNest | .loopUnroll _ | .loopPeel _ | .loopFusion
  | .crossFnFuse | .contifyScc | .recDp => true

structure LoopProgram where
  iters : Nat
  fuelLimit : Nat
  stagedHasFuelBounds : Bool
  effectiveBackEdges : Nat
  deriving DecidableEq, Repr

def canonicalProgram (iters fuelLimit : Nat) (hasFuel : Bool) : LoopProgram :=
  { iters, fuelLimit, stagedHasFuelBounds := hasFuel, effectiveBackEdges := iters - 1 }

def evalLoopProgram {S : Type} (step : S → S) (s : S) (p : LoopProgram) : FuelOutcome S :=
  if p.effectiveBackEdges ≤ p.fuelLimit then
    .ok (iterStep step p.iters s) (p.fuelLimit - p.effectiveBackEdges)
  else .exhausted

def applyPassRaw (pass : MiddleEndPass) (p : LoopProgram) : LoopProgram :=
  match pass with
  | .constFold | .dce | .sroa | .licmPure => p
  | .loopUnroll u =>
      if u ≥ 2 then { p with effectiveBackEdges := unrolledBackEdges u p.iters } else p
  | .loopPeel c =>
      if c ≥ 1 then { p with effectiveBackEdges := peeledBackEdges c p.iters } else p
  | .loopNest | .loopFusion | .crossFnFuse | .contifyScc | .recDp =>
      { p with effectiveBackEdges := p.effectiveBackEdges / 2 }

def applyPassGated (pass : MiddleEndPass) (p : LoopProgram) : LoopProgram :=
  if p.stagedHasFuelBounds && isStepReshaping pass then p else applyPassRaw pass p

def runPipelineGated : List MiddleEndPass → LoopProgram → LoopProgram
  | [], p => p
  | pass :: rest, p => runPipelineGated rest (applyPassGated pass p)

def runPipelineUngated : List MiddleEndPass → LoopProgram → LoopProgram
  | [], p => p
  | pass :: rest, p => runPipelineUngated rest (applyPassRaw pass p)

theorem applyPassGated_preserves_fuel_flag (pass : MiddleEndPass) (p : LoopProgram) :
    (applyPassGated pass p).stagedHasFuelBounds = p.stagedHasFuelBounds := by
  unfold applyPassGated
  cases hf : p.stagedHasFuelBounds <;> cases pass <;> simp [isStepReshaping, applyPassRaw, hf] <;>
    split <;> simp [hf]
/-- info: 'ZedVerify.FuelStepAccountingSound.applyPassGated_preserves_fuel_flag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.applyPassGated_preserves_fuel_flag
theorem applyPassGated_id_when_fueled (pass : MiddleEndPass) (p : LoopProgram)
    (hf : p.stagedHasFuelBounds = true) :
    applyPassGated pass p = p := by
  unfold applyPassGated
  cases pass <;> simp [isStepReshaping, applyPassRaw, hf]
/-- info: 'ZedVerify.FuelStepAccountingSound.applyPassGated_id_when_fueled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.applyPassGated_id_when_fueled
theorem gated_pipeline_id_when_fueled (passes : List MiddleEndPass) (p : LoopProgram)
    (hf : p.stagedHasFuelBounds = true) :
    runPipelineGated passes p = p := by
  induction passes with
  | nil => rfl
  | cons pass rest ih =>
      simp only [runPipelineGated, applyPassGated_id_when_fueled pass p hf]; exact ih
/-- info: 'ZedVerify.FuelStepAccountingSound.gated_pipeline_id_when_fueled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.gated_pipeline_id_when_fueled
theorem canonicalProgram_eq_theta {S : Type} (step : S → S) (s : S)
    (iters fuelLimit : Nat) (hasFuel : Bool) :
    evalLoopProgram step s (canonicalProgram iters fuelLimit hasFuel) =
      evalThetaBackEdges step iters fuelLimit s := by
  rw [theta_backedges_exact]; rfl
/-- info: 'ZedVerify.FuelStepAccountingSound.canonicalProgram_eq_theta' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.canonicalProgram_eq_theta
inductive ExecTier where | kernel | prePeJit | postPeJit | aot
  deriving DecidableEq, Repr

def evalTierGated {S : Type} (step : S → S) (s : S)
    (passes : List MiddleEndPass) (p : LoopProgram) : ExecTier → FuelOutcome S
  | .kernel | .prePeJit => evalLoopProgram step s p
  | .postPeJit | .aot => evalLoopProgram step s (runPipelineGated passes p)

theorem four_way_parity_under_fuel_gate {S : Type} (step : S → S) (s : S)
    (passes : List MiddleEndPass) (p : LoopProgram)
    (hf : p.stagedHasFuelBounds = true) (t1 t2 : ExecTier) :
    evalTierGated step s passes p t1 = evalTierGated step s passes p t2 := by
  have hpipe : runPipelineGated passes p = p := gated_pipeline_id_when_fueled passes p hf
  cases t1 <;> cases t2 <;> simp [evalTierGated, hpipe]
/-- info: 'ZedVerify.FuelStepAccountingSound.four_way_parity_under_fuel_gate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.four_way_parity_under_fuel_gate
theorem four_way_exhausted_iff {S : Type} (step : S → S) (s : S)
    (passes : List MiddleEndPass) (p : LoopProgram)
    (hf : p.stagedHasFuelBounds = true) (t1 t2 : ExecTier) :
    evalTierGated step s passes p t1 = .exhausted ↔
    evalTierGated step s passes p t2 = .exhausted := by
  rw [four_way_parity_under_fuel_gate step s passes p hf t1 t2]
/-- info: 'ZedVerify.FuelStepAccountingSound.four_way_exhausted_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.four_way_exhausted_iff
theorem ungated_pipeline_breaks_parity_bug12 :
    let p := canonicalProgram 5 3 true
    evalLoopProgram fuelLoop3Step (0, 0) p = .exhausted ∧
    evalLoopProgram fuelLoop3Step (0, 0)
      (runPipelineUngated [.constFold, .loopUnroll 2, .dce] p) = .ok (5, 15) 1 := by
  decide
/-- info: 'ZedVerify.FuelStepAccountingSound.ungated_pipeline_breaks_parity_bug12' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.FuelStepAccountingSound.ungated_pipeline_breaks_parity_bug12

end ZedVerify.FuelStepAccountingSound
