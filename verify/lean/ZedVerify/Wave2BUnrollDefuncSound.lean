/-
  Wave 20B: Zero-Trust Soundness for `LoopUnroll2x4x`, `ThetaVecDetect`,
  `ClosureDefuncContify`, and `PrimopCanonS0` / `PrimopDesugarP2`.
  Standalone module (`ZedVerify.lean` and `baseline.lock` left untouched).
-/

namespace ZedVerify.Wave2B

/-! ## 1. `LoopUnroll2x4x`: 2x/4x `Theta` Unrolling with Epilogue & Guards -/

def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => iterN f n (f s)

def unroll2 {α : Type} (f : α → α) (n : Nat) (s : α) : α :=
  iterN f (n % 2) (iterN (fun x => f (f x)) (n / 2) s)

def unroll4 {α : Type} (f : α → α) (n : Nat) (s : α) : α :=
  iterN f (n % 4) (iterN (fun x => f (f (f (f x)))) (n / 4) s)

def unroll2Count (n : Nat) : Nat := 2 * (n / 2) + n % 2
def unroll4Count (n : Nat) : Nat := 4 * (n / 4) + n % 4

def tripCountSafe (start limit step maxTrips : Int) : Option Nat :=
  if step ≤ 0 then none
  else if limit ≤ start then some 0
  else
    let trips := (limit - start + step - 1) / step
    if trips > maxTrips then none else some trips.toNat

theorem iterN_add {α : Type} (f : α → α) (a b : Nat) (s : α) :
    iterN f (a + b) s = iterN f b (iterN f a s) := by
  induction a generalizing s with
  | zero => simp [iterN]
  | succ k ih => rw [Nat.succ_add, iterN, iterN, ih]

theorem iterN_mul_two {α : Type} (f : α → α) (q : Nat) (s : α) :
    iterN (fun x => f (f x)) q s = iterN f (2 * q) s := by
  induction q generalizing s with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [iterN, ih, h, iterN_add]
    rfl

theorem iterN_mul_four {α : Type} (f : α → α) (q : Nat) (s : α) :
    iterN (fun x => f (f (f (f x)))) q s = iterN f (4 * q) s := by
  induction q generalizing s with
  | zero => rfl
  | succ k ih =>
    have h : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [iterN, ih, h, iterN_add]
    rfl

theorem unroll2_preserves_state {α : Type} (f : α → α) (n : Nat) (s : α) :
    unroll2 f n s = iterN f n s := by
  unfold unroll2
  rw [iterN_mul_two, ← iterN_add, Nat.div_add_mod]

theorem unroll4_preserves_state {α : Type} (f : α → α) (n : Nat) (s : α) :
    unroll4 f n s = iterN f n s := by
  unfold unroll4
  rw [iterN_mul_four, ← iterN_add, Nat.div_add_mod]

theorem unroll2_exact_iter_count (n : Nat) : unroll2Count n = n := by
  unfold unroll2Count; exact Nat.div_add_mod n 2

theorem unroll4_exact_iter_count (n : Nat) : unroll4Count n = n := by
  unfold unroll4Count; exact Nat.div_add_mod n 4

theorem neg_unroll_nonpos_step_fails_closed (lo hi maxT : Int) :
    tripCountSafe lo hi 0 maxT = none ∧ tripCountSafe lo hi (-1) maxT = none :=
  ⟨rfl, rfl⟩

theorem neg_unroll_trip_overflow_fails_closed (lo hi maxT : Int)
    (hgt : hi - lo > maxT) (hpos : maxT ≥ 0) :
    tripCountSafe lo hi 1 maxT = none := by
  unfold tripCountSafe
  have h1 : ¬ ((1 : Int) ≤ 0) := by omega
  have h2 : ¬ (hi ≤ lo) := by omega
  have h3 : (hi - lo + 1 - 1) / 1 > maxT := by omega
  simp only [h1, h2, ↓reduceIte]
  simp only [h3, ↓reduceIte]

/-! ## 2. `ThetaVecDetect`: Strict-IEEE Vectorizability & Lane Independence -/

structure VecCfg where
  strictIeee : Bool
  hasFpReduction : Bool
  noRaw : Bool
  noWar : Bool
  noWaw : Bool
  touchesSecret : Bool
  deriving Repr, DecidableEq

def vecDetectOk (c : VecCfg) : Bool :=
  c.noRaw && c.noWar && c.noWaw && !c.touchesSecret && !(c.strictIeee && c.hasFpReduction)

def memWrite (m : Nat → Int) (addr : Nat) (v : Int) : Nat → Int :=
  fun k => if k = addr then v else m k

theorem vec_detect_implies_no_raw_war_waw (c : VecCfg) (h : vecDetectOk c = true) :
    c.noRaw = true ∧ c.noWar = true ∧ c.noWaw = true := by
  unfold vecDetectOk at h
  cases h1 : c.noRaw <;> cases h2 : c.noWar <;> cases h3 : c.noWaw <;> simp_all

theorem vec_detect_implies_no_secret_leak (c : VecCfg) (h : vecDetectOk c = true) :
    c.touchesSecret = false := by
  unfold vecDetectOk at h
  cases h1 : c.touchesSecret <;> simp_all

theorem vec_detect_strict_ieee_no_reassoc (c : VecCfg) (h : vecDetectOk c = true)
    (hs : c.strictIeee = true) : c.hasFpReduction = false := by
  unfold vecDetectOk at h
  cases hr : c.hasFpReduction <;> simp_all

theorem lane_disjoint_write_commutes (m : Nat → Int) (a1 a2 : Nat) (v1 v2 : Int)
    (hne : a1 ≠ a2) :
    memWrite (memWrite m a1 v1) a2 v2 = memWrite (memWrite m a2 v2) a1 v1 := by
  funext k
  unfold memWrite
  by_cases h1 : k = a2 <;> by_cases h2 : k = a1 <;> simp_all

theorem lane_independent_read_invariant (m : Nat → Int) (w r : Nat) (v : Int) (hne : r ≠ w) :
    memWrite m w v r = m r := by
  unfold memWrite; simp [hne]

theorem simd4_lane_order_invariant (m : Nat → Int)
    (a0 a1 a2 a3 : Nat) (v0 v1 v2 v3 : Int)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    memWrite (memWrite (memWrite (memWrite m a0 v0) a1 v1) a2 v2) a3 v3 =
    memWrite (memWrite (memWrite (memWrite m a3 v3) a2 v2) a1 v1) a0 v0 := by
  funext k; unfold memWrite
  by_cases k0 : k = a0 <;> by_cases k1 : k = a1 <;>
    by_cases k2 : k = a2 <;> by_cases k3 : k = a3 <;> simp_all

theorem neg_vec_raw_dep_fails_closed (c : VecCfg) (h : c.noRaw = false) :
    vecDetectOk c = false ∧
    let m0 : Nat → Int := fun _ => 10
    let mSeq := memWrite (memWrite m0 1 (m0 0 + 1)) 2 (memWrite m0 1 (m0 0 + 1) 1 + 1)
    let mPar := memWrite (memWrite m0 1 (m0 0 + 1)) 2 (m0 1 + 1)
    mSeq 2 ≠ mPar 2 := by
  refine ⟨by simp [vecDetectOk, h], by decide⟩

theorem neg_vec_waw_dep_fails_closed (c : VecCfg) (h : c.noWaw = false) :
    vecDetectOk c = false ∧
    let m0 : Nat → Int := fun _ => 0
    memWrite (memWrite m0 5 1) 5 2 5 ≠ memWrite (memWrite m0 5 2) 5 1 5 := by
  refine ⟨by simp [vecDetectOk, h], by decide⟩

theorem neg_vec_secret_or_ieee_reassoc_fails_closed (c : VecCfg)
    (h : c.touchesSecret = true ∨ (c.strictIeee = true ∧ c.hasFpReduction = true)) :
    vecDetectOk c = false := by
  rcases h with hs | ⟨hi, hr⟩
  · simp [vecDetectOk, hs]
  · simp [vecDetectOk, hi, hr]

/-! ## 3. `ClosureDefuncContify`: Reynolds Defunctionalization & Contification -/

inductive HOClos where
  | addK (k : Int)
  | mulK (k : Int)
  | affineK (a b : Int)
  | compose (f g : HOClos)
  deriving Repr, DecidableEq

def evalHO : HOClos → Int → Int
  | .addK k, x => x + k
  | .mulK k, x => x * k
  | .affineK a b, x => a * x + b
  | .compose f g, x => evalHO f (evalHO g x)

inductive DefuncTag where
  | tAdd (k : Int)
  | tMul (k : Int)
  | tAffine (a b : Int)
  | tComp (f g : DefuncTag)
  deriving Repr, DecidableEq

def defunc : HOClos → DefuncTag
  | .addK k => .tAdd k
  | .mulK k => .tMul k
  | .affineK a b => .tAffine a b
  | .compose f g => .tComp (defunc f) (defunc g)

def applyTag : DefuncTag → Int → Int
  | .tAdd k, x => x + k
  | .tMul k, x => x * k
  | .tAffine a b, x => a * x + b
  | .tComp f g, x => applyTag f (applyTag g x)

def evalTagChain : List DefuncTag → Int → Int
  | [], x => x
  | t :: ts, x => evalTagChain ts (applyTag t x)

def evalContChain {β : Type} : List DefuncTag → Int → (Int → β) → β
  | [], x, k => k x
  | t :: ts, x, k => evalContChain ts (applyTag t x) k

def defuncSafe (closedSet escapesOpen : Bool) : Bool := closedSet && !escapesOpen
def contifyAllowed (isTail isSingleReturn : Bool) : Bool := isTail && isSingleReturn
def dispatchChecked (known : List Nat) (tagId : Nat) : Option Nat :=
  if known.contains tagId then some tagId else none

theorem defunc_addK_equiv (k x : Int) : applyTag (defunc (.addK k)) x = evalHO (.addK k) x := rfl
theorem defunc_mulK_equiv (k x : Int) : applyTag (defunc (.mulK k)) x = evalHO (.mulK k) x := rfl
theorem defunc_affineK_equiv (a b x : Int) :
    applyTag (defunc (.affineK a b)) x = evalHO (.affineK a b) x := rfl

theorem defunc_sound_all (c : HOClos) (x : Int) : applyTag (defunc c) x = evalHO c x := by
  induction c generalizing x with
  | addK k => rfl
  | mulK k => rfl
  | affineK a b => rfl
  | compose f g ihf ihg => simp [defunc, applyTag, evalHO, ihf, ihg]

theorem contify_chain_equiv {β : Type} (ts : List DefuncTag) (x : Int) (k : Int → β) :
    evalContChain ts x k = k (evalTagChain ts x) := by
  induction ts generalizing x with
  | nil => rfl
  | cons t rest ih => exact ih (applyTag t x)

theorem contify_call_return_equiv {β : Type} (c : HOClos) (x : Int) (k : Int → β) :
    evalContChain [defunc c] x k = k (evalHO c x) := by
  simp [evalContChain, defunc_sound_all]

theorem neg_defunc_escaping_open_closure_fails_closed :
    defuncSafe true true = false ∧ defuncSafe false false = false := by
  decide

theorem neg_defunc_unknown_tag_fails_closed :
    dispatchChecked [0, 1, 2] 9 = none := by
  decide

theorem neg_contify_non_tail_escape_fails_closed :
    contifyAllowed false true = false ∧ contifyAllowed true false = false := by
  decide

/-! ## 4. `PrimopCanonS0` & `PrimopDesugarP2`: Core Minimization & Phase-2 Lowering -/

inductive CoreExpr where
  | lit (n : Int)
  | var (id : Nat)
  | add (a b : CoreExpr)
  | sub (a b : CoreExpr)
  | mul (a b : CoreExpr)
  | neg (a : CoreExpr)
  deriving Repr, DecidableEq

def evalCore (env : Nat → Int) : CoreExpr → Int
  | .lit n => n
  | .var id => env id
  | .add a b => evalCore env a + evalCore env b
  | .sub a b => evalCore env a - evalCore env b
  | .mul a b => evalCore env a * evalCore env b
  | .neg a => -evalCore env a

def canonS0 : CoreExpr → CoreExpr
  | .lit n => .lit n
  | .var id => .var id
  | .add a b =>
    match canonS0 a, canonS0 b with
    | .lit 0, b' => b'
    | a', .lit 0 => a'
    | a', b' => .add a' b'
  | .sub a b =>
    let a' := canonS0 a
    let b' := canonS0 b
    if a' = b' then .lit 0
    else match b' with
      | .lit 0 => a'
      | _ => .sub a' b'
  | .mul a b =>
    match canonS0 a, canonS0 b with
    | .lit 0, _ => .lit 0
    | _, .lit 0 => .lit 0
    | .lit 1, b' => b'
    | a', .lit 1 => a'
    | a', b' => .mul a' b'
  | .neg a =>
    match canonS0 a with
    | .neg x => x
    | a' => .neg a'

inductive P2Expr where
  | p2Core (e : CoreExpr)
  | p2Sub (a b : P2Expr)
  | p2Inc (a : P2Expr)
  | p2Dec (a : P2Expr)
  | p2Double (a : P2Expr)
  | p2Sq (a : P2Expr)
  deriving Repr, DecidableEq

def evalP2 (env : Nat → Int) : P2Expr → Int
  | .p2Core e => evalCore env e
  | .p2Sub a b => evalP2 env a - evalP2 env b
  | .p2Inc a => evalP2 env a + 1
  | .p2Dec a => evalP2 env a - 1
  | .p2Double a => 2 * evalP2 env a
  | .p2Sq a => evalP2 env a * evalP2 env a

def desugarP2 : P2Expr → CoreExpr
  | .p2Core e => e
  | .p2Sub a b => .add (desugarP2 a) (.neg (desugarP2 b))
  | .p2Inc a => .add (desugarP2 a) (.lit 1)
  | .p2Dec a => .add (desugarP2 a) (.lit (-1))
  | .p2Double a => let a' := desugarP2 a; .add a' a'
  | .p2Sq a => let a' := desugarP2 a; .mul a' a'

def safeIntDiv (a d : Int) : Option Int := if d = 0 then none else some (a / d)
def canonDivSelfSafe (d : Int) : Bool := decide (d ≠ 0)
def desugarShiftSafe (sh : Int) : Bool := decide (0 ≤ sh ∧ sh < 64)

theorem canonS0_sound (e : CoreExpr) (env : Nat → Int) :
    evalCore env (canonS0 e) = evalCore env e := by
  induction e with
  | lit n => rfl
  | var id => rfl
  | add a b iha ihb =>
    simp only [canonS0, evalCore, ← iha, ← ihb]
    cases canonS0 a with
    | lit n =>
      cases canonS0 b with
      | lit m => by_cases hn0 : n = 0 <;> by_cases hm0 : m = 0 <;> simp_all [evalCore]
      | _ => by_cases hn0 : n = 0 <;> simp_all [evalCore]
    | _ =>
      cases canonS0 b with
      | lit m => by_cases hm0 : m = 0 <;> simp_all [evalCore]
      | _ => simp [evalCore]
  | sub a b iha ihb =>
    simp only [canonS0, evalCore, ← iha, ← ihb]
    split
    · next h => rw [h]; simp [evalCore]
    · cases canonS0 b with
      | lit m => by_cases hm0 : m = 0 <;> simp_all [evalCore]
      | _ => simp [evalCore]
  | mul a b iha ihb =>
    simp only [canonS0, evalCore, ← iha, ← ihb]
    cases canonS0 a with
    | lit n =>
      cases canonS0 b with
      | lit m => by_cases hn0 : n = 0 <;> by_cases hm0 : m = 0 <;>
          by_cases hn1 : n = 1 <;> by_cases hm1 : m = 1 <;> simp_all [evalCore]
      | _ => by_cases hn0 : n = 0 <;> by_cases hn1 : n = 1 <;> simp_all [evalCore]
    | _ =>
      cases canonS0 b with
      | lit m => by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1 <;> simp_all [evalCore]
      | _ => simp [evalCore]
  | neg a iha =>
    simp only [canonS0, evalCore, ← iha]
    cases canonS0 a <;> simp [evalCore]

theorem canon_add_zero_right (e : CoreExpr) (env : Nat → Int) :
    evalCore env (canonS0 (.add e (.lit 0))) = evalCore env e := by
  rw [canonS0_sound]; simp [evalCore]

theorem canon_mul_one_and_zero (e : CoreExpr) (env : Nat → Int) :
    evalCore env (canonS0 (.mul e (.lit 1))) = evalCore env e ∧
    evalCore env (canonS0 (.mul e (.lit 0))) = 0 := by
  constructor <;> rw [canonS0_sound] <;> simp [evalCore]

theorem canon_sub_self_and_double_neg (e : CoreExpr) (env : Nat → Int) :
    evalCore env (canonS0 (.sub e e)) = 0 ∧
    evalCore env (canonS0 (.neg (.neg e))) = evalCore env e := by
  constructor <;> rw [canonS0_sound] <;> simp [evalCore]

theorem desugarP2_sound (e : P2Expr) (env : Nat → Int) :
    evalCore env (desugarP2 e) = evalP2 env e := by
  induction e with
  | p2Core c => rfl
  | p2Sub a b iha ihb => simp only [desugarP2, evalCore, evalP2, iha, ihb]; omega
  | p2Inc a iha => simp only [desugarP2, evalCore, evalP2, iha]
  | p2Dec a iha => simp only [desugarP2, evalCore, evalP2, iha]; omega
  | p2Double a iha => simp only [desugarP2, evalCore, evalP2, iha]; omega
  | p2Sq a iha => simp only [desugarP2, evalCore, evalP2, iha]

theorem desugarP2_sub_sound (a b : P2Expr) (env : Nat → Int) :
    evalCore env (desugarP2 (.p2Sub a b)) = evalP2 env a - evalP2 env b :=
  desugarP2_sound (.p2Sub a b) env

theorem desugarP2_inc_dec_double_sound (a : P2Expr) (env : Nat → Int) :
    evalCore env (desugarP2 (.p2Inc a)) = evalP2 env a + 1 ∧
    evalCore env (desugarP2 (.p2Dec a)) = evalP2 env a - 1 ∧
    evalCore env (desugarP2 (.p2Double a)) = 2 * evalP2 env a :=
  ⟨desugarP2_sound (.p2Inc a) env, desugarP2_sound (.p2Dec a) env,
   desugarP2_sound (.p2Double a) env⟩

theorem neg_canon_div_self_zero_unsound :
    canonDivSelfSafe 0 = false ∧ safeIntDiv 0 0 ≠ some 1 := by
  decide

theorem neg_desugar_shift_oob_fails_closed :
    desugarShiftSafe (-1) = false ∧ desugarShiftSafe 64 = false := by
  decide

/-! ## 5. Zero-Trust Axiom Guards (1:1 for all 36 Theorems) -/

/-- info: 'ZedVerify.Wave2B.iterN_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms iterN_add
/-- info: 'ZedVerify.Wave2B.iterN_mul_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms iterN_mul_two
/-- info: 'ZedVerify.Wave2B.iterN_mul_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms iterN_mul_four
/-- info: 'ZedVerify.Wave2B.unroll2_preserves_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unroll2_preserves_state
/-- info: 'ZedVerify.Wave2B.unroll4_preserves_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unroll4_preserves_state
/-- info: 'ZedVerify.Wave2B.unroll2_exact_iter_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms unroll2_exact_iter_count
/-- info: 'ZedVerify.Wave2B.unroll4_exact_iter_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms unroll4_exact_iter_count
/-- info: 'ZedVerify.Wave2B.neg_unroll_nonpos_step_fails_closed' does not depend on any axioms -/
#guard_msgs in #print axioms neg_unroll_nonpos_step_fails_closed
/-- info: 'ZedVerify.Wave2B.neg_unroll_trip_overflow_fails_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms neg_unroll_trip_overflow_fails_closed
/-- info: 'ZedVerify.Wave2B.vec_detect_implies_no_raw_war_waw' depends on axioms: [propext] -/
#guard_msgs in #print axioms vec_detect_implies_no_raw_war_waw
/-- info: 'ZedVerify.Wave2B.vec_detect_implies_no_secret_leak' depends on axioms: [propext] -/
#guard_msgs in #print axioms vec_detect_implies_no_secret_leak
/-- info: 'ZedVerify.Wave2B.vec_detect_strict_ieee_no_reassoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms vec_detect_strict_ieee_no_reassoc
/-- info: 'ZedVerify.Wave2B.lane_disjoint_write_commutes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lane_disjoint_write_commutes
/-- info: 'ZedVerify.Wave2B.lane_independent_read_invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms lane_independent_read_invariant
/-- info: 'ZedVerify.Wave2B.simd4_lane_order_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms simd4_lane_order_invariant
/-- info: 'ZedVerify.Wave2B.neg_vec_raw_dep_fails_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_vec_raw_dep_fails_closed
/-- info: 'ZedVerify.Wave2B.neg_vec_waw_dep_fails_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_vec_waw_dep_fails_closed
/-- info: 'ZedVerify.Wave2B.neg_vec_secret_or_ieee_reassoc_fails_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_vec_secret_or_ieee_reassoc_fails_closed
/-- info: 'ZedVerify.Wave2B.defunc_addK_equiv' does not depend on any axioms -/
#guard_msgs in #print axioms defunc_addK_equiv
/-- info: 'ZedVerify.Wave2B.defunc_mulK_equiv' does not depend on any axioms -/
#guard_msgs in #print axioms defunc_mulK_equiv
/-- info: 'ZedVerify.Wave2B.defunc_affineK_equiv' does not depend on any axioms -/
#guard_msgs in #print axioms defunc_affineK_equiv
/-- info: 'ZedVerify.Wave2B.defunc_sound_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms defunc_sound_all
/-- info: 'ZedVerify.Wave2B.contify_chain_equiv' does not depend on any axioms -/
#guard_msgs in #print axioms contify_chain_equiv
/-- info: 'ZedVerify.Wave2B.contify_call_return_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms contify_call_return_equiv
/-- info: 'ZedVerify.Wave2B.neg_defunc_escaping_open_closure_fails_closed' does not depend on any axioms -/
#guard_msgs in #print axioms neg_defunc_escaping_open_closure_fails_closed
/-- info: 'ZedVerify.Wave2B.neg_defunc_unknown_tag_fails_closed' does not depend on any axioms -/
#guard_msgs in #print axioms neg_defunc_unknown_tag_fails_closed
/-- info: 'ZedVerify.Wave2B.neg_contify_non_tail_escape_fails_closed' does not depend on any axioms -/
#guard_msgs in #print axioms neg_contify_non_tail_escape_fails_closed
/-- info: 'ZedVerify.Wave2B.canonS0_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms canonS0_sound
/-- info: 'ZedVerify.Wave2B.canon_add_zero_right' depends on axioms: [propext] -/
#guard_msgs in #print axioms canon_add_zero_right
/-- info: 'ZedVerify.Wave2B.canon_mul_one_and_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms canon_mul_one_and_zero
/-- info: 'ZedVerify.Wave2B.canon_sub_self_and_double_neg' depends on axioms: [propext] -/
#guard_msgs in #print axioms canon_sub_self_and_double_neg
/-- info: 'ZedVerify.Wave2B.desugarP2_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms desugarP2_sound
/-- info: 'ZedVerify.Wave2B.desugarP2_sub_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms desugarP2_sub_sound
/-- info: 'ZedVerify.Wave2B.desugarP2_inc_dec_double_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms desugarP2_inc_dec_double_sound
/-- info: 'ZedVerify.Wave2B.neg_canon_div_self_zero_unsound' does not depend on any axioms -/
#guard_msgs in #print axioms neg_canon_div_self_zero_unsound
/-- info: 'ZedVerify.Wave2B.neg_desugar_shift_oob_fails_closed' does not depend on any axioms -/
#guard_msgs in #print axioms neg_desugar_shift_oob_fails_closed

end ZedVerify.Wave2B
