/-
  Inner-Theta / ElseHandle LICM & Affine Induction-Variable Strength Reduction
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 12.
-/
namespace ZedVerify.InnerLicmAffineIvSr

structure ExprMeta where
  isInvariant  : Bool
  needsRc      : Bool
  isPure       : Bool
  cryptoSafeOk : Bool
deriving DecidableEq, Repr

def canHoist (inCrypto : Bool) (m : ExprMeta) : Bool :=
  m.isInvariant && !m.needsRc && m.isPure && (!inCrypto || m.cryptoSafeOk)

def cseLookup : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else cseLookup rest q

def cseInsert (env : List (Nat × Nat)) (k v : Nat) : List (Nat × Nat) :=
  match cseLookup env k with
  | some _ => env
  | none   => (k, v) :: env

def affineDirect (base stride : Int) (k : Nat) : Int :=
  (k : Int) * stride + base

def affineStep (stride acc : Int) : Int :=
  acc + stride

def affineIter (base stride : Int) : Nat → Int
  | 0     => base
  | n + 1 => affineStep stride (affineIter base stride n)

def thetaLoopDirect (base stride inv : Int) : Nat → Int
  | 0     => 0
  | n + 1 => thetaLoopDirect base stride inv n + (inv + affineDirect base stride n)

def thetaLoopHoistedSr (base stride inv : Int) : Nat → Int
  | 0     => 0
  | n + 1 => thetaLoopHoistedSr base stride inv n + (inv + affineIter base stride n)

def elseHandleEval (cond : Bool) (inv : Int) (f : Int → Int) : Int :=
  if cond then f inv else inv

/-- Theorem 1: Any hoistable expression must have `needsRc = false`. -/
theorem can_hoist_requires_no_rc (inCrypto : Bool) (m : ExprMeta)
    (h : canHoist inCrypto m = true) : m.needsRc = false := by
  cases m with
  | mk inv rc pure cs =>
    cases inCrypto <;> cases inv <;> cases rc <;> cases pure <;> cases cs <;> simp [canHoist] at h ⊢

/--
info: 'ZedVerify.InnerLicmAffineIvSr.can_hoist_requires_no_rc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.can_hoist_requires_no_rc

/-- Theorem 2: Any hoistable expression must be pure (`isPure = true`). -/
theorem can_hoist_requires_pure (inCrypto : Bool) (m : ExprMeta)
    (h : canHoist inCrypto m = true) : m.isPure = true := by
  cases m with
  | mk inv rc pure cs =>
    cases inCrypto <;> cases inv <;> cases rc <;> cases pure <;> cases cs <;> simp [canHoist] at h ⊢

/--
info: 'ZedVerify.InnerLicmAffineIvSr.can_hoist_requires_pure' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.can_hoist_requires_pure

/-- Theorem 3: Inside `@cryptosafe`, hoisting requires `cryptoSafeOk = true`. -/
theorem can_hoist_crypto_requires_guard (m : ExprMeta)
    (h : canHoist true m = true) : m.cryptoSafeOk = true := by
  cases m with
  | mk inv rc pure cs =>
    cases inv <;> cases rc <;> cases pure <;> cases cs <;> simp [canHoist] at h ⊢

/--
info: 'ZedVerify.InnerLicmAffineIvSr.can_hoist_crypto_requires_guard' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.can_hoist_crypto_requires_guard

/-- Theorem 4: Strength-reduced affine IV `aff' = aff + stride` equals `k * stride + base`. -/
theorem affine_sr_exact (base stride : Int) (k : Nat) :
    affineIter base stride k = affineDirect base stride k := by
  induction k with
  | zero => simp [affineIter, affineDirect]
  | succ n ih =>
    simp [affineIter, affineStep, affineDirect, ih, Int.add_mul]
    omega

/--
info: 'ZedVerify.InnerLicmAffineIvSr.affine_sr_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.affine_sr_exact

/-- Theorem 5: Each strength-reduced induction step adds `stride` exactly. -/
theorem affine_sr_step_commutes (base stride : Int) (k : Nat) :
    affineIter base stride (k + 1) = affineIter base stride k + stride := by
  rfl

/--
info: 'ZedVerify.InnerLicmAffineIvSr.affine_sr_step_commutes' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.affine_sr_step_commutes

/-- Theorem 6: Zero-stride affine IV stays constant at `base` for all iterations. -/
theorem affine_sr_zero_stride_const (base : Int) (k : Nat) :
    affineIter base 0 k = base := by
  rw [affine_sr_exact]
  simp [affineDirect]

/--
info: 'ZedVerify.InnerLicmAffineIvSr.affine_sr_zero_stride_const' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.affine_sr_zero_stride_const

/-- Theorem 7: Unit-stride affine IV equals `base + k`. -/
theorem affine_sr_unit_stride (base : Int) (k : Nat) :
    affineIter base 1 k = (k : Int) + base := by
  rw [affine_sr_exact]
  simp [affineDirect]

/--
info: 'ZedVerify.InnerLicmAffineIvSr.affine_sr_unit_stride' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.affine_sr_unit_stride

/-- Theorem 8: Inner-Theta loop with hoisted scalar + affine SR bisimulates direct loop. -/
theorem theta_hoisted_sr_bisim (base stride inv : Int) (n : Nat) :
    thetaLoopHoistedSr base stride inv n = thetaLoopDirect base stride inv n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [thetaLoopHoistedSr, thetaLoopDirect, ih, affine_sr_exact]

/--
info: 'ZedVerify.InnerLicmAffineIvSr.theta_hoisted_sr_bisim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.theta_hoisted_sr_bisim

/-- Theorem 9: CSE deduplication preserves first binding and inserts absent keys. -/
theorem cse_insert_lookup (env : List (Nat × Nat)) (k v : Nat) :
    cseLookup (cseInsert env k v) k =
      match cseLookup env k with
      | some old => some old
      | none     => some v := by
  unfold cseInsert
  cases h : cseLookup env k with
  | some old => simp [h]
  | none     => simp [cseLookup]

/--
info: 'ZedVerify.InnerLicmAffineIvSr.cse_insert_lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.cse_insert_lookup

/-- Theorem 10: Pure scalar hoisted before `ElseHandle.body` yields identical output. -/
theorem else_handle_hoist_pure_equiv (cond : Bool) (inv : Int) (f : Int → Int) :
    (let h := inv; elseHandleEval cond h f) = elseHandleEval cond inv f := by
  rfl

/--
info: 'ZedVerify.InnerLicmAffineIvSr.else_handle_hoist_pure_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.else_handle_hoist_pure_equiv

/-- Theorem 11 (Negative Control 1): Unit-stride SR diverges on non-unit stride `4` at `k = 2`. -/
theorem neg_non_unit_stride_mismatch :
    affineIter 10 1 2 ≠ affineDirect 10 4 2 := by
  decide

/--
info: 'ZedVerify.InnerLicmAffineIvSr.neg_non_unit_stride_mismatch' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.neg_non_unit_stride_mismatch

/-- Theorem 12 (Negative Control 2): RC-bearing or impure expressions are rejected by LICM. -/
theorem neg_rc_or_impure_rejected :
    let rcExpr : ExprMeta := { isInvariant := true, needsRc := true, isPure := true, cryptoSafeOk := true }
    let impExpr : ExprMeta := { isInvariant := true, needsRc := false, isPure := false, cryptoSafeOk := true }
    canHoist false rcExpr = false ∧ canHoist false impExpr = false := by
  decide

/--
info: 'ZedVerify.InnerLicmAffineIvSr.neg_rc_or_impure_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InnerLicmAffineIvSr.neg_rc_or_impure_rejected

end ZedVerify.InnerLicmAffineIvSr
