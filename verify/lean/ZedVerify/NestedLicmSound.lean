/-
  Inner-Theta / ElseHandle Scalar & Guarded-Load LICM + Perceus RC Rollback
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 14 (#137).
-/
namespace ZedVerify.NestedLicmSound

structure LoadGuard where
  idxInv     : Bool
  lenInv     : Bool
  inBounds   : Bool
  readsMut   : Bool
deriving DecidableEq, Repr

structure IrPassState where
  irHash  : Nat
  rcDelta : Int
deriving DecidableEq, Repr

def canHoistGuardedLoad (g : LoadGuard) : Bool :=
  g.idxInv && g.lenInv && g.inBounds && !g.readsMut

def rcBalanceRollback (pre post : IrPassState) : IrPassState :=
  if post.rcDelta == 0 then post else pre

def arrayReadAt (arr : List Int) (idx : Nat) (dflt : Int) : Int :=
  match arr[idx]? with
  | some v => v
  | none   => dflt

def innerLoopDirect (arr : List Int) (idx : Nat) (dflt : Int) : Nat → Int
  | 0     => 0
  | n + 1 => innerLoopDirect arr idx dflt n + arrayReadAt arr idx dflt

def innerLoopHoisted (arr : List Int) (idx : Nat) (dflt : Int) (n : Nat) : Int :=
  let v := arrayReadAt arr idx dflt
  (n : Int) * v

def elseHandleScalarHoist (hasErr : Bool) (inv errVal : Int) (f : Int → Int) : Int :=
  if hasErr then errVal else f inv

/-- Theorem 1: Guarded load hoisting requires `inBounds = true` fail-closed. -/
theorem hoist_load_requires_in_bounds (g : LoadGuard) (h : canHoistGuardedLoad g = true) :
    g.inBounds = true := by
  cases g with
  | mk ii li ib rm =>
    cases ii <;> cases li <;> cases ib <;> cases rm <;> simp [canHoistGuardedLoad] at h ⊢

/--
info: 'ZedVerify.NestedLicmSound.hoist_load_requires_in_bounds' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.hoist_load_requires_in_bounds

/-- Theorem 2: Guarded load hoisting requires `readsMut = false` (immutable buffer). -/
theorem hoist_load_requires_immutable (g : LoadGuard) (h : canHoistGuardedLoad g = true) :
    g.readsMut = false := by
  cases g with
  | mk ii li ib rm =>
    cases ii <;> cases li <;> cases ib <;> cases rm <;> simp [canHoistGuardedLoad] at h ⊢

/--
info: 'ZedVerify.NestedLicmSound.hoist_load_requires_immutable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.hoist_load_requires_immutable

/-- Theorem 3: Guarded load hoisting requires both `idxInv` and `lenInv` loop-invariant. -/
theorem hoist_load_requires_invariance (g : LoadGuard) (h : canHoistGuardedLoad g = true) :
    g.idxInv = true ∧ g.lenInv = true := by
  cases g with
  | mk ii li ib rm =>
    cases ii <;> cases li <;> cases ib <;> cases rm <;> simp [canHoistGuardedLoad] at h ⊢

/--
info: 'ZedVerify.NestedLicmSound.hoist_load_requires_invariance' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.hoist_load_requires_invariance

/-- Theorem 4: Hoisted guarded-load inner loop equals direct per-iteration load sum. -/
theorem inner_loop_hoisted_load_equiv (arr : List Int) (idx : Nat) (dflt : Int) (n : Nat) :
    innerLoopHoisted arr idx dflt n = innerLoopDirect arr idx dflt n := by
  induction n with
  | zero => simp [innerLoopHoisted, innerLoopDirect]
  | succ k ih =>
    simp only [innerLoopHoisted, innerLoopDirect, ← ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

/--
info: 'ZedVerify.NestedLicmSound.inner_loop_hoisted_load_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.inner_loop_hoisted_load_equiv

/-- Theorem 5: Perceus RC rollback always guarantees `rcDelta = 0` when `pre.rcDelta = 0`. -/
theorem rc_rollback_preserves_zero_delta (pre post : IrPassState) (hpre : pre.rcDelta = 0) :
    (rcBalanceRollback pre post).rcDelta = 0 := by
  unfold rcBalanceRollback
  split
  · next h => simpa using h
  · exact hpre

/--
info: 'ZedVerify.NestedLicmSound.rc_rollback_preserves_zero_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.rc_rollback_preserves_zero_delta

/-- Theorem 6: Balanced post-LICM IR (`post.rcDelta = 0`) is accepted without rollback. -/
theorem rc_rollback_accepts_balanced (pre post : IrPassState) (h : post.rcDelta = 0) :
    rcBalanceRollback pre post = post := by
  simp [rcBalanceRollback, h]

/--
info: 'ZedVerify.NestedLicmSound.rc_rollback_accepts_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.rc_rollback_accepts_balanced

/-- Theorem 7: Unbalanced post-LICM IR (`post.rcDelta ≠ 0`) rolls back to `pre` identically. -/
theorem rc_rollback_reverts_unbalanced (pre post : IrPassState) (h : post.rcDelta ≠ 0) :
    rcBalanceRollback pre post = pre := by
  have hf : (post.rcDelta == 0) = false := beq_eq_false_iff_ne.mpr h
  simp [rcBalanceRollback, hf]

/--
info: 'ZedVerify.NestedLicmSound.rc_rollback_reverts_unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.rc_rollback_reverts_unbalanced

/-- Theorem 8: RC rollback is idempotent on any balanced `pre` state. -/
theorem rc_rollback_idempotent (pre post : IrPassState) (hpre : pre.rcDelta = 0) :
    rcBalanceRollback pre (rcBalanceRollback pre post) = rcBalanceRollback pre post := by
  have hz := rc_rollback_preserves_zero_delta pre post hpre
  exact rc_rollback_accepts_balanced pre (rcBalanceRollback pre post) hz

/--
info: 'ZedVerify.NestedLicmSound.rc_rollback_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.rc_rollback_idempotent

/-- Theorem 9: `ElseHandle` error path returns `errVal` regardless of hoisted pure scalar. -/
theorem else_handle_err_path_invariant (inv1 inv2 errVal : Int) (f : Int → Int) :
    elseHandleScalarHoist true inv1 errVal f = elseHandleScalarHoist true inv2 errVal f := by
  rfl

/--
info: 'ZedVerify.NestedLicmSound.else_handle_err_path_invariant' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.else_handle_err_path_invariant

/-- Theorem 10: `ElseHandle` ok path evaluates `f inv` identically with hoisted `inv`. -/
theorem else_handle_ok_path_exact (inv errVal : Int) (f : Int → Int) :
    elseHandleScalarHoist false inv errVal f = f inv := by
  rfl

/--
info: 'ZedVerify.NestedLicmSound.else_handle_ok_path_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.else_handle_ok_path_exact

/-- Theorem 11 (Negative Control 1): Unguarded OOB or mutable load is rejected by LICM. -/
theorem neg_unguarded_or_mutable_load_rejected :
    canHoistGuardedLoad { idxInv := true, lenInv := true, inBounds := false, readsMut := false } = false ∧
    canHoistGuardedLoad { idxInv := true, lenInv := true, inBounds := true, readsMut := true } = false := by
  decide

/--
info: 'ZedVerify.NestedLicmSound.neg_unguarded_or_mutable_load_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.neg_unguarded_or_mutable_load_rejected

/-- Theorem 12 (Negative Control 2): Non-zero RC drift (`rcDelta = 2`) rolls back to `pre`. -/
theorem neg_rc_drift_triggers_rollback :
    let pre  : IrPassState := { irHash := 101, rcDelta := 0 }
    let post : IrPassState := { irHash := 202, rcDelta := 2 }
    rcBalanceRollback pre post = pre ∧ rcBalanceRollback pre post ≠ post := by
  decide

/--
info: 'ZedVerify.NestedLicmSound.neg_rc_drift_triggers_rollback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.NestedLicmSound.neg_rc_drift_triggers_rollback

end ZedVerify.NestedLicmSound
