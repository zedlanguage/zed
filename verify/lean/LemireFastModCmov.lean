/-
  Wave 9 — Lemire `fastmod`, Overflow-Elided Small-Int Arithmetic & Branchless `CMOV` Widening (#113)
  Zero-trust Lean 4 formal soundness proofs (no sorry, no custom axioms).
-/

namespace ZedVerify.LemireFastModCmov

/-- Barrett/Lemire reciprocal quotient approximation `(x * m) / B`. -/
def barrettQuot (x m B : Nat) : Nat :=
  (x * m) / B

/-- Barrett/Lemire remainder `x - barrettQuot(x, m, B) * d`. -/
def barrettRem (x m B d : Nat) : Nat :=
  x - barrettQuot x m B * d

/-- Signed 64-bit integer bounds. -/
def MIN_I64 : Int := -9223372036854775808
def MAX_I64 : Int := 9223372036854775807

/-- Predicate that an integer fits in signed 64-bit two's complement range. -/
def fitsI64 (x : Int) : Prop :=
  MIN_I64 ≤ x ∧ x ≤ MAX_I64

/-- Arm effect classification for branchless `CMOV` widening. -/
inductive ArmEffect where
  | pureVal (v : Int)
  | traps
  deriving DecidableEq, Repr

/-- Purity check for a single `if`/`match` arm. -/
def armIsPure : ArmEffect → Bool
  | .pureVal _ => true
  | .traps     => false

/-- `CMOV` lowering gate: both arms must be pure (non-trapping). -/
def canCmov (a b : ArmEffect) : Bool :=
  armIsPure a && armIsPure b

/-- Branching `if` evaluation (only evaluates the selected arm). -/
def evalBranch (c : Bool) (a b : ArmEffect) : Option Int :=
  match (if c then a else b) with
  | .pureVal v => some v
  | .traps     => none

/-- Branchless `CMOV` evaluation (eagerly evaluates both arms, then selects). -/
def evalCmov (c : Bool) (a b : ArmEffect) : Option Int :=
  match a, b with
  | .pureVal va, .pureVal vb => some (if c then va else vb)
  | _, _ => none

/-- Theorem 1: Barrett/Lemire reciprocal quotient equals exact `x / d` under error bound. -/
theorem barrett_quot_exact (x m B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ m * d) (herr : x * (m * d - B) < B) :
    barrettQuot x m B = x / d := by
  unfold barrettQuot
  have hmul : x * m * d = x * B + x * (m * d - B) := by
    have h1 : m * d = B + (m * d - B) := (Nat.add_sub_of_le hge).symm
    calc x * m * d = x * (m * d) := Nat.mul_assoc x m d
      _ = x * (B + (m * d - B)) := congrArg (x * ·) h1
      _ = x * B + x * (m * d - B) := Nat.mul_add x B (m * d - B)
  have hlo : (x / d) * B ≤ x * m := by
    have h1 : (x / d) * d ≤ x := Nat.div_mul_le_self x d
    have h2 : (x / d) * d * m ≤ x * m := Nat.mul_le_mul_right m h1
    have h3 : (x / d) * B ≤ (x / d) * (m * d) := Nat.mul_le_mul_left (x / d) hge
    have h4 : (x / d) * (m * d) = (x / d) * d * m := by
      rw [Nat.mul_comm m d, ← Nat.mul_assoc]
    exact Nat.le_trans h3 (h4 ▸ h2)
  have hhi : x * m < (x / d + 1) * B := by
    have hlt : x < (x / d + 1) * d := by
      have := Nat.div_add_mod x d
      have := Nat.mod_lt x hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / d) d]
      omega
    have h1 : x * m * d < (x / d + 1) * B * d := by
      rw [hmul]
      have h2 : x * B + x * (m * d - B) < (x + 1) * B := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left herr (x * B)
      have h3 : x + 1 ≤ (x / d + 1) * d := hlt
      have h4 : (x + 1) * B ≤ (x / d + 1) * d * B := Nat.mul_le_mul_right B h3
      have h5 : (x / d + 1) * d * B = (x / d + 1) * B * d := by
        rw [Nat.mul_assoc, Nat.mul_comm d B, ← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le h2 (h5 ▸ h4)
    exact Nat.lt_of_mul_lt_mul_right h1
  have hge_div : x / d ≤ (x * m) / B := (Nat.le_div_iff_mul_le hB).mpr hlo
  have hlt_div : (x * m) / B < x / d + 1 := (Nat.div_lt_iff_lt_mul hB).mpr hhi
  omega

/-- info: 'ZedVerify.LemireFastModCmov.barrett_quot_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.barrett_quot_exact

/-- Theorem 2: Barrett/Lemire remainder equals exact `x % d` under error bound. -/
theorem barrett_rem_exact (x m B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ m * d) (herr : x * (m * d - B) < B) :
    barrettRem x m B d = x % d := by
  unfold barrettRem
  rw [barrett_quot_exact x m B d hB hd hge herr]
  have h := Nat.div_add_mod x d
  rw [Nat.mul_comm] at h
  omega

/-- info: 'ZedVerify.LemireFastModCmov.barrett_rem_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.barrett_rem_exact

/-- Theorem 3: Barrett/Lemire remainder is strictly less than positive divisor `d`. -/
theorem fastmod_rem_lt_divisor (x m B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ m * d) (herr : x * (m * d - B) < B) :
    barrettRem x m B d < d := by
  rw [barrett_rem_exact x m B d hB hd hge herr]
  exact Nat.mod_lt x hd

/-- info: 'ZedVerify.LemireFastModCmov.fastmod_rem_lt_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.fastmod_rem_lt_divisor

/-- Theorem 4: Reconstruction identity `barrettQuot * d + barrettRem = x`. -/
theorem fastmod_div_mul_add_rem (x m B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ m * d) (herr : x * (m * d - B) < B) :
    barrettQuot x m B * d + barrettRem x m B d = x := by
  rw [barrett_quot_exact x m B d hB hd hge herr, barrett_rem_exact x m B d hB hd hge herr]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x d

/-- info: 'ZedVerify.LemireFastModCmov.fastmod_div_mul_add_rem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.fastmod_div_mul_add_rem

/-- Theorem 5: Bounded small-int addition never overflows signed 64-bit integer range. -/
theorem small_int_add_no_overflow (a b : Int)
    (ha : -4611686018427387903 ≤ a ∧ a ≤ 4611686018427387903)
    (hb : -4611686018427387903 ≤ b ∧ b ≤ 4611686018427387903) :
    fitsI64 (a + b) := by
  unfold fitsI64 MIN_I64 MAX_I64
  omega

/-- info: 'ZedVerify.LemireFastModCmov.small_int_add_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.small_int_add_no_overflow

/-- Theorem 6: Bounded small-int subtraction never overflows signed 64-bit integer range. -/
theorem small_int_sub_no_overflow (a b : Int)
    (ha : -4611686018427387903 ≤ a ∧ a ≤ 4611686018427387903)
    (hb : -4611686018427387903 ≤ b ∧ b ≤ 4611686018427387903) :
    fitsI64 (a - b) := by
  unfold fitsI64 MIN_I64 MAX_I64
  omega

/-- info: 'ZedVerify.LemireFastModCmov.small_int_sub_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.small_int_sub_no_overflow

/-- Theorem 7: Non-negative 30-bit integer multiplication never overflows `MAX_I64`. -/
theorem small_int_mul_no_overflow (a b : Nat) (ha : a ≤ 1073741824) (hb : b ≤ 1073741824) :
    fitsI64 (Int.ofNat (a * b)) := by
  unfold fitsI64 MIN_I64 MAX_I64
  have h1 : a * b ≤ 1073741824 * 1073741824 := Nat.mul_le_mul ha hb
  exact ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), Int.ofNat_le.mpr (Nat.le_trans h1 (by decide))⟩

/-- info: 'ZedVerify.LemireFastModCmov.small_int_mul_no_overflow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.small_int_mul_no_overflow

/-- Theorem 8: Branchless `CMOV` select equals branching `if` whenever `canCmov a b = true`. -/
theorem cmov_select_eq_branch (c : Bool) (a b : ArmEffect) (h : canCmov a b = true) :
    evalCmov c a b = evalBranch c a b := by
  cases a <;> cases b <;> cases c <;> simp [canCmov, armIsPure, evalCmov, evalBranch] at h ⊢

/-- info: 'ZedVerify.LemireFastModCmov.cmov_select_eq_branch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.cmov_select_eq_branch

/-- Theorem 9: `CMOV` over pure arms always produces `some _` (never traps). -/
theorem cmov_select_preserves_purity (c : Bool) (a b : ArmEffect) (h : canCmov a b = true) :
    (evalCmov c a b).isSome = true := by
  cases a <;> cases b <;> cases c <;> simp [canCmov, armIsPure, evalCmov] at h ⊢

/-- info: 'ZedVerify.LemireFastModCmov.cmov_select_preserves_purity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.cmov_select_preserves_purity

/-- Theorem 10: Chained 2-level branchless `CMOV` widening equals nested branching `if`. -/
theorem cmov_widening_chain_eq (c1 c2 : Bool) (v1 v2 v3 : Int) :
    evalCmov c1 (.pureVal v1) (.pureVal (if c2 then v2 else v3)) =
    evalBranch c1 (.pureVal v1) (if c2 then .pureVal v2 else .pureVal v3) := by
  cases c1 <;> cases c2 <;> simp [evalCmov, evalBranch]

/-- info: 'ZedVerify.LemireFastModCmov.cmov_widening_chain_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.cmov_widening_chain_eq

/-- Theorem 11 (Negative Control 1): Trapping untaken arm blocks `CMOV` (`canCmov = false`) and diverges from eager eval. -/
theorem neg_ctrl_trapping_arm_blocks_cmov (v : Int) :
    canCmov (.pureVal v) .traps = false ∧
    evalCmov true (.pureVal v) .traps ≠ evalBranch true (.pureVal v) .traps := by
  simp [canCmov, armIsPure, evalCmov, evalBranch]

/-- info: 'ZedVerify.LemireFastModCmov.neg_ctrl_trapping_arm_blocks_cmov' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.neg_ctrl_trapping_arm_blocks_cmov

/-- Theorem 12 (Negative Control 2): Unbounded `MAX_I64 + 1` overflows signed 64-bit range. -/
theorem neg_ctrl_unbounded_add_can_overflow :
    ¬ fitsI64 (MAX_I64 + 1) := by
  unfold fitsI64 MIN_I64 MAX_I64
  omega

/-- info: 'ZedVerify.LemireFastModCmov.neg_ctrl_unbounded_add_can_overflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastModCmov.neg_ctrl_unbounded_add_can_overflow

end ZedVerify.LemireFastModCmov
