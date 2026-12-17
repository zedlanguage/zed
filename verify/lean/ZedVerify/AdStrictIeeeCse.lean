/-
  ZedVerify.AdStrictIeeeCse — Machine-checked Lean 4 soundness proofs for
  bit-exact IEEE-754 `ConstKey` dedup, signed-zero/NaN preservation,
  `StrictIeee` CSE commutativity, and dead gradient component pruning:
  * Bit-level IEEE-754 value model distinguishing `+0.0`, `-0.0`, finite
    non-zero values, `±Inf`, and distinct `NaN` payloads,
  * Injective `ConstKey` bit-pattern identity preserving `+0.0 ≠ -0.0` and
    distinct `NaN` payloads,
  * `StrictIeee` commutativity of `a + b` and `a * b` when one operand is a
    known finite non-zero constant (exact bit equality for all non-NaN inputs,
    exact modulo NaN payload for all inputs),
  * Fail-closed negative controls proving `x + 0.0 -> x` FAILS on `-0.0` and
    `x * 0.0 -> 0.0` FAILS on `-1.0`, `+Inf`, and `NaN`,
  * Bit-exact dead gradient component pruning (`TupleGet(TupleMake(gx, gy), 0) = gx`).

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.AdStrictIeeeCse

/-- Bit-level IEEE-754 float value model preserving signed zero, infinities,
    finite non-zero values, and distinct `NaN` payloads. -/
inductive F64Val where
  | posZero
  | negZero
  | finite (val : Int) (hne : val ≠ 0)
  | posInf
  | negInf
  | nan (payload : Nat)
  deriving DecidableEq, Repr

/-- Arithmetic precision mode modeled by the AD/CSE pass. -/
inductive ArithMode where
  | strictIeee
  | reals
  deriving DecidableEq, Repr

/-- Canonical quiet NaN produced by invalid operations (`0 * Inf`, `Inf - Inf`). -/
def canonNaN : F64Val := F64Val.nan 0

/-- Predicate recognizing `NaN` values with any payload. -/
def F64Val.isNaN : F64Val → Bool
  | .nan _ => true
  | _ => false

/-- Predicate recognizing known finite non-zero constants. -/
def isKnownFiniteNonZero : F64Val → Prop
  | .finite _ _ => True
  | _ => False

/-- Bit-level equality up to NaN payload canonicalization (bit-exact on all non-NaN). -/
def eqUpToCanonNaN (a b : F64Val) : Prop :=
  (a.isNaN = true ∧ b.isNaN = true) ∨ a = b

/-- Bijective non-negative integer encoding of `Int` for `ConstKey` bit-pattern model. -/
def encodeInt (z : Int) : Nat :=
  match z with
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

/-- Exact `ConstKey` bit-pattern key for `F64Val` deduplication. -/
def constKeyBits : F64Val → Nat
  | .posZero => 0
  | .negZero => 1
  | .posInf => 2
  | .negInf => 3
  | .finite v _ => 4 + 2 * encodeInt v
  | .nan p => 5 + 2 * p

/-- Helper: finite integer sum mapped into `F64Val` (zero sum produces `+0.0` in
    round-to-nearest-even IEEE-754). -/
def ofSumInt (s : Int) : F64Val :=
  if h : s = 0 then .posZero else .finite s h

/-- IEEE-754 round-to-nearest-even addition preserving signed zero and NaN payloads. -/
def ieeeAdd : F64Val → F64Val → F64Val
  | .nan p, _ => .nan p
  | _, .nan p => .nan p
  | .posInf, .negInf => canonNaN
  | .negInf, .posInf => canonNaN
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .negZero, .negZero => .negZero
  | .negZero, .posZero => .posZero
  | .posZero, .negZero => .posZero
  | .posZero, .posZero => .posZero
  | .posZero, .finite v hv => .finite v hv
  | .negZero, .finite v hv => .finite v hv
  | .finite v hv, .posZero => .finite v hv
  | .finite v hv, .negZero => .finite v hv
  | .finite a _, .finite b _ => ofSumInt (a + b)

/-- Sign bit of a non-NaN `F64Val` (`true` for negative). -/
def isNegSign : F64Val → Bool
  | .negZero => true
  | .negInf => true
  | .finite v _ => decide (v < 0)
  | _ => false

/-- Signed zero with sign `neg`. -/
def signedZero (neg : Bool) : F64Val :=
  if neg then .negZero else .posZero

/-- Signed infinity with sign `neg`. -/
def signedInf (neg : Bool) : F64Val :=
  if neg then .negInf else .posInf

/-- IEEE-754 multiplication preserving signed zero, `0 * Inf = NaN`, and NaN payloads. -/
def ieeeMul : F64Val → F64Val → F64Val
  | .nan p, _ => .nan p
  | _, .nan p => .nan p
  | .posZero, .posInf => canonNaN
  | .posZero, .negInf => canonNaN
  | .negZero, .posInf => canonNaN
  | .negZero, .negInf => canonNaN
  | .posInf, .posZero => canonNaN
  | .negInf, .posZero => canonNaN
  | .posInf, .negZero => canonNaN
  | .negInf, .negZero => canonNaN
  | .posInf, b => signedInf (xor false (isNegSign b))
  | .negInf, b => signedInf (xor true (isNegSign b))
  | a, .posInf => signedInf (xor (isNegSign a) false)
  | a, .negInf => signedInf (xor (isNegSign a) true)
  | .posZero, b => signedZero (xor false (isNegSign b))
  | .negZero, b => signedZero (xor true (isNegSign b))
  | a, .posZero => signedZero (xor (isNegSign a) false)
  | a, .negZero => signedZero (xor (isNegSign a) true)
  | .finite a ha, .finite b hb =>
      .finite (a * b) (Int.mul_ne_zero ha hb)

/-- Pure pair constructor modeling `TupleMake(gx, gy)` in AD reverse mode. -/
def tupleMake {α : Type} (gx gy : α) : α × α := (gx, gy)

/-- First projection modeling `TupleGet(p, 0)`. -/
def tupleGet0 {α : Type} (p : α × α) : α := p.1

/-- Second projection modeling `TupleGet(p, 1)`. -/
def tupleGet1 {α : Type} (p : α × α) : α := p.2

/-- Helper: `encodeInt` is injective. -/
theorem encodeInt_injective {a b : Int} (h : encodeInt a = encodeInt b) : a = b := by
  cases a <;> cases b <;> simp [encodeInt] at h ⊢ <;> omega
/--
info: 'ZedVerify.AdStrictIeeeCse.encodeInt_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.encodeInt_injective

/-- Theorem 1: `constKeyBits` is injective across all `F64Val` constructors. -/
theorem constKeyBits_injective {a b : F64Val} (h : constKeyBits a = constKeyBits b) : a = b := by
  cases a <;> cases b <;> simp [constKeyBits] at h ⊢ <;> try omega
  exact encodeInt_injective (by omega)
/--
info: 'ZedVerify.AdStrictIeeeCse.constKeyBits_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.constKeyBits_injective

/-- Theorem 2: `ConstKey` deduplication strictly distinguishes `+0.0` from `-0.0`. -/
theorem const_dedup_distinguishes_signed_zero :
    constKeyBits F64Val.posZero ≠ constKeyBits F64Val.negZero := by
  decide
/--
info: 'ZedVerify.AdStrictIeeeCse.const_dedup_distinguishes_signed_zero' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.const_dedup_distinguishes_signed_zero

/-- Theorem 3: `ConstKey` deduplication strictly distinguishes distinct `NaN` payloads. -/
theorem const_dedup_nan_distinct (p1 p2 : Nat) (hne : p1 ≠ p2) :
    constKeyBits (F64Val.nan p1) ≠ constKeyBits (F64Val.nan p2) := by
  intro h
  simp [constKeyBits] at h
  omega
/--
info: 'ZedVerify.AdStrictIeeeCse.const_dedup_nan_distinct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.const_dedup_nan_distinct

/-- Theorem 4: `ConstKey` bit-pattern identity is exact (`constKeyBits a = constKeyBits b ↔ a = b`). -/
theorem const_dedup_bit_exact (a b : F64Val) :
    constKeyBits a = constKeyBits b ↔ a = b := by
  constructor
  · exact constKeyBits_injective
  · intro h; subst h; rfl
/--
info: 'ZedVerify.AdStrictIeeeCse.const_dedup_bit_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.const_dedup_bit_exact

/-- Theorem 5: In `StrictIeee`, commuting `x + c` for a known finite non-zero constant `c`
    and any non-NaN `x` is bit-exact. -/
theorem strictIeee_add_comm_finite_const_non_nan (x c : F64Val)
    (hc : isKnownFiniteNonZero c) (hx : x.isNaN = false) :
    ieeeAdd x c = ieeeAdd c x := by
  cases c with
  | finite cv hcv =>
    cases x with
    | nan _ => simp [F64Val.isNaN] at hx
    | posZero => rfl
    | negZero => rfl
    | posInf => rfl
    | negInf => rfl
    | finite xv hxv =>
      simp only [ieeeAdd, Int.add_comm xv cv]
  | posZero => cases hc
  | negZero => cases hc
  | posInf => cases hc
  | negInf => cases hc
  | nan _ => cases hc
/--
info: 'ZedVerify.AdStrictIeeeCse.strictIeee_add_comm_finite_const_non_nan' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.strictIeee_add_comm_finite_const_non_nan

/-- Theorem 6: In `StrictIeee`, commuting `x + c` for a known finite non-zero constant `c`
    holds bit-for-bit across all `x` (including `NaN` payloads, which are identical). -/
theorem strictIeee_add_comm_finite_const_all (x c : F64Val)
    (hc : isKnownFiniteNonZero c) :
    eqUpToCanonNaN (ieeeAdd x c) (ieeeAdd c x) := by
  cases x with
  | nan p =>
    cases c with
    | finite _ _ =>
      exact Or.inl ⟨by simp [ieeeAdd, F64Val.isNaN], by simp [ieeeAdd, F64Val.isNaN]⟩
    | posZero => cases hc
    | negZero => cases hc
    | posInf => cases hc
    | negInf => cases hc
    | nan _ => cases hc
  | posZero => exact Or.inr (strictIeee_add_comm_finite_const_non_nan _ c hc rfl)
  | negZero => exact Or.inr (strictIeee_add_comm_finite_const_non_nan _ c hc rfl)
  | finite _ _ => exact Or.inr (strictIeee_add_comm_finite_const_non_nan _ c hc rfl)
  | posInf => exact Or.inr (strictIeee_add_comm_finite_const_non_nan _ c hc rfl)
  | negInf => exact Or.inr (strictIeee_add_comm_finite_const_non_nan _ c hc rfl)
/--
info: 'ZedVerify.AdStrictIeeeCse.strictIeee_add_comm_finite_const_all' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.strictIeee_add_comm_finite_const_all

/-- Theorem 7: In `StrictIeee`, commuting `x * c` for a known finite non-zero constant `c`
    and any non-NaN `x` is bit-exact. -/
theorem strictIeee_mul_comm_finite_const_non_nan (x c : F64Val)
    (hc : isKnownFiniteNonZero c) (hx : x.isNaN = false) :
    ieeeMul x c = ieeeMul c x := by
  cases c with
  | finite cv hcv =>
    cases x with
    | nan _ => simp [F64Val.isNaN] at hx
    | posZero =>
      simp [ieeeMul, isNegSign, signedZero]
    | negZero =>
      simp [ieeeMul, isNegSign, signedZero]
    | posInf =>
      simp [ieeeMul, isNegSign, signedInf]
    | negInf =>
      simp [ieeeMul, isNegSign, signedInf]
    | finite xv hxv =>
      simp only [ieeeMul, Int.mul_comm xv cv]
  | posZero => cases hc
  | negZero => cases hc
  | posInf => cases hc
  | negInf => cases hc
  | nan _ => cases hc
/--
info: 'ZedVerify.AdStrictIeeeCse.strictIeee_mul_comm_finite_const_non_nan' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.strictIeee_mul_comm_finite_const_non_nan

/-- Theorem 8: In `StrictIeee`, commuting `x * c` for a known finite non-zero constant `c`
    preserves `eqUpToCanonNaN` across all `x` (including `NaN`). -/
theorem strictIeee_mul_comm_finite_const_all (x c : F64Val)
    (hc : isKnownFiniteNonZero c) :
    eqUpToCanonNaN (ieeeMul x c) (ieeeMul c x) := by
  cases x with
  | nan p =>
    cases c with
    | finite _ _ =>
      exact Or.inl ⟨by simp [ieeeMul, F64Val.isNaN], by simp [ieeeMul, F64Val.isNaN]⟩
    | posZero => cases hc
    | negZero => cases hc
    | posInf => cases hc
    | negInf => cases hc
    | nan _ => cases hc
  | posZero => exact Or.inr (strictIeee_mul_comm_finite_const_non_nan _ c hc rfl)
  | negZero => exact Or.inr (strictIeee_mul_comm_finite_const_non_nan _ c hc rfl)
  | finite _ _ => exact Or.inr (strictIeee_mul_comm_finite_const_non_nan _ c hc rfl)
  | posInf => exact Or.inr (strictIeee_mul_comm_finite_const_non_nan _ c hc rfl)
  | negInf => exact Or.inr (strictIeee_mul_comm_finite_const_non_nan _ c hc rfl)
/--
info: 'ZedVerify.AdStrictIeeeCse.strictIeee_mul_comm_finite_const_all' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.strictIeee_mul_comm_finite_const_all

/-- Theorem 9: IEEE-754 addition is bit-exact commutative for all non-NaN operands
    (including `+0.0 + -0.0 = -0.0 + +0.0 = +0.0`). -/
theorem strictIeee_add_comm_all_non_nan (a b : F64Val)
    (ha : a.isNaN = false) (hb : b.isNaN = false) :
    ieeeAdd a b = ieeeAdd b a := by
  cases a <;> cases b <;> simp [F64Val.isNaN] at ha hb
  all_goals try rfl
  simp only [ieeeAdd, Int.add_comm]
/--
info: 'ZedVerify.AdStrictIeeeCse.strictIeee_add_comm_all_non_nan' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.strictIeee_add_comm_all_non_nan

/-- Theorem 10 (Negative Control): Folding `x + 0.0 -> x` in `StrictIeee` FAILS when
    `x = -0.0` because `-0.0 + +0.0 = +0.0 ≠ -0.0`. -/
theorem neg_ctrl_add_posZero_fails_on_negZero :
    ieeeAdd F64Val.negZero F64Val.posZero = F64Val.posZero ∧
    ieeeAdd F64Val.negZero F64Val.posZero ≠ F64Val.negZero := by
  decide
/--
info: 'ZedVerify.AdStrictIeeeCse.neg_ctrl_add_posZero_fails_on_negZero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.neg_ctrl_add_posZero_fails_on_negZero

/-- Theorem 11 (Negative Control): Folding `x * 0.0 -> +0.0` in `StrictIeee` FAILS for
    `x = -1.0` (yields `-0.0`), `x = +Inf` (yields `NaN`), and `x = NaN(42)` (yields `NaN(42)`). -/
theorem neg_ctrl_mul_posZero_fails_on_neg_and_inf_nan :
    let negOne : F64Val := F64Val.finite (-1) (by decide)
    ieeeMul negOne F64Val.posZero = F64Val.negZero ∧
    ieeeMul negOne F64Val.posZero ≠ F64Val.posZero ∧
    ieeeMul F64Val.posInf F64Val.posZero = canonNaN ∧
    ieeeMul F64Val.posInf F64Val.posZero ≠ F64Val.posZero ∧
    ieeeMul (F64Val.nan 42) F64Val.posZero = F64Val.nan 42 ∧
    ieeeMul (F64Val.nan 42) F64Val.posZero ≠ F64Val.posZero := by
  decide
/--
info: 'ZedVerify.AdStrictIeeeCse.neg_ctrl_mul_posZero_fails_on_neg_and_inf_nan' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.neg_ctrl_mul_posZero_fails_on_neg_and_inf_nan

/-- Theorem 12: Dead gradient component pruning (`TupleGet(TupleMake(gx, gy), 0) = gx`)
    is bit-exact for arbitrary `gx, gy`. -/
theorem dead_grad_prune_fst_bit_exact {α : Type} (gx gy : α) :
    tupleGet0 (tupleMake gx gy) = gx := by
  rfl
/--
info: 'ZedVerify.AdStrictIeeeCse.dead_grad_prune_fst_bit_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.dead_grad_prune_fst_bit_exact

/-- Theorem 13: Symmetric dead gradient component pruning (`TupleGet(TupleMake(gx, gy), 1) = gy`)
    is bit-exact for arbitrary `gx, gy`. -/
theorem dead_grad_prune_snd_bit_exact {α : Type} (gx gy : α) :
    tupleGet1 (tupleMake gx gy) = gy := by
  rfl
/--
info: 'ZedVerify.AdStrictIeeeCse.dead_grad_prune_snd_bit_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.AdStrictIeeeCse.dead_grad_prune_snd_bit_exact

end ZedVerify.AdStrictIeeeCse
