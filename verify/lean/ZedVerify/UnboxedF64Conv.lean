/-
  ZedVerify.UnboxedF64Conv — Machine-checked Lean 4 soundness proofs for
  unboxed `F64` conversion, truncation fusion, NaN canonicalization deferral,
  and union type-tag specialization (`crates/zed-codegen/src/ssa_f64_conv.rs`):
  * Exact IEEE-754 binary64 integer bounds `MAX_LOSSLESS_I64_IN_F64 = 2^53`
    and `MAX_EXACT_I64_IN_F64 = 2^63 - 1024`,
  * Lossless `CastToInt(CastToF64(n)) = n` for `|n| ≤ 2^53` plus non-injective
    negative control witness above `2^53`,
  * `CastToInt(trunc(x)) = CastToInt(x)` fusion equivalence and closed-interval
    elision of saturated range checks,
  * Deferral of NaN canonicalization across unboxed `F64` arithmetic chains to
    the boxing boundary plus uncanonicalized escape negative control,
  * Soundness of `zir_type_is_f64_only` over `f64 | #notDifferentiable` unions
    (preventing `Int` / `F32` / `Rat` confusion).

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.UnboxedF64Conv

/-- Exact IEEE-754 binary64 contiguous lossless integer ceiling `2^53`. -/
def MAX_LOSSLESS_I64_IN_F64 : Int := 2 ^ 53

/-- Largest signed `i64` exactly representable in binary64: `2^63 - 1024`. -/
def MAX_EXACT_I64_IN_F64 : Int := 2 ^ 63 - 1024

/-- Signed 64-bit minimum `-2^63` (exact in binary64). -/
def MIN_I64 : Int := -(2 ^ 63)

/-- Signed 64-bit maximum `2^63 - 1`. -/
def MAX_I64 : Int := 2 ^ 63 - 1

/-- Binary64 ULP spacing at magnitude `m` for key integer regimes. -/
def binary64IntUlp (m : Nat) : Nat :=
  if m ≤ 2 ^ 53 then 1
  else if m ≤ 2 ^ 54 then 2
  else 1024

/-- Round-to-nearest-even to a multiple of `step` (`step ∈ {1, 2, 1024}`). -/
def roundNearestEvenNat (m step : Nat) : Nat :=
  if step ≤ 1 then m
  else
    let q := m / step
    let r := m % step
    let half := step / 2
    if r < half then q * step
    else if r > half then (q + 1) * step
    else if q % 2 == 0 then q * step
    else (q + 1) * step

/-- Model of `CastToF64` (IEEE-754 binary64 value of a signed `i64`). -/
def castToF64 (n : Int) : Int :=
  let m := n.natAbs
  let r := roundNearestEvenNat m (binary64IntUlp m)
  if n < 0 then -(r : Int) else (r : Int)

/-- Saturating `CastToInt` clamping finite integral doubles to `[MIN_I64, MAX_I64]`. -/
def satCastToInt (x : Int) : Int :=
  if x < MIN_I64 then MIN_I64
  else if x > MAX_I64 then MAX_I64
  else x

/-- Raw unguarded `CastToInt` (valid when range is already proven in bounds). -/
def rawCastToInt (x : Int) : Int := x

/-- Exact value of `MAX_LOSSLESS_I64_IN_F64 = 9007199254740992`. -/
theorem max_lossless_i64_in_f64_val :
    MAX_LOSSLESS_I64_IN_F64 = 9007199254740992 := by
  decide
/--
info: 'ZedVerify.UnboxedF64Conv.max_lossless_i64_in_f64_val' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.max_lossless_i64_in_f64_val

/-- `MAX_EXACT_I64_IN_F64` equals `9223372036854774784` and is strictly below `MAX_I64`. -/
theorem max_exact_i64_in_f64_bounds :
    MAX_EXACT_I64_IN_F64 = 9223372036854774784 ∧
    MIN_I64 < MAX_EXACT_I64_IN_F64 ∧
    MAX_EXACT_I64_IN_F64 < MAX_I64 := by
  decide
/--
info: 'ZedVerify.UnboxedF64Conv.max_exact_i64_in_f64_bounds' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.max_exact_i64_in_f64_bounds

/-- `MAX_EXACT_I64_IN_F64` is an exact multiple of the `2^62..2^63` binary64 ULP (`1024`). -/
theorem max_exact_i64_in_f64_exact_ulp :
    castToF64 MAX_EXACT_I64_IN_F64 = MAX_EXACT_I64_IN_F64 ∧
    castToF64 MIN_I64 = MIN_I64 := by
  decide
/--
info: 'ZedVerify.UnboxedF64Conv.max_exact_i64_in_f64_exact_ulp' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.max_exact_i64_in_f64_exact_ulp

/-- Lossless `CastToInt(CastToF64(n)) = n` for all `|n| ≤ 2^53`. -/
theorem cast_i64_f64_lossless_roundtrip (n : Int)
    (hlo : -MAX_LOSSLESS_I64_IN_F64 ≤ n) (hhi : n ≤ MAX_LOSSLESS_I64_IN_F64) :
    satCastToInt (castToF64 n) = n := by
  have hle : n.natAbs ≤ 2 ^ 53 := by
    unfold MAX_LOSSLESS_I64_IN_F64 at hlo hhi
    omega
  have hulp : binary64IntUlp n.natAbs = 1 := by
    unfold binary64IntUlp
    simp [hle]
  have hcast : castToF64 n = n := by
    unfold castToF64
    dsimp only
    rw [hulp]
    unfold roundNearestEvenNat
    simp only [Nat.le_refl, ↓reduceIte]
    split <;> omega
  rw [hcast]
  unfold satCastToInt MIN_I64 MAX_I64 MAX_LOSSLESS_I64_IN_F64 at *
  omega
/--
info: 'ZedVerify.UnboxedF64Conv.cast_i64_f64_lossless_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.cast_i64_f64_lossless_roundtrip

/-- Negative control: `CastToF64` is non-injective immediately above `2^53`. -/
theorem cast_i64_f64_non_injective_above_2p53 :
    let a := MAX_LOSSLESS_I64_IN_F64
    let b := MAX_LOSSLESS_I64_IN_F64 + 1
    a ≠ b ∧ castToF64 a = castToF64 b ∧ satCastToInt (castToF64 b) ≠ b := by
  decide
/--
info: 'ZedVerify.UnboxedF64Conv.cast_i64_f64_non_injective_above_2p53' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.cast_i64_f64_non_injective_above_2p53

/-- Negative control: `MAX_EXACT_I64_IN_F64 + 1023 = MAX_I64` rounds to `2^63 > MAX_I64`. -/
theorem cast_i64_f64_overflow_above_max_exact :
    castToF64 MAX_I64 = (2 ^ 63 : Int) ∧ castToF64 MAX_I64 > MAX_I64 := by
  decide
/--
info: 'ZedVerify.UnboxedF64Conv.cast_i64_f64_overflow_above_max_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.cast_i64_f64_overflow_above_max_exact

/-- Rational/dyadic finite `F64` value represented as `num / den` (`den > 0`). -/
structure FiniteF64 where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Truncate toward zero (`trunc(x)` in IEEE-754) using `Int.tdiv`. -/
def truncF64 (x : FiniteF64) : FiniteF64 :=
  ⟨Int.tdiv x.num (x.den : Int) * (x.den : Int), x.den, x.den_pos⟩

/-- `CastToInt` on a finite `F64`: truncate toward zero and saturate to `i64`. -/
def castFiniteToInt (x : FiniteF64) : Int :=
  satCastToInt (Int.tdiv x.num (x.den : Int))

/-- Fusion equivalence: `CastToInt(trunc(x)) = CastToInt(x)` for every finite `F64`. -/
theorem cast_trunc_fusion (x : FiniteF64) :
    castFiniteToInt (truncF64 x) = castFiniteToInt x := by
  unfold castFiniteToInt truncF64
  have hne : (x.den : Int) ≠ 0 := by
    have := x.den_pos
    omega
  rw [Int.mul_tdiv_cancel _ hne]
/--
info: 'ZedVerify.UnboxedF64Conv.cast_trunc_fusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.cast_trunc_fusion

/-- Closed-interval elision of saturated range checks when `[lo, hi] ⊆ [MIN_I64, MAX_EXACT]`. -/
theorem saturated_range_check_elision (lo hi x : Int)
    (hlo : MIN_I64 ≤ lo) (hhi : hi ≤ MAX_EXACT_I64_IN_F64)
    (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    satCastToInt x = rawCastToInt x := by
  unfold satCastToInt rawCastToInt MIN_I64 MAX_I64 MAX_EXACT_I64_IN_F64 at *
  omega
/--
info: 'ZedVerify.UnboxedF64Conv.saturated_range_check_elision' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.saturated_range_check_elision

/-- Canonical quiet NaN payload used at the NaN-boxed `ZedValue` boundary. -/
def CANON_NAN_PAYLOAD : Nat := 0x7ff8000000000000

/-- Unboxed `F64` register state: either a finite number or a NaN with arbitrary payload. -/
inductive F64Reg where
  | finite (v : Int)
  | nan (payload : Nat)
  deriving DecidableEq

/-- Canonicalize any NaN payload to `CANON_NAN_PAYLOAD`, leaving finite values unchanged. -/
def canonNaN : F64Reg → F64Reg
  | .finite v => .finite v
  | .nan _ => .nan CANON_NAN_PAYLOAD

/-- Boxing boundary converts an unboxed `F64` register to a canonical NaN-boxed value. -/
def boxF64 (x : F64Reg) : F64Reg := canonNaN x

/-- Unboxed `F64` addition propagating NaN payload (non-canonicalized). -/
def f64Add : F64Reg → F64Reg → F64Reg
  | .finite a, .finite b => .finite (a + b)
  | .nan p, _ => .nan p
  | .finite _, .nan p => .nan p

/-- Unboxed `F64` multiplication propagating NaN payload (non-canonicalized). -/
def f64Mul : F64Reg → F64Reg → F64Reg
  | .finite a, .finite b => .finite (a * b)
  | .nan p, _ => .nan p
  | .finite _, .nan p => .nan p

/-- Unboxed arithmetic chain AST for proving NaN canonicalization deferral. -/
inductive F64Chain where
  | leaf (x : F64Reg)
  | add (l r : F64Chain)
  | mul (l r : F64Chain)

/-- Evaluate an unboxed chain without intermediate NaN canonicalization. -/
def evalUnboxed : F64Chain → F64Reg
  | .leaf x => x
  | .add l r => f64Add (evalUnboxed l) (evalUnboxed r)
  | .mul l r => f64Mul (evalUnboxed l) (evalUnboxed r)

/-- Evaluate a chain canonicalizing after every single operation (eager baseline). -/
def evalEagerCanon : F64Chain → F64Reg
  | .leaf x => canonNaN x
  | .add l r => canonNaN (f64Add (evalEagerCanon l) (evalEagerCanon r))
  | .mul l r => canonNaN (f64Mul (evalEagerCanon l) (evalEagerCanon r))

/-- `canonNaN` is idempotent. -/
theorem nan_canon_idempotent (x : F64Reg) :
    canonNaN (canonNaN x) = canonNaN x := by
  cases x <;> rfl
/--
info: 'ZedVerify.UnboxedF64Conv.nan_canon_idempotent' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.nan_canon_idempotent

/-- Deferring NaN canonicalization past `f64Add` to `boxF64` preserves exact boxed bits. -/
theorem nan_canon_defer_add (a b : F64Reg) :
    boxF64 (f64Add (canonNaN a) (canonNaN b)) = boxF64 (f64Add a b) := by
  cases a <;> cases b <;> rfl
/--
info: 'ZedVerify.UnboxedF64Conv.nan_canon_defer_add' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.nan_canon_defer_add

/-- Deferring NaN canonicalization past `f64Mul` to `boxF64` preserves exact boxed bits. -/
theorem nan_canon_defer_mul (a b : F64Reg) :
    boxF64 (f64Mul (canonNaN a) (canonNaN b)) = boxF64 (f64Mul a b) := by
  cases a <;> cases b <;> rfl
/--
info: 'ZedVerify.UnboxedF64Conv.nan_canon_defer_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.nan_canon_defer_mul

/-- Full chain deferral: boxing once at exit equals eager per-op canonicalization. -/
theorem nan_canon_defer_chain (e : F64Chain) :
    boxF64 (evalUnboxed e) = evalEagerCanon e := by
  induction e with
  | leaf x => rfl
  | add l r ihl ihr =>
    unfold evalUnboxed evalEagerCanon
    rw [← ihl, ← ihr]
    unfold boxF64
    cases evalUnboxed l <;> cases evalUnboxed r <;> rfl
  | mul l r ihl ihr =>
    unfold evalUnboxed evalEagerCanon
    rw [← ihl, ← ihr]
    unfold boxF64
    cases evalUnboxed l <;> cases evalUnboxed r <;> rfl
/--
info: 'ZedVerify.UnboxedF64Conv.nan_canon_defer_chain' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.nan_canon_defer_chain

/-- Negative control: omitting `boxF64` at an escape boundary leaks a non-canonical NaN. -/
theorem nan_uncanonicalized_escape_negative_control :
    let badNaN := F64Reg.nan 0x7ff8000000000001
    let escaped := f64Add badNaN (F64Reg.finite 42)
    escaped ≠ F64Reg.nan CANON_NAN_PAYLOAD ∧ boxF64 escaped = F64Reg.nan CANON_NAN_PAYLOAD := by
  decide
/--
info: 'ZedVerify.UnboxedF64Conv.nan_uncanonicalized_escape_negative_control' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.nan_uncanonicalized_escape_negative_control

/-- ZIR static type lattice subset relevant to `zir_type_is_f64_only`. -/
inductive ZirTy where
  | f64
  | f32
  | int
  | rat
  | bool
  | sym (tag : Nat)
  | union (a b : ZirTy)
  deriving DecidableEq

/-- Runtime value tag inhabiting a `ZirTy`. -/
inductive ValTag where
  | f64
  | f32
  | int
  | rat
  | bool
  | sym (tag : Nat)
  deriving DecidableEq

/-- Typing relation `v ∈ t`. -/
def inhabits (v : ValTag) : ZirTy → Prop
  | .f64 => v = .f64
  | .f32 => v = .f32
  | .int => v = .int
  | .rat => v = .rat
  | .bool => v = .bool
  | .sym k' => v = .sym k'
  | .union a b => inhabits v a ∨ inhabits v b

/-- Predicate `zir_type_is_f64_only`: true iff every numeric member is `f64` (atoms allowed). -/
def zirTypeIsF64Only : ZirTy → Bool
  | .f64 => true
  | .sym _ => true
  | .union a b => zirTypeIsF64Only a && zirTypeIsF64Only b
  | .f32 | .int | .rat | .bool => false

/-- Strict pure-`f64` predicate (no atom/symbol sentinels). -/
def zirTypeIsStrictF64 : ZirTy → Bool
  | .f64 => true
  | .union a b => zirTypeIsStrictF64 a && zirTypeIsStrictF64 b
  | _ => false

/-- Soundness of `zir_type_is_f64_only`: never admits `Int`, `F32`, `Rat`, or `Bool`. -/
theorem zir_type_is_f64_only_sound (t : ZirTy) (v : ValTag)
    (ht : zirTypeIsF64Only t = true) (hv : inhabits v t) :
    v = .f64 ∨ ∃ k, v = .sym k := by
  induction t with
  | f64 => exact Or.inl hv
  | sym k => exact Or.inr ⟨k, hv⟩
  | f32 => simp [zirTypeIsF64Only] at ht
  | int => simp [zirTypeIsF64Only] at ht
  | rat => simp [zirTypeIsF64Only] at ht
  | bool => simp [zirTypeIsF64Only] at ht
  | union a b iha ihb =>
    simp only [zirTypeIsF64Only, Bool.and_eq_true] at ht
    rcases hv with hva | hvb
    · exact iha ht.1 hva
    · exact ihb ht.2 hvb
/--
info: 'ZedVerify.UnboxedF64Conv.zir_type_is_f64_only_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.zir_type_is_f64_only_sound

/-- `f64 | #notDifferentiable` passes `zirTypeIsF64Only` while mixed numeric unions are rejected. -/
theorem zir_type_f64_union_sym_no_confusion :
    let notDiff := ZirTy.union .f64 (.sym 1)
    zirTypeIsF64Only notDiff = true ∧
    zirTypeIsStrictF64 notDiff = false ∧
    zirTypeIsF64Only (.union .f64 .int) = false ∧
    zirTypeIsF64Only (.union .f64 .f32) = false ∧
    zirTypeIsF64Only (.union .f64 .rat) = false := by
  decide
/--
info: 'ZedVerify.UnboxedF64Conv.zir_type_f64_union_sym_no_confusion' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnboxedF64Conv.zir_type_f64_union_sym_no_confusion

end ZedVerify.UnboxedF64Conv
