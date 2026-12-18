/-
  Wave 15 (#158): Demand-Driven f64 NaN-Canonicalization Sinking and DFG Elision.
  Matches `crates/zed-codegen/src/ssa_prim_f64.rs` and boundary-only canonical NaN
  preservation invariants. Complete kernel-checked proofs.
-/

namespace ZedVerify.F64NanCanonSinkSound

/-- IEEE-754 binary64 quiet canonical NaN bit pattern (`0x7ff8_0000_0000_0000`). -/
def canonNanBits : Nat := 0x7ff8000000000000

/-- Exponent mask for binary64 (`0x7ff0_0000_0000_0000`). -/
def expMask : Nat := 0x7ff0000000000000

/-- Fraction (payload) mask for binary64 (`0x000f_ffff_ffff_ffff`). -/
def fracMask : Nat := 0x000fffffffffffff

/-- Predicate deciding whether a 64-bit IEEE-754 word encodes a NaN. -/
def isNanBits (w : Nat) : Bool :=
  (w &&& expMask) == expMask && (w &&& fracMask) != 0

/-- Boundary NaN canonicalization: maps every NaN bit pattern to `canonNanBits`. -/
def canonNan (w : Nat) : Nat :=
  if isNanBits w then canonNanBits else w

/-- Binary f64 op model: NaN-propagating (any NaN input yields some NaN output). -/
structure NanPropOp where
  eval : Nat → Nat → Nat
  propLeft : ∀ a b, isNanBits a = true → isNanBits (eval a b) = true
  propRight : ∀ a b, isNanBits b = true → isNanBits (eval a b) = true
  nonNanDet : ∀ a b, isNanBits a = false → isNanBits b = false → eval a b = eval a b

inductive ZirPrimTy where
  | f64 | int | f32 | rat | atom
  deriving Repr, DecidableEq

inductive ZirTy where
  | prim (p : ZirPrimTy)
  | union (arms : List ZirPrimTy)
  deriving Repr, DecidableEq

/-- Mirrors `zir_type_is_f64_only` in `crates/zed-codegen/src/ssa_prim_f64.rs`. -/
def zirTypeIsF64Only : ZirTy → Bool
  | .prim .f64 => true
  | .union arms =>
      arms.contains .f64 &&
      !(arms.contains .int || arms.contains .f32 || arms.contains .rat)
  | _ => false

theorem canon_nan_is_nan : isNanBits canonNanBits = true := by
  decide

theorem canon_nan_fixed_on_canon : canonNan canonNanBits = canonNanBits := by
  decide

theorem canon_nan_non_nan_identity (w : Nat) (h : isNanBits w = false) :
    canonNan w = w := by
  simp [canonNan, h]

theorem canon_nan_on_nan_eq_const (w : Nat) (h : isNanBits w = true) :
    canonNan w = canonNanBits := by
  simp [canonNan, h]

theorem canon_nan_idempotent (w : Nat) :
    canonNan (canonNan w) = canonNan w := by
  unfold canonNan
  by_cases h : isNanBits w = true
  · simp [h, canon_nan_is_nan]
  · simp [h]

theorem canon_nan_preserves_is_nan (w : Nat) :
    isNanBits (canonNan w) = isNanBits w := by
  unfold canonNan
  by_cases h : isNanBits w = true
  · simp [h, canon_nan_is_nan]
  · simp [h]

/-- Sinking `canonNan` across a NaN-propagating binary op yields identical bits. -/
theorem sink_canon_across_nan_prop_op (op : NanPropOp) (a b : Nat) :
    canonNan (op.eval (canonNan a) (canonNan b)) = canonNan (op.eval a b) := by
  by_cases ha : isNanBits a = true
  · have h1 : isNanBits (op.eval (canonNan a) (canonNan b)) = true :=
      op.propLeft _ _ (by rw [canon_nan_preserves_is_nan]; exact ha)
    have h2 : isNanBits (op.eval a b) = true := op.propLeft _ _ ha
    rw [canon_nan_on_nan_eq_const _ h1, canon_nan_on_nan_eq_const _ h2]
  · by_cases hb : isNanBits b = true
    · have h1 : isNanBits (op.eval (canonNan a) (canonNan b)) = true :=
        op.propRight _ _ (by rw [canon_nan_preserves_is_nan]; exact hb)
      have h2 : isNanBits (op.eval a b) = true := op.propRight _ _ hb
      rw [canon_nan_on_nan_eq_const _ h1, canon_nan_on_nan_eq_const _ h2]
    · have ha' : isNanBits a = false := Bool.eq_false_iff.mpr ha
      have hb' : isNanBits b = false := Bool.eq_false_iff.mpr hb
      simp [canon_nan_non_nan_identity a ha', canon_nan_non_nan_identity b hb']

/-- Two-stage fused chain needs only one canonicalization at the exit boundary. -/
theorem sink_canon_two_stage (op1 op2 : NanPropOp) (a b c : Nat) :
    canonNan (op2.eval (canonNan (op1.eval (canonNan a) (canonNan b))) (canonNan c)) =
      canonNan (op2.eval (op1.eval a b) c) := by
  rw [sink_canon_across_nan_prop_op op1 a b]
  exact sink_canon_across_nan_prop_op op2 (op1.eval a b) c

theorem f64_only_prim_true : zirTypeIsF64Only (.prim .f64) = true := by
  rfl

theorem f64_only_ad_union_true :
    zirTypeIsF64Only (.union [.f64, .atom]) = true := by
  decide

/-- Negative control 1: Non-canonical NaN payload differs from `canonNanBits` without canon. -/
theorem neg_uncanon_nan_payload_differs :
    let payloadNan : Nat := 0x7ff8000000000001
    isNanBits payloadNan = true ∧ payloadNan ≠ canonNanBits := by
  decide

/-- Negative control 2: `Union([F64, Int])` is rejected by `zirTypeIsF64Only`. -/
theorem neg_f64_int_union_rejected :
    zirTypeIsF64Only (.union [.f64, .int]) = false := by
  decide

/-- info: 'ZedVerify.F64NanCanonSinkSound.canon_nan_is_nan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.canon_nan_is_nan

/-- info: 'ZedVerify.F64NanCanonSinkSound.canon_nan_fixed_on_canon' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.canon_nan_fixed_on_canon

/-- info: 'ZedVerify.F64NanCanonSinkSound.canon_nan_non_nan_identity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.canon_nan_non_nan_identity

/-- info: 'ZedVerify.F64NanCanonSinkSound.canon_nan_on_nan_eq_const' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.canon_nan_on_nan_eq_const

/-- info: 'ZedVerify.F64NanCanonSinkSound.canon_nan_idempotent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.canon_nan_idempotent

/-- info: 'ZedVerify.F64NanCanonSinkSound.canon_nan_preserves_is_nan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.canon_nan_preserves_is_nan

/-- info: 'ZedVerify.F64NanCanonSinkSound.sink_canon_across_nan_prop_op' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.sink_canon_across_nan_prop_op

/-- info: 'ZedVerify.F64NanCanonSinkSound.sink_canon_two_stage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.sink_canon_two_stage

/-- info: 'ZedVerify.F64NanCanonSinkSound.f64_only_prim_true' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.f64_only_prim_true

/-- info: 'ZedVerify.F64NanCanonSinkSound.f64_only_ad_union_true' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.f64_only_ad_union_true

/-- info: 'ZedVerify.F64NanCanonSinkSound.neg_uncanon_nan_payload_differs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.neg_uncanon_nan_payload_differs

/-- info: 'ZedVerify.F64NanCanonSinkSound.neg_f64_int_union_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.F64NanCanonSinkSound.neg_f64_int_union_rejected

end ZedVerify.F64NanCanonSinkSound
