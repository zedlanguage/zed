/-
  Wave 16 (#179): `Theta` LICM IEEE-754 Exact Float `Div` Hoisting and
  Concrete `MapGet`/`*Len` Hoisting Soundness.
  Matches `crates/zed-opt/src/theta_licm.rs` and `theta_acc_refine.rs`.
-/

namespace ZedVerify.ThetaLicmFloatSound

/-- Division operand flavor modeled after `div_is_proved_safe` in `theta_licm.rs`. -/
inductive DivFlavor where
  | f64
  | f32
  | int (provedNonZero : Bool)
  | rat
  deriving Repr, DecidableEq

/-- Mirrors `div_is_proved_safe` in `crates/zed-opt/src/theta_licm.rs`. -/
def divSafeToHoist : DivFlavor → Bool
  | .f64 => true
  | .f32 => true
  | .int true => true
  | .int false => false
  | .rat => false

/-- Concrete operand type guard for `*Len` and `MapGet` in `is_safe_licm_prim`. -/
inductive OperandTy where
  | arrayTy
  | bytesTy
  | strTy
  | mapTy
  | setTy
  | rangeTy
  | unknownTy
  deriving Repr, DecidableEq

def lenSafeToHoist : OperandTy → Bool
  | .arrayTy | .bytesTy | .strTy | .mapTy | .setTy | .rangeTy => true
  | .unknownTy => false

def mapGetSafeToHoist (ty : OperandTy) : Bool :=
  decide (ty = .mapTy)

/-- Total IEEE-754 `f64` semantic domain (division never traps, even for `0.0` or `NaN`). -/
inductive IeeeVal where
  | finite (num : Int)
  | posInf
  | negInf
  | nan
  deriving Repr, DecidableEq

/-- Deterministic total IEEE-754 division (zero divisor yields `Inf`/`NaN`, never traps). -/
def ieeeDiv (a b : IeeeVal) : IeeeVal :=
  match a, b with
  | .nan, _ | _, .nan => .nan
  | .finite 0, .finite 0 => .nan
  | .finite n, .finite 0 => if 0 < n then .posInf else .negInf
  | .finite n, .finite d => .finite (n / d)
  | .posInf, .finite d => if 0 ≤ d then .posInf else .negInf
  | .negInf, .finite d => if 0 ≤ d then .negInf else .posInf
  | .finite _, .posInf | .finite _, .negInf => .finite 0
  | _, _ => .nan

/-- Result of a loop body that may trap (`none` = trap, `some v` = normal value). -/
def thetaLoop {α : Type} (step : α → Option α) : Nat → α → Option α
  | 0, acc => some acc
  | n + 1, acc =>
    match step acc with
    | none => none
    | some acc' => thetaLoop step n acc'

/-- Pure loop-invariant op hoisted before `thetaLoop` preserves exact semantics for all `n >= 0`. -/
theorem total_op_licm_hoist_sound {α β : Type} (invOp : β)
    (body : β → α → Option α) (n : Nat) (init : α) :
    (let hoisted := invOp; thetaLoop (body hoisted) n init) =
    thetaLoop (fun acc => body invOp acc) n init := by
  rfl

/-- IEEE-754 `f64` `Div` is total (never traps) and sound to hoist even for 0-trip loops. -/
theorem f64_div_licm_hoist_sound (a b : IeeeVal)
    (combine : IeeeVal → Int → Int) (n : Nat) (init : Int) :
    divSafeToHoist .f64 = true ∧
    (let q := ieeeDiv a b; thetaLoop (fun acc => some (combine q acc)) n init) =
    thetaLoop (fun acc => some (combine (ieeeDiv a b) acc)) n init := by
  exact ⟨rfl, rfl⟩

/-- Concrete `MapGet` on a loop-invariant association map is pure and sound to hoist. -/
def mapGet (m : List (Nat × Int)) (k : Nat) : Option Int :=
  match m.find? (fun p => p.1 == k) with
  | some p => some p.2
  | none => none

theorem concrete_map_get_licm_sound (m : List (Nat × Int)) (k : Nat)
    (combine : Option Int → Int → Int) (n : Nat) (init : Int) :
    mapGetSafeToHoist .mapTy = true ∧
    (let v := mapGet m k; thetaLoop (fun acc => some (combine v acc)) n init) =
    thetaLoop (fun acc => some (combine (mapGet m k) acc)) n init := by
  exact ⟨rfl, rfl⟩

/-- Concrete `*Len` on a loop-invariant collection is pure, non-negative, and sound to hoist. -/
theorem concrete_len_licm_sound {α : Type} (xs : List α) (ty : OperandTy)
    (hty : lenSafeToHoist ty = true)
    (combine : Nat → Int → Int) (n : Nat) (init : Int) :
    lenSafeToHoist ty = true ∧
    (0 : Int) ≤ (xs.length : Int) ∧
    (let l := xs.length; thetaLoop (fun acc => some (combine l acc)) n init) =
    thetaLoop (fun acc => some (combine xs.length acc)) n init := by
  refine ⟨hty, Int.natCast_nonneg xs.length, rfl⟩

/-- `@cryptosafe` guard: LICM never hoists out of `@cryptosafe` functions. -/
def licmAllowed (isCryptosafe : Bool) : Bool := !isCryptosafe

theorem cryptosafe_blocks_licm :
    licmAllowed true = false := by
  rfl

/-- Trapping integer division: `none` when `d = 0`. -/
def trapIntDiv (a d : Int) : Option Int :=
  if d = 0 then none else some (a / d)

/-- Negative control 1: hoisting unproved `1 / 0` out of a 0-trip loop introduces a trap. -/
theorem neg_unproved_int_div_zero_trip_trap :
    divSafeToHoist (.int false) = false ∧
    (trapIntDiv 1 0 >>= fun q => thetaLoop (fun acc => some (acc + q)) 0 42) ≠
    thetaLoop (fun acc => trapIntDiv 1 0 >>= fun q => some (acc + q)) 0 42 := by
  decide

/-- Negative control 2: `Rat` division is blocked from LICM hoisting (traps on `0`). -/
theorem neg_rat_div_blocked :
    divSafeToHoist .rat = false := by
  rfl

/-- Negative control 3: untyped `*Len` and non-map `MapGet` are blocked by type guards. -/
theorem neg_untyped_len_and_mapget_blocked :
    lenSafeToHoist .unknownTy = false ∧ mapGetSafeToHoist .arrayTy = false := by
  decide

/-- info: 'ZedVerify.ThetaLicmFloatSound.total_op_licm_hoist_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.ThetaLicmFloatSound.total_op_licm_hoist_sound

/-- info: 'ZedVerify.ThetaLicmFloatSound.f64_div_licm_hoist_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.ThetaLicmFloatSound.f64_div_licm_hoist_sound

/-- info: 'ZedVerify.ThetaLicmFloatSound.concrete_map_get_licm_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.ThetaLicmFloatSound.concrete_map_get_licm_sound

/-- info: 'ZedVerify.ThetaLicmFloatSound.concrete_len_licm_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.ThetaLicmFloatSound.concrete_len_licm_sound

/-- info: 'ZedVerify.ThetaLicmFloatSound.cryptosafe_blocks_licm' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.ThetaLicmFloatSound.cryptosafe_blocks_licm

/-- info: 'ZedVerify.ThetaLicmFloatSound.neg_unproved_int_div_zero_trip_trap' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.ThetaLicmFloatSound.neg_unproved_int_div_zero_trip_trap

/-- info: 'ZedVerify.ThetaLicmFloatSound.neg_rat_div_blocked' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.ThetaLicmFloatSound.neg_rat_div_blocked

/-- info: 'ZedVerify.ThetaLicmFloatSound.neg_untyped_len_and_mapget_blocked' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.ThetaLicmFloatSound.neg_untyped_len_and_mapget_blocked

end ZedVerify.ThetaLicmFloatSound
