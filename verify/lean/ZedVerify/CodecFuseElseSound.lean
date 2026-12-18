/-
  Wave 16 (#178): Multi-Stage UMP `codec_fuse` `ElseHandle` `caught_atom`
  Neutralization & `idx`-State Fusion Soundness.
  Matches `crates/zed-opt/src/codec_fuse/{scan,fuse_pair,emit,clone}.rs`.
-/

namespace ZedVerify.CodecFuseElseSound

/-- Outcome of an indexed buffer access (`#oob` modeled as error atom `1`). -/
inductive Outcome (α : Type) where
  | ok (val : α)
  | err (atom : Nat)
  deriving Repr, DecidableEq

/-- `Get(buf, idx)` returning `err oobAtom` when `idx >= buf.length`. -/
def bufGet {α : Type} (oobAtom : Nat) (buf : List α) (idx : Nat) : Outcome α :=
  match buf[idx]? with
  | some v => .ok v
  | none => .err oobAtom

/-- `ElseHandle(body, caughtAtom, fallback)` catches `caughtAtom` and substitutes `fallback`. -/
def elseHandle {α : Type} (body : Outcome α) (caughtAtom : Nat) (fallback : α) : Outcome α :=
  match body with
  | .ok v => .ok v
  | .err a => if a = caughtAtom then .ok fallback else .err a

/-- In-bounds `ElseHandle`-wrapped `Get` always yields `ok elem` without triggering `caughtAtom`. -/
theorem in_bounds_else_handle_get_neutralized {α : Type}
    (oobAtom caughtAtom : Nat) (buf : List α) (idx : Nat) (fb : α)
    (h : idx < buf.length) :
    elseHandle (bufGet oobAtom buf idx) caughtAtom fb = .ok buf[idx] := by
  unfold bufGet elseHandle
  simp [List.getElem?_eq_getElem h]

/-- Unfused consumer fold over materialized `buf` using `ElseHandle(Get(buf, i))` and index state. -/
def unfusedIdxFold {α β : Type} (oobAtom caughtAtom : Nat) (fb : α)
    (step : β → Nat → α → β) (buf : List α) (acc : β) (idx : Nat) : β :=
  if h : idx < buf.length then
    let v :=
      match elseHandle (bufGet oobAtom buf idx) caughtAtom fb with
      | .ok x => x
      | .err _ => fb
    unfusedIdxFold oobAtom caughtAtom fb step buf (step acc idx v) (idx + 1)
  else
    acc
termination_by buf.length - idx

/-- Fused stream fold with `keep_idx_state` (zero intermediate buffer materialization). -/
def fusedIdxFold {α β : Type} (step : β → Nat → α → β) : List α → β → Nat → β
  | [], acc, _ => acc
  | x :: xs, acc, idx => fusedIdxFold step xs (step acc idx x) (idx + 1)

/-- Helper: `unfusedIdxFold` at offset `idx` equals `fusedIdxFold` over `buf.drop idx`. -/
theorem unfused_eq_fused_drop {α β : Type} (oobAtom caughtAtom : Nat) (fb : α)
    (step : β → Nat → α → β) (buf : List α) (idx : Nat) (acc : β) :
    unfusedIdxFold oobAtom caughtAtom fb step buf acc idx =
    fusedIdxFold step (buf.drop idx) acc idx := by
  unfold unfusedIdxFold
  by_cases h : idx < buf.length
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    rw [in_bounds_else_handle_get_neutralized oobAtom caughtAtom buf idx fb h]
    have hdrop : buf.drop idx = buf[idx] :: buf.drop (idx + 1) := List.drop_eq_getElem_cons h
    rw [hdrop]
    simp only [fusedIdxFold]
    exact unfused_eq_fused_drop oobAtom caughtAtom fb step buf (idx + 1) (step acc idx buf[idx])
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have hge : buf.length ≤ idx := Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le hge]
    rfl
termination_by buf.length - idx

/-- Main Theorem 1: Neutralizing `ElseHandle(Get)` + fusing `idx` state equals materialized fold. -/
theorem codec_fuse_else_idx_sound {α β : Type} (oobAtom caughtAtom : Nat) (fb : α)
    (step : β → Nat → α → β) (buf : List α) (init : β) :
    unfusedIdxFold oobAtom caughtAtom fb step buf init 0 =
    fusedIdxFold step buf init 0 := by
  rw [unfused_eq_fused_drop]
  simp

/-- Multi-stage fusion: producer map `f` followed by fused `idx`-state consumer pipeline. -/
def fusedTwoStage {α β γ : Type} (f : α → β) (step : γ → Nat → β → γ) :
    List α → γ → Nat → γ
  | [], acc, _ => acc
  | x :: xs, acc, idx => fusedTwoStage f step xs (step acc idx (f x)) (idx + 1)

/-- Main Theorem 2: 2-stage producer `map f` + consumer `ElseHandle(Get)` + `idx` fusion. -/
theorem multi_stage_codec_fuse_sound {α β γ : Type} (oobAtom caughtAtom : Nat) (fb : β)
    (f : α → β) (step : γ → Nat → β → γ) (src : List α) (init : γ) :
    unfusedIdxFold oobAtom caughtAtom fb step (src.map f) init 0 =
    fusedTwoStage f step src init 0 := by
  rw [codec_fuse_else_idx_sound]
  suffices h : ∀ (xs : List α) (acc : γ) (idx : Nat),
      fusedIdxFold step (xs.map f) acc idx = fusedTwoStage f step xs acc idx from h src init 0
  intro xs
  induction xs with
  | nil => intro acc idx; rfl
  | cons x xs ih =>
    intro acc idx
    simp only [List.map_cons, fusedIdxFold, fusedTwoStage]
    exact ih (step acc idx (f x)) (idx + 1)

/-- Mirrors `scan.rs` guard: `buf` must not appear in `ElseHandle` arms or other inputs. -/
def elseHandleFuseAllowed (inBounds : Bool) (bufInArms : Bool) (bufInOtherInputs : Bool) : Bool :=
  inBounds && !bufInArms && !bufInOtherInputs

/-- Negative control 1: out-of-bounds `idx = buf.length` triggers `caughtAtom` fallback. -/
theorem neg_oob_triggers_caught_atom :
    elseHandle (bufGet 1 [10, 20] 2) 1 99 = .ok 99 := by
  rfl

/-- Negative control 2: `buf` referenced inside an `ElseHandle` arm blocks fusion. -/
theorem neg_buf_in_arm_blocks_fusion :
    elseHandleFuseAllowed true true false = false := by
  rfl

/-- Negative control 3: `elseHandle` does NOT swallow an uncaught error atom (`2 ≠ 1`). -/
theorem neg_uncaught_atom_propagates :
    elseHandle (bufGet 2 [10] 5) 1 99 = .err 2 := by
  rfl

/-- info: 'ZedVerify.CodecFuseElseSound.in_bounds_else_handle_get_neutralized' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodecFuseElseSound.in_bounds_else_handle_get_neutralized

/-- info: 'ZedVerify.CodecFuseElseSound.unfused_eq_fused_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodecFuseElseSound.unfused_eq_fused_drop

/-- info: 'ZedVerify.CodecFuseElseSound.codec_fuse_else_idx_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodecFuseElseSound.codec_fuse_else_idx_sound

/-- info: 'ZedVerify.CodecFuseElseSound.multi_stage_codec_fuse_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodecFuseElseSound.multi_stage_codec_fuse_sound

/-- info: 'ZedVerify.CodecFuseElseSound.neg_oob_triggers_caught_atom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodecFuseElseSound.neg_oob_triggers_caught_atom

/-- info: 'ZedVerify.CodecFuseElseSound.neg_buf_in_arm_blocks_fusion' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.CodecFuseElseSound.neg_buf_in_arm_blocks_fusion

/-- info: 'ZedVerify.CodecFuseElseSound.neg_uncaught_atom_propagates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodecFuseElseSound.neg_uncaught_atom_propagates

end ZedVerify.CodecFuseElseSound
