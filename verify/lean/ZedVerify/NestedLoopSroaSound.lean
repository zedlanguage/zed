/-
  Wave 16 (#c6fb12e6, #181): Conditional `Gamma`/`ElseHandle` `RecordWith` &
  2-Level Nested `Theta` SROA Unboxing Soundness.
  Matches `crates/zed-opt/src/interproc_sroa/{loop_sroa,gamma_sroa,record_emit}.rs`.
-/

namespace ZedVerify.NestedLoopSroaSound

/-- Inner nested record (level 2). -/
structure Vec2 where
  x : Int
  y : Int
  deriving Repr, DecidableEq

/-- Outer 2-level nested record (e.g., `Body { pos: Vec2, vel: Vec2, mass: Int }`). -/
structure Body where
  pos : Vec2
  vel : Vec2
  mass : Int
  deriving Repr, DecidableEq

/-- Fully scalarized 5-register carrier after 2 rounds of nested SROA unboxing. -/
structure UnboxedBody where
  px : Int
  py : Int
  vx : Int
  vy : Int
  mass : Int
  deriving Repr, DecidableEq

def unboxBody (b : Body) : UnboxedBody :=
  { px := b.pos.x, py := b.pos.y, vx := b.vel.x, vy := b.vel.y, mass := b.mass }

def reboxBody (u : UnboxedBody) : Body :=
  { pos := { x := u.px, y := u.py }, vel := { x := u.vx, y := u.vy }, mass := u.mass }

/-- Bijection right inverse: `reboxBody (unboxBody b) = b`. -/
theorem rebox_unbox_id (b : Body) : reboxBody (unboxBody b) = b := by
  cases b with
  | mk p v m =>
    cases p
    cases v
    rfl

/-- Bijection left inverse: `unboxBody (reboxBody u) = u`. -/
theorem unbox_rebox_id (u : UnboxedBody) : unboxBody (reboxBody u) = u := by
  cases u
  rfl

/-- Boxed conditional `Gamma` `RecordWith` step: updates `pos` when `cond`, else `vel`. -/
def gammaStepBoxed (cond : Bool) (dx dy : Int) (b : Body) : Body :=
  if cond then
    { b with pos := { x := b.pos.x + dx, y := b.pos.y + dy } }
  else
    { b with vel := { x := b.vel.x + dx, y := b.vel.y + dy } }

/-- Scalarized conditional `Gamma` step operating directly on 5 unboxed registers. -/
def gammaStepUnboxed (cond : Bool) (dx dy : Int) (u : UnboxedBody) : UnboxedBody :=
  if cond then
    { u with px := u.px + dx, py := u.py + dy }
  else
    { u with vx := u.vx + dx, vy := u.vy + dy }

/-- Conditional `Gamma` `RecordWith` commutes with 2-level SROA unboxing. -/
theorem gamma_record_with_sroa_commutes (cond : Bool) (dx dy : Int) (b : Body) :
    unboxBody (gammaStepBoxed cond dx dy b) = gammaStepUnboxed cond dx dy (unboxBody b) := by
  cases cond <;> rfl

/-- Boxed `ElseHandle` `RecordWith` step: normal branch updates `pos`, handler zeros `vel`. -/
def elseHandleStepBoxed (err : Bool) (dx dy : Int) (b : Body) : Body :=
  if err then
    { b with vel := { x := 0, y := 0 } }
  else
    { b with pos := { x := b.pos.x + dx, y := b.pos.y + dy } }

/-- Scalarized `ElseHandle` step on unboxed registers. -/
def elseHandleStepUnboxed (err : Bool) (dx dy : Int) (u : UnboxedBody) : UnboxedBody :=
  if err then
    { u with vx := 0, vy := 0 }
  else
    { u with px := u.px + dx, py := u.py + dy }

/-- `ElseHandle` `RecordWith` commutes with 2-level SROA unboxing. -/
theorem else_handle_record_with_sroa_commutes (err : Bool) (dx dy : Int) (b : Body) :
    unboxBody (elseHandleStepBoxed err dx dy b) = elseHandleStepUnboxed err dx dy (unboxBody b) := by
  cases err <;> rfl

/-- Inner `Theta` loop (boxed) running `k` conditional steps. -/
def innerThetaBoxed (condFn : Nat → Bool) (dx dy : Int) : Nat → Body → Body
  | 0, b => b
  | k + 1, b => innerThetaBoxed condFn dx dy k (gammaStepBoxed (condFn k) dx dy b)

/-- Inner `Theta` loop (scalarized) running `k` conditional steps. -/
def innerThetaUnboxed (condFn : Nat → Bool) (dx dy : Int) : Nat → UnboxedBody → UnboxedBody
  | 0, u => u
  | k + 1, u => innerThetaUnboxed condFn dx dy k (gammaStepUnboxed (condFn k) dx dy u)

/-- Inner `Theta` SROA soundness by induction on trip count `k`. -/
theorem inner_theta_sroa_sound (condFn : Nat → Bool) (dx dy : Int) (k : Nat) (b : Body) :
    unboxBody (innerThetaBoxed condFn dx dy k b) =
    innerThetaUnboxed condFn dx dy k (unboxBody b) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [innerThetaBoxed, innerThetaUnboxed]
    rw [ih, gamma_record_with_sroa_commutes]

/-- Outer 2-level nested `Theta` loop (boxed): `m` rounds of `k` inner steps + `ElseHandle`. -/
def nestedThetaBoxed (condFn : Nat → Bool) (errFn : Nat → Bool) (dx dy : Int) (k : Nat) :
    Nat → Body → Body
  | 0, b => b
  | m + 1, b =>
    let b1 := innerThetaBoxed condFn dx dy k b
    let b2 := elseHandleStepBoxed (errFn m) dx dy b1
    nestedThetaBoxed condFn errFn dx dy k m b2

/-- Outer 2-level nested `Theta` loop (scalarized): zero heap record allocations. -/
def nestedThetaUnboxed (condFn : Nat → Bool) (errFn : Nat → Bool) (dx dy : Int) (k : Nat) :
    Nat → UnboxedBody → UnboxedBody
  | 0, u => u
  | m + 1, u =>
    let u1 := innerThetaUnboxed condFn dx dy k u
    let u2 := elseHandleStepUnboxed (errFn m) dx dy u1
    nestedThetaUnboxed condFn errFn dx dy k m u2

/-- 2-level nested `Theta` SROA soundness (including rebox equivalence at exit). -/
theorem nested_theta_sroa_sound (condFn errFn : Nat → Bool) (dx dy : Int) (k m : Nat) (b : Body) :
    reboxBody (nestedThetaUnboxed condFn errFn dx dy k m (unboxBody b)) =
    nestedThetaBoxed condFn errFn dx dy k m b := by
  have h : ∀ n (st : Body),
      unboxBody (nestedThetaBoxed condFn errFn dx dy k n st) =
      nestedThetaUnboxed condFn errFn dx dy k n (unboxBody st) := by
    intro n
    induction n with
    | zero => intro st; rfl
    | succ n ih =>
      intro st
      simp only [nestedThetaBoxed, nestedThetaUnboxed]
      rw [ih, else_handle_record_with_sroa_commutes, inner_theta_sroa_sound]
  rw [← h m b, rebox_unbox_id]

/-- Mirrors `loop_sroa.rs` fail-closed eligibility gate (non-escaping, single-use, <= 8 rounds). -/
def sroaEligible (escapes : Bool) (useCount rounds : Nat) : Bool :=
  !escapes && decide (useCount ≤ 1) && decide (rounds ≤ 8)

/-- Negative control 1: escaping record parameter is fail-closed rejected. -/
theorem neg_escaped_record_rejected (u r : Nat) :
    sroaEligible true u r = false := by
  rfl

/-- Negative control 2: multi-use (`useCount = 2`) record chain is fail-closed rejected. -/
theorem neg_multi_use_record_rejected :
    sroaEligible false 2 2 = false := by
  rfl

/-- info: 'ZedVerify.NestedLoopSroaSound.rebox_unbox_id' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NestedLoopSroaSound.rebox_unbox_id

/-- info: 'ZedVerify.NestedLoopSroaSound.unbox_rebox_id' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NestedLoopSroaSound.unbox_rebox_id

/-- info: 'ZedVerify.NestedLoopSroaSound.gamma_record_with_sroa_commutes' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NestedLoopSroaSound.gamma_record_with_sroa_commutes

/-- info: 'ZedVerify.NestedLoopSroaSound.else_handle_record_with_sroa_commutes' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NestedLoopSroaSound.else_handle_record_with_sroa_commutes

/-- info: 'ZedVerify.NestedLoopSroaSound.inner_theta_sroa_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NestedLoopSroaSound.inner_theta_sroa_sound

/-- info: 'ZedVerify.NestedLoopSroaSound.nested_theta_sroa_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NestedLoopSroaSound.nested_theta_sroa_sound

/-- info: 'ZedVerify.NestedLoopSroaSound.neg_escaped_record_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NestedLoopSroaSound.neg_escaped_record_rejected

/-- info: 'ZedVerify.NestedLoopSroaSound.neg_multi_use_record_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NestedLoopSroaSound.neg_multi_use_record_rejected

end ZedVerify.NestedLoopSroaSound
