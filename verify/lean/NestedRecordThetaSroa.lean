/-
  ZedVerify.NestedRecordThetaSroa — Machine-checked Lean 4 soundness proofs for
  Wave 9 (#111): Multi-level nested-record `Theta` SROA and loop-depth hot inlining
  (Commit `21e2bf1b`, `crates/zed-opt/src/interproc_sroa/`):
  * Models nested record trees `Body { pos : Vec3, vel : Vec3, tag : Int }` with
    a cold sibling field `tag` across loop-carried `Theta` state,
  * Proves exact 1-step and `k`-step field bisimulation between heap-allocated
    nested record updates and scalar-unpacked register loops with `0` heap allocs,
  * Proves loop-depth hot-inlining equivalence and monotonicity, plus 2 negative
    controls verifying fail-closed rejection.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.NestedRecordThetaSroa

/-- 3D integer vector representing a nested inner record (`Vec3`). -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

/-- Outer loop-carried record `Body` with nested `pos`/`vel` and cold sibling `tag`. -/
structure Body where
  pos : Vec3
  vel : Vec3
  tag : Int
  deriving DecidableEq, Repr

/-- Scalarized 7-register representation of `Body` (6 hot scalars + 1 cold tag). -/
structure ScalarBody where
  px : Int
  py : Int
  pz : Int
  vx : Int
  vy : Int
  vz : Int
  tag : Int
  deriving DecidableEq, Repr

/-- Unpack a nested heap `Body` into scalar `Theta` registers. -/
def unpackBody (b : Body) : ScalarBody :=
  { px := b.pos.x, py := b.pos.y, pz := b.pos.z
  , vx := b.vel.x, vy := b.vel.y, vz := b.vel.z
  , tag := b.tag }

/-- Repack scalar `Theta` registers back into a nested `Body`. -/
def repackBody (s : ScalarBody) : Body :=
  { pos := { x := s.px, y := s.py, z := s.pz }
  , vel := { x := s.vx, y := s.vy, z := s.vz }
  , tag := s.tag }

/-- Vector addition helper (`integratePos`), candidate for loop-depth hot inlining. -/
def vec3Add (a b : Vec3) : Vec3 :=
  { x := a.x + b.x, y := a.y + b.y, z := a.z + b.z }

/-- Heap-allocated `Theta` state: nested `Body` + cumulative heap record allocations. -/
structure HeapLoopState where
  body : Body
  allocs : Nat
  deriving DecidableEq, Repr

/-- Scalarized `Theta` state: unpacked `ScalarBody` + cumulative heap allocations. -/
structure ScalarLoopState where
  regs : ScalarBody
  allocs : Nat
  deriving DecidableEq, Repr

/-- One heap-allocated integration step (allocates 1 `Vec3` + 1 `Body` = 2 heap records). -/
def stepHeap (st : HeapLoopState) (dv : Vec3) : HeapLoopState :=
  let v' := vec3Add st.body.vel dv
  let p' := vec3Add st.body.pos v'
  { body := { pos := p', vel := v', tag := st.body.tag }
  , allocs := st.allocs + 2 }

/-- One scalarized SROA integration step (`0` heap allocations). -/
def stepScalar (st : ScalarLoopState) (dv : Vec3) : ScalarLoopState :=
  let vx' := st.regs.vx + dv.x
  let vy' := st.regs.vy + dv.y
  let vz' := st.regs.vz + dv.z
  { regs :=
      { px := st.regs.px + vx'
      , py := st.regs.py + vy'
      , pz := st.regs.pz + vz'
      , vx := vx', vy := vy', vz := vz'
      , tag := st.regs.tag }
  , allocs := st.allocs }

/-- Execute `k` iterations of the heap-allocated `Theta` loop. -/
def runHeap (st : HeapLoopState) (dv : Vec3) : Nat → HeapLoopState
  | 0 => st
  | k + 1 => runHeap (stepHeap st dv) dv k

/-- Execute `k` iterations of the scalarized SROA `Theta` loop. -/
def runScalar (st : ScalarLoopState) (dv : Vec3) : Nat → ScalarLoopState
  | 0 => st
  | k + 1 => runScalar (stepScalar st dv) dv k

/-- Loop-depth hot-inlining gate: inline small helpers when `loopDepth >= 1`. -/
def hotInlineEligible (loopDepth : Nat) (bodySize : Nat) (maxSize : Nat) : Bool :=
  decide (1 ≤ loopDepth ∧ bodySize ≤ maxSize)

/-- Direct inlined body of `stepHeap` (no helper call to `vec3Add`). -/
def stepHeapInlined (st : HeapLoopState) (dv : Vec3) : HeapLoopState :=
  { body :=
      { pos :=
          { x := st.body.pos.x + (st.body.vel.x + dv.x)
          , y := st.body.pos.y + (st.body.vel.y + dv.y)
          , z := st.body.pos.z + (st.body.vel.z + dv.z) }
      , vel :=
          { x := st.body.vel.x + dv.x
          , y := st.body.vel.y + dv.y
          , z := st.body.vel.z + dv.z }
      , tag := st.body.tag }
  , allocs := st.allocs + 2 }

/-- Buggy step that omits the velocity update (used for negative control). -/
def stepScalarBuggyNoVel (st : ScalarLoopState) (_dv : Vec3) : ScalarLoopState :=
  { regs :=
      { px := st.regs.px + st.regs.vx
      , py := st.regs.py + st.regs.vy
      , pz := st.regs.pz + st.regs.vz
      , vx := st.regs.vx, vy := st.regs.vy, vz := st.regs.vz
      , tag := st.regs.tag }
  , allocs := st.allocs }

/-- Theorem 1: `repackBody (unpackBody b) = b` (lossless nested unpack/repack). -/
theorem nested_unpack_repack_roundtrip (b : Body) :
    repackBody (unpackBody b) = b := by
  cases b with
  | mk pos vel tag =>
    cases pos
    cases vel
    rfl
/--
info: 'ZedVerify.NestedRecordThetaSroa.nested_unpack_repack_roundtrip' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.nested_unpack_repack_roundtrip

/-- Theorem 2: `unpackBody (repackBody s) = s` (inverse bijection). -/
theorem nested_repack_unpack_roundtrip (s : ScalarBody) :
    unpackBody (repackBody s) = s := by
  cases s
  rfl
/--
info: 'ZedVerify.NestedRecordThetaSroa.nested_repack_unpack_roundtrip' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.nested_repack_unpack_roundtrip

/-- Theorem 3: Single-step bisimulation between heap nested `Body` update and scalar SROA. -/
theorem step_nested_heap_vs_scalar_single (st : HeapLoopState) (dv : Vec3) (a : Nat) :
    (stepScalar { regs := unpackBody st.body, allocs := a } dv).regs =
    unpackBody (stepHeap st dv).body := by
  rfl
/--
info: 'ZedVerify.NestedRecordThetaSroa.step_nested_heap_vs_scalar_single' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.step_nested_heap_vs_scalar_single

/-- Theorem 4: Cold sibling field `tag` is invariant across arbitrary `k` iterations. -/
theorem theta_nested_preserves_cold_sibling (st : ScalarLoopState) (dv : Vec3) (k : Nat) :
    (runScalar st dv k).regs.tag = st.regs.tag := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    simpa [runScalar, stepScalar] using ih (stepScalar st dv)
/--
info: 'ZedVerify.NestedRecordThetaSroa.theta_nested_preserves_cold_sibling' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.theta_nested_preserves_cold_sibling

/-- Theorem 5: Exact `k`-iteration bisimulation between heap nested `Theta` and scalar SROA. -/
theorem theta_nested_sroa_bisim (st : HeapLoopState) (dv : Vec3) (a k : Nat) :
    (runScalar { regs := unpackBody st.body, allocs := a } dv k).regs =
    unpackBody (runHeap st dv k).body := by
  induction k generalizing st a with
  | zero => rfl
  | succ k ih =>
    simp only [runScalar, runHeap]
    exact ih (stepHeap st dv) a
/--
info: 'ZedVerify.NestedRecordThetaSroa.theta_nested_sroa_bisim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.theta_nested_sroa_bisim

/-- Theorem 6: Repacking scalarized registers after `k` steps equals the heap `Body`. -/
theorem theta_nested_sroa_repack_eq (st : HeapLoopState) (dv : Vec3) (k : Nat) :
    repackBody (runScalar { regs := unpackBody st.body, allocs := 0 } dv k).regs =
    (runHeap st dv k).body := by
  rw [theta_nested_sroa_bisim st dv 0 k, nested_unpack_repack_roundtrip]

/-- info: 'ZedVerify.NestedRecordThetaSroa.theta_nested_sroa_repack_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.theta_nested_sroa_repack_eq

/-- Theorem 7: Scalarized nested-record `Theta` performs `0` heap allocations over `k` steps. -/
theorem theta_nested_sroa_zero_heap_allocs (s : ScalarBody) (dv : Vec3) (k : Nat) :
    (runScalar { regs := s, allocs := 0 } dv k).allocs = 0 := by
  have h : ∀ a, (runScalar { regs := s, allocs := a } dv k).allocs = a := by
    induction k generalizing s with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      simp only [runScalar, stepScalar]
      exact ih _ a
  exact h 0
/--
info: 'ZedVerify.NestedRecordThetaSroa.theta_nested_sroa_zero_heap_allocs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.theta_nested_sroa_zero_heap_allocs

/-- Theorem 8: Unoptimized heap `Theta` performs `2 * k` heap allocations over `k` steps. -/
theorem theta_heap_allocs_linear (st : HeapLoopState) (dv : Vec3) (k : Nat) :
    (runHeap st dv k).allocs = st.allocs + 2 * k := by
  induction k generalizing st with
  | zero => simp [runHeap]
  | succ k ih =>
    simp only [runHeap, stepHeap]
    rw [ih]
    simp only []
    omega

/-- info: 'ZedVerify.NestedRecordThetaSroa.theta_heap_allocs_linear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.theta_heap_allocs_linear

/-- Theorem 9: Loop-depth hot inlining of `vec3Add` preserves exact step semantics. -/
theorem hot_inline_preserves_step (st : HeapLoopState) (dv : Vec3) :
    stepHeapInlined st dv = stepHeap st dv := by
  rfl
/--
info: 'ZedVerify.NestedRecordThetaSroa.hot_inline_preserves_step' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.hot_inline_preserves_step

/-- Theorem 10: Hot-loop inline gate is monotone in `loopDepth`. -/
theorem hot_inline_gate_monotone (d1 d2 bodySize maxSize : Nat)
    (hd : d1 ≤ d2) (h : hotInlineEligible d1 bodySize maxSize = true) :
    hotInlineEligible d2 bodySize maxSize = true := by
  simp only [hotInlineEligible, decide_eq_true_eq] at h ⊢
  exact ⟨by omega, h.2⟩

/-- info: 'ZedVerify.NestedRecordThetaSroa.hot_inline_gate_monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.hot_inline_gate_monotone

/-- Theorem 11 (Negative Control 1): Omitting velocity update diverges from heap `Body` after 1 step. -/
theorem neg_ctrl_dropped_vel_update_diverges :
    let b : Body := { pos := { x := 0, y := 0, z := 0 }, vel := { x := 1, y := 0, z := 0 }, tag := 7 }
    let dv : Vec3 := { x := 2, y := 0, z := 0 }
    (stepScalarBuggyNoVel { regs := unpackBody b, allocs := 0 } dv).regs ≠
    unpackBody (stepHeap { body := b, allocs := 0 } dv).body := by
  decide
/--
info: 'ZedVerify.NestedRecordThetaSroa.neg_ctrl_dropped_vel_update_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.neg_ctrl_dropped_vel_update_diverges

/-- Theorem 12 (Negative Control 2): Cold code at `loopDepth = 0` is rejected by hot-loop gate. -/
theorem neg_ctrl_cold_depth_zero_not_hot (bodySize maxSize : Nat) :
    hotInlineEligible 0 bodySize maxSize = false := by
  simp [hotInlineEligible]
/--
info: 'ZedVerify.NestedRecordThetaSroa.neg_ctrl_cold_depth_zero_not_hot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.NestedRecordThetaSroa.neg_ctrl_cold_depth_zero_not_hot

end ZedVerify.NestedRecordThetaSroa
