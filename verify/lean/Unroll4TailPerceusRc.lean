/-
  4x-Unrolled Theta Remainder Tail-Loop Perceus RC Balance
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 12.
-/
namespace ZedVerify.Unroll4TailPerceusRc

structure RcState where
  liveOuter : Int
  liveIter  : Int
deriving DecidableEq, Repr

def rcDupOuter (n : Int) (s : RcState) : RcState :=
  { s with liveOuter := s.liveOuter + n }

def rcDropOuter (n : Int) (s : RcState) : RcState :=
  { s with liveOuter := s.liveOuter - n }

def rcIterStep (s : RcState) : RcState :=
  let s1 := { s with liveIter := s.liveIter + 1 }
  { s1 with liveIter := s1.liveIter - 1 }

def runScalarSteps : Nat → RcState → RcState
  | 0,     s => s
  | k + 1, s => runScalarSteps k (rcIterStep s)

def runUnroll4Main : Nat → RcState → RcState
  | 0,     s => s
  | k + 1, s => runUnroll4Main k (rcIterStep (rcIterStep (rcIterStep (rcIterStep s))))

def unroll4Run (iters outerVars : Nat) : RcState :=
  let s0 : RcState := { liveOuter := (outerVars : Int), liveIter := 0 }
  let s1 := runUnroll4Main (iters / 4) s0
  let rem := iters % 4
  if rem == 0 then
    rcDropOuter (outerVars : Int) s1
  else if rem == 1 then
    rcDropOuter (outerVars : Int) (rcIterStep s1)
  else
    rcDropOuter (outerVars : Int) (runScalarSteps rem s1)

def executedSteps (iters : Nat) : Nat :=
  let mainSteps := 4 * (iters / 4)
  let rem := iters % 4
  if rem == 0 then mainSteps
  else if rem == 1 then mainSteps + 1
  else mainSteps + rem

def buggyMissingTailDrop (iters outerVars : Nat) : RcState :=
  let s0 : RcState := { liveOuter := (outerVars : Int), liveIter := 0 }
  let s1 := runUnroll4Main (iters / 4) s0
  let rem := iters % 4
  if rem == 0 then
    rcDropOuter (outerVars : Int) s1
  else if rem == 1 then
    rcDropOuter (outerVars : Int) (rcIterStep s1)
  else
    runScalarSteps rem s1

def buggyDoubleDropDone (iters outerVars : Nat) : RcState :=
  let s0 : RcState := { liveOuter := (outerVars : Int), liveIter := 0 }
  let s1 := runUnroll4Main (iters / 4) s0
  rcDropOuter (outerVars : Int) (rcDropOuter (outerVars : Int) s1)

/-- Theorem 1: `iters % 4` exhaustively partitions into `{0, 1, 2, 3}`. -/
theorem rem_partition_mod4 (iters : Nat) :
    iters % 4 = 0 ∨ iters % 4 = 1 ∨ iters % 4 = 2 ∨ iters % 4 = 3 := by
  omega

/--
info: 'ZedVerify.Unroll4TailPerceusRc.rem_partition_mod4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.rem_partition_mod4

/-- Theorem 2: 4x main loop plus remainder covers `iters` iterations exactly. -/
theorem unroll4_iters_decomp (iters : Nat) :
    4 * (iters / 4) + iters % 4 = iters := by
  omega

/--
info: 'ZedVerify.Unroll4TailPerceusRc.unroll4_iters_decomp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.unroll4_iters_decomp

/-- Theorem 3: A single borrowed iteration step leaves `RcState` unchanged. -/
theorem rc_iter_step_noop (s : RcState) :
    rcIterStep s = s := by
  cases s with
  | mk o i =>
    simp [rcIterStep]

/--
info: 'ZedVerify.Unroll4TailPerceusRc.rc_iter_step_noop' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.rc_iter_step_noop

/-- Theorem 4: `runScalarSteps` preserves `RcState` across any remainder count. -/
theorem run_scalar_steps_noop (k : Nat) (s : RcState) :
    runScalarSteps k s = s := by
  induction k with
  | zero => rfl
  | succ n ih => simp [runScalarSteps, rc_iter_step_noop, ih]

/--
info: 'ZedVerify.Unroll4TailPerceusRc.run_scalar_steps_noop' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.run_scalar_steps_noop

/-- Theorem 5: `runUnroll4Main` preserves `RcState` across any number of 4x chunks. -/
theorem run_unroll4_main_noop (k : Nat) (s : RcState) :
    runUnroll4Main k s = s := by
  induction k with
  | zero => rfl
  | succ n ih => simp [runUnroll4Main, rc_iter_step_noop, ih]

/--
info: 'ZedVerify.Unroll4TailPerceusRc.run_unroll4_main_noop' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.run_unroll4_main_noop

/-- Theorem 6: `br_done` (`iters % 4 = 0`) leaves zero live outer references. -/
theorem br_done_zero_drift (iters outerVars : Nat) (h : iters % 4 = 0) :
    (unroll4Run iters outerVars).liveOuter = 0 := by
  simp [unroll4Run, run_unroll4_main_noop, rcDropOuter, h]

/--
info: 'ZedVerify.Unroll4TailPerceusRc.br_done_zero_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.br_done_zero_drift

/-- Theorem 7: `br_scalar` (`iters % 4 = 1`) leaves zero live outer references. -/
theorem br_scalar_zero_drift (iters outerVars : Nat) (h : iters % 4 = 1) :
    (unroll4Run iters outerVars).liveOuter = 0 := by
  simp [unroll4Run, run_unroll4_main_noop, rc_iter_step_noop, rcDropOuter, h]

/--
info: 'ZedVerify.Unroll4TailPerceusRc.br_scalar_zero_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.br_scalar_zero_drift

/-- Theorem 8: All `iters` and `outerVars` yield exact zero net RC drift (`liveOuter = 0, liveIter = 0`). -/
theorem unroll4_all_iters_zero_drift (iters outerVars : Nat) :
    unroll4Run iters outerVars = { liveOuter := 0, liveIter := 0 } := by
  unfold unroll4Run
  simp only [run_unroll4_main_noop, rc_iter_step_noop, run_scalar_steps_noop]
  split <;> simp [rcDropOuter]

/--
info: 'ZedVerify.Unroll4TailPerceusRc.unroll4_all_iters_zero_drift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.unroll4_all_iters_zero_drift

/-- Theorem 9: Total executed loop steps across `br_done`/`br_scalar`/`br_tail` equals `iters`. -/
theorem unroll4_executed_steps_exact (iters : Nat) :
    executedSteps iters = iters := by
  unfold executedSteps
  dsimp only
  split
  · next h =>
    have h0 : iters % 4 = 0 := by simpa using h
    omega
  · split
    · next h1 =>
      have h1' : iters % 4 = 1 := by simpa using h1
      omega
    · omega

/--
info: 'ZedVerify.Unroll4TailPerceusRc.unroll4_executed_steps_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.unroll4_executed_steps_exact

/-- Theorem 10: Perceus dup followed by matching drop cancels identically. -/
theorem rc_dup_drop_cancel (k : Int) (s : RcState) :
    rcDropOuter k (rcDupOuter k s) = s := by
  cases s with
  | mk o i =>
    simp [rcDropOuter, rcDupOuter]

/--
info: 'ZedVerify.Unroll4TailPerceusRc.rc_dup_drop_cancel' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.rc_dup_drop_cancel

/-- Theorem 11 (Negative Control 1): Missing exit drop on `br_tail` leaks `3` heap objects. -/
theorem neg_missing_tail_drop_leaks :
    (buggyMissingTailDrop 6 3).liveOuter = 3 := by
  decide

/--
info: 'ZedVerify.Unroll4TailPerceusRc.neg_missing_tail_drop_leaks' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.neg_missing_tail_drop_leaks

/-- Theorem 12 (Negative Control 2): Double drop on `br_done` underflows RC to `-1`. -/
theorem neg_double_drop_underflows :
    (buggyDoubleDropDone 8 1).liveOuter = -1 := by
  decide

/--
info: 'ZedVerify.Unroll4TailPerceusRc.neg_double_drop_underflows' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Unroll4TailPerceusRc.neg_double_drop_underflows

end ZedVerify.Unroll4TailPerceusRc
