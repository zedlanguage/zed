/-
  Wave 10 — Two-Axis `HostSpec × TargetProfile` Partial Evaluation Specialization Soundness
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.TwoAxisSpecSoundness

/-- Host environment axis (`HostSpec`). -/
inductive HostArch where
  | x86_64
  | aarch64
  deriving DecidableEq, Repr

structure HostSpec where
  arch      : HostArch
  simdLanes : Nat
  deriving DecidableEq, Repr

/-- Target profile axis (`TargetProfile`): backend × scheduler. -/
inductive Backend where
  | native
  | wasm
  | mlir
  deriving DecidableEq, Repr

inductive Scheduler where
  | serial
  | heartbeat
  deriving DecidableEq, Repr

structure TargetProfile where
  backend   : Backend
  scheduler : Scheduler
  deriving DecidableEq, Repr

/-- Mini-IR with two-axis dispatch branches over `HostSpec` and `TargetProfile`. -/
inductive SpecIR where
  | lit (v : Int)
  | add (a b : SpecIR)
  | ifArch (expected : HostArch) (t e : SpecIR)
  | ifBackend (expected : Backend) (t e : SpecIR)
  | ifSched (expected : Scheduler) (t e : SpecIR)
  deriving DecidableEq, Repr

/-- Full dynamic evaluation of `SpecIR` under `(host, target)`. -/
def evalIR (h : HostSpec) (t : TargetProfile) : SpecIR → Int
  | .lit v => v
  | .add a b => evalIR h t a + evalIR h t b
  | .ifArch exp tb eb => if h.arch = exp then evalIR h t tb else evalIR h t eb
  | .ifBackend exp tb eb => if t.backend = exp then evalIR h t tb else evalIR h t eb
  | .ifSched exp tb eb => if t.scheduler = exp then evalIR h t tb else evalIR h t eb

/-- Axis-1 partial evaluation: specialize away `HostSpec` arch branches. -/
def specializeHost (h : HostSpec) : SpecIR → SpecIR
  | .lit v => .lit v
  | .add a b => .add (specializeHost h a) (specializeHost h b)
  | .ifArch exp tb eb => if h.arch = exp then specializeHost h tb else specializeHost h eb
  | .ifBackend exp tb eb => .ifBackend exp (specializeHost h tb) (specializeHost h eb)
  | .ifSched exp tb eb => .ifSched exp (specializeHost h tb) (specializeHost h eb)

/-- Axis-2 partial evaluation: specialize away `TargetProfile` backend & scheduler branches. -/
def specializeTarget (t : TargetProfile) : SpecIR → SpecIR
  | .lit v => .lit v
  | .add a b => .add (specializeTarget t a) (specializeTarget t b)
  | .ifArch exp tb eb => .ifArch exp (specializeTarget t tb) (specializeTarget t eb)
  | .ifBackend exp tb eb => if t.backend = exp then specializeTarget t tb else specializeTarget t eb
  | .ifSched exp tb eb => if t.scheduler = exp then specializeTarget t tb else specializeTarget t eb

/-- Joint two-axis partial evaluation (`HostSpec × TargetProfile`). -/
def specializeTwoAxis (h : HostSpec) (t : TargetProfile) (ir : SpecIR) : SpecIR :=
  specializeTarget t (specializeHost h ir)

/-- Count remaining dynamic dispatch branches in `SpecIR`. -/
def branchCount : SpecIR → Nat
  | .lit _ => 0
  | .add a b => branchCount a + branchCount b
  | .ifArch _ tb eb => 1 + branchCount tb + branchCount eb
  | .ifBackend _ tb eb => 1 + branchCount tb + branchCount eb
  | .ifSched _ tb eb => 1 + branchCount tb + branchCount eb

/-- Theorem 1: Axis-1 `HostSpec` specialization preserves exact evaluation on every target. -/
theorem specialize_host_sound (h : HostSpec) (t : TargetProfile) (ir : SpecIR) :
    evalIR h t (specializeHost h ir) = evalIR h t ir := by
  induction ir with
  | lit v => rfl
  | add a b iha ihb => simp [specializeHost, evalIR, iha, ihb]
  | ifArch exp tb eb iht ihe =>
      by_cases hc : h.arch = exp <;> simp [specializeHost, evalIR, hc, iht, ihe]
  | ifBackend exp tb eb iht ihe =>
      by_cases hc : t.backend = exp <;> simp [specializeHost, evalIR, hc, iht, ihe]
  | ifSched exp tb eb iht ihe =>
      by_cases hc : t.scheduler = exp <;> simp [specializeHost, evalIR, hc, iht, ihe]

/--
info: 'ZedVerify.TwoAxisSpecSoundness.specialize_host_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.specialize_host_sound

/-- Theorem 2: Axis-2 `TargetProfile` specialization preserves exact evaluation on every host. -/
theorem specialize_target_sound (h : HostSpec) (t : TargetProfile) (ir : SpecIR) :
    evalIR h t (specializeTarget t ir) = evalIR h t ir := by
  induction ir with
  | lit v => rfl
  | add a b iha ihb => simp [specializeTarget, evalIR, iha, ihb]
  | ifArch exp tb eb iht ihe =>
      by_cases hc : h.arch = exp <;> simp [specializeTarget, evalIR, hc, iht, ihe]
  | ifBackend exp tb eb iht ihe =>
      by_cases hc : t.backend = exp <;> simp [specializeTarget, evalIR, hc, iht, ihe]
  | ifSched exp tb eb iht ihe =>
      by_cases hc : t.scheduler = exp <;> simp [specializeTarget, evalIR, hc, iht, ihe]

/--
info: 'ZedVerify.TwoAxisSpecSoundness.specialize_target_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.specialize_target_sound

/-- Theorem 3: Joint two-axis `HostSpec × TargetProfile` specialization is bit-exact sound. -/
theorem specialize_two_axis_sound (h : HostSpec) (t : TargetProfile) (ir : SpecIR) :
    evalIR h t (specializeTwoAxis h t ir) = evalIR h t ir := by
  unfold specializeTwoAxis
  rw [specialize_target_sound, specialize_host_sound]

/--
info: 'ZedVerify.TwoAxisSpecSoundness.specialize_two_axis_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.specialize_two_axis_sound

/-- Theorem 4: Two-axis specialization eliminates 100% of dynamic host/target dispatch branches. -/
theorem specialize_two_axis_zero_branches (h : HostSpec) (t : TargetProfile) (ir : SpecIR) :
    branchCount (specializeTwoAxis h t ir) = 0 := by
  unfold specializeTwoAxis
  induction ir with
  | lit v => rfl
  | add a b iha ihb => simp [specializeHost, specializeTarget, branchCount, iha, ihb]
  | ifArch exp tb eb iht ihe =>
      simp only [specializeHost]
      split
      · exact iht
      · exact ihe
  | ifBackend exp tb eb iht ihe =>
      simp only [specializeHost, specializeTarget]
      split
      · exact iht
      · exact ihe
  | ifSched exp tb eb iht ihe =>
      simp only [specializeHost, specializeTarget]
      split
      · exact iht
      · exact ihe

/--
info: 'ZedVerify.TwoAxisSpecSoundness.specialize_two_axis_zero_branches' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.specialize_two_axis_zero_branches

/-- Theorem 5: Axis-1 and Axis-2 specializations commute. -/
theorem specialize_axes_commute (h : HostSpec) (t : TargetProfile) (ir : SpecIR) :
    specializeTarget t (specializeHost h ir) = specializeHost h (specializeTarget t ir) := by
  induction ir with
  | lit v => rfl
  | add a b iha ihb => simp [specializeHost, specializeTarget, iha, ihb]
  | ifArch exp tb eb iht ihe =>
      simp only [specializeHost, specializeTarget]
      split <;> simp [iht, ihe]
  | ifBackend exp tb eb iht ihe =>
      simp only [specializeHost, specializeTarget]
      split <;> simp [iht, ihe]
  | ifSched exp tb eb iht ihe =>
      simp only [specializeHost, specializeTarget]
      split <;> simp [iht, ihe]

/--
info: 'ZedVerify.TwoAxisSpecSoundness.specialize_axes_commute' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.specialize_axes_commute

/-- Theorem 6: `specializeHost` is idempotent. -/
theorem specialize_host_idempotent (h : HostSpec) (ir : SpecIR) :
    specializeHost h (specializeHost h ir) = specializeHost h ir := by
  induction ir with
  | lit v => rfl
  | add a b iha ihb => simp [specializeHost, iha, ihb]
  | ifArch exp tb eb iht ihe =>
      simp only [specializeHost]
      split
      · exact iht
      · exact ihe
  | ifBackend exp tb eb iht ihe =>
      simp [specializeHost, iht, ihe]
  | ifSched exp tb eb iht ihe =>
      simp [specializeHost, iht, ihe]

/--
info: 'ZedVerify.TwoAxisSpecSoundness.specialize_host_idempotent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.specialize_host_idempotent

/-- Theorem 7: `specializeTarget` is idempotent. -/
theorem specialize_target_idempotent (t : TargetProfile) (ir : SpecIR) :
    specializeTarget t (specializeTarget t ir) = specializeTarget t ir := by
  induction ir with
  | lit v => rfl
  | add a b iha ihb => simp [specializeTarget, iha, ihb]
  | ifArch exp tb eb iht ihe =>
      simp [specializeTarget, iht, ihe]
  | ifBackend exp tb eb iht ihe =>
      simp only [specializeTarget]
      split
      · exact iht
      · exact ihe
  | ifSched exp tb eb iht ihe =>
      simp only [specializeTarget]
      split
      · exact iht
      · exact ihe

/--
info: 'ZedVerify.TwoAxisSpecSoundness.specialize_target_idempotent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.specialize_target_idempotent

/-- Theorem 8: Two-axis specialization is idempotent. -/
theorem specialize_two_axis_idempotent (h : HostSpec) (t : TargetProfile) (ir : SpecIR) :
    specializeTwoAxis h t (specializeTwoAxis h t ir) = specializeTwoAxis h t ir := by
  unfold specializeTwoAxis
  calc specializeTarget t (specializeHost h (specializeTarget t (specializeHost h ir)))
    _ = specializeTarget t (specializeTarget t (specializeHost h (specializeHost h ir))) := by
          rw [← specialize_axes_commute]
    _ = specializeTarget t (specializeHost h (specializeHost h ir)) :=
          specialize_target_idempotent t _
    _ = specializeTarget t (specializeHost h ir) := by
          rw [specialize_host_idempotent]

/--
info: 'ZedVerify.TwoAxisSpecSoundness.specialize_two_axis_idempotent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.specialize_two_axis_idempotent

/-- Theorem 9: `specializeHost` never increases branch count. -/
theorem specialize_host_branch_le (h : HostSpec) (ir : SpecIR) :
    branchCount (specializeHost h ir) ≤ branchCount ir := by
  induction ir with
  | lit v => exact Nat.le_refl 0
  | add a b iha ihb =>
      simp only [specializeHost, branchCount]
      omega
  | ifArch exp tb eb iht ihe =>
      simp only [specializeHost, branchCount]
      split <;> omega
  | ifBackend exp tb eb iht ihe =>
      simp only [specializeHost, branchCount]
      omega
  | ifSched exp tb eb iht ihe =>
      simp only [specializeHost, branchCount]
      omega

/--
info: 'ZedVerify.TwoAxisSpecSoundness.specialize_host_branch_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.specialize_host_branch_le

/-- Theorem 10: Specialized IR evaluates identically regardless of unused target/host metadata. -/
theorem specialized_ir_target_invariant (h1 h2 : HostSpec) (t1 t2 : TargetProfile) (ir : SpecIR) :
    evalIR h2 t2 (specializeTwoAxis h1 t1 ir) = evalIR h1 t1 ir := by
  have hzero := specialize_two_axis_zero_branches h1 t1 ir
  have hinv : ∀ e, branchCount e = 0 → evalIR h2 t2 e = evalIR h1 t1 e := by
    intro e
    induction e with
    | lit v => intro _; rfl
    | add a b iha ihb =>
        intro hz
        simp only [branchCount] at hz
        simp only [evalIR, iha (by omega), ihb (by omega)]
    | ifArch _ _ _ _ _ => intro hz; simp [branchCount] at hz
    | ifBackend _ _ _ _ _ => intro hz; simp [branchCount] at hz
    | ifSched _ _ _ _ _ => intro hz; simp [branchCount] at hz
  rw [hinv _ hzero, specialize_two_axis_sound]

/--
info: 'ZedVerify.TwoAxisSpecSoundness.specialized_ir_target_invariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.specialized_ir_target_invariant

/-- Theorem 11 (Negative Control 1): Running `wasm`-specialized IR on a `native`-expecting branch diverges from `native`. -/
theorem neg_wrong_backend_spec_diverges :
    let h : HostSpec := { arch := .x86_64, simdLanes := 4 }
    let tNative : TargetProfile := { backend := .native, scheduler := .heartbeat }
    let tWasm : TargetProfile := { backend := .wasm, scheduler := .serial }
    let ir : SpecIR := .ifBackend .native (.lit 1) (.lit 2)
    evalIR h tNative (specializeTwoAxis h tWasm ir) ≠ evalIR h tNative ir := by
  decide

/--
info: 'ZedVerify.TwoAxisSpecSoundness.neg_wrong_backend_spec_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.neg_wrong_backend_spec_diverges

/-- Theorem 12 (Negative Control 2): Running `aarch64`-specialized IR on an `x86_64` branch diverges from `x86_64`. -/
theorem neg_wrong_arch_spec_diverges :
    let hX86 : HostSpec := { arch := .x86_64, simdLanes := 4 }
    let hArm : HostSpec := { arch := .aarch64, simdLanes := 4 }
    let t : TargetProfile := { backend := .native, scheduler := .serial }
    let ir : SpecIR := .ifArch .x86_64 (.lit 10) (.lit 20)
    evalIR hX86 t (specializeTwoAxis hArm t ir) ≠ evalIR hX86 t ir := by
  decide

/--
info: 'ZedVerify.TwoAxisSpecSoundness.neg_wrong_arch_spec_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.TwoAxisSpecSoundness.neg_wrong_arch_spec_diverges

end ZedVerify.TwoAxisSpecSoundness
