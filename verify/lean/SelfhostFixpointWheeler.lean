/-
  Wave 11 — Hermetic `stage1 -> stage2 == stage3` Bootstrap Fixpoint Determinism
  & Wheeler Diverse Double-Compiling (DDC) Compiler-Trust Soundness
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.SelfhostFixpointWheeler

/-- Abstract hermetic compilation model (`Source`, `Binary`, deterministic `compile`). -/
structure CompilerModel where
  Source  : Type
  Binary  : Type
  compile : Binary → Source → Binary

/-- Iterated self-hosting bootstrap stage `k` starting from seed compiler `seed` on source `src`. -/
def stage (M : CompilerModel) (seed : M.Binary) (src : M.Source) : Nat → M.Binary
  | 0 => seed
  | k + 1 => M.compile (stage M seed src k) src

/-- Semantic faithfulness predicate: binary `b` compiles every source identically to spec `spec`. -/
def faithful (M : CompilerModel) (spec : M.Source → M.Binary) (b : M.Binary) : Prop :=
  ∀ s : M.Source, M.compile b s = spec s

/-- Wheeler Diverse Double-Compiling (DDC) double-compile artifact:
    compile compiler source `src` with `c`, then compile `src` again with that result. -/
def ddcStage2 (M : CompilerModel) (c : M.Binary) (src : M.Source) : M.Binary :=
  M.compile (M.compile c src) src

/-- Concrete 2-compiler model for negative controls (`clean = 0`, `trojan = 1`). -/
def trojanCompile (c : Nat) (s : Nat) : Nat :=
  if c = 1 ∧ s = 1 then 1 else 0

abbrev trojanModel : CompilerModel :=
  { Source := Nat, Binary := Nat, compile := trojanCompile }

/-- Non-deterministic build model parameterized by timestamp `ts` (negative control). -/
def stampedCompile (ts : Nat) (c : Nat) (s : Nat) : Nat :=
  c + s + ts

/-- Theorem 1: Hermetic compilation is deterministic (`compile b s = compile b s`). -/
theorem hermetic_compile_deterministic (M : CompilerModel) (b : M.Binary) (s : M.Source) :
    M.compile b s = M.compile b s :=
  rfl

/--
info: 'ZedVerify.SelfhostFixpointWheeler.hermetic_compile_deterministic' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.hermetic_compile_deterministic

/-- Theorem 2: Fixpoint stability: if `stage 2 = stage 3`, then `stage (k + 2) = stage 2`. -/
theorem bootstrap_fixpoint_all_stages (M : CompilerModel) (seed : M.Binary) (src : M.Source)
    (hfix : stage M seed src 2 = stage M seed src 3) (k : Nat) :
    stage M seed src (k + 2) = stage M seed src 2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      show M.compile (stage M seed src (m + 2)) src = stage M seed src 2
      rw [ih]
      exact hfix.symm

/--
info: 'ZedVerify.SelfhostFixpointWheeler.bootstrap_fixpoint_all_stages' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.bootstrap_fixpoint_all_stages

/-- Theorem 3: Stronger 1-step fixpoint: if `stage 1 = stage 2`, then `stage 2 = stage 3`. -/
theorem bootstrap_stage1_eq_stage2_implies_stage3 (M : CompilerModel) (seed : M.Binary) (src : M.Source)
    (h12 : stage M seed src 1 = stage M seed src 2) :
    stage M seed src 2 = stage M seed src 3 := by
  show stage M seed src 2 = M.compile (stage M seed src 2) src
  rw [← h12]
  exact h12

/--
info: 'ZedVerify.SelfhostFixpointWheeler.bootstrap_stage1_eq_stage2_implies_stage3' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.bootstrap_stage1_eq_stage2_implies_stage3

/-- Theorem 4: Equal `stage 2` binaries from two different seeds produce bit-identical `stage 3`. -/
theorem bootstrap_confluence_from_stage2 (M : CompilerModel) (seed1 seed2 : M.Binary) (src : M.Source)
    (heq : stage M seed1 src 2 = stage M seed2 src 2) :
    stage M seed1 src 3 = stage M seed2 src 3 := by
  show M.compile (stage M seed1 src 2) src = M.compile (stage M seed2 src 2) src
  rw [heq]

/--
info: 'ZedVerify.SelfhostFixpointWheeler.bootstrap_confluence_from_stage2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.bootstrap_confluence_from_stage2

/-- Theorem 5: Wheeler DDC — trusted compiler `T` faithfully compiling `src` produces `spec src`. -/
theorem wheeler_ddc_trusted_stage1 (M : CompilerModel) (spec : M.Source → M.Binary)
    (T : M.Binary) (src : M.Source) (hT : faithful M spec T) :
    M.compile T src = spec src :=
  hT src

/--
info: 'ZedVerify.SelfhostFixpointWheeler.wheeler_ddc_trusted_stage1' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.wheeler_ddc_trusted_stage1

/-- Theorem 6: Wheeler DDC — if `stage1(T)` is faithful to `spec`, then `ddcStage2 T src = spec src`. -/
theorem wheeler_ddc_trusted_stage2 (M : CompilerModel) (spec : M.Source → M.Binary)
    (T : M.Binary) (src : M.Source)
    (hT1 : faithful M spec (M.compile T src)) :
    ddcStage2 M T src = spec src :=
  hT1 src

/--
info: 'ZedVerify.SelfhostFixpointWheeler.wheeler_ddc_trusted_stage2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.wheeler_ddc_trusted_stage2

/-- Theorem 7: Wheeler DDC Main Soundness Theorem — if `ddcStage2 C src = ddcStage2 T src` and
    `ddcStage2 T src` equals the clean self-compiled binary `spec src`, then `stage2(C) = spec src`. -/
theorem wheeler_ddc_soundness (M : CompilerModel) (spec : M.Source → M.Binary)
    (T C : M.Binary) (src : M.Source)
    (hT1 : faithful M spec (M.compile T src))
    (hddc : ddcStage2 M C src = ddcStage2 M T src) :
    ddcStage2 M C src = spec src := by
  rw [hddc]
  exact hT1 src

/--
info: 'ZedVerify.SelfhostFixpointWheeler.wheeler_ddc_soundness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.wheeler_ddc_soundness

/-- Theorem 8: Wheeler DDC — faithful `compile` for `spec src` makes `stage2(C)` faithful. -/
theorem wheeler_ddc_yields_faithful_stage2 (M : CompilerModel) (spec : M.Source → M.Binary)
    (T C : M.Binary) (src : M.Source)
    (hSpecFaithful : faithful M spec (spec src))
    (hT1 : faithful M spec (M.compile T src))
    (hddc : ddcStage2 M C src = ddcStage2 M T src) :
    faithful M spec (ddcStage2 M C src) := by
  rw [wheeler_ddc_soundness M spec T C src hT1 hddc]
  exact hSpecFaithful

/--
info: 'ZedVerify.SelfhostFixpointWheeler.wheeler_ddc_yields_faithful_stage2' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.wheeler_ddc_yields_faithful_stage2

/-- Theorem 9: Wheeler DDC — `stage2(C) == stage3(C)` holds automatically once `ddcStage2 C src = spec src`
    and `spec src` is faithful. -/
theorem wheeler_ddc_implies_fixpoint (M : CompilerModel) (spec : M.Source → M.Binary)
    (T C : M.Binary) (src : M.Source)
    (hSpecFaithful : faithful M spec (spec src))
    (hT1 : faithful M spec (M.compile T src))
    (hddc : ddcStage2 M C src = ddcStage2 M T src) :
    stage M C src 2 = stage M C src 3 := by
  have h2 : stage M C src 2 = spec src := wheeler_ddc_soundness M spec T C src hT1 hddc
  show stage M C src 2 = M.compile (stage M C src 2) src
  rw [h2, hSpecFaithful src]

/--
info: 'ZedVerify.SelfhostFixpointWheeler.wheeler_ddc_implies_fixpoint' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.wheeler_ddc_implies_fixpoint

/-- Theorem 10: Two faithful compilers always produce bit-identical binaries on every source. -/
theorem faithful_compilers_agree (M : CompilerModel) (spec : M.Source → M.Binary)
    (c1 c2 : M.Binary) (h1 : faithful M spec c1) (h2 : faithful M spec c2) (s : M.Source) :
    M.compile c1 s = M.compile c2 s := by
  rw [h1 s, h2 s]

/--
info: 'ZedVerify.SelfhostFixpointWheeler.faithful_compilers_agree' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.faithful_compilers_agree

/-- Theorem 11 (Negative Control 1): Thompson trusting-trust Trojan (`C = 1`) self-reproduces
    (`stage2 = stage3 = 1`), yet Wheeler DDC against clean `T = 0` catches it (`1 ≠ 0`). -/
theorem neg_wheeler_ddc_catches_trojan :
    stage trojanModel 1 1 2 = stage trojanModel 1 1 3 ∧
    ddcStage2 trojanModel 1 1 ≠ ddcStage2 trojanModel 0 1 := by
  decide

/--
info: 'ZedVerify.SelfhostFixpointWheeler.neg_wheeler_ddc_catches_trojan' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.neg_wheeler_ddc_catches_trojan

/-- Theorem 12 (Negative Control 2): Non-hermetic timestamp injection breaks determinism (`ts1 ≠ ts2`). -/
theorem neg_non_hermetic_timestamp_breaks_determinism :
    stampedCompile 100 1 1 ≠ stampedCompile 101 1 1 := by
  decide

/--
info: 'ZedVerify.SelfhostFixpointWheeler.neg_non_hermetic_timestamp_breaks_determinism' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SelfhostFixpointWheeler.neg_non_hermetic_timestamp_breaks_determinism

end ZedVerify.SelfhostFixpointWheeler
