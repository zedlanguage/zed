/-
  Relational Equivalence (`Meets` + `PartialEquiv` => `TotalRefine` & `RelSim`)
  and Whole-Program Segment Replacement & `--cpu-tiers` Multi-Versioning Parity.
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 17 (`docs/TODO.md` §6.2).
-/
namespace ZedVerify.RelSimEquiv

/-- Observable step outcome of a deterministic state machine. -/
inductive Outcome (V : Type) where
  | running
  | halted (val : V)
  | trapped
deriving DecidableEq, Repr

/-- Deterministic small-step program over state `S` and return value `V`. -/
structure Prog (S V : Type) where
  step : S → S
  obs : S → Outcome V

/-- Fuel-bounded `n`-step execution of `p` from state `s`. -/
def runN {S V : Type} (p : Prog S V) : Nat → S → S
  | 0, s => s
  | n + 1, s => runN p n (p.step s)

/-- `p` terminates from `s` with value `v` in finitely many steps. -/
def TerminatesAt {S V : Type} (p : Prog S V) (s : S) (v : V) : Prop :=
  ∃ n : Nat, p.obs (runN p n s) = .halted v

/-- `p` never enters `.trapped` from `s` along any prefix of execution. -/
def SafeFor {S V : Type} (p : Prog S V) (s : S) : Prop :=
  ∀ n : Nat, p.obs (runN p n s) ≠ .trapped

/-- `Meets`: safety of `p₁` transfers across relation `R` to safety of `p₂`. -/
def Meets {S₁ S₂ V : Type} (R : S₁ → S₂ → Prop)
    (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → SafeFor p₁ s₁ → SafeFor p₂ s₂

/-- `PartialEquiv`: under safety of `p₁`, halting values of `p₁` and `p₂` agree bilaterally. -/
def PartialEquiv {S₁ S₂ V : Type} (R : S₁ → S₂ → Prop)
    (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → SafeFor p₁ s₁ →
    ∀ v, TerminatesAt p₁ s₁ v ↔ TerminatesAt p₂ s₂ v

/-- `TotalRefine`: `p₂` preserves safety AND exact termination equivalence on every safe `p₁` state. -/
def TotalRefine {S₁ S₂ V : Type} (R : S₁ → S₂ → Prop)
    (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → SafeFor p₁ s₁ →
    SafeFor p₂ s₂ ∧ (∀ v, TerminatesAt p₁ s₁ v ↔ TerminatesAt p₂ s₂ v)

/-- Lockstep relational simulation witness between `p₁` and `p₂`. -/
structure RelSim {S₁ S₂ V : Type} (R : S₁ → S₂ → Prop)
    (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) : Prop where
  sim_step : ∀ s₁ s₂, R s₁ s₂ → R (p₁.step s₁) (p₂.step s₂)
  sim_obs : ∀ s₁ s₂, R s₁ s₂ → p₁.obs s₁ = p₂.obs s₂

/-- A single straight-line or cut-point program segment transforming state `S`. -/
structure Segment (S : Type) where
  exec : S → S

/-- Sequential execution of a list of whole-program segments. -/
def execSegments {S : Type} : List (Segment S) → S → S
  | [], s => s
  | seg :: rest, s => execSegments rest (seg.exec s)

/-- Relational equivalence between two segments with respect to invariant `R`. -/
def SegRelEquiv {S : Type} (R : S → S → Prop) (a b : Segment S) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → R (a.exec s₁) (b.exec s₂)

/-- Pointwise relational equivalence over two equal-length segment lists. -/
inductive SegListRel {S : Type} (R : S → S → Prop) : List (Segment S) → List (Segment S) → Prop where
  | nil : SegListRel R [] []
  | cons {a b : Segment S} {as bs : List (Segment S)} :
      SegRelEquiv R a b → SegListRel R as bs → SegListRel R (a :: as) (b :: bs)

/-- Replaces the segment at 0-based index `idx` with `rep`. -/
def replaceAt {S : Type} : List (Segment S) → Nat → Segment S → List (Segment S)
  | [], _, _ => []
  | _ :: rest, 0, rep => rep :: rest
  | seg :: rest, idx + 1, rep => seg :: replaceAt rest idx rep

/-- CPU microarchitecture tiers for `--cpu-tiers=multi` dispatch. -/
inductive CpuTier where
  | baseline
  | x86V3Plus
  | x86V4Plus
  | arm64Sve2
deriving DecidableEq, Repr

/-- Multi-versioned kernel bundle dispatched by hardware `CpuTier`. -/
structure TierDispatch (In Out : Type) where
  baseFn : In → Out
  v3Fn : In → Out
  v4Fn : In → Out
  sve2Fn : In → Out

/-- Selects and evaluates the tier-specific implementation for `tier`. -/
def evalTier {In Out : Type} (d : TierDispatch In Out) (tier : CpuTier) (x : In) : Out :=
  match tier with
  | .baseline => d.baseFn x
  | .x86V3Plus => d.v3Fn x
  | .x86V4Plus => d.v4Fn x
  | .arm64Sve2 => d.sve2Fn x

/-- Theorem 1: Zero-step execution is the identity. -/
theorem runN_zero {S V : Type} (p : Prog S V) (s : S) :
    runN p 0 s = s := by
  rfl

/-- info: 'ZedVerify.RelSimEquiv.runN_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.runN_zero

/-- Theorem 2: Fuel-bounded execution is additive (`runN p (m + n) s = runN p n (runN p m s)`). -/
theorem runN_add {S V : Type} (p : Prog S V) (m n : Nat) (s : S) :
    runN p (m + n) s = runN p n (runN p m s) := by
  induction m generalizing s with
  | zero => simp [runN]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (p.step s)

/-- info: 'ZedVerify.RelSimEquiv.runN_add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.runN_add

/-- Theorem 3: `Meets` + `PartialEquiv` implies `TotalRefine`. -/
theorem meets_and_partial_equiv_implies_total_refine {S₁ S₂ V : Type}
    (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V)
    (hMeets : Meets R p₁ p₂) (hPart : PartialEquiv R p₁ p₂) :
    TotalRefine R p₁ p₂ := by
  intro s₁ s₂ hR hSafe
  exact ⟨hMeets s₁ s₂ hR hSafe, hPart s₁ s₂ hR hSafe⟩

/--
info: 'ZedVerify.RelSimEquiv.meets_and_partial_equiv_implies_total_refine' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.meets_and_partial_equiv_implies_total_refine

/-- Theorem 4: `TotalRefine` is reflexive under `Eq`. -/
theorem total_refine_refl {S V : Type} (p : Prog S V) :
    TotalRefine Eq p p := by
  intro s₁ s₂ hEq hSafe
  subst hEq
  exact ⟨hSafe, fun _ => Iff.rfl⟩

/-- info: 'ZedVerify.RelSimEquiv.total_refine_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.total_refine_refl

/-- Theorem 5: `TotalRefine` composes transitively across relational composition. -/
theorem total_refine_trans {S₁ S₂ S₃ V : Type}
    (R₁ : S₁ → S₂ → Prop) (R₂ : S₂ → S₃ → Prop)
    (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) (p₃ : Prog S₃ V)
    (h12 : TotalRefine R₁ p₁ p₂) (h23 : TotalRefine R₂ p₂ p₃) :
    TotalRefine (fun s₁ s₃ => ∃ s₂, R₁ s₁ s₂ ∧ R₂ s₂ s₃) p₁ p₃ := by
  intro s₁ s₃ ⟨s₂, hR1, hR2⟩ hSafe1
  have ⟨hSafe2, hTerm12⟩ := h12 s₁ s₂ hR1 hSafe1
  have ⟨hSafe3, hTerm23⟩ := h23 s₂ s₃ hR2 hSafe2
  exact ⟨hSafe3, fun v => (hTerm12 v).trans (hTerm23 v)⟩

/-- info: 'ZedVerify.RelSimEquiv.total_refine_trans' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.total_refine_trans

/-- Theorem 6: `RelSim` preserves relation `R` across arbitrary `n` steps. -/
theorem relsim_runN {S₁ S₂ V : Type}
    (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V)
    (hSim : RelSim R p₁ p₂) (n : Nat) :
    ∀ s₁ s₂, R s₁ s₂ → R (runN p₁ n s₁) (runN p₂ n s₂) := by
  induction n with
  | zero => intro _ _ hR; exact hR
  | succ k ih =>
    intro s₁ s₂ hR
    exact ih (p₁.step s₁) (p₂.step s₂) (hSim.sim_step s₁ s₂ hR)

/-- info: 'ZedVerify.RelSimEquiv.relsim_runN' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.relsim_runN

/-- Theorem 7: `RelSim` implies `Meets` (safety preservation). -/
theorem relsim_implies_meets {S₁ S₂ V : Type}
    (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V)
    (hSim : RelSim R p₁ p₂) :
    Meets R p₁ p₂ := by
  intro s₁ s₂ hR hSafe n
  have hRn := relsim_runN R p₁ p₂ hSim n s₁ s₂ hR
  rw [← hSim.sim_obs _ _ hRn]
  exact hSafe n

/-- info: 'ZedVerify.RelSimEquiv.relsim_implies_meets' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.relsim_implies_meets

/-- Theorem 8: `RelSim` implies `PartialEquiv` and `TotalRefine`. -/
theorem relsim_implies_total_refine {S₁ S₂ V : Type}
    (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V)
    (hSim : RelSim R p₁ p₂) :
    TotalRefine R p₁ p₂ := by
  apply meets_and_partial_equiv_implies_total_refine R p₁ p₂ (relsim_implies_meets R p₁ p₂ hSim)
  intro s₁ s₂ hR _ v
  constructor
  · intro ⟨n, hn⟩
    have hRn := relsim_runN R p₁ p₂ hSim n s₁ s₂ hR
    exact ⟨n, (hSim.sim_obs _ _ hRn).symm.trans hn⟩
  · intro ⟨n, hn⟩
    have hRn := relsim_runN R p₁ p₂ hSim n s₁ s₂ hR
    exact ⟨n, (hSim.sim_obs _ _ hRn).trans hn⟩

/-- info: 'ZedVerify.RelSimEquiv.relsim_implies_total_refine' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.relsim_implies_total_refine

/-- Theorem 9: Segment relational equivalence composes across sequential segments. -/
theorem seg_rel_equiv_compose {S : Type} (R : S → S → Prop)
    (a₁ b₁ a₂ b₂ : Segment S)
    (h1 : SegRelEquiv R a₁ b₁) (h2 : SegRelEquiv R a₂ b₂) :
    SegRelEquiv R ⟨fun s => a₂.exec (a₁.exec s)⟩ ⟨fun s => b₂.exec (b₁.exec s)⟩ := by
  intro s₁ s₂ hR
  exact h2 _ _ (h1 s₁ s₂ hR)

/-- info: 'ZedVerify.RelSimEquiv.seg_rel_equiv_compose' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.seg_rel_equiv_compose

/-- Theorem 10: A list of self-`SegRelEquiv` segments preserves `R` end-to-end. -/
theorem execSegments_self_preserves {S : Type} (R : S → S → Prop)
    (segs : List (Segment S)) (hAll : ∀ seg ∈ segs, SegRelEquiv R seg seg) :
    ∀ s₁ s₂, R s₁ s₂ → R (execSegments segs s₁) (execSegments segs s₂) := by
  induction segs with
  | nil => intro _ _ hR; exact hR
  | cons hd tl ih =>
    intro s₁ s₂ hR
    have hMid := hAll hd List.mem_cons_self s₁ s₂ hR
    exact ih (fun seg hM => hAll seg (List.mem_cons_of_mem hd hM)) _ _ hMid

/-- info: 'ZedVerify.RelSimEquiv.execSegments_self_preserves' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.execSegments_self_preserves

/-- Theorem 11: Whole-program single-segment replacement preserves `R` when every untouched segment
    preserves `R` and the replacement segment is `SegRelEquiv R` to the original at `idx`. -/
theorem whole_program_segment_replacement {S : Type} (R : S → S → Prop)
    (segs : List (Segment S)) (idx : Nat) (rep : Segment S)
    (hAll : ∀ seg ∈ segs, SegRelEquiv R seg seg)
    (hRep : ∀ orig, segs[idx]? = some orig → SegRelEquiv R orig rep) :
    ∀ s₁ s₂, R s₁ s₂ →
      R (execSegments segs s₁) (execSegments (replaceAt segs idx rep) s₂) := by
  induction segs generalizing idx with
  | nil => intro _ _ hR; exact hR
  | cons hd tl ih =>
    cases idx with
    | zero =>
      intro s₁ s₂ hR
      have hMid : R (hd.exec s₁) (rep.exec s₂) := hRep hd rfl s₁ s₂ hR
      exact execSegments_self_preserves R tl
        (fun seg hM => hAll seg (List.mem_cons_of_mem hd hM)) _ _ hMid
    | succ k =>
      intro s₁ s₂ hR
      have hMid : R (hd.exec s₁) (hd.exec s₂) := hAll hd List.mem_cons_self s₁ s₂ hR
      exact ih k
        (fun seg hM => hAll seg (List.mem_cons_of_mem hd hM))
        (fun orig hGet => hRep orig hGet)
        (hd.exec s₁) (hd.exec s₂) hMid

/-- info: 'ZedVerify.RelSimEquiv.whole_program_segment_replacement' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.whole_program_segment_replacement

/-- Theorem 12: Pointwise `SegListRel R` over two segment lists preserves `R` end-to-end
    (certifying pure-Zed backend vs Cranelift whole-program parity). -/
theorem whole_program_list_relsim {S : Type} (R : S → S → Prop)
    (p₁ p₂ : List (Segment S)) (hPair : SegListRel R p₁ p₂) :
    ∀ s₁ s₂, R s₁ s₂ → R (execSegments p₁ s₁) (execSegments p₂ s₂) := by
  induction hPair with
  | nil => intro _ _ hR; exact hR
  | cons hSeg _ ih =>
    intro s₁ s₂ hR
    exact ih _ _ (hSeg s₁ s₂ hR)

/-- info: 'ZedVerify.RelSimEquiv.whole_program_list_relsim' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.whole_program_list_relsim

/-- Theorem 13: `--cpu-tiers` multi-versioning dispatch returns the exact baseline result for every
    `CpuTier` when each specialized tier refines `baseFn`. -/
theorem cpu_tiers_multi_version_equiv {In Out : Type} (d : TierDispatch In Out)
    (hv3 : ∀ x, d.v3Fn x = d.baseFn x)
    (hv4 : ∀ x, d.v4Fn x = d.baseFn x)
    (hsve : ∀ x, d.sve2Fn x = d.baseFn x)
    (tier : CpuTier) (x : In) :
    evalTier d tier x = d.baseFn x := by
  cases tier with
  | baseline => rfl
  | x86V3Plus => exact hv3 x
  | x86V4Plus => exact hv4 x
  | arm64Sve2 => exact hsve x

/-- info: 'ZedVerify.RelSimEquiv.cpu_tiers_multi_version_equiv' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.cpu_tiers_multi_version_equiv

/-- Theorem 14 (Negative Control 1): `PartialEquiv` without `Meets` fails `TotalRefine` because a
    trapping target breaks `SafeFor`. -/
theorem neg_missing_meets_fails_total_refine :
    let pSafe : Prog Nat Nat := ⟨fun n => n, fun _ => .running⟩
    let pTrap : Prog Nat Nat := ⟨fun n => n, fun _ => .trapped⟩
    PartialEquiv Eq pSafe pTrap ∧ ¬ TotalRefine Eq pSafe pTrap := by
  constructor
  · intro s₁ s₂ _ _ v
    constructor
    · intro ⟨n, hn⟩; cases n <;> simp at hn
    · intro ⟨n, hn⟩; cases n <;> simp at hn
  · intro hTot
    have hSafe : SafeFor (⟨fun n => n, fun _ => .running⟩ : Prog Nat Nat) 0 := by
      intro n
      cases n <;> simp
    have hTrapSafe := (hTot 0 0 rfl hSafe).1 0
    exact hTrapSafe rfl

/-- info: 'ZedVerify.RelSimEquiv.neg_missing_meets_fails_total_refine' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.neg_missing_meets_fails_total_refine

/-- Theorem 15 (Negative Control 2): Replacing one segment with a non-equivalent segment breaks
    whole-program output equivalence. -/
theorem neg_unverified_segment_breaks_whole_prog :
    let orig : List (Segment Nat) := [⟨fun x => x + 1⟩, ⟨fun x => x * 2⟩]
    let broken := replaceAt orig 1 ⟨fun x => x * 3⟩
    execSegments orig 5 ≠ execSegments broken 5 := by
  decide

/-- info: 'ZedVerify.RelSimEquiv.neg_unverified_segment_breaks_whole_prog' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.neg_unverified_segment_breaks_whole_prog

/-- Theorem 16 (Negative Control 3): A buggy `x86V4Plus` tier diverges from `baseline`. -/
theorem neg_divergent_cpu_tier_fails_multiversion :
    let d : TierDispatch Nat Nat := ⟨fun x => x + 1, fun x => x + 1, fun x => x + 2, fun x => x + 1⟩
    evalTier d .x86V4Plus 10 ≠ evalTier d .baseline 10 := by
  decide

/-- info: 'ZedVerify.RelSimEquiv.neg_divergent_cpu_tier_fails_multiversion' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.RelSimEquiv.neg_divergent_cpu_tier_fails_multiversion

end ZedVerify.RelSimEquiv
