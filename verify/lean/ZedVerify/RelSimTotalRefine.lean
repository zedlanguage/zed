/-
  Zero-Trust Lean 4 Proofs (§6.2):
  (1) Relational Equivalence: `Meets` + `PartialEquiv` => `TotalRefine` & `RelSim`
  (2) Compositional `RelSim` Transitivity & Segment-by-Segment Whole-Program Replacement
  (3) Cut-Point Affine / Degree-2 Loop Invariant Preservation (`rowMajor` / `mulLe`)
  (4) `--cpu-tiers` Multi-Versioning & `LivePatchEngine` Hot-Swap Equivalence
  (5) Fail-Closed Negative Controls
  Zero-trust Lean 4 proofs for ZedPL/zedc (`--trust=0 -DwarningAsError=true`).
-/
namespace ZedVerify.RelSimTotalRefine
/-! ## 1. Relational Machine Semantics: `Meets`, `PartialEquiv`, `TotalRefine`, `RelSim` -/
inductive Outcome (V : Type) where
  | running | halted (val : V) | trapped
deriving DecidableEq, Repr

structure Prog (S V : Type) where
  step : S → S
  obs : S → Outcome V

def runN {S V : Type} (p : Prog S V) : Nat → S → S
  | 0, s => s
  | n + 1, s => runN p n (p.step s)

def TerminatesAt {S V : Type} (p : Prog S V) (s : S) (v : V) : Prop :=
  ∃ n : Nat, p.obs (runN p n s) = .halted v

def SafeFor {S V : Type} (p : Prog S V) (s : S) : Prop :=
  ∀ n : Nat, p.obs (runN p n s) ≠ .trapped

def relComp {S₁ S₂ S₃ : Type} (R₁ : S₁ → S₂ → Prop) (R₂ : S₂ → S₃ → Prop) :
    S₁ → S₃ → Prop := fun s₁ s₃ => ∃ s₂, R₁ s₁ s₂ ∧ R₂ s₂ s₃

def Meets {S₁ S₂ V : Type} (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → SafeFor p₁ s₁ → SafeFor p₂ s₂

def PartialEquiv {S₁ S₂ V : Type} (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → SafeFor p₁ s₁ → ∀ v, TerminatesAt p₁ s₁ v ↔ TerminatesAt p₂ s₂ v

def TotalRefine {S₁ S₂ V : Type} (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → SafeFor p₁ s₁ →
    SafeFor p₂ s₂ ∧ (∀ v, TerminatesAt p₁ s₁ v ↔ TerminatesAt p₂ s₂ v)

structure RelSim {S₁ S₂ V : Type} (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) : Prop where
  sim_step : ∀ s₁ s₂, R s₁ s₂ → R (p₁.step s₁) (p₂.step s₂)
  sim_obs : ∀ s₁ s₂, R s₁ s₂ → p₁.obs s₁ = p₂.obs s₂

theorem runN_zero {S V : Type} (p : Prog S V) (s : S) : runN p 0 s = s := rfl
/-- info: 'ZedVerify.RelSimTotalRefine.runN_zero' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.runN_zero
theorem runN_add {S V : Type} (p : Prog S V) (m n : Nat) (s : S) :
    runN p (m + n) s = runN p n (runN p m s) := by
  induction m generalizing s with
  | zero => simp [runN]
  | succ k ih => rw [Nat.succ_add]; exact ih (p.step s)
/-- info: 'ZedVerify.RelSimTotalRefine.runN_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.runN_add
theorem meets_and_partial_equiv_implies_total_refine {S₁ S₂ V : Type}
    (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V)
    (hMeets : Meets R p₁ p₂) (hPart : PartialEquiv R p₁ p₂) : TotalRefine R p₁ p₂ :=
  fun s₁ s₂ hR hSafe => ⟨hMeets s₁ s₂ hR hSafe, hPart s₁ s₂ hR hSafe⟩
/--
info: 'ZedVerify.RelSimTotalRefine.meets_and_partial_equiv_implies_total_refine' does not depend on any axioms
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.meets_and_partial_equiv_implies_total_refine
theorem total_refine_refl {S V : Type} (p : Prog S V) : TotalRefine Eq p p := by
  intro s₁ s₂ hEq hSafe; subst hEq; exact ⟨hSafe, fun _ => Iff.rfl⟩
/-- info: 'ZedVerify.RelSimTotalRefine.total_refine_refl' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.total_refine_refl
theorem total_refine_trans {S₁ S₂ S₃ V : Type}
    (R₁ : S₁ → S₂ → Prop) (R₂ : S₂ → S₃ → Prop)
    (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) (p₃ : Prog S₃ V)
    (h12 : TotalRefine R₁ p₁ p₂) (h23 : TotalRefine R₂ p₂ p₃) :
    TotalRefine (relComp R₁ R₂) p₁ p₃ := by
  intro s₁ s₃ ⟨s₂, hR1, hR2⟩ hSafe1
  have ⟨hSafe2, hTerm12⟩ := h12 s₁ s₂ hR1 hSafe1
  have ⟨hSafe3, hTerm23⟩ := h23 s₂ s₃ hR2 hSafe2
  exact ⟨hSafe3, fun v => (hTerm12 v).trans (hTerm23 v)⟩
/-- info: 'ZedVerify.RelSimTotalRefine.total_refine_trans' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.total_refine_trans
theorem relsim_refl {S V : Type} (p : Prog S V) : RelSim Eq p p :=
  ⟨fun _ _ h => h ▸ rfl, fun _ _ h => h ▸ rfl⟩
/-- info: 'ZedVerify.RelSimTotalRefine.relsim_refl' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.relsim_refl
theorem relsim_symm {S₁ S₂ V : Type} (R : S₁ → S₂ → Prop)
    (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) (h : RelSim R p₁ p₂) :
    RelSim (fun s₂ s₁ => R s₁ s₂) p₂ p₁ :=
  ⟨fun s₂ s₁ hR => h.sim_step s₁ s₂ hR, fun s₂ s₁ hR => (h.sim_obs s₁ s₂ hR).symm⟩
/-- info: 'ZedVerify.RelSimTotalRefine.relsim_symm' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.relsim_symm
theorem relsim_trans {S₁ S₂ S₃ V : Type}
    (R₁ : S₁ → S₂ → Prop) (R₂ : S₂ → S₃ → Prop)
    (p₁ : Prog S₁ V) (p₂ : Prog S₂ V) (p₃ : Prog S₃ V)
    (h12 : RelSim R₁ p₁ p₂) (h23 : RelSim R₂ p₂ p₃) :
    RelSim (relComp R₁ R₂) p₁ p₃ :=
  ⟨fun _ _ ⟨s₂, h1, h2⟩ => ⟨p₂.step s₂, h12.sim_step _ _ h1, h23.sim_step _ _ h2⟩,
   fun _ _ ⟨_, h1, h2⟩ => (h12.sim_obs _ _ h1).trans (h23.sim_obs _ _ h2)⟩
/-- info: 'ZedVerify.RelSimTotalRefine.relsim_trans' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.relsim_trans
theorem relsim_runN {S₁ S₂ V : Type}
    (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V)
    (hSim : RelSim R p₁ p₂) (n : Nat) :
    ∀ s₁ s₂, R s₁ s₂ → R (runN p₁ n s₁) (runN p₂ n s₂) := by
  induction n with
  | zero => intro _ _ hR; exact hR
  | succ k ih => intro s₁ s₂ hR; exact ih _ _ (hSim.sim_step s₁ s₂ hR)
/-- info: 'ZedVerify.RelSimTotalRefine.relsim_runN' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.relsim_runN
theorem relsim_implies_meets {S₁ S₂ V : Type}
    (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V)
    (hSim : RelSim R p₁ p₂) : Meets R p₁ p₂ := by
  intro s₁ s₂ hR hSafe n
  rw [← hSim.sim_obs _ _ (relsim_runN R p₁ p₂ hSim n s₁ s₂ hR)]
  exact hSafe n
/-- info: 'ZedVerify.RelSimTotalRefine.relsim_implies_meets' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.relsim_implies_meets
theorem relsim_implies_partial_equiv {S₁ S₂ V : Type}
    (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V)
    (hSim : RelSim R p₁ p₂) : PartialEquiv R p₁ p₂ := by
  intro s₁ s₂ hR _ v
  constructor
  · intro ⟨n, hn⟩
    exact ⟨n, (hSim.sim_obs _ _ (relsim_runN R p₁ p₂ hSim n s₁ s₂ hR)).symm.trans hn⟩
  · intro ⟨n, hn⟩
    exact ⟨n, (hSim.sim_obs _ _ (relsim_runN R p₁ p₂ hSim n s₁ s₂ hR)).trans hn⟩
/-- info: 'ZedVerify.RelSimTotalRefine.relsim_implies_partial_equiv' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.relsim_implies_partial_equiv
theorem relsim_implies_total_refine {S₁ S₂ V : Type}
    (R : S₁ → S₂ → Prop) (p₁ : Prog S₁ V) (p₂ : Prog S₂ V)
    (hSim : RelSim R p₁ p₂) : TotalRefine R p₁ p₂ :=
  meets_and_partial_equiv_implies_total_refine R p₁ p₂
    (relsim_implies_meets R p₁ p₂ hSim) (relsim_implies_partial_equiv R p₁ p₂ hSim)
/-- info: 'ZedVerify.RelSimTotalRefine.relsim_implies_total_refine' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.relsim_implies_total_refine
/-! ## 2. Segment-by-Segment Whole-Program Replacement & Dead-Register Masking -/
structure Segment (S : Type) where
  exec : S → S

def execSegments {S : Type} : List (Segment S) → S → S
  | [], s => s
  | seg :: rest, s => execSegments rest (seg.exec s)

def SegRelEquiv {S : Type} (R : S → S → Prop) (a b : Segment S) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → R (a.exec s₁) (b.exec s₂)

inductive SegListRel {S : Type} (R : S → S → Prop) :
    List (Segment S) → List (Segment S) → Prop where
  | nil : SegListRel R [] []
  | cons {a b : Segment S} {as bs : List (Segment S)} :
      SegRelEquiv R a b → SegListRel R as bs → SegListRel R (a :: as) (b :: bs)

def replaceAt {S : Type} : List (Segment S) → Nat → Segment S → List (Segment S)
  | [], _, _ => []
  | _ :: rest, 0, rep => rep :: rest
  | seg :: rest, idx + 1, rep => seg :: replaceAt rest idx rep

def LiveMaskEq (live : Nat → Bool) (r₁ r₂ : Nat → Int) : Prop :=
  ∀ idx, live idx = true → r₁ idx = r₂ idx

theorem execSegments_append {S : Type} (xs ys : List (Segment S)) (s : S) :
    execSegments (xs ++ ys) s = execSegments ys (execSegments xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons hd tl ih => exact ih (hd.exec s)
/-- info: 'ZedVerify.RelSimTotalRefine.execSegments_append' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.execSegments_append
theorem seg_rel_equiv_compose {S : Type} (R : S → S → Prop)
    (a₁ b₁ a₂ b₂ : Segment S) (h1 : SegRelEquiv R a₁ b₁) (h2 : SegRelEquiv R a₂ b₂) :
    SegRelEquiv R ⟨fun s => a₂.exec (a₁.exec s)⟩ ⟨fun s => b₂.exec (b₁.exec s)⟩ :=
  fun s₁ s₂ hR => h2 _ _ (h1 s₁ s₂ hR)
/-- info: 'ZedVerify.RelSimTotalRefine.seg_rel_equiv_compose' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.seg_rel_equiv_compose
theorem execSegments_self_preserves {S : Type} (R : S → S → Prop)
    (segs : List (Segment S)) (hAll : ∀ seg ∈ segs, SegRelEquiv R seg seg) :
    ∀ s₁ s₂, R s₁ s₂ → R (execSegments segs s₁) (execSegments segs s₂) := by
  induction segs with
  | nil => intro _ _ hR; exact hR
  | cons hd tl ih =>
    intro s₁ s₂ hR
    exact ih (fun seg hM => hAll seg (List.mem_cons_of_mem hd hM)) _ _
      (hAll hd List.mem_cons_self s₁ s₂ hR)
/-- info: 'ZedVerify.RelSimTotalRefine.execSegments_self_preserves' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.execSegments_self_preserves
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
      exact execSegments_self_preserves R tl
        (fun seg hM => hAll seg (List.mem_cons_of_mem hd hM)) _ _ (hRep hd rfl s₁ s₂ hR)
    | succ k =>
      intro s₁ s₂ hR
      exact ih k (fun seg hM => hAll seg (List.mem_cons_of_mem hd hM))
        (fun orig hGet => hRep orig hGet) _ _ (hAll hd List.mem_cons_self s₁ s₂ hR)
/--
info: 'ZedVerify.RelSimTotalRefine.whole_program_segment_replacement' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.whole_program_segment_replacement
theorem whole_program_list_relsim {S : Type} (R : S → S → Prop)
    (p₁ p₂ : List (Segment S)) (hPair : SegListRel R p₁ p₂) :
    ∀ s₁ s₂, R s₁ s₂ → R (execSegments p₁ s₁) (execSegments p₂ s₂) := by
  induction hPair with
  | nil => intro _ _ hR; exact hR
  | cons hSeg _ ih => intro s₁ s₂ hR; exact ih _ _ (hSeg s₁ s₂ hR)
/-- info: 'ZedVerify.RelSimTotalRefine.whole_program_list_relsim' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.whole_program_list_relsim
theorem dead_reg_write_preserves_live_mask (live : Nat → Bool) (deadReg : Nat) (val : Int)
    (hDead : live deadReg = false) :
    SegRelEquiv (LiveMaskEq live) ⟨fun r => r⟩
      ⟨fun r k => if k == deadReg then val else r k⟩ := by
  intro r₁ r₂ hEq idx hLive
  have hNe : (idx == deadReg) = false := by
    cases h : (idx == deadReg) with
    | false => rfl
    | true => have hIdx : idx = deadReg := beq_iff_eq.mp h; subst hIdx; rw [hDead] at hLive; cases hLive
  simp [hNe, hEq idx hLive]
/--
info: 'ZedVerify.RelSimTotalRefine.dead_reg_write_preserves_live_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.dead_reg_write_preserves_live_mask
/-! ## 3. Cut-Point Affine / Degree-2 Loop Invariants (`rowMajor` / `mulLe`) -/
def rowMajor (i j cols : Nat) : Nat := i * cols + j

structure CutLoopState where
  i : Nat
  j : Nat
  rows : Nat
  cols : Nat
  lin : Nat
deriving DecidableEq, Repr

def CutInv (s : CutLoopState) : Prop :=
  s.i ≤ s.rows ∧ s.j ≤ s.cols ∧ s.lin = rowMajor s.i s.j s.cols

def cutLoopStep (s : CutLoopState) : CutLoopState :=
  if s.i < s.rows then
    if s.j + 1 < s.cols then { s with j := s.j + 1, lin := s.lin + 1 }
    else if s.j < s.cols then { s with i := s.i + 1, j := 0, lin := s.lin + 1 }
    else s
  else s

theorem mulLe {a b c d : Nat} (hac : a ≤ c) (hbd : b ≤ d) : a * b ≤ c * d :=
  Nat.mul_le_mul hac hbd
/-- info: 'ZedVerify.RelSimTotalRefine.mulLe' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.mulLe
theorem rowMajor_lt {i j rows cols : Nat} (hi : i < rows) (hj : j < cols) :
    rowMajor i j cols < rows * cols := by
  unfold rowMajor
  have h1 : i * cols + j < i * cols + cols := Nat.add_lt_add_left hj (i * cols)
  have h2 : i * cols + cols = (i + 1) * cols := (Nat.succ_mul i cols).symm
  have h3 : (i + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hi
  omega
/-- info: 'ZedVerify.RelSimTotalRefine.rowMajor_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.rowMajor_lt
theorem rowMajor_inj {i₁ j₁ i₂ j₂ cols : Nat}
    (hj₁ : j₁ < cols) (hj₂ : j₂ < cols)
    (heq : rowMajor i₁ j₁ cols = rowMajor i₂ j₂ cols) : i₁ = i₂ ∧ j₁ = j₂ := by
  unfold rowMajor at heq
  rw [Nat.mul_comm i₁ cols, Nat.mul_comm i₂ cols] at heq
  have hDiv : (cols * i₁ + j₁) / cols = (cols * i₂ + j₂) / cols := congrArg (· / cols) heq
  have hMod : (cols * i₁ + j₁) % cols = (cols * i₂ + j₂) % cols := congrArg (· % cols) heq
  have hc : 0 < cols := Nat.lt_of_le_of_lt (Nat.zero_le j₁) hj₁
  rw [Nat.mul_add_div hc, Nat.mul_add_div hc, Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂] at hDiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hMod
  omega
/-- info: 'ZedVerify.RelSimTotalRefine.rowMajor_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.rowMajor_inj
theorem cut_inv_init (rows cols : Nat) :
    CutInv { i := 0, j := 0, rows := rows, cols := cols, lin := 0 } := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩; simp [rowMajor]
/-- info: 'ZedVerify.RelSimTotalRefine.cut_inv_init' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.cut_inv_init
theorem cut_inv_step (s : CutLoopState) (h : CutInv s) : CutInv (cutLoopStep s) := by
  obtain ⟨hi, hj, hlin⟩ := h
  unfold cutLoopStep
  split
  · rename_i hlt_i
    split
    · rename_i hlt_j1; dsimp only [CutInv]; refine ⟨hi, by omega, ?_⟩; simp [rowMajor, hlin]; omega
    · split
      · rename_i hge_j1 hlt_j
        dsimp only [CutInv]; have hjEq : s.j + 1 = s.cols := by omega
        refine ⟨by omega, Nat.zero_le _, ?_⟩
        simp only [rowMajor, hlin, Nat.add_zero, Nat.succ_mul]; omega
      · exact ⟨hi, hj, hlin⟩
  · exact ⟨hi, hj, hlin⟩
/-- info: 'ZedVerify.RelSimTotalRefine.cut_inv_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.cut_inv_step
theorem cut_loop_sr_relsim :
    let pDirect : Prog CutLoopState Nat :=
      ⟨cutLoopStep, fun s => if s.i < s.rows ∧ s.j < s.cols then .running
                             else .halted (rowMajor s.i s.j s.cols)⟩
    let pSr : Prog CutLoopState Nat :=
      ⟨cutLoopStep, fun s => if s.i < s.rows ∧ s.j < s.cols then .running
                             else .halted s.lin⟩
    RelSim (fun s₁ s₂ => s₁ = s₂ ∧ CutInv s₁) pDirect pSr := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ ⟨hEq, hInv⟩; subst hEq; exact ⟨rfl, cut_inv_step s₁ hInv⟩
  · intro s₁ s₂ ⟨hEq, hInv⟩; subst hEq; simp [hInv.2.2]
/-- info: 'ZedVerify.RelSimTotalRefine.cut_loop_sr_relsim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.cut_loop_sr_relsim
/-! ## 4. `--cpu-tiers` Multi-Versioning & `LivePatchEngine` Hot-Swap Equivalence -/
inductive CpuTier where
  | baseline | x86V3Plus | x86V4Plus | arm64Sve2
deriving DecidableEq, Repr

structure TierProgBundle (S V : Type) where
  baseProg : Prog S V
  v3Prog : Prog S V
  v4Prog : Prog S V
  sve2Prog : Prog S V

def evalTierProg {S V : Type} (b : TierProgBundle S V) : CpuTier → Prog S V
  | .baseline => b.baseProg | .x86V3Plus => b.v3Prog
  | .x86V4Plus => b.v4Prog | .arm64Sve2 => b.sve2Prog

theorem cpu_tiers_multi_version_relsim {S V : Type}
    (b : TierProgBundle S V) (R : S → S → Prop)
    (hBase : RelSim R b.baseProg b.baseProg) (hV3 : RelSim R b.baseProg b.v3Prog)
    (hV4 : RelSim R b.baseProg b.v4Prog) (hSve : RelSim R b.baseProg b.sve2Prog) (tier : CpuTier) :
    RelSim R b.baseProg (evalTierProg b tier) := by
  cases tier with
  | baseline => exact hBase | x86V3Plus => exact hV3
  | x86V4Plus => exact hV4 | arm64Sve2 => exact hSve
/--
info: 'ZedVerify.RelSimTotalRefine.cpu_tiers_multi_version_relsim' does not depend on any axioms
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.cpu_tiers_multi_version_relsim
theorem cpu_tiers_pairwise_total_refine {S V : Type}
    (b : TierProgBundle S V) (R : S → S → Prop)
    (hBase : RelSim R b.baseProg b.baseProg) (hV3 : RelSim R b.baseProg b.v3Prog)
    (hV4 : RelSim R b.baseProg b.v4Prog) (hSve : RelSim R b.baseProg b.sve2Prog)
    (t₁ t₂ : CpuTier) :
    TotalRefine (relComp (fun s₂ s₁ => R s₁ s₂) R) (evalTierProg b t₁) (evalTierProg b t₂) :=
  relsim_implies_total_refine _ _ _
    (relsim_trans _ _ _ b.baseProg _
      (relsim_symm R b.baseProg (evalTierProg b t₁)
        (cpu_tiers_multi_version_relsim b R hBase hV3 hV4 hSve t₁))
      (cpu_tiers_multi_version_relsim b R hBase hV3 hV4 hSve t₂))
/--
info: 'ZedVerify.RelSimTotalRefine.cpu_tiers_pairwise_total_refine' does not depend on any axioms
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.cpu_tiers_pairwise_total_refine
structure LivePatchTable (S V : Type) where
  epoch : Nat
  versions : Nat → Prog S V

def activeProg {S V : Type} (tbl : LivePatchTable S V) : Prog S V := tbl.versions tbl.epoch

def hotSwap {S V : Type} (tbl : LivePatchTable S V) (next : Prog S V) : LivePatchTable S V :=
  let ep' := tbl.epoch + 1
  { epoch := ep', versions := fun e => if e == ep' then next else tbl.versions e }

theorem live_patch_snapshot_immutable {S V : Type}
    (tbl : LivePatchTable S V) (next : Prog S V) (readerEp : Nat) (hle : readerEp ≤ tbl.epoch) :
    (hotSwap tbl next).versions readerEp = tbl.versions readerEp := by
  unfold hotSwap
  have hNe : (readerEp == tbl.epoch + 1) = false := by
    cases h : (readerEp == tbl.epoch + 1) with
    | false => rfl
    | true => have := beq_iff_eq.mp h; omega
  simp [hNe]
/--
info: 'ZedVerify.RelSimTotalRefine.live_patch_snapshot_immutable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.live_patch_snapshot_immutable
theorem live_patch_hotswap_total_refine {S V : Type}
    (R : S → S → Prop) (tbl : LivePatchTable S V) (next : Prog S V)
    (hSim : RelSim R (activeProg tbl) next) :
    TotalRefine R (activeProg tbl) (activeProg (hotSwap tbl next)) := by
  have hAct : activeProg (hotSwap tbl next) = next := by unfold activeProg hotSwap; simp
  rw [hAct]; exact relsim_implies_total_refine R (activeProg tbl) next hSim
/--
info: 'ZedVerify.RelSimTotalRefine.live_patch_hotswap_total_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.live_patch_hotswap_total_refine
theorem live_patch_two_hop_hotswap_total_refine {S V : Type}
    (R₁ R₂ : S → S → Prop) (tbl : LivePatchTable S V) (p₁ p₂ : Prog S V)
    (h1 : RelSim R₁ (activeProg tbl) p₁) (h2 : RelSim R₂ p₁ p₂) :
    TotalRefine (relComp R₁ R₂) (activeProg tbl)
      (activeProg (hotSwap (hotSwap tbl p₁) p₂)) := by
  have hAct : activeProg (hotSwap (hotSwap tbl p₁) p₂) = p₂ := by unfold activeProg hotSwap; simp
  rw [hAct]; exact relsim_implies_total_refine _ _ _ (relsim_trans R₁ R₂ _ p₁ p₂ h1 h2)
/--
info: 'ZedVerify.RelSimTotalRefine.live_patch_two_hop_hotswap_total_refine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.live_patch_two_hop_hotswap_total_refine
/-! ## 5. Fail-Closed Negative Controls -/
theorem neg_partial_equiv_without_meets_fails_total_refine :
    let pSafe : Prog Nat Nat := ⟨fun n => n, fun _ => .running⟩
    let pTrap : Prog Nat Nat := ⟨fun n => n, fun _ => .trapped⟩
    PartialEquiv Eq pSafe pTrap ∧ ¬ TotalRefine Eq pSafe pTrap := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ _ _ v; constructor <;> (intro ⟨n, hn⟩; cases n <;> simp at hn)
  · intro hTot
    have hSafe : SafeFor (⟨fun n => n, fun _ => .running⟩ : Prog Nat Nat) 0 := by
      intro n; cases n <;> simp
    exact (hTot 0 0 rfl hSafe).1 0 rfl
/--
info: 'ZedVerify.RelSimTotalRefine.neg_partial_equiv_without_meets_fails_total_refine' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.neg_partial_equiv_without_meets_fails_total_refine
theorem neg_meets_without_partial_equiv_fails_total_refine :
    let p1 : Prog Nat Nat := ⟨fun n => n, fun _ => .halted 1⟩
    let p2 : Prog Nat Nat := ⟨fun n => n, fun _ => .halted 2⟩
    Meets Eq p1 p2 ∧ ¬ TotalRefine Eq p1 p2 := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ n; cases n <;> simp
  · intro hTot
    have hSafe : SafeFor (⟨fun n => n, fun _ => .halted 1⟩ : Prog Nat Nat) 0 := by
      intro n; cases n <;> simp
    have ⟨n, hn⟩ := ((hTot 0 0 rfl hSafe).2 1).mp ⟨0, rfl⟩
    cases n <;> simp at hn
/--
info: 'ZedVerify.RelSimTotalRefine.neg_meets_without_partial_equiv_fails_total_refine' depends on axioms: [propext]
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.neg_meets_without_partial_equiv_fails_total_refine
theorem neg_unverified_segment_breaks_replacement :
    let orig : List (Segment Nat) := [⟨fun x => x + 1⟩, ⟨fun x => x * 2⟩]
    let broken := replaceAt orig 1 ⟨fun x => x * 3⟩
    execSegments orig 5 ≠ execSegments broken 5 := by decide
/--
info: 'ZedVerify.RelSimTotalRefine.neg_unverified_segment_breaks_replacement' does not depend on any axioms
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.neg_unverified_segment_breaks_replacement
theorem neg_rowMajor_oob_fails_bound : ¬ (rowMajor 2 4 4 < 3 * 4) := by decide
/-- info: 'ZedVerify.RelSimTotalRefine.neg_rowMajor_oob_fails_bound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.neg_rowMajor_oob_fails_bound
theorem neg_divergent_cpu_tier_breaks_parity :
    let base : Prog Nat Nat := ⟨fun n => n, fun n => .halted (n + 1)⟩
    let buggy : Prog Nat Nat := ⟨fun n => n, fun n => .halted (n + 2)⟩
    let b : TierProgBundle Nat Nat := ⟨base, base, buggy, base⟩
    (evalTierProg b .x86V4Plus).obs 10 ≠ (evalTierProg b .baseline).obs 10 := by decide
/--
info: 'ZedVerify.RelSimTotalRefine.neg_divergent_cpu_tier_breaks_parity' does not depend on any axioms
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.neg_divergent_cpu_tier_breaks_parity
theorem neg_unverified_hotswap_breaks_refine :
    let pOld : Prog Nat Nat := ⟨fun n => n, fun n => .halted n⟩
    let pBad : Prog Nat Nat := ⟨fun n => n, fun _ => .trapped⟩
    let tbl : LivePatchTable Nat Nat := ⟨0, fun _ => pOld⟩
    ¬ TotalRefine Eq (activeProg tbl) (activeProg (hotSwap tbl pBad)) := by
  dsimp only; intro hTot
  have hSafe : SafeFor (⟨fun n => n, fun n => .halted n⟩ : Prog Nat Nat) 0 := by
    intro n; cases n <;> simp
  have hTrap := (hTot 0 0 rfl hSafe).1 0
  unfold activeProg hotSwap at hTrap
  simp at hTrap
/--
info: 'ZedVerify.RelSimTotalRefine.neg_unverified_hotswap_breaks_refine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.RelSimTotalRefine.neg_unverified_hotswap_breaks_refine
end ZedVerify.RelSimTotalRefine
