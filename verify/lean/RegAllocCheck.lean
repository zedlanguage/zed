/-
  Rideau–Leroy Equational Register-Allocation Translation Validator Soundness
  Zero-trust standalone Lean 4 proofs for ZedPL/zedc (`zed/backend/x64_full/check_alloc.zed`).
-/
namespace ZedVerify.RegAllocCheck

/-- Physical machine storage location: either an architectural register or a stack spill slot. -/
inductive Loc where
  | reg (r : Nat)
  | spill (s : Nat)
deriving DecidableEq, Repr

abbrev VReg := Nat
abbrev Val := Int
abbrev Env := VReg → Val
abbrev MState := Loc → Val
abbrev EqMap := Loc → Option VReg

/-- Rideau–Leroy semantic agreement invariant: every mapped location holds the exact SSA value. -/
def agrees (eqm : EqMap) (env : Env) (st : MState) : Prop :=
  ∀ (l : Loc) (v : VReg), eqm l = some v → st l = env v

/-- Concrete single register/spill move (`dst ← src`) on machine state. -/
def stepMove (st : MState) (dst src : Loc) : MState :=
  fun l => if l = dst then st src else st l

/-- Abstract equational update for a single move (`eqm[dst ↦ eqm src]`). -/
def absMove (eqm : EqMap) (dst src : Loc) : EqMap :=
  fun l => if l = dst then eqm src else eqm l

/-- Concrete sequential execution of a lowered parallel-copy move list. -/
def stepSeq (st : MState) : List (Loc × Loc) → MState
  | [] => st
  | (dst, src) :: rest => stepSeq (stepMove st dst src) rest

/-- Abstract symbolic execution of a lowered parallel-copy move list. -/
def absSeq (eqm : EqMap) : List (Loc × Loc) → EqMap
  | [] => eqm
  | (dst, src) :: rest => absSeq (absMove eqm dst src) rest

/-- Concrete SSA environment update when instruction defines `v := res`. -/
def updateEnv (env : Env) (v : VReg) (res : Val) : Env :=
  fun x => if x = v then res else env x

/-- Concrete machine state update when instruction writes `dst := res`. -/
def updateMState (st : MState) (dst : Loc) (res : Val) : MState :=
  fun l => if l = dst then res else st l

/-- Abstract equational update when instruction defines `v` at home location `dst`. -/
def absDef (eqm : EqMap) (dst : Loc) (v : VReg) : EqMap :=
  fun l => if l = dst then some v else eqm l

/-- Concrete call step overwriting all caller-saved locations with arbitrary callee values `junk`. -/
def stepCall (clobbered : Loc → Bool) (junk : MState) (st : MState) : MState :=
  fun l => if clobbered l then junk l else st l

/-- Abstract call step clearing equations for all caller-saved locations. -/
def absClobber (clobbered : Loc → Bool) (eqm : EqMap) : EqMap :=
  fun l => if clobbered l then none else eqm l

/-- Decidable parallel-copy acceptance predicate: every `(dst, src)` equation holds post-sequence. -/
def parCopyOk (eqm : EqMap) : List (Loc × VReg) → Bool
  | [] => true
  | (dst, src) :: rest => (eqm dst == some src) && parCopyOk eqm rest

/-- Decidable live-out acceptance predicate: every live vreg `v` resides at `home v`. -/
def liveOutOk (eqm : EqMap) (home : VReg → Loc) : List VReg → Bool
  | [] => true
  | v :: rest => (eqm (home v) == some v) && liveOutOk eqm home rest

/-- Abstract instruction trace step modeling moves, pure definitions, and call clobbers. -/
inductive Step where
  | move (dst src : Loc)
  | op (v : VReg) (dst : Loc) (res : Val)
  | call (clobbered : Loc → Bool) (junk : MState)

/-- Concrete execution of one pre/post trace step. -/
def runStepConcrete (s : Step) (env : Env) (st : MState) : Env × MState :=
  match s with
  | Step.move dst src => (env, stepMove st dst src)
  | Step.op v dst res => (updateEnv env v res, updateMState st dst res)
  | Step.call clob junk => (env, stepCall clob junk st)

/-- Abstract equational transfer for one trace step. -/
def runStepAbs (s : Step) (eqm : EqMap) : EqMap :=
  match s with
  | Step.move dst src => absMove eqm dst src
  | Step.op v dst _ => absDef eqm dst v
  | Step.call clob _ => absClobber clob eqm

/-- SSA freshness condition required by `op`: no other mapped location holds `v`. -/
def stepFresh (s : Step) (eqm : EqMap) : Prop :=
  match s with
  | Step.op v dst _ => ∀ l, l ≠ dst → eqm l ≠ some v
  | _ => True

/-- Multi-step concrete execution of a trace. -/
def runTraceConcrete : List Step → Env → MState → Env × MState
  | [], env, st => (env, st)
  | s :: rest, env, st =>
    let (env', st') := runStepConcrete s env st
    runTraceConcrete rest env' st'

/-- Multi-step abstract equational execution of a trace. -/
def runTraceAbs : List Step → EqMap → EqMap
  | [], eqm => eqm
  | s :: rest, eqm => runTraceAbs rest (runStepAbs s eqm)

/-- All `Step.op` instructions in the trace satisfy SSA freshness. -/
def traceFresh : List Step → EqMap → Prop
  | [], _ => True
  | s :: rest, eqm => stepFresh s eqm ∧ traceFresh rest (runStepAbs s eqm)

/-- Theorem 1: A single register/spill move preserves Rideau–Leroy semantic agreement. -/
theorem stepMove_preserves_agrees (eqm : EqMap) (env : Env) (st : MState) (dst src : Loc)
    (h : agrees eqm env st) :
    agrees (absMove eqm dst src) env (stepMove st dst src) := by
  intro l v hl
  unfold absMove at hl
  unfold stepMove
  if hld : l = dst then
    simp only [hld, ↓reduceIte] at hl ⊢
    exact h src v hl
  else
    simp only [hld, ↓reduceIte] at hl ⊢
    exact h l v hl

/--
info: 'ZedVerify.RegAllocCheck.stepMove_preserves_agrees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCheck.stepMove_preserves_agrees

/-- Theorem 2: Any lowered move sequence preserves Rideau–Leroy semantic agreement. -/
theorem stepSeq_preserves_agrees (moves : List (Loc × Loc)) (eqm : EqMap) (env : Env) (st : MState)
    (h : agrees eqm env st) :
    agrees (absSeq eqm moves) env (stepSeq st moves) := by
  induction moves generalizing eqm st with
  | nil => exact h
  | cons mv rest ih =>
    cases mv with
    | mk dst src =>
      exact ih (absMove eqm dst src) (stepMove st dst src)
        (stepMove_preserves_agrees eqm env st dst src h)

/--
info: 'ZedVerify.RegAllocCheck.stepSeq_preserves_agrees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCheck.stepSeq_preserves_agrees

/-- Helper: `parCopyOk = true` implies every listed `(dst, src)` satisfies `eqm dst = some src`. -/
theorem parCopyOk_mem (eqm : EqMap) (pairs : List (Loc × VReg))
    (hok : parCopyOk eqm pairs = true) :
    ∀ p, p ∈ pairs → eqm p.1 = some p.2 := by
  induction pairs with
  | nil =>
    intro p hp
    cases hp
  | cons hd tl ih =>
    cases hd with
    | mk d s =>
      simp only [parCopyOk, Bool.and_eq_true, beq_iff_eq] at hok
      intro p hp
      cases hp with
      | head => exact hok.1
      | tail _ hmem => exact ih hok.2 p hmem

/--
info: 'ZedVerify.RegAllocCheck.parCopyOk_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCheck.parCopyOk_mem

/-- Theorem 3: Parallel-copy translation validation soundness (including scratch cycle breaking). -/
theorem parCopy_sound (moves : List (Loc × Loc)) (pairs : List (Loc × VReg))
    (eqm : EqMap) (env : Env) (st : MState)
    (h : agrees eqm env st)
    (hok : parCopyOk (absSeq eqm moves) pairs = true) :
    ∀ dst src, (dst, src) ∈ pairs → stepSeq st moves dst = env src := by
  intro dst src hmem
  have hag := stepSeq_preserves_agrees moves eqm env st h
  have heq := parCopyOk_mem (absSeq eqm moves) pairs hok (dst, src) hmem
  exact hag dst src heq

/--
info: 'ZedVerify.RegAllocCheck.parCopy_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCheck.parCopy_sound

/-- Theorem 4: Pure SSA definition preserves semantic agreement when `v` is fresh. -/
theorem stepOp_preserves_agrees (eqm : EqMap) (env : Env) (st : MState)
    (v : VReg) (dst : Loc) (res : Val)
    (h : agrees eqm env st)
    (hfresh : ∀ l, l ≠ dst → eqm l ≠ some v) :
    agrees (absDef eqm dst v) (updateEnv env v res) (updateMState st dst res) := by
  intro l w hl
  unfold absDef at hl
  unfold updateMState updateEnv
  if hld : l = dst then
    simp only [hld, ↓reduceIte] at hl ⊢
    injection hl with hvw
    subst hvw
    simp
  else
    simp only [hld, ↓reduceIte] at hl ⊢
    have hne : w ≠ v := by
      intro hwv
      subst hwv
      exact hfresh l hld hl
    simp only [hne, ↓reduceIte]
    exact h l w hl

/--
info: 'ZedVerify.RegAllocCheck.stepOp_preserves_agrees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCheck.stepOp_preserves_agrees

/-- Theorem 5: Call-clobbering preserves agreement for all non-clobbered locations. -/
theorem stepCall_preserves_agrees (clobbered : Loc → Bool) (junk st : MState)
    (eqm : EqMap) (env : Env) (h : agrees eqm env st) :
    agrees (absClobber clobbered eqm) env (stepCall clobbered junk st) := by
  intro l v hl
  unfold absClobber at hl
  unfold stepCall
  cases hc : clobbered l
  · rw [hc] at hl
    simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
    exact h l v hl
  · rw [hc] at hl
    simp at hl

/--
info: 'ZedVerify.RegAllocCheck.stepCall_preserves_agrees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCheck.stepCall_preserves_agrees

/-- Helper: `liveOutOk = true` implies every live output `v` is mapped at `home v`. -/
theorem liveOutOk_mem (eqm : EqMap) (home : VReg → Loc) (liveOuts : List VReg)
    (hok : liveOutOk eqm home liveOuts = true) :
    ∀ v, v ∈ liveOuts → eqm (home v) = some v := by
  induction liveOuts with
  | nil =>
    intro v hv
    cases hv
  | cons hd tl ih =>
    simp only [liveOutOk, Bool.and_eq_true, beq_iff_eq] at hok
    intro v hv
    cases hv with
    | head => exact hok.1
    | tail _ hmem => exact ih hok.2 v hmem

/--
info: 'ZedVerify.RegAllocCheck.liveOutOk_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCheck.liveOutOk_mem

/-- Theorem 6 (Main Soundness): Accepted `(pre, post)` preserves every live output value. -/
theorem check_alloc_live_out_sound (trace : List Step) (eqm : EqMap) (env : Env) (st : MState)
    (home : VReg → Loc) (liveOuts : List VReg)
    (hinit : agrees eqm env st)
    (hfresh : traceFresh trace eqm)
    (hok : liveOutOk (runTraceAbs trace eqm) home liveOuts = true) :
    ∀ v, v ∈ liveOuts →
      (runTraceConcrete trace env st).2 (home v) = (runTraceConcrete trace env st).1 v := by
  have htrace : ∀ (tr : List Step) (e0 : EqMap) (ev0 : Env) (s0 : MState),
      agrees e0 ev0 s0 → traceFresh tr e0 →
      agrees (runTraceAbs tr e0) (runTraceConcrete tr ev0 s0).1 (runTraceConcrete tr ev0 s0).2 := by
    intro tr
    induction tr with
    | nil =>
      intro e0 ev0 s0 ha _
      exact ha
    | cons s rest ih =>
      intro e0 ev0 s0 ha hf
      rcases hf with ⟨hfs, hfr⟩
      cases s with
      | move dst src =>
        exact ih (absMove e0 dst src) ev0 (stepMove s0 dst src)
          (stepMove_preserves_agrees e0 ev0 s0 dst src ha) hfr
      | op v dst res =>
        exact ih (absDef e0 dst v) (updateEnv ev0 v res) (updateMState s0 dst res)
          (stepOp_preserves_agrees e0 ev0 s0 v dst res ha hfs) hfr
      | call clob junk =>
        exact ih (absClobber clob e0) ev0 (stepCall clob junk s0)
          (stepCall_preserves_agrees clob junk s0 e0 ev0 ha) hfr
  have hfinal := htrace trace eqm env st hinit hfresh
  intro v hv
  exact hfinal (home v) v (liveOutOk_mem (runTraceAbs trace eqm) home liveOuts hok v hv)

/--
info: 'ZedVerify.RegAllocCheck.check_alloc_live_out_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCheck.check_alloc_live_out_sound

/-- Theorem 7 (Negative Witness): Clobbering a live register is rejected (`liveOutOk = false`). -/
theorem clobbered_reg_rejected :
    let eq0 : EqMap := fun l => if l = Loc.reg 0 then some 0 else none
    let eq1 : EqMap := absDef eq0 (Loc.reg 0) 1
    liveOutOk eq1 (fun _ => Loc.reg 0) [0, 1] = false := by
  decide

/--
info: 'ZedVerify.RegAllocCheck.clobbered_reg_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCheck.clobbered_reg_rejected

/-- Theorem 8 (Parallel-Copy Cycle Witness): Naive swap rejected; scratch-broken swap accepted. -/
theorem cycle_swap_naive_rejected_scratch_accepted :
    let r0 := Loc.reg 0
    let r1 := Loc.reg 1
    let tmp := Loc.reg 10
    let eq0 : EqMap := fun l =>
      if l = r0 then some 0 else if l = r1 then some 1 else none
    let naive := [(r0, r1), (r1, r0)]
    let safe := [(tmp, r0), (r0, r1), (r1, tmp)]
    let spec := [(r0, 1), (r1, 0)]
    parCopyOk (absSeq eq0 naive) spec = false ∧
    parCopyOk (absSeq eq0 safe) spec = true := by
  decide

/--
info: 'ZedVerify.RegAllocCheck.cycle_swap_naive_rejected_scratch_accepted' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RegAllocCheck.cycle_swap_naive_rejected_scratch_accepted

end ZedVerify.RegAllocCheck
