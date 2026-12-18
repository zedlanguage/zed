/-
  Wave-Scoped QSBR Epoch Grace-Period Soundness & Parked INACTIVE Thread Non-Pinning
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 18A.
-/
namespace ZedVerify.QsbrEpochGraceSound

/-- Per-worker thread epoch state: `inactive` (parked/blocked on I/O) or `active epoch`. -/
inductive ThreadState where
  | inactive : ThreadState
  | active (epoch : Nat) : ThreadState
  deriving DecidableEq, Repr

/-- A memory block retired at `retireEpoch` awaiting QSBR grace-period reclamation. -/
structure RetiredBlock where
  blockId : Nat
  retireEpoch : Nat
  deriving DecidableEq, Repr

/-- Global wave-scoped QSBR state: monotonic wave counter, worker slots, and retirement bag. -/
structure QsbrState where
  globalEpoch : Nat
  threads : List ThreadState
  retired : List RetiredBlock

/-- Well-formedness invariant: no active worker or retired block exceeds `globalEpoch`. -/
structure QsbrWf (s : QsbrState) : Prop where
  active_le_global : ∀ e, ThreadState.active e ∈ s.threads → e ≤ s.globalEpoch
  retired_le_global : ∀ b, b ∈ s.retired → b.retireEpoch ≤ s.globalEpoch

/-- Minimum epoch across all `active` worker slots, defaulting to `default` if all are `inactive`. -/
def minActiveEpoch (default : Nat) : List ThreadState → Nat
  | [] => default
  | ThreadState.inactive :: ts => minActiveEpoch default ts
  | ThreadState.active e :: ts => Nat.min e (minActiveEpoch default ts)

/-- Safe reclamation frontier: strictly older epochs (`retireEpoch < graceFrontier s`) have 0 readers. -/
def graceFrontier (s : QsbrState) : Nat :=
  minActiveEpoch s.globalEpoch s.threads

/-- Predicate deciding whether retired block `b` is safe to reclaim in state `s`. -/
def canReclaim (s : QsbrState) (b : RetiredBlock) : Bool :=
  decide (b.retireEpoch < graceFrontier s)

/-- Advance the global wave epoch by 1 (asymmetric `membarrier` boundary). -/
def advanceWave (s : QsbrState) : QsbrState :=
  { s with globalEpoch := s.globalEpoch + 1 }

/-- Retire a block at the current `globalEpoch`. -/
def retireBlock (s : QsbrState) (bid : Nat) : QsbrState :=
  { s with retired := ⟨bid, s.globalEpoch⟩ :: s.retired }

/-- Worker `idx` reaches a quiescent boundary and publishes `tls_epoch = global_epoch`. -/
def quiescentPublish (s : QsbrState) (idx : Nat) : QsbrState :=
  { s with threads := s.threads.set idx (ThreadState.active s.globalEpoch) }

/-- Worker `idx` parks/blocks on I/O and publishes `tls_epoch = INACTIVE`. -/
def parkThread (s : QsbrState) (idx : Nat) : QsbrState :=
  { s with threads := s.threads.set idx ThreadState.inactive }

/-- Structurally recursive partition into `(reclaimable, retained)` retired blocks. -/
def partitionReclaim (s : QsbrState) :
    List RetiredBlock → List RetiredBlock × List RetiredBlock
  | [] => ([], [])
  | b :: bs =>
    let res := partitionReclaim s bs
    if canReclaim s b then (b :: res.1, res.2) else (res.1, b :: res.2)

/-- Execute one QSBR reclamation sweep, returning `(reclaimedBlocks, updatedState)`. -/
def reclaimStep (s : QsbrState) : List RetiredBlock × QsbrState :=
  let res := partitionReclaim s s.retired
  (res.1, { s with retired := res.2 })

private theorem mem_partitionReclaim_fst (s : QsbrState) (bs : List RetiredBlock)
    (b : RetiredBlock) :
    b ∈ (partitionReclaim s bs).1 ↔ b ∈ bs ∧ canReclaim s b = true := by
  induction bs with
  | nil => simp [partitionReclaim]
  | cons x xs ih =>
    unfold partitionReclaim
    cases hx : canReclaim s x
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, ih]
      constructor
      · rintro ⟨hmem, hcan⟩; exact ⟨Or.inr hmem, hcan⟩
      · rintro ⟨rfl | hmem, hcan⟩
        · rw [hx] at hcan; cases hcan
        · exact ⟨hmem, hcan⟩
    · simp only [ite_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hmem, hcan⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr hmem, hcan⟩
      · rintro ⟨rfl | hmem, hcan⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hmem, hcan⟩

private theorem mem_partitionReclaim_snd (s : QsbrState) (bs : List RetiredBlock)
    (b : RetiredBlock) :
    b ∈ (partitionReclaim s bs).2 → b ∈ bs := by
  induction bs with
  | nil => simp [partitionReclaim]
  | cons x xs ih =>
    unfold partitionReclaim
    cases hx : canReclaim s x
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons]
      rintro (rfl | hb)
      · exact Or.inl rfl
      · exact Or.inr (ih hb)
    · simp only [ite_true]
      intro hb; exact List.mem_cons_of_mem x (ih hb)

private theorem mem_set_cases {α : Type} {xs : List α} {idx : Nat} {v x : α}
    (h : x ∈ xs.set idx v) : x ∈ xs ∨ x = v := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons y ys ih =>
    cases idx with
    | zero =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | hIn
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem y hIn)
    | succ k =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | hIn
      · exact Or.inl List.mem_cons_self
      · rcases ih hIn with hOld | hEq
        · exact Or.inl (List.mem_cons_of_mem y hOld)
        · exact Or.inr hEq

/-- Theorem 1: `minActiveEpoch` never exceeds its `default` bound (`globalEpoch`). -/
theorem min_active_le_default (d : Nat) (ts : List ThreadState) :
    minActiveEpoch d ts ≤ d := by
  induction ts with
  | nil => exact Nat.le_refl d
  | cons t rest ih =>
    cases t with
    | inactive => exact ih
    | active e =>
      unfold minActiveEpoch
      exact Nat.le_trans (Nat.min_le_right e (minActiveEpoch d rest)) ih

/--
info: 'ZedVerify.QsbrEpochGraceSound.min_active_le_default' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.min_active_le_default

/-- Theorem 2: `minActiveEpoch` is a lower bound on every `active` worker's published epoch. -/
theorem min_active_le_active (d e : Nat) (ts : List ThreadState)
    (hMem : ThreadState.active e ∈ ts) :
    minActiveEpoch d ts ≤ e := by
  induction ts with
  | nil => simp at hMem
  | cons t rest ih =>
    cases t with
    | inactive =>
      simp at hMem
      exact ih hMem
    | active e0 =>
      unfold minActiveEpoch
      simp only [List.mem_cons] at hMem
      rcases hMem with hEq | hRest
      · cases hEq; exact Nat.min_le_left e (minActiveEpoch d rest)
      · exact Nat.le_trans (Nat.min_le_right e0 (minActiveEpoch d rest)) (ih hRest)

/--
info: 'ZedVerify.QsbrEpochGraceSound.min_active_le_active' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.min_active_le_active

/-- Theorem 3: Strict threshold characterization of `minActiveEpoch`. -/
theorem min_active_gt_iff (d k : Nat) (ts : List ThreadState) :
    k < minActiveEpoch d ts ↔ k < d ∧ ∀ e, ThreadState.active e ∈ ts → k < e := by
  induction ts with
  | nil => simp [minActiveEpoch]
  | cons t rest ih =>
    cases t with
    | inactive =>
      simp [minActiveEpoch, ih]
    | active e0 =>
      simp only [minActiveEpoch, Nat.lt_min, ih, List.mem_cons]
      constructor
      · rintro ⟨hk0, hkd, hrest⟩
        refine ⟨hkd, fun e he => ?_⟩
        rcases he with hEq | hIn
        · cases hEq; exact hk0
        · exact hrest e hIn
      · rintro ⟨hkd, hall⟩
        exact ⟨hall e0 (Or.inl rfl), hkd, fun e he => hall e (Or.inr he)⟩

/--
info: 'ZedVerify.QsbrEpochGraceSound.min_active_gt_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.min_active_gt_iff

/-- Theorem 4: Grace-period safety — no retired block is reclaimed while an active reader
    observes `e ≤ b.retireEpoch`. -/
theorem no_reclaim_while_reader_active (s : QsbrState) (b : RetiredBlock)
    (e : Nat) (hActive : ThreadState.active e ∈ s.threads) (hObs : e ≤ b.retireEpoch) :
    canReclaim s b = false := by
  unfold canReclaim graceFrontier
  have hMin : minActiveEpoch s.globalEpoch s.threads ≤ e :=
    min_active_le_active s.globalEpoch e s.threads hActive
  have hNotLt : ¬ (b.retireEpoch < minActiveEpoch s.globalEpoch s.threads) := by omega
  exact decide_eq_false hNotLt

/--
info: 'ZedVerify.QsbrEpochGraceSound.no_reclaim_while_reader_active' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.no_reclaim_while_reader_active

/-- Theorem 5: Off-by-one guard — an active reader at the exact `retireEpoch` blocks reclaim. -/
theorem active_reader_blocks_reclaim (s : QsbrState) (b : RetiredBlock)
    (hActive : ThreadState.active b.retireEpoch ∈ s.threads) :
    canReclaim s b = false :=
  no_reclaim_while_reader_active s b b.retireEpoch hActive (Nat.le_refl _)

/--
info: 'ZedVerify.QsbrEpochGraceSound.active_reader_blocks_reclaim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.active_reader_blocks_reclaim

/-- Theorem 6: Every block freed by `reclaimStep` is strictly older than every active reader. -/
theorem reclaim_step_sound (s : QsbrState) (b : RetiredBlock)
    (hFreed : b ∈ (reclaimStep s).1) (e : Nat) (hActive : ThreadState.active e ∈ s.threads) :
    b.retireEpoch < e := by
  unfold reclaimStep at hFreed
  have hCan : canReclaim s b = true := ((mem_partitionReclaim_fst s s.retired b).mp hFreed).2
  unfold canReclaim graceFrontier at hCan
  have hLt : b.retireEpoch < minActiveEpoch s.globalEpoch s.threads := of_decide_eq_true hCan
  have hMin : minActiveEpoch s.globalEpoch s.threads ≤ e :=
    min_active_le_active s.globalEpoch e s.threads hActive
  omega

/--
info: 'ZedVerify.QsbrEpochGraceSound.reclaim_step_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.reclaim_step_sound

/-- Theorem 7: `reclaimStep` preserves `QsbrWf`. -/
theorem reclaim_step_preserves_wf (s : QsbrState) (hWf : QsbrWf s) :
    QsbrWf (reclaimStep s).2 := by
  constructor
  · exact hWf.active_le_global
  · intro b hb
    exact hWf.retired_le_global b (mem_partitionReclaim_snd s s.retired b hb)

/--
info: 'ZedVerify.QsbrEpochGraceSound.reclaim_step_preserves_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.reclaim_step_preserves_wf

/-- Theorem 8: Prepending an `INACTIVE` thread leaves `minActiveEpoch` invariant. -/
theorem inactive_prepend_preserves_frontier (d : Nat) (ts : List ThreadState) :
    minActiveEpoch d (ThreadState.inactive :: ts) = minActiveEpoch d ts :=
  rfl

/--
info: 'ZedVerify.QsbrEpochGraceSound.inactive_prepend_preserves_frontier' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.inactive_prepend_preserves_frontier

private theorem minActiveEpoch_all_inactive (d : Nat) (ts : List ThreadState)
    (hAll : ∀ t ∈ ts, t = ThreadState.inactive) :
    minActiveEpoch d ts = d := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    have ht : t = ThreadState.inactive := hAll t (List.mem_cons_self)
    subst ht
    exact ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx))

/-- Theorem 9: Parked `INACTIVE` threads never pin epochs — when all threads are `INACTIVE`,
    `graceFrontier` advances cleanly to `globalEpoch`. -/
theorem inactive_never_pins_epoch (s : QsbrState)
    (hAll : ∀ t ∈ s.threads, t = ThreadState.inactive) :
    graceFrontier s = s.globalEpoch :=
  minActiveEpoch_all_inactive s.globalEpoch s.threads hAll

/--
info: 'ZedVerify.QsbrEpochGraceSound.inactive_never_pins_epoch' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.inactive_never_pins_epoch

/-- Theorem 10: When all threads are `INACTIVE`, every block from a prior epoch is reclaimable. -/
theorem all_inactive_reclaims_prior_epochs (s : QsbrState) (b : RetiredBlock)
    (hAll : ∀ t ∈ s.threads, t = ThreadState.inactive) (hOld : b.retireEpoch < s.globalEpoch) :
    canReclaim s b = true := by
  unfold canReclaim
  rw [inactive_never_pins_epoch s hAll]
  exact decide_eq_true hOld

/--
info: 'ZedVerify.QsbrEpochGraceSound.all_inactive_reclaims_prior_epochs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.all_inactive_reclaims_prior_epochs

private theorem minActiveEpoch_set_inactive_ge (d : Nat) (ts : List ThreadState) (idx : Nat) :
    minActiveEpoch d ts ≤ minActiveEpoch d (ts.set idx ThreadState.inactive) := by
  induction ts generalizing idx with
  | nil => simp [minActiveEpoch]
  | cons t rest ih =>
    cases idx with
    | zero =>
      cases t with
      | inactive => simp [minActiveEpoch]
      | active e =>
        simp only [List.set, minActiveEpoch]
        exact Nat.min_le_right e (minActiveEpoch d rest)
    | succ k =>
      cases t with
      | inactive =>
        simp only [List.set, minActiveEpoch]
        exact ih k
      | active e =>
        simp only [List.set, minActiveEpoch]
        exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (ih k)⟩

/-- Theorem 11: Parking any worker to `INACTIVE` monotonically advances (never lowers)
    the `graceFrontier`. -/
theorem park_thread_monotonic_frontier (s : QsbrState) (idx : Nat) :
    graceFrontier s ≤ graceFrontier (parkThread s idx) :=
  minActiveEpoch_set_inactive_ge s.globalEpoch s.threads idx

/--
info: 'ZedVerify.QsbrEpochGraceSound.park_thread_monotonic_frontier' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.park_thread_monotonic_frontier

/-- Theorem 12: Advancing the global wave epoch preserves `QsbrWf`. -/
theorem advance_wave_preserves_wf (s : QsbrState) (hWf : QsbrWf s) :
    QsbrWf (advanceWave s) := by
  constructor
  · intro e he
    exact Nat.le_succ_of_le (hWf.active_le_global e he)
  · intro b hb
    exact Nat.le_succ_of_le (hWf.retired_le_global b hb)

/--
info: 'ZedVerify.QsbrEpochGraceSound.advance_wave_preserves_wf' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.advance_wave_preserves_wf

/-- Theorem 13: Retiring a new block at `globalEpoch` preserves `QsbrWf`. -/
theorem retire_block_preserves_wf (s : QsbrState) (bid : Nat) (hWf : QsbrWf s) :
    QsbrWf (retireBlock s bid) := by
  constructor
  · exact hWf.active_le_global
  · intro b hb
    simp only [retireBlock, List.mem_cons] at hb
    rcases hb with rfl | hOld
    · exact Nat.le_refl s.globalEpoch
    · exact hWf.retired_le_global b hOld

/--
info: 'ZedVerify.QsbrEpochGraceSound.retire_block_preserves_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.retire_block_preserves_wf

/-- Theorem 14: Publishing `tls_epoch = global_epoch` at a quiescent state preserves `QsbrWf`. -/
theorem quiescent_publish_preserves_wf (s : QsbrState) (idx : Nat) (hWf : QsbrWf s) :
    QsbrWf (quiescentPublish s idx) := by
  constructor
  · intro e he
    simp only [quiescentPublish] at he
    rcases mem_set_cases he with hOld | hNew
    · exact hWf.active_le_global e hOld
    · cases hNew; exact Nat.le_refl s.globalEpoch
  · exact hWf.retired_le_global

/--
info: 'ZedVerify.QsbrEpochGraceSound.quiescent_publish_preserves_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.quiescent_publish_preserves_wf

/-- Theorem 15: After all active workers publish `e ≥ globalEpoch` (with any number of parked
    `INACTIVE` workers), every block retired in an earlier wave is reclaimable. -/
theorem wave_quiescence_reclaims (s : QsbrState) (b : RetiredBlock)
    (hOld : b.retireEpoch < s.globalEpoch)
    (hQuiescent : ∀ e, ThreadState.active e ∈ s.threads → s.globalEpoch ≤ e) :
    canReclaim s b = true := by
  unfold canReclaim graceFrontier
  have hLt : b.retireEpoch < minActiveEpoch s.globalEpoch s.threads := by
    rw [min_active_gt_iff]
    refine ⟨hOld, fun e he => ?_⟩
    have := hQuiescent e he
    omega
  exact decide_eq_true hLt

/--
info: 'ZedVerify.QsbrEpochGraceSound.wave_quiescence_reclaims' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.QsbrEpochGraceSound.wave_quiescence_reclaims

end ZedVerify.QsbrEpochGraceSound
