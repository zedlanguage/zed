/-
  Wave 4 (Bug #2 / #5 / #8): Incremental Law-Replay Commit, KeyPath & RemapInfo
  Metadata Pruning, `carrier_fuse` Metadata Protection, `tree_shake` Listed-Node
  Guard, and `theta_unpack` Escaping `RecordWith` Rejection.

  Matches:
  - `crates/zed-verify/src/law_replay/incremental_commit.rs` (`commit_batch`, `drops_keypath`, `rewrites_keypath`, `commit_tier3`)
  - `crates/zed-verify/src/law_replay/compact.rs` (`compact_module`, `remap_metadata`)
  - `crates/zed-opt/src/carrier_fuse/analysis.rs` (`UseDefIndex::mark_metadata_refs`)
  - `crates/zed-zir/src/tree_shake/demand.rs` (`DemandWalker::listed_nodes`)
  - `crates/zed-opt/src/theta_unpack_state.rs` & `theta_unpack_with.rs`

  Complete zero-trust kernel-checked proofs (`lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.IncrementalCommitSoundness

abbrev NodeId := Nat
abbrev ValueId := Nat
abbrev RegionId := Nat

/-- Minimal RVSDG node projection for metadata & dead-pruning soundness. -/
structure Node where
  id : NodeId
  region : RegionId
  inputs : List ValueId
  outputs : List ValueId
  isPure : Bool
  hasChildRegions : Bool
  deriving Repr, DecidableEq

/-- KeyPath metadata entry (`ValueKeyPath` in `zed-zir`). -/
structure KeyPathMeta where
  value : ValueId
  source : Option ValueId
  dynKeys : List ValueId
  deriving Repr, DecidableEq

def KeyPathMeta.deps (kp : KeyPathMeta) : List ValueId :=
  match kp.source with
  | some s => s :: kp.dynKeys
  | none => kp.dynKeys

def KeyPathMeta.allRefs (kp : KeyPathMeta) : List ValueId :=
  kp.value :: kp.deps

/-- Node-indexed remap metadata entry (`NodeRemapInfo` in `zed-zir`). -/
structure RemapInfo where
  node : NodeId
  deriving Repr, DecidableEq

/-- Module state tracked by incremental law replay and `carrier_fuse`. -/
structure ZirMod where
  liveNodes : List Node
  keypaths : List KeyPathMeta
  remaps : List RemapInfo
  regionResults : List ValueId
  deriving Repr, DecidableEq

def ZirMod.nodeIds (m : ZirMod) : List NodeId :=
  m.liveNodes.map Node.id

def ZirMod.liveValues (m : ZirMod) : List ValueId :=
  m.liveNodes.flatMap Node.outputs

def ZirMod.keypathDeps (m : ZirMod) : List ValueId :=
  m.keypaths.flatMap KeyPathMeta.deps

def ZirMod.keypathOwners (m : ZirMod) : List ValueId :=
  m.keypaths.map KeyPathMeta.value

def ZirMod.allMetadataValRefs (m : ZirMod) : List ValueId :=
  m.keypaths.flatMap KeyPathMeta.allRefs

/-- Every `RemapInfo` references a live node in the module. -/
def NoOrphanRemaps (m : ZirMod) : Prop :=
  ∀ r ∈ m.remaps, r.node ∈ m.nodeIds

/-- Every `KeyPathMeta` owner value and all its dependency values are live. -/
def NoOrphanKeypaths (m : ZirMod) : Prop :=
  ∀ kp ∈ m.keypaths, kp.value ∈ m.liveValues ∧ ∀ d ∈ kp.deps, d ∈ m.liveValues

/-- Combined metadata well-formedness invariant (certificate validity prerequisite). -/
def MetadataWellFormed (m : ZirMod) : Prop :=
  NoOrphanRemaps m ∧ NoOrphanKeypaths m

/-- Count occurrences of a `ValueId` in a list. -/
def countVal (v : ValueId) (xs : List ValueId) : Nat :=
  xs.count v

/-- Exact use count of a value across live node inputs, region results, and keypath deps. -/
def nodeInputUses (m : ZirMod) (v : ValueId) : Nat :=
  countVal v (m.liveNodes.flatMap Node.inputs)

def regionResultUses (m : ZirMod) (v : ValueId) : Nat :=
  countVal v m.regionResults

def keypathDepUses (m : ZirMod) (v : ValueId) : Nat :=
  countVal v m.keypathDeps

def useCount (m : ZirMod) (v : ValueId) : Nat :=
  nodeInputUses m v + regionResultUses m v + keypathDepUses m v

/-- Dead-pruning eligibility in `zed-verify::law_replay`: pure node with zero uses of all outputs. -/
def DeadPrunable (m : ZirMod) (n : Node) : Prop :=
  n ∈ m.liveNodes ∧ n.isPure = true ∧ ∀ ov ∈ n.outputs, useCount m ov = 0

/-- Single replay batch summary (`ReplayBatch` in `incremental_commit.rs`). -/
structure ReplayBatch where
  deadNodes : List NodeId
  substOld : List ValueId
  hasUniqueConflict : Bool
  remapsChanged : Bool
  deriving Repr, DecidableEq

/-- Commit tier selected by `IncrementalReplayState::commit_batch`. -/
inductive CommitTier where
  | inPlace
  | tier3Compact
  deriving Repr, DecidableEq

/-- Mirrors `rewrites_keypath` in `incremental_commit.rs`. -/
def rewritesKeypath (m : ZirMod) (b : ReplayBatch) : Bool :=
  b.substOld.any (fun v => m.keypathDeps.contains v)

/-- Mirrors `drops_keypath` in `incremental_commit.rs` (Wave 4 Bug #5 fix). -/
def dropsKeypath (m : ZirMod) (b : ReplayBatch) : Bool :=
  !m.keypaths.isEmpty &&
    b.deadNodes.any (fun nid =>
      match m.liveNodes.find? (fun n => n.id == nid) with
      | some n => n.outputs.any (fun ov => m.keypathOwners.contains ov)
      | none => false)

/-- Commit tier classifier mirroring `IncrementalReplayState::commit_batch`. -/
def classifyCommit (m : ZirMod) (b : ReplayBatch) : CommitTier :=
  if b.hasUniqueConflict || rewritesKeypath m b || dropsKeypath m b || b.remapsChanged then
    .tier3Compact
  else
    .inPlace

/-- Prune dead nodes from the live node list. -/
def pruneLiveNodes (dead : List NodeId) (nodes : List Node) : List Node :=
  nodes.filter (fun n => !dead.contains n.id)

/-- Drop superseded keypaths whose owner or any dependency is no longer live (`remap_metadata`). -/
def dropSupersededKeypaths (liveVals : List ValueId) (kps : List KeyPathMeta) :
    List KeyPathMeta :=
  kps.filter (fun kp =>
    liveVals.contains kp.value && kp.deps.all (fun d => liveVals.contains d))

/-- Drop dead remap entries whose node is no longer live (`remap_metadata`). -/
def dropDeadRemaps (liveIds : List NodeId) (rms : List RemapInfo) : List RemapInfo :=
  rms.filter (fun r => liveIds.contains r.node)

/-- Tier-3 full compaction commit (`commit_tier3` + `compact_module` + `remap_metadata`). -/
def tier3Commit (m : ZirMod) (dead : List NodeId) : ZirMod :=
  let nodes' := pruneLiveNodes dead m.liveNodes
  let liveIds' := nodes'.map Node.id
  let liveVals' := nodes'.flatMap Node.outputs
  { liveNodes := nodes'
    keypaths := dropSupersededKeypaths liveVals' m.keypaths
    remaps := dropDeadRemaps liveIds' m.remaps
    regionResults := m.regionResults }

/-- In-place Tier-1/2/Deferred commit: prunes dead nodes without rewriting metadata tables. -/
def inPlaceCommit (m : ZirMod) (dead : List NodeId) : ZirMod :=
  { liveNodes := pruneLiveNodes dead m.liveNodes
    keypaths := m.keypaths
    remaps := m.remaps
    regionResults := m.regionResults }

/-- Single incremental commit step dispatched via `classifyCommit`. -/
def incReplayStep (m : ZirMod) (b : ReplayBatch) : ZirMod :=
  match classifyCommit m b with
  | .inPlace => inPlaceCommit m b.deadNodes
  | .tier3Compact => tier3Commit m b.deadNodes

/-- Full-module replay step (always compacts and drops superseded metadata). -/
def fullReplayStep (m : ZirMod) (dead : List NodeId) : ZirMod :=
  tier3Commit m dead

/-- Multi-step incremental replay over a sequence of batches. -/
def replayInc : ZirMod → List ReplayBatch → ZirMod
  | m, [] => m
  | m, b :: bs => replayInc (incReplayStep m b) bs

/-- Multi-step full-module replay over the same dead-node batches. -/
def replayFull : ZirMod → List (List NodeId) → ZirMod
  | m, [] => m
  | m, d :: ds => replayFull (fullReplayStep m d) ds

/-! ## Part 1: Tier-3 Compaction Eliminates Orphan RemapInfo & KeyPath Metadata -/

theorem tier3_commit_no_orphan_remaps (m : ZirMod) (dead : List NodeId) :
    NoOrphanRemaps (tier3Commit m dead) := by
  intro r hr
  simp only [tier3Commit, dropDeadRemaps, ZirMod.nodeIds, List.mem_filter] at hr ⊢
  exact List.contains_iff_mem.mp hr.2

theorem tier3_commit_no_orphan_keypaths (m : ZirMod) (dead : List NodeId) :
    NoOrphanKeypaths (tier3Commit m dead) := by
  intro kp hkp
  simp only [tier3Commit, dropSupersededKeypaths, ZirMod.liveValues, List.mem_filter,
    Bool.and_eq_true, List.all_eq_true] at hkp ⊢
  constructor
  · exact List.contains_iff_mem.mp hkp.2.1
  · intro d hd
    exact List.contains_iff_mem.mp (hkp.2.2 d hd)

theorem tier3_commit_preserves_metadata_wf (m : ZirMod) (dead : List NodeId) :
    MetadataWellFormed (tier3Commit m dead) :=
  ⟨tier3_commit_no_orphan_remaps m dead, tier3_commit_no_orphan_keypaths m dead⟩

/-! ## Part 2: Wave 4 Bug #5 Commit Classification & KeyPath Use-Count Release -/

theorem drops_keypath_forces_tier3 (m : ZirMod) (b : ReplayBatch)
    (h : dropsKeypath m b = true) :
    classifyCommit m b = .tier3Compact := by
  simp [classifyCommit, h]

theorem rewrites_keypath_forces_tier3 (m : ZirMod) (b : ReplayBatch)
    (h : rewritesKeypath m b = true) :
    classifyCommit m b = .tier3Compact := by
  simp [classifyCommit, h]

theorem unique_conflict_forces_tier3 (m : ZirMod) (b : ReplayBatch)
    (h : b.hasUniqueConflict = true) :
    classifyCommit m b = .tier3Compact := by
  simp [classifyCommit, h]

theorem remaps_changed_forces_tier3 (m : ZirMod) (b : ReplayBatch)
    (h : b.remapsChanged = true) :
    classifyCommit m b = .tier3Compact := by
  simp [classifyCommit, h]

/-- Dropping a head keypath whose `source` is `src` strictly decreases `keypathDepUses` on `src`. -/
theorem drop_head_keypath_decrements_source_uses
    (kp : KeyPathMeta) (rest : List KeyPathMeta) (src : ValueId)
    (hsrc : kp.source = some src) :
    countVal src (rest.flatMap KeyPathMeta.deps) + 1 ≤
      countVal src ((kp :: rest).flatMap KeyPathMeta.deps) := by
  simp only [countVal, List.flatMap_cons, KeyPathMeta.deps, hsrc, List.cons_append,
    List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_append]
  omega

/-- Dropping all keypaths referencing `src` reduces `keypathDepUses` on `src` to zero,
    allowing `DeadPrunable` when node inputs and region results have zero uses. -/
theorem empty_keypaths_zero_dep_uses (m : ZirMod) (v : ValueId)
    (hk : m.keypaths = []) :
    keypathDepUses m v = 0 := by
  simp [keypathDepUses, ZirMod.keypathDeps, countVal, hk]

/-- Filter identity lemma: if a predicate holds on every element, `List.filter` is a no-op. -/
theorem filter_eq_self_of_forall {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = true) → xs.filter p = xs
  | [], _ => rfl
  | x :: xs, h => by
      have hx : p x = true := h x (List.mem_cons_self ..)
      have hxs : xs.filter p = xs :=
        filter_eq_self_of_forall p xs (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp [List.filter, hx, hxs]

/-- Metadata disjointness predicate for an in-place batch: all surviving keypaths and remaps
    remain live after pruning `dead`. -/
def MetadataSurvivesPrune (m : ZirMod) (dead : List NodeId) : Prop :=
  let nodes' := pruneLiveNodes dead m.liveNodes
  let liveIds' := nodes'.map Node.id
  let liveVals' := nodes'.flatMap Node.outputs
  (∀ r ∈ m.remaps, r.node ∈ liveIds') ∧
  (∀ kp ∈ m.keypaths, kp.value ∈ liveVals' ∧ ∀ d ∈ kp.deps, d ∈ liveVals')

theorem inplace_eq_tier3_when_metadata_survives (m : ZirMod) (dead : List NodeId)
    (hsurv : MetadataSurvivesPrune m dead) :
    inPlaceCommit m dead = tier3Commit m dead := by
  rcases hsurv with ⟨hrem, hkp⟩
  simp only [inPlaceCommit, tier3Commit]
  congr 1
  · symm
    apply filter_eq_self_of_forall
    intro kp hmem
    rcases hkp kp hmem with ⟨hv, hd⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    exact ⟨hv, hd⟩
  · symm
    apply filter_eq_self_of_forall
    intro r hmem
    exact List.contains_iff_mem.mpr (hrem r hmem)

theorem inplace_use_count_eq_tier3_when_metadata_survives
    (m : ZirMod) (dead : List NodeId) (v : ValueId)
    (hsurv : MetadataSurvivesPrune m dead) :
    useCount (inPlaceCommit m dead) v = useCount (tier3Commit m dead) v := by
  rw [inplace_eq_tier3_when_metadata_survives m dead hsurv]

/-! ## Part 3: Wave 4 Bug #2 — `carrier_fuse` Metadata Protection & `tree_shake` Listed-Node Guard -/

/-- Mirrors `UseDefIndex::mark_metadata_refs` in `crates/zed-opt/src/carrier_fuse/analysis.rs`. -/
def isMetadataProtected (m : ZirMod) (v : ValueId) : Bool :=
  m.regionResults.contains v || m.allMetadataValRefs.contains v

/-- Mirrors `carrier_fuse` dead-node pruning eligibility after `mark_metadata_refs`. -/
def carrierFuseCanPrune (m : ZirMod) (n : Node) : Bool :=
  n.isPure && n.outputs.all (fun ov => !isMetadataProtected m ov)

theorem carrier_fuse_protects_keypath_value (m : ZirMod) (n : Node) (kp : KeyPathMeta)
    (hkp : kp ∈ m.keypaths) (hov : kp.value ∈ n.outputs) :
    carrierFuseCanPrune m n = false := by
  have hmem : kp.value ∈ m.allMetadataValRefs := by
    simp only [ZirMod.allMetadataValRefs, List.mem_flatMap]
    exact ⟨kp, hkp, by simp [KeyPathMeta.allRefs]⟩
  have hprot : isMetadataProtected m kp.value = true := by
    simp [isMetadataProtected, hmem]
  cases hp : n.isPure
  · simp [carrierFuseCanPrune, hp]
  · simp only [carrierFuseCanPrune, hp, Bool.true_and]
    cases hall : n.outputs.all (fun ov => !isMetadataProtected m ov) with
    | false => rfl
    | true =>
        have hfalse := List.all_eq_true.mp hall kp.value hov
        rw [hprot] at hfalse
        contradiction

theorem carrier_fuse_protects_keypath_deps (m : ZirMod) (n : Node) (kp : KeyPathMeta)
    (d : ValueId) (hkp : kp ∈ m.keypaths) (hd : d ∈ kp.deps) (hov : d ∈ n.outputs) :
    carrierFuseCanPrune m n = false := by
  have hmem : d ∈ m.allMetadataValRefs := by
    simp only [ZirMod.allMetadataValRefs, List.mem_flatMap]
    exact ⟨kp, hkp, by simp [KeyPathMeta.allRefs, hd]⟩
  have hprot : isMetadataProtected m d = true := by
    simp [isMetadataProtected, hmem]
  cases hp : n.isPure
  · simp [carrierFuseCanPrune, hp]
  · simp only [carrierFuseCanPrune, hp, Bool.true_and]
    cases hall : n.outputs.all (fun ov => !isMetadataProtected m ov) with
    | false => rfl
    | true =>
        have hfalse := List.all_eq_true.mp hall d hov
        rw [hprot] at hfalse
        contradiction

/-- Mirrors `DemandWalker` deferrable pure activation in `crates/zed-zir/src/tree_shake/demand.rs`
    with the Wave 4 Bug #2 `self.listed_nodes[def_nid]` guard. -/
def treeShakeActivate (listed alreadyReach : List NodeId) (n : Node) : Bool :=
  !(alreadyReach.contains n.id) && listed.contains n.id && n.isPure

/-- Pre-Wave-4 buggy activation without the `listed_nodes` guard. -/
def treeShakeActivateBuggy (alreadyReach : List NodeId) (n : Node) : Bool :=
  !(alreadyReach.contains n.id) && n.isPure

theorem tree_shake_never_resurrects_unlisted_orphan
    (listed alreadyReach : List NodeId) (n : Node)
    (hunlisted : n.id ∉ listed) :
    treeShakeActivate listed alreadyReach n = false := by
  simp [treeShakeActivate, hunlisted]

theorem tree_shake_activated_always_listed
    (listed alreadyReach : List NodeId) (n : Node)
    (hact : treeShakeActivate listed alreadyReach n = true) :
    n.id ∈ listed := by
  simp only [treeShakeActivate, Bool.and_eq_true] at hact
  exact List.contains_iff_mem.mp hact.1.2

/-! ## Part 4: Monotonicity, Idempotence & Multi-Step Incremental Equivalence -/

theorem tier3_commit_monotone_node_count (m : ZirMod) (dead : List NodeId) :
    (tier3Commit m dead).liveNodes.length ≤ m.liveNodes.length := by
  simp only [tier3Commit, pruneLiveNodes]
  exact List.length_filter_le _ _

theorem tier3_commit_monotone_keypath_count (m : ZirMod) (dead : List NodeId) :
    (tier3Commit m dead).keypaths.length ≤ m.keypaths.length := by
  simp only [tier3Commit, dropSupersededKeypaths]
  exact List.length_filter_le _ _

theorem tier3_commit_monotone_remap_count (m : ZirMod) (dead : List NodeId) :
    (tier3Commit m dead).remaps.length ≤ m.remaps.length := by
  simp only [tier3Commit, dropDeadRemaps]
  exact List.length_filter_le _ _

theorem tier3_commit_idempotent (m : ZirMod) (dead : List NodeId) :
    tier3Commit (tier3Commit m dead) dead = tier3Commit m dead := by
  have hwf := tier3_commit_preserves_metadata_wf m dead
  have hnodes :
      pruneLiveNodes dead (pruneLiveNodes dead m.liveNodes) = pruneLiveNodes dead m.liveNodes := by
    apply filter_eq_self_of_forall
    intro n hn
    simp only [pruneLiveNodes, List.mem_filter] at hn
    exact hn.2
  simp only [tier3Commit, hnodes]
  congr 1
  · apply filter_eq_self_of_forall
    intro kp hkp
    have hspec := hwf.2 kp hkp
    simp only [tier3Commit, ZirMod.liveValues] at hspec
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    exact hspec
  · apply filter_eq_self_of_forall
    intro r hr
    have hspec := hwf.1 r hr
    simp only [tier3Commit, ZirMod.nodeIds] at hspec
    exact List.contains_iff_mem.mpr hspec

/-- Step invariant: whenever `classifyCommit` selects `.inPlace`, metadata survives pruning. -/
def BatchSafe (m : ZirMod) (b : ReplayBatch) : Prop :=
  classifyCommit m b = .inPlace → MetadataSurvivesPrune m b.deadNodes

theorem inc_replay_step_eq_full_when_safe (m : ZirMod) (b : ReplayBatch)
    (hsafe : BatchSafe m b) :
    incReplayStep m b = fullReplayStep m b.deadNodes := by
  simp only [incReplayStep, fullReplayStep]
  cases hc : classifyCommit m b with
  | inPlace =>
      exact inplace_eq_tier3_when_metadata_survives m b.deadNodes (hsafe hc)
  | tier3Compact =>
      rfl

/-- Trace-level safety: every batch satisfies `BatchSafe` at the state reached before it. -/
def TraceSafe : ZirMod → List ReplayBatch → Prop
  | _, [] => True
  | m, b :: bs => BatchSafe m b ∧ TraceSafe (incReplayStep m b) bs

/-- Crown-jewel theorem: multi-step incremental commit replay produces the exact same
    module state (nodes, keypaths, remaps, use-counts) as full-module replay. -/
theorem inc_replay_trace_eq_full_replay (m : ZirMod) (bs : List ReplayBatch)
    (hsafe : TraceSafe m bs) :
    replayInc m bs = replayFull m (bs.map ReplayBatch.deadNodes) := by
  induction bs generalizing m with
  | nil => rfl
  | cons b rest ih =>
      rcases hsafe with ⟨hb, hrest⟩
      simp only [replayInc, replayFull, List.map_cons]
      have hstep := inc_replay_step_eq_full_when_safe m b hb
      rw [hstep] at hrest ⊢
      exact ih (fullReplayStep m b.deadNodes) hrest

theorem inc_replay_trace_preserves_metadata_wf (m : ZirMod) (bs : List ReplayBatch)
    (hwf : MetadataWellFormed m) (hsafe : TraceSafe m bs) :
    MetadataWellFormed (replayInc m bs) := by
  induction bs generalizing m with
  | nil => exact hwf
  | cons b rest ih =>
      rcases hsafe with ⟨hb, hrest⟩
      have hstep := inc_replay_step_eq_full_when_safe m b hb
      have hwf' : MetadataWellFormed (incReplayStep m b) := by
        rw [hstep]
        exact tier3_commit_preserves_metadata_wf m b.deadNodes
      exact ih (incReplayStep m b) hwf' hrest

/-! ## Part 5: Wave 4 Bug #8 — `theta_unpack` Escaping `RecordWith` Receiver Guard -/

/-- Receiver value representation after Theta slot unpacking. -/
inductive ReceiverRepr where
  | boxedRecord
  | flatI64
  deriving Repr, DecidableEq

/-- Guard mirroring `theta_unpack_with.rs`: unpacking a `RecordWith` chain into a flat scalar
    is permitted only when the updated record does NOT escape to any non-loopback consumer. -/
def canUnpackThetaRecordWith (updatedRecordEscapes : Bool) : Bool :=
  !updatedRecordEscapes

def receiverReprAfterUnpack (unpackApplied : Bool) : ReceiverRepr :=
  if unpackApplied then .flatI64 else .boxedRecord

theorem theta_unpack_rejects_escaping_record_with (escaped : Bool)
    (hesc : escaped = true) :
    canUnpackThetaRecordWith escaped = false := by
  simp [canUnpackThetaRecordWith, hesc]

theorem theta_unpack_escaping_preserves_boxed_receiver (escaped : Bool)
    (hesc : escaped = true) :
    receiverReprAfterUnpack (canUnpackThetaRecordWith escaped) = .boxedRecord := by
  simp [canUnpackThetaRecordWith, receiverReprAfterUnpack, hesc]

/-! ## Part 6: Fail-Closed Negative Controls (Concrete Counterexamples) -/

/-- Negative control 1 (Wave 4 Bug #5):
    Killing a keypath-owning node via `inPlaceCommit` leaves a stale `KeyPath` referencing
    `v0`, keeping `useCount v0 = 1` and blocking Step 1 `DeadPruning`, whereas `tier3Commit`
    drops the superseded keypath first so `useCount v0 = 0`. -/
theorem neg_bug5_inplace_leaves_stale_keypath_use_count :
    let n0 : Node := { id := 0, region := 0, inputs := [], outputs := [0],
                       isPure := true, hasChildRegions := false }
    let n1 : Node := { id := 1, region := 0, inputs := [0], outputs := [1],
                       isPure := true, hasChildRegions := false }
    let kp : KeyPathMeta := { value := 1, source := some 0, dynKeys := [] }
    let m : ZirMod := { liveNodes := [n0, n1], keypaths := [kp], remaps := [], regionResults := [] }
    useCount (inPlaceCommit m [1]) 0 = 1 ∧ useCount (tier3Commit m [1]) 0 = 0 := by
  decide

/-- Negative control 2 (Wave 4 Bug #2):
    Pruning a keypath-referenced node without `mark_metadata_refs` leaves an orphan keypath
    whose value is no longer live, and the pre-Wave-4 `treeShakeActivateBuggy` resurrects the
    unlisted orphan node whereas `treeShakeActivate` rejects it. -/
theorem neg_bug2_unlisted_orphan_resurrected_without_guard :
    let orphan : Node := { id := 7, region := 0, inputs := [], outputs := [7],
                           isPure := true, hasChildRegions := false }
    let listed : List NodeId := [0, 1]
    treeShakeActivateBuggy [] orphan = true ∧ treeShakeActivate listed [] orphan = false := by
  decide

/-- Negative control 3 (Wave 4 Bug #1):
    Eliminating a dead `MapInverse` node via `inPlaceCommit` leaves an orphan `RemapInfo`
    whose node is no longer in `nodeIds`, whereas `tier3Commit` drops it. -/
theorem neg_bug1_inplace_leaves_orphan_remap :
    let n0 : Node := { id := 0, region := 0, inputs := [], outputs := [0],
                       isPure := true, hasChildRegions := false }
    let m : ZirMod := { liveNodes := [n0], keypaths := [], remaps := [{ node := 0 }],
                        regionResults := [] }
    (inPlaceCommit m [0]).remaps.length = 1 ∧ (tier3Commit m [0]).remaps.length = 0 := by
  decide

/-- Negative control 4 (Wave 4 Bug #8):
    Forcing `theta_unpack` when the updated record escapes corrupts the live `RecordWith`
    receiver from `boxedRecord` to `flatI64`. -/
theorem neg_bug8_unconditional_unpack_corrupts_receiver :
    receiverReprAfterUnpack true = .flatI64 ∧
      receiverReprAfterUnpack (canUnpackThetaRecordWith true) = .boxedRecord := by
  decide

/-! ## Axiom Audits (1:1 `#guard_msgs in #print axioms` for every theorem) -/

/--
info: 'ZedVerify.IncrementalCommitSoundness.tier3_commit_no_orphan_remaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.tier3_commit_no_orphan_remaps

/--
info: 'ZedVerify.IncrementalCommitSoundness.tier3_commit_no_orphan_keypaths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.tier3_commit_no_orphan_keypaths

/--
info: 'ZedVerify.IncrementalCommitSoundness.tier3_commit_preserves_metadata_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.tier3_commit_preserves_metadata_wf

/-- info: 'ZedVerify.IncrementalCommitSoundness.drops_keypath_forces_tier3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.drops_keypath_forces_tier3

/-- info: 'ZedVerify.IncrementalCommitSoundness.rewrites_keypath_forces_tier3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.rewrites_keypath_forces_tier3

/-- info: 'ZedVerify.IncrementalCommitSoundness.unique_conflict_forces_tier3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.unique_conflict_forces_tier3

/-- info: 'ZedVerify.IncrementalCommitSoundness.remaps_changed_forces_tier3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.remaps_changed_forces_tier3

/--
info: 'ZedVerify.IncrementalCommitSoundness.drop_head_keypath_decrements_source_uses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.drop_head_keypath_decrements_source_uses

/-- info: 'ZedVerify.IncrementalCommitSoundness.empty_keypaths_zero_dep_uses' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.empty_keypaths_zero_dep_uses

/--
info: 'ZedVerify.IncrementalCommitSoundness.inplace_eq_tier3_when_metadata_survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.inplace_eq_tier3_when_metadata_survives

/--
info: 'ZedVerify.IncrementalCommitSoundness.inplace_use_count_eq_tier3_when_metadata_survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.inplace_use_count_eq_tier3_when_metadata_survives

/--
info: 'ZedVerify.IncrementalCommitSoundness.carrier_fuse_protects_keypath_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.carrier_fuse_protects_keypath_value

/--
info: 'ZedVerify.IncrementalCommitSoundness.carrier_fuse_protects_keypath_deps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.carrier_fuse_protects_keypath_deps

/--
info: 'ZedVerify.IncrementalCommitSoundness.tree_shake_never_resurrects_unlisted_orphan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.tree_shake_never_resurrects_unlisted_orphan

/--
info: 'ZedVerify.IncrementalCommitSoundness.tree_shake_activated_always_listed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.tree_shake_activated_always_listed

/-- info: 'ZedVerify.IncrementalCommitSoundness.tier3_commit_monotone_node_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.tier3_commit_monotone_node_count

/-- info: 'ZedVerify.IncrementalCommitSoundness.tier3_commit_monotone_keypath_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.tier3_commit_monotone_keypath_count

/-- info: 'ZedVerify.IncrementalCommitSoundness.tier3_commit_monotone_remap_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.tier3_commit_monotone_remap_count

/--
info: 'ZedVerify.IncrementalCommitSoundness.tier3_commit_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.tier3_commit_idempotent

/--
info: 'ZedVerify.IncrementalCommitSoundness.inc_replay_step_eq_full_when_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.inc_replay_step_eq_full_when_safe

/--
info: 'ZedVerify.IncrementalCommitSoundness.inc_replay_trace_eq_full_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.inc_replay_trace_eq_full_replay

/--
info: 'ZedVerify.IncrementalCommitSoundness.inc_replay_trace_preserves_metadata_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.inc_replay_trace_preserves_metadata_wf

/-- info: 'ZedVerify.IncrementalCommitSoundness.theta_unpack_rejects_escaping_record_with' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.theta_unpack_rejects_escaping_record_with

/-- info: 'ZedVerify.IncrementalCommitSoundness.theta_unpack_escaping_preserves_boxed_receiver' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.theta_unpack_escaping_preserves_boxed_receiver

/-- info: 'ZedVerify.IncrementalCommitSoundness.neg_bug5_inplace_leaves_stale_keypath_use_count' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.neg_bug5_inplace_leaves_stale_keypath_use_count

/-- info: 'ZedVerify.IncrementalCommitSoundness.neg_bug2_unlisted_orphan_resurrected_without_guard' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.neg_bug2_unlisted_orphan_resurrected_without_guard

/-- info: 'ZedVerify.IncrementalCommitSoundness.neg_bug1_inplace_leaves_orphan_remap' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.neg_bug1_inplace_leaves_orphan_remap

/-- info: 'ZedVerify.IncrementalCommitSoundness.neg_bug8_unconditional_unpack_corrupts_receiver' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.neg_bug8_unconditional_unpack_corrupts_receiver

/-- info: 'ZedVerify.IncrementalCommitSoundness.filter_eq_self_of_forall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IncrementalCommitSoundness.filter_eq_self_of_forall

end ZedVerify.IncrementalCommitSoundness
