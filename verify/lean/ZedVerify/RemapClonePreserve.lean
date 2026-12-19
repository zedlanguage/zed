/-
  Zero-Trust Lean 4 Proofs:
  ZIR Node/Region Cloning Preserves `NodeRemapInfo` Metadata & Remap Well-Formedness (Bug #11).
  Formalizes `copy_node_remap_info` across ZIR node/region cloning passes
  (`inline_small`, `closure_defunc`, `codec_fuse`, `rc_specialize`, `interproc_sroa`, `sm_fuse`),
  dead-lambda tree-shaking compaction (`tree_shake::meta::remap_remaps`), and negative
  counterexamples proving omitting `copy_node_remap_info` breaks `validate_module`.
  Zero-trust Lean 4 proofs for ZedPL/zedc.
-/
namespace ZedVerify.RemapClonePreserve

/-! ## 1. ZIR Remap Primitive & Metadata Model -/
inductive PrimOp where
  | reindex | group | discard | mapInverse | mapImage | classes | other (tag : Nat)
  deriving DecidableEq, Repr

def PrimOp.isRemapPrim : PrimOp → Bool
  | .reindex | .group | .discard | .mapInverse | .mapImage | .classes => true
  | .other _ => false

def PrimOp.requiresRemapMeta : PrimOp → Bool
  | .reindex | .group | .discard | .classes => true
  | .mapInverse | .mapImage | .other _ => false

inductive ZirRemapOp where
  | reindex (hasValFn : Bool) | group | discard (topDown : Bool) | inverse | image | classes (mode : Nat)
  deriving DecidableEq, Repr

def ZirRemapOp.expectedPrim : ZirRemapOp → PrimOp
  | .reindex _ => .reindex | .group => .group | .discard _ => .discard
  | .inverse => .mapInverse | .image => .mapImage | .classes _ => .classes

inductive EdgeInvertibility where
  | bijective | injective | finitelyInvertible | backlinked
  deriving DecidableEq, Repr

structure InjectivityCert where
  catalogEntry : Nat
  invertibility : EdgeInvertibility
  structValid : Bool
  requiresCollisionAtom : Bool
  powerDomainValid : Bool
  isLayoutBijection : Bool
  isAffine : Bool
  deriving DecidableEq, Repr

inductive LineageTransform where
  | preserve | widen | drop | repack (validBijection : Bool)
  deriving DecidableEq, Repr

def LineageTransform.isValid : LineageTransform → Bool
  | .repack ok => ok
  | _ => true

inductive EmptyLevelPolicy where
  | preserveEmpty | dropExplicit
  deriving DecidableEq, Repr

structure NodeRemapInfo where
  node : Nat
  op : ZirRemapOp
  cert : Option InjectivityCert
  lineage : LineageTransform
  emptyLevelPolicy : EmptyLevelPolicy
  mayCollide : Bool
  deriving DecidableEq, Repr

def NodeRemapInfo.sameMetadata (a b : NodeRemapInfo) : Prop :=
  a.op = b.op ∧ a.cert = b.cert ∧ a.lineage = b.lineage ∧
    a.emptyLevelPolicy = b.emptyLevelPolicy ∧ a.mayCollide = b.mayCollide

def NodeRemapInfo.isFusibleLogicalOp (r : NodeRemapInfo) : Bool :=
  !r.mayCollide && match r.op with
    | .reindex _ | .group | .discard _ => true | .inverse | .image | .classes _ => false

def NodeRemapInfo.isLayoutBijection (r : NodeRemapInfo) : Bool :=
  !r.mayCollide && match r.cert with | some c => c.isLayoutBijection | none => false

def NodeRemapInfo.isAffineLayoutBijection (r : NodeRemapInfo) : Bool :=
  r.isLayoutBijection && match r.cert with | some c => c.isAffine | none => false

structure ZirNode where
  id : Nat
  region : Nat
  prim : PrimOp
  arity : Nat
  deriving DecidableEq, Repr

structure ZirModule where
  nodes : List ZirNode
  remaps : List NodeRemapInfo
  deriving DecidableEq, Repr

/-! ## 2. Lookup Helpers & `validate_module` Remap Well-Formedness -/
def findNode (nodes : List ZirNode) (nid : Nat) : Option ZirNode := nodes.find? (fun n => n.id == nid)
def findRemap (remaps : List NodeRemapInfo) (nid : Nat) : Option NodeRemapInfo := remaps.find? (fun r => r.node == nid)
def countRemapsFor (remaps : List NodeRemapInfo) (nid : Nat) : Nat := (remaps.filter (fun r => r.node == nid)).length
def UniqueNodeIds (nodes : List ZirNode) : Prop := (nodes.map ZirNode.id).Nodup
def UniqueRemapNodes (remaps : List NodeRemapInfo) : Prop := (remaps.map NodeRemapInfo.node).Nodup
def FreshNodeId (nodes : List ZirNode) (nid : Nat) : Prop := nid ∉ nodes.map ZirNode.id

def ValidRemapEntry (nodes : List ZirNode) (r : NodeRemapInfo) : Prop :=
  (∃ n, findNode nodes r.node = some n ∧ n.prim = r.op.expectedPrim) ∧
  (∀ hasValFn, r.op = .reindex hasValFn →
    (∃ n, findNode nodes r.node = some n ∧ n.arity = if hasValFn then 3 else 2) ∧ r.cert.isSome = true) ∧
  (∀ c, r.cert = some c →
    c.structValid = true ∧ (c.requiresCollisionAtom = true → r.mayCollide = true) ∧ c.powerDomainValid = true) ∧
  r.lineage.isValid = true

def RequiredRemapsPresent (nodes : List ZirNode) (remaps : List NodeRemapInfo) : Prop :=
  ∀ n ∈ nodes, n.prim.requiresRemapMeta = true → (findRemap remaps n.id).isSome = true

def ModuleRemapWF (m : ZirModule) : Prop :=
  UniqueNodeIds m.nodes ∧ UniqueRemapNodes m.remaps ∧
  (∀ r ∈ m.remaps, ValidRemapEntry m.nodes r) ∧ RequiredRemapsPresent m.nodes m.remaps

/-! ## 3. Core List & Lookup Preservation Lemmas -/
private theorem findNode_id {nodes : List ZirNode} {nid : Nat} {n : ZirNode}
    (h : findNode nodes nid = some n) : n.id = nid :=
  eq_of_beq (List.find?_some (p := fun (x : ZirNode) => x.id == nid) h)

private theorem findRemap_node {remaps : List NodeRemapInfo} {nid : Nat} {r : NodeRemapInfo}
    (h : findRemap remaps nid = some r) : r.node = nid :=
  eq_of_beq (List.find?_some (p := fun (x : NodeRemapInfo) => x.node == nid) h)

private theorem find?_eq_none_of_not_mem {α : Type} (l : List α) (f : α → Nat) (k : Nat)
    (h : k ∉ l.map f) : l.find? (fun x => f x == k) = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : (f a == k) = false := beq_false_of_ne (Ne.symm h.1)
      simp only [List.find?_cons, hne]; exact ih h.2

private theorem find?_mem_of_nodup {α : Type} (l : List α) (f : α → Nat) (a : α)
    (hnodup : (l.map f).Nodup) (hmem : a ∈ l) : l.find? (fun x => f x == f a) = some a := by
  induction l with
  | nil => cases hmem
  | cons x t ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp
      · have hne : f x ≠ f a := fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨a, htail, rfl⟩)
        have hbf : (f x == f a) = false := beq_false_of_ne hne
        simp only [List.find?_cons, hbf]; exact ih hnodup.2 htail

private theorem findNode_mem_of_nodup (nodes : List ZirNode) (n : ZirNode)
    (huniq : UniqueNodeIds nodes) (hmem : n ∈ nodes) : findNode nodes n.id = some n :=
  find?_mem_of_nodup nodes ZirNode.id n huniq hmem

private theorem findRemap_mem_of_nodup (remaps : List NodeRemapInfo) (r : NodeRemapInfo)
    (huniq : UniqueRemapNodes remaps) (hmem : r ∈ remaps) : findRemap remaps r.node = some r :=
  find?_mem_of_nodup remaps NodeRemapInfo.node r huniq hmem

private theorem find?_append_left_some {α : Type} (l₁ l₂ : List α) (p : α → Bool) (a : α)
    (h : l₁.find? p = some a) : (l₁ ++ l₂).find? p = some a := by
  rw [List.find?_append, h]; rfl

private theorem find?_append_of_not_mem {α : Type} (l : List α) (f : α → Nat) (a : α)
    (hfresh : f a ∉ l.map f) : (l ++ [a]).find? (fun x => f x == f a) = some a := by
  rw [List.find?_append, find?_eq_none_of_not_mem l f (f a) hfresh]; simp

private theorem nodup_append_singleton {α : Type} (l : List α) (a : α)
    (hnodup : l.Nodup) (hfresh : a ∉ l) : (l ++ [a]).Nodup := by
  rw [List.nodup_append]; refine ⟨hnodup, by simp, ?_⟩
  intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
  exact fun heq => hfresh (heq ▸ hx)

private theorem countRemapsFor_eq_one_of_nodup (remaps : List NodeRemapInfo) (r : NodeRemapInfo)
    (hnodup : UniqueRemapNodes remaps) (hmem : r ∈ remaps) : countRemapsFor remaps r.node = 1 := by
  unfold countRemapsFor
  induction remaps with
  | nil => cases hmem
  | cons x t ih =>
      simp only [UniqueRemapNodes, List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
        have hzero : (t.filter (fun y => y.node == r.node)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy hbeq; exact hnodup.1 (List.mem_map.mpr ⟨y, hy, eq_of_beq hbeq⟩)
        omega
      · have hne : x.node ≠ r.node := fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨r, htail, rfl⟩)
        have hbf : (x.node == r.node) = false := beq_false_of_ne hne
        simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte]; exact ih hnodup.2 htail

/-- Theorem 1: A fresh node ID cannot appear in `m.remaps` of a well-formed module. -/
theorem fresh_node_not_in_remaps (m : ZirModule) (newNid : Nat)
    (hwf : ModuleRemapWF m) (hfresh : FreshNodeId m.nodes newNid) :
    newNid ∉ m.remaps.map NodeRemapInfo.node := by
  intro hmem; rcases List.mem_map.mp hmem with ⟨r, hr, hrid⟩
  rcases (hwf.2.2.1 r hr).1 with ⟨n, hfind, _⟩
  exact hfresh (List.mem_map.mpr ⟨n, List.mem_of_find?_eq_some hfind, by rw [findNode_id hfind, hrid]⟩)
/--
info: 'ZedVerify.RemapClonePreserve.fresh_node_not_in_remaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.fresh_node_not_in_remaps

/-! ## 4. `copy_node_remap_info` & Single-Node Cloning Soundness (Bug #11) -/
def copyNodeRemapInfo (remaps : List NodeRemapInfo) (srcNid newNid : Nat) : List NodeRemapInfo :=
  match findRemap remaps srcNid with
  | some info => remaps ++ [{ info with node := newNid }]
  | none => remaps

def cloneNodeWithRemap (m : ZirModule) (srcNid newNid newRegion : Nat) : ZirModule :=
  match findNode m.nodes srcNid with
  | some src =>
      { nodes := m.nodes ++ [{ src with id := newNid, region := newRegion }]
        remaps := copyNodeRemapInfo m.remaps srcNid newNid }
  | none => m

/-- Theorem 2: `copyNodeRemapInfo` preserves all existing remap lookups on other node IDs. -/
theorem copyNodeRemapInfo_preserves_existing (remaps : List NodeRemapInfo)
    (srcNid newNid nid : Nat) (hne : nid ≠ newNid) :
    findRemap (copyNodeRemapInfo remaps srcNid newNid) nid = findRemap remaps nid := by
  unfold copyNodeRemapInfo
  cases findRemap remaps srcNid with
  | none => rfl
  | some info =>
      unfold findRemap; rw [List.find?_append]
      cases remaps.find? (fun r => r.node == nid) with
      | some _ => rfl
      | none => have hbf : (newNid == nid) = false := beq_false_of_ne (Ne.symm hne); simp [hbf]
/--
info: 'ZedVerify.RemapClonePreserve.copyNodeRemapInfo_preserves_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.copyNodeRemapInfo_preserves_existing

/-- Theorem 3: `copyNodeRemapInfo` attaches an exact metadata copy onto `newNid`. -/
theorem copyNodeRemapInfo_clones_metadata (remaps : List NodeRemapInfo)
    (srcNid newNid : Nat) (info : NodeRemapInfo)
    (hsrc : findRemap remaps srcNid = some info) (hfresh : newNid ∉ remaps.map NodeRemapInfo.node) :
    findRemap (copyNodeRemapInfo remaps srcNid newNid) newNid = some { info with node := newNid } ∧
    info.sameMetadata { info with node := newNid } := by
  unfold copyNodeRemapInfo; rw [hsrc]
  exact ⟨find?_append_of_not_mem remaps NodeRemapInfo.node { info with node := newNid } hfresh,
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
/--
info: 'ZedVerify.RemapClonePreserve.copyNodeRemapInfo_clones_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.copyNodeRemapInfo_clones_metadata

/-- Theorem 4: Cloned `NodeRemapInfo` preserves fusion, layout-bijection, and affine-bijection predicates. -/
theorem cloned_remap_preserves_predicates (info : NodeRemapInfo) (newNid : Nat) :
    let cloned := { info with node := newNid }
    cloned.isFusibleLogicalOp = info.isFusibleLogicalOp ∧
    cloned.isLayoutBijection = info.isLayoutBijection ∧
    cloned.isAffineLayoutBijection = info.isAffineLayoutBijection ∧
    cloned.mayCollide = info.mayCollide ∧ cloned.lineage = info.lineage ∧
    cloned.emptyLevelPolicy = info.emptyLevelPolicy :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/--
info: 'ZedVerify.RemapClonePreserve.cloned_remap_preserves_predicates' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.cloned_remap_preserves_predicates

/-- Theorem 5: `copyNodeRemapInfo` preserves uniqueness of remap node IDs. -/
theorem copyNodeRemapInfo_preserves_unique (remaps : List NodeRemapInfo) (srcNid newNid : Nat)
    (huniq : UniqueRemapNodes remaps) (hfresh : newNid ∉ remaps.map NodeRemapInfo.node) :
    UniqueRemapNodes (copyNodeRemapInfo remaps srcNid newNid) := by
  unfold copyNodeRemapInfo UniqueRemapNodes at *
  cases findRemap remaps srcNid with
  | none => exact huniq
  | some info =>
      rw [List.map_append, List.map_singleton]
      exact nodup_append_singleton (remaps.map NodeRemapInfo.node) newNid huniq hfresh
/--
info: 'ZedVerify.RemapClonePreserve.copyNodeRemapInfo_preserves_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.copyNodeRemapInfo_preserves_unique

/-- Theorem 6: Cloned remap node has multiplicity exactly 1 in the remap table. -/
theorem copyNodeRemapInfo_unique_count (remaps : List NodeRemapInfo)
    (srcNid newNid : Nat) (info : NodeRemapInfo)
    (huniq : UniqueRemapNodes remaps) (hsrc : findRemap remaps srcNid = some info)
    (hfresh : newNid ∉ remaps.map NodeRemapInfo.node) :
    countRemapsFor (copyNodeRemapInfo remaps srcNid newNid) newNid = 1 := by
  have huniq' := copyNodeRemapInfo_preserves_unique remaps srcNid newNid huniq hfresh
  have hmem : { info with node := newNid } ∈ copyNodeRemapInfo remaps srcNid newNid := by
    unfold copyNodeRemapInfo; rw [hsrc]; exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  exact countRemapsFor_eq_one_of_nodup _ { info with node := newNid } huniq' hmem
/--
info: 'ZedVerify.RemapClonePreserve.copyNodeRemapInfo_unique_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.copyNodeRemapInfo_unique_count

private theorem validRemapEntry_append_node (nodes : List ZirNode) (extra : ZirNode)
    (r : NodeRemapInfo) (hvalid : ValidRemapEntry nodes r) : ValidRemapEntry (nodes ++ [extra]) r := by
  rcases hvalid with ⟨⟨n, hfind, hprim⟩, hreidx, hcert, hlin⟩
  refine ⟨⟨n, find?_append_left_some nodes [extra] _ n hfind, hprim⟩, ?_, hcert, hlin⟩
  intro hasValFn hop; rcases hreidx hasValFn hop with ⟨⟨n', hfind', har⟩, hsome⟩
  exact ⟨⟨n', find?_append_left_some nodes [extra] _ n' hfind', har⟩, hsome⟩

/-- Theorem 7: `cloneNodeWithRemap` preserves full module remap well-formedness (`validate_module`). -/
theorem cloneNodeWithRemap_preserves_wf (m : ZirModule) (srcNid newNid newRegion : Nat)
    (hwf : ModuleRemapWF m) (hfresh : FreshNodeId m.nodes newNid) :
    ModuleRemapWF (cloneNodeWithRemap m srcNid newNid newRegion) := by
  unfold cloneNodeWithRemap
  cases hsrc : findNode m.nodes srcNid with
  | none => exact hwf
  | some src =>
      have hsrcMem : src ∈ m.nodes := List.mem_of_find?_eq_some hsrc
      have hsrcId : src.id = srcNid := findNode_id hsrc
      have hfreshR := fresh_node_not_in_remaps m newNid hwf hfresh
      let dst : ZirNode := { src with id := newNid, region := newRegion }
      have huniqN : UniqueNodeIds (m.nodes ++ [dst]) := by
        unfold UniqueNodeIds; rw [List.map_append, List.map_singleton]
        exact nodup_append_singleton (m.nodes.map ZirNode.id) newNid hwf.1 hfresh
      have huniqR := copyNodeRemapInfo_preserves_unique m.remaps srcNid newNid hwf.2.1 hfreshR
      have hfindDst : findNode (m.nodes ++ [dst]) newNid = some dst :=
        find?_append_of_not_mem m.nodes ZirNode.id dst hfresh
      have hallValid : ∀ r ∈ copyNodeRemapInfo m.remaps srcNid newNid, ValidRemapEntry (m.nodes ++ [dst]) r := by
        intro r hr; unfold copyNodeRemapInfo at hr
        cases hrm : findRemap m.remaps srcNid with
        | none => rw [hrm] at hr; exact validRemapEntry_append_node m.nodes dst r (hwf.2.2.1 r hr)
        | some info =>
            rw [hrm] at hr
            rcases List.mem_append.mp hr with hold | hnew
            · exact validRemapEntry_append_node m.nodes dst r (hwf.2.2.1 r hold)
            · simp only [List.mem_singleton] at hnew; subst hnew
              have hinfoId : info.node = srcNid := findRemap_node hrm
              rcases hwf.2.2.1 info (List.mem_of_find?_eq_some hrm) with ⟨⟨n0, hf0, hp0⟩, hre0, hc0, hl0⟩
              rw [hinfoId, hsrc] at hf0; injection hf0 with hnsrc; subst hnsrc
              refine ⟨⟨dst, hfindDst, hp0⟩, ?_, hc0, hl0⟩
              intro hasValFn hop; rcases hre0 hasValFn hop with ⟨⟨n1, hf1, har1⟩, hsome1⟩
              rw [hinfoId, hsrc] at hf1; injection hf1 with hnsrc1; subst hnsrc1
              exact ⟨⟨dst, hfindDst, har1⟩, hsome1⟩
      have hreq : RequiredRemapsPresent (m.nodes ++ [dst]) (copyNodeRemapInfo m.remaps srcNid newNid) := by
        intro n hn hneeds
        rcases List.mem_append.mp hn with hold | hnew
        · have hne : n.id ≠ newNid := fun heq => hfresh (heq ▸ List.mem_map.mpr ⟨n, hold, rfl⟩)
          rw [copyNodeRemapInfo_preserves_existing m.remaps srcNid newNid n.id hne]
          exact hwf.2.2.2 n hold hneeds
        · simp only [List.mem_singleton] at hnew; subst hnew
          have hsrcReq : (findRemap m.remaps srcNid).isSome = true := by
            rw [← hsrcId]; exact hwf.2.2.2 src hsrcMem hneeds
          cases hrm : findRemap m.remaps srcNid with
          | none => rw [hrm] at hsrcReq; cases hsrcReq
          | some info =>
              rw [(copyNodeRemapInfo_clones_metadata m.remaps srcNid newNid info hrm hfreshR).1]; rfl
      exact ⟨huniqN, huniqR, hallValid, hreq⟩
/--
info: 'ZedVerify.RemapClonePreserve.cloneNodeWithRemap_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.cloneNodeWithRemap_preserves_wf

/-- Theorem 8: Every cloned remap primitive (`Reindex`, `Group`, `Discard`, `MapInverse`,
    `MapImage`, `Classes`) retains a unique matching `NodeRemapInfo` with identical metadata. -/
theorem cloneNodeWithRemap_all_six_prims_retain_meta (m : ZirModule)
    (src : ZirNode) (info : NodeRemapInfo) (newNid newRegion : Nat)
    (hwf : ModuleRemapWF m) (hsrcMem : src ∈ m.nodes) (hprim : src.prim.isRemapPrim = true)
    (hinfo : findRemap m.remaps src.id = some info) (hfresh : FreshNodeId m.nodes newNid) :
    let m' := cloneNodeWithRemap m src.id newNid newRegion
    findRemap m'.remaps newNid = some { info with node := newNid } ∧
    countRemapsFor m'.remaps newNid = 1 ∧ info.sameMetadata { info with node := newNid } ∧
    (∃ dst, findNode m'.nodes newNid = some dst ∧ dst.prim = src.prim ∧ dst.prim.isRemapPrim = true) := by
  have hfindSrc := findNode_mem_of_nodup m.nodes src hwf.1 hsrcMem
  have hfreshR := fresh_node_not_in_remaps m newNid hwf hfresh
  dsimp only [cloneNodeWithRemap]; rw [hfindSrc]
  have hcl := copyNodeRemapInfo_clones_metadata m.remaps src.id newNid info hinfo hfreshR
  have hcnt := copyNodeRemapInfo_unique_count m.remaps src.id newNid info hwf.2.1 hinfo hfreshR
  have hdst := find?_append_of_not_mem m.nodes ZirNode.id { src with id := newNid, region := newRegion } hfresh
  exact ⟨hcl.1, hcnt, hcl.2, ⟨{ src with id := newNid, region := newRegion }, hdst, rfl, hprim⟩⟩
/--
info: 'ZedVerify.RemapClonePreserve.cloneNodeWithRemap_all_six_prims_retain_meta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.cloneNodeWithRemap_all_six_prims_retain_meta

/-! ## 5. Deep Region Cloning & Multi-Pass Composition -/
structure CloneStep where
  srcNid : Nat
  newNid : Nat
  newRegion : Nat
  deriving DecidableEq, Repr

def cloneRegionPlan (m : ZirModule) : List CloneStep → ZirModule
  | [] => m
  | step :: rest => cloneRegionPlan (cloneNodeWithRemap m step.srcNid step.newNid step.newRegion) rest

def FreshPlan (nodes : List ZirNode) : List CloneStep → Prop
  | [] => True
  | step :: rest => FreshNodeId nodes step.newNid ∧ (∀ s ∈ rest, s.newNid ≠ step.newNid) ∧ FreshPlan nodes rest

private theorem freshPlan_step (m : ZirModule) (step : CloneStep) (rest : List CloneStep)
    (hplan : FreshPlan m.nodes (step :: rest)) :
    FreshPlan (cloneNodeWithRemap m step.srcNid step.newNid step.newRegion).nodes rest := by
  rcases hplan with ⟨_, hdisj, hrest⟩
  have hsub : ∀ nid, nid ≠ step.newNid → FreshNodeId m.nodes nid →
      FreshNodeId (cloneNodeWithRemap m step.srcNid step.newNid step.newRegion).nodes nid := by
    intro nid hne hfr; unfold cloneNodeWithRemap FreshNodeId at *
    cases findNode m.nodes step.srcNid with
    | none => exact hfr
    | some _ =>
        rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
        intro hmem; rcases hmem with hold | heq; exact hfr hold; exact hne heq
  induction rest with
  | nil => trivial
  | cons s tl ih =>
      rcases hrest with ⟨hsfr, hsdisj, htl⟩
      refine ⟨hsub s.newNid (hdisj s (List.mem_cons.mpr (Or.inl rfl))) hsfr, hsdisj, ?_⟩
      exact ih (fun x hx => hdisj x (List.mem_cons.mpr (Or.inr hx))) htl

/-- Theorem 9: Deep region cloning over any fresh clone plan preserves `ModuleRemapWF`. -/
theorem cloneRegionPlan_preserves_wf (m : ZirModule) (plan : List CloneStep)
    (hwf : ModuleRemapWF m) (hplan : FreshPlan m.nodes plan) :
    ModuleRemapWF (cloneRegionPlan m plan) := by
  induction plan generalizing m with
  | nil => exact hwf
  | cons step rest ih =>
      exact ih _ (cloneNodeWithRemap_preserves_wf m step.srcNid step.newNid step.newRegion hwf hplan.1)
        (freshPlan_step m step rest hplan)
/--
info: 'ZedVerify.RemapClonePreserve.cloneRegionPlan_preserves_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.cloneRegionPlan_preserves_wf

/-- Theorem 10: Sequential composition of cloning passes preserves `ModuleRemapWF`. -/
theorem clone_pass_chain_preserves_wf (m : ZirModule) (p1 p2 : List CloneStep)
    (hwf : ModuleRemapWF m) (hp1 : FreshPlan m.nodes p1)
    (hp2 : FreshPlan (cloneRegionPlan m p1).nodes p2) :
    ModuleRemapWF (cloneRegionPlan (cloneRegionPlan m p1) p2) :=
  cloneRegionPlan_preserves_wf _ p2 (cloneRegionPlan_preserves_wf m p1 hwf hp1) hp2
/--
info: 'ZedVerify.RemapClonePreserve.clone_pass_chain_preserves_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.clone_pass_chain_preserves_wf

/-- Theorem 11: Any existing remap entry in `m` remains unchanged after a fresh region clone. -/
theorem cloneRegionPlan_preserves_existing_remap (m : ZirModule) (plan : List CloneStep)
    (nid : Nat) (hmem : nid ∈ m.nodes.map ZirNode.id) (hplan : FreshPlan m.nodes plan) :
    findRemap (cloneRegionPlan m plan).remaps nid = findRemap m.remaps nid := by
  induction plan generalizing m with
  | nil => rfl
  | cons step rest ih =>
      have hne : nid ≠ step.newNid := fun heq => hplan.1 (heq ▸ hmem)
      have hmem1 : nid ∈ (cloneNodeWithRemap m step.srcNid step.newNid step.newRegion).nodes.map ZirNode.id := by
        unfold cloneNodeWithRemap
        cases findNode m.nodes step.srcNid with
        | none => exact hmem
        | some _ => rw [List.map_append]; exact List.mem_append.mpr (Or.inl hmem)
      dsimp only [cloneRegionPlan]; rw [ih _ hmem1 (freshPlan_step m step rest hplan)]
      unfold cloneNodeWithRemap
      cases findNode m.nodes step.srcNid with
      | none => rfl
      | some _ => exact copyNodeRemapInfo_preserves_existing m.remaps step.srcNid step.newNid nid hne
/--
info: 'ZedVerify.RemapClonePreserve.cloneRegionPlan_preserves_existing_remap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.cloneRegionPlan_preserves_existing_remap

/-! ## 6. Dead-Lambda Tree-Shaking Compaction (`tree_shake::meta::remap_remaps`) -/
def LiveMapInjective (liveMap : Nat → Option Nat) : Prop :=
  ∀ a b c, liveMap a = some c → liveMap b = some c → a = b

def compactNodes (liveMap : Nat → Option Nat) (nodes : List ZirNode) : List ZirNode :=
  nodes.filterMap fun n => (liveMap n.id).map fun nid' => { n with id := nid' }

def compactRemaps (liveMap : Nat → Option Nat) (remaps : List NodeRemapInfo) : List NodeRemapInfo :=
  remaps.filterMap fun r => (liveMap r.node).map fun nid' => { r with node := nid' }

def treeShakeCompact (liveMap : Nat → Option Nat) (m : ZirModule) : ZirModule :=
  { nodes := compactNodes liveMap m.nodes, remaps := compactRemaps liveMap m.remaps }

private theorem filterMap_id_nodup {α : Type} (l : List α) (getId : α → Nat)
    (setId : α → Nat → α) (hget : ∀ x k, getId (setId x k) = k)
    (liveMap : Nat → Option Nat) (hnodup : (l.map getId).Nodup) (hinj : LiveMapInjective liveMap) :
    ((l.filterMap fun x => (liveMap (getId x)).map (setId x)).map getId).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup; simp only [List.filterMap_cons]
      cases hma : liveMap (getId a) with
      | none => exact ih hnodup.2
      | some k =>
          simp only [Option.map_some, List.map_cons, hget, List.nodup_cons]
          refine ⟨?_, ih hnodup.2⟩
          intro hmem; rcases List.mem_map.mp hmem with ⟨y, hy, hyid⟩
          rcases List.mem_filterMap.mp hy with ⟨b, hb, hmb⟩
          cases hmb' : liveMap (getId b) with
          | none => rw [hmb'] at hmb; cases hmb
          | some kb =>
              rw [hmb', Option.map_some] at hmb; injection hmb with hyb; subst hyb; rw [hget] at hyid
              exact hnodup.1 (List.mem_map.mpr ⟨b, hb, (hinj _ _ _ hma (hyid ▸ hmb')).symm⟩)

/-- Theorem 12: Tree-shaking compaction preserves node ID uniqueness. -/
theorem compactNodes_unique (liveMap : Nat → Option Nat) (nodes : List ZirNode)
    (huniq : UniqueNodeIds nodes) (hinj : LiveMapInjective liveMap) :
    UniqueNodeIds (compactNodes liveMap nodes) :=
  filterMap_id_nodup nodes ZirNode.id (fun n k => { n with id := k }) (fun _ _ => rfl) liveMap huniq hinj
/--
info: 'ZedVerify.RemapClonePreserve.compactNodes_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.compactNodes_unique

/-- Theorem 13: Tree-shaking compaction preserves remap node ID uniqueness. -/
theorem compactRemaps_unique (liveMap : Nat → Option Nat) (remaps : List NodeRemapInfo)
    (huniq : UniqueRemapNodes remaps) (hinj : LiveMapInjective liveMap) :
    UniqueRemapNodes (compactRemaps liveMap remaps) :=
  filterMap_id_nodup remaps NodeRemapInfo.node (fun r k => { r with node := k }) (fun _ _ => rfl) liveMap huniq hinj
/--
info: 'ZedVerify.RemapClonePreserve.compactRemaps_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.compactRemaps_unique

/-- Theorem 14: Dead-lambda tree-shaking compaction preserves `ModuleRemapWF`. -/
theorem treeShakeCompact_preserves_wf (liveMap : Nat → Option Nat) (m : ZirModule)
    (hwf : ModuleRemapWF m) (hinj : LiveMapInjective liveMap) :
    ModuleRemapWF (treeShakeCompact liveMap m) := by
  have huniqN := compactNodes_unique liveMap m.nodes hwf.1 hinj
  have huniqR := compactRemaps_unique liveMap m.remaps hwf.2.1 hinj
  have hfindNodeC : ∀ n ∈ m.nodes, ∀ k, liveMap n.id = some k →
      findNode (compactNodes liveMap m.nodes) k = some { n with id := k } := fun n hn k hlk =>
    findNode_mem_of_nodup (compactNodes liveMap m.nodes) { n with id := k } huniqN
      (List.mem_filterMap.mpr ⟨n, hn, by simp [hlk]⟩)
  have hallValid : ∀ r' ∈ compactRemaps liveMap m.remaps, ValidRemapEntry (compactNodes liveMap m.nodes) r' := by
    intro r' hr'; rcases List.mem_filterMap.mp hr' with ⟨r, hr, hmr⟩
    cases hlk : liveMap r.node with
    | none => rw [hlk] at hmr; cases hmr
    | some k =>
        rw [hlk, Option.map_some] at hmr; injection hmr with hreq; subst hreq
        rcases hwf.2.2.1 r hr with ⟨⟨n, hfn, hpn⟩, hre, hce, hli⟩
        refine ⟨⟨{ n with id := k }, hfindNodeC n (List.mem_of_find?_eq_some hfn) k (findNode_id hfn ▸ hlk), hpn⟩, ?_, hce, hli⟩
        intro hasValFn hop; rcases hre hasValFn hop with ⟨⟨n1, hfn1, har1⟩, hsome1⟩
        exact ⟨⟨{ n1 with id := k }, hfindNodeC n1 (List.mem_of_find?_eq_some hfn1) k (findNode_id hfn1 ▸ hlk), har1⟩, hsome1⟩
  have hreq : RequiredRemapsPresent (compactNodes liveMap m.nodes) (compactRemaps liveMap m.remaps) := by
    intro n' hn' hneeds; rcases List.mem_filterMap.mp hn' with ⟨n, hn, hmn⟩
    cases hlk : liveMap n.id with
    | none => rw [hlk] at hmn; cases hmn
    | some k =>
        rw [hlk, Option.map_some] at hmn; injection hmn with hneq; subst hneq
        have hsrcReq := hwf.2.2.2 n hn hneeds
        cases hrm : findRemap m.remaps n.id with
        | none => rw [hrm] at hsrcReq; cases hsrcReq
        | some info =>
            have hr'Mem : { info with node := k } ∈ compactRemaps liveMap m.remaps :=
              List.mem_filterMap.mpr ⟨info, List.mem_of_find?_eq_some hrm, by simp [findRemap_node hrm, hlk]⟩
            have hf' := findRemap_mem_of_nodup (compactRemaps liveMap m.remaps) { info with node := k } huniqR hr'Mem
            change (findRemap (compactRemaps liveMap m.remaps) k).isSome = true
            rw [hf']; rfl
  exact ⟨huniqN, huniqR, hallValid, hreq⟩
/--
info: 'ZedVerify.RemapClonePreserve.treeShakeCompact_preserves_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.treeShakeCompact_preserves_wf

/-- Theorem 15: Every live remap entry retains identical metadata under tree-shaking compaction. -/
theorem treeShakeCompact_live_remap_preserved (liveMap : Nat → Option Nat) (m : ZirModule)
    (nid nid' : Nat) (info : NodeRemapInfo) (hwf : ModuleRemapWF m) (hinj : LiveMapInjective liveMap)
    (hlive : liveMap nid = some nid') (hfind : findRemap m.remaps nid = some info) :
    findRemap (treeShakeCompact liveMap m).remaps nid' = some { info with node := nid' } ∧
    info.sameMetadata { info with node := nid' } := by
  have huniqR := compactRemaps_unique liveMap m.remaps hwf.2.1 hinj
  have hmem' : { info with node := nid' } ∈ compactRemaps liveMap m.remaps :=
    List.mem_filterMap.mpr ⟨info, List.mem_of_find?_eq_some hfind, by simp [findRemap_node hfind, hlive]⟩
  exact ⟨findRemap_mem_of_nodup (compactRemaps liveMap m.remaps) { info with node := nid' } huniqR hmem',
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
/--
info: 'ZedVerify.RemapClonePreserve.treeShakeCompact_live_remap_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.treeShakeCompact_live_remap_preserved

/-- Theorem 16: End-to-end region clone followed by dead-lambda tree-shaking preserves `ModuleRemapWF`. -/
theorem clone_then_treeShake_preserves_wf (m : ZirModule) (plan : List CloneStep)
    (liveMap : Nat → Option Nat) (hwf : ModuleRemapWF m) (hplan : FreshPlan m.nodes plan)
    (hinj : LiveMapInjective liveMap) :
    ModuleRemapWF (treeShakeCompact liveMap (cloneRegionPlan m plan)) :=
  treeShakeCompact_preserves_wf liveMap _ (cloneRegionPlan_preserves_wf m plan hwf hplan) hinj
/--
info: 'ZedVerify.RemapClonePreserve.clone_then_treeShake_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.clone_then_treeShake_preserves_wf

/-! ## 7. Negative Counterexamples: Omitting `copy_node_remap_info` Breaks `validate_module` -/
def cloneNodeWithoutRemap (m : ZirModule) (srcNid newNid newRegion : Nat) : ZirModule :=
  match findNode m.nodes srcNid with
  | some src => { nodes := m.nodes ++ [{ src with id := newNid, region := newRegion }], remaps := m.remaps }
  | none => m

/-- Theorem 17 (General Negative Theorem): Omitting `copy_node_remap_info` when cloning ANY
    required remap primitive (`Reindex`, `Group`, `Discard`, `Classes`) ALWAYS breaks `ModuleRemapWF`. -/
theorem neg_omit_copy_breaks_wf_any_required (m : ZirModule) (src : ZirNode)
    (newNid newRegion : Nat) (hwf : ModuleRemapWF m) (hsrcMem : src ∈ m.nodes)
    (hreq : src.prim.requiresRemapMeta = true) (hfresh : FreshNodeId m.nodes newNid) :
    ¬ ModuleRemapWF (cloneNodeWithoutRemap m src.id newNid newRegion) := by
  intro hbad
  have hfindSrc := findNode_mem_of_nodup m.nodes src hwf.1 hsrcMem
  unfold cloneNodeWithoutRemap at hbad; rw [hfindSrc] at hbad; dsimp only at hbad
  let dst : ZirNode := { src with id := newNid, region := newRegion }
  have hsome := hbad.2.2.2 dst (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))) hreq
  have hnone := find?_eq_none_of_not_mem m.remaps NodeRemapInfo.node newNid
    (fresh_node_not_in_remaps m newNid hwf hfresh)
  unfold findRemap at hsome; dsimp only [dst] at hsome; rw [hnone] at hsome; cases hsome
/--
info: 'ZedVerify.RemapClonePreserve.neg_omit_copy_breaks_wf_any_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.neg_omit_copy_breaks_wf_any_required

def sampleIdentityCert : InjectivityCert :=
  { catalogEntry := 1, invertibility := .bijective, structValid := true,
    requiresCollisionAtom := false, powerDomainValid := true, isLayoutBijection := true, isAffine := true }

def bug11ReindexMod : ZirModule :=
  { nodes := [{ id := 0, region := 0, prim := .reindex, arity := 2 }]
    remaps := [{ node := 0, op := .reindex false, cert := some sampleIdentityCert,
                 lineage := .preserve, emptyLevelPolicy := .preserveEmpty, mayCollide := false }] }

/-- Theorem 18: Concrete Bug #11 `Reindex` module is well-formed before cloning. -/
theorem bug11_reindex_mod_wf : ModuleRemapWF bug11ReindexMod := by
  refine ⟨by simp [UniqueNodeIds, bug11ReindexMod], by simp [UniqueRemapNodes, bug11ReindexMod], ?_, ?_⟩
  · intro r hr; simp only [bug11ReindexMod, List.mem_singleton] at hr; subst hr
    refine ⟨⟨_, rfl, rfl⟩, ?_, ?_, rfl⟩
    · intro b hb; injection hb with hbf; subst hbf; exact ⟨⟨_, rfl, rfl⟩, rfl⟩
    · intro c hc; injection hc with hce; subst hce; exact ⟨rfl, fun h => Bool.noConfusion h, rfl⟩
  · intro n hn _; simp only [bug11ReindexMod, List.mem_singleton] at hn; subst hn; rfl
/--
info: 'ZedVerify.RemapClonePreserve.bug11_reindex_mod_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.bug11_reindex_mod_wf

/-- Theorem 19 (Concrete Counterexample): Omitting `copy_node_remap_info` on `bug11ReindexMod`
    breaks `ModuleRemapWF`, whereas `cloneNodeWithRemap` preserves it. -/
theorem neg_bug11_counterexample_reindex :
    ¬ ModuleRemapWF (cloneNodeWithoutRemap bug11ReindexMod 0 1 1) ∧
    ModuleRemapWF (cloneNodeWithRemap bug11ReindexMod 0 1 1) := by
  have hfresh : FreshNodeId bug11ReindexMod.nodes 1 := by simp [FreshNodeId, bug11ReindexMod]
  refine ⟨?_, cloneNodeWithRemap_preserves_wf bug11ReindexMod 0 1 1 bug11_reindex_mod_wf hfresh⟩
  exact neg_omit_copy_breaks_wf_any_required bug11ReindexMod
    { id := 0, region := 0, prim := .reindex, arity := 2 } 1 1
    bug11_reindex_mod_wf (List.mem_singleton.mpr rfl) rfl hfresh
/--
info: 'ZedVerify.RemapClonePreserve.neg_bug11_counterexample_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.neg_bug11_counterexample_reindex

def bug11MapInverseMod : ZirModule :=
  { nodes := [{ id := 0, region := 0, prim := .mapInverse, arity := 1 }]
    remaps := [{ node := 0, op := .inverse, cert := none,
                 lineage := .preserve, emptyLevelPolicy := .preserveEmpty, mayCollide := false }] }

/-- Theorem 20 (Negative Control — `MapInverse` Metadata Loss): Omitting `copy_node_remap_info`
    silently drops `MapInverse` metadata on the cloned node, while `cloneNodeWithRemap` retains it. -/
theorem neg_omit_copy_drops_map_inverse_metadata :
    findRemap (cloneNodeWithoutRemap bug11MapInverseMod 0 1 1).remaps 1 = none ∧
    (findRemap (cloneNodeWithRemap bug11MapInverseMod 0 1 1).remaps 1).isSome = true := by
  decide
/--
info: 'ZedVerify.RemapClonePreserve.neg_omit_copy_drops_map_inverse_metadata' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.neg_omit_copy_drops_map_inverse_metadata

/-- Theorem 21 (Negative Control — Duplicate Remap Entry): Appending a duplicate `NodeRemapInfo`
    for an already-annotated node violates `ModuleRemapWF`. -/
theorem neg_duplicate_remap_breaks_wf :
    ¬ ModuleRemapWF { bug11ReindexMod with remaps := bug11ReindexMod.remaps ++ bug11ReindexMod.remaps } := by
  intro hwf; have hnd := hwf.2.1; simp [UniqueRemapNodes, bug11ReindexMod] at hnd
/--
info: 'ZedVerify.RemapClonePreserve.neg_duplicate_remap_breaks_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.RemapClonePreserve.neg_duplicate_remap_breaks_wf

end ZedVerify.RemapClonePreserve
