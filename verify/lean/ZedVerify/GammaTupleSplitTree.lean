/-
  ZedVerify.GammaTupleSplitTree — Machine-checked Lean 4 soundness proofs for
  Wave P1 nested `Gamma` tree tuple scalarization
  (`crates/zed-opt/src/gamma_tuple_split_tree.rs` & `gamma_tuple_split.rs`).

  Proves:
  * Denotational semantics preservation across arbitrarily nested `if / else if / else`
    chains and balanced `Gamma` trees (`k`-tuple construction + `TupleGet` projection
    equals direct `k`-output scalarized `Gamma` tree evaluation).
  * Bottom-up closed `IntInterval` hull soundness (`[min(lo_a, lo_b), max(hi_a, hi_b)]`)
    over-approximating every reachable branch value at every tree node.
  * `@cryptosafe` isolation: any `@cryptosafe` node anywhere in the tree leaves the
    entire tree unchanged.
  * Arity (`1 <= k <= 64`) and depth (`<= 256`) guard isolation, plus concrete
    nested-chain and balanced-tree witnesses.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.GammaTupleSplitTree

/-- Maximum tuple arity scalarized across a `Gamma` join (`MAX_GAMMA_TUPLE_SPLIT_ARITY`). -/
def MAX_ARITY : Nat := 64

/-- Maximum nesting depth of `Gamma` trees scalarized atomically (`MAX_GAMMA_TREE_DEPTH`). -/
def MAX_DEPTH : Nat := 256

/-- Closed integer interval `[lo, hi]` mirroring `zed_zir::IntInterval::closed`. -/
structure IntInterval where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

/-- Interval membership `lo <= v <= hi`. -/
def IntInterval.contains (iv : IntInterval) (v : Int) : Prop :=
  iv.lo ≤ v ∧ v ≤ iv.hi

/-- Closed interval hull `[min(lo_a, lo_b), max(hi_a, hi_b)]` mirroring `build_slot_fact`. -/
def IntInterval.hull (a b : IntInterval) : IntInterval :=
  { lo := min a.lo b.lo, hi := max a.hi b.hi }

/-- Pure `Gamma` tree returning a `k`-tuple (`TupleMake(k)` at leaves, `Gamma` internally). -/
inductive GammaTree (k : Nat) where
  | make (elems : Fin k → Int)
  | gamma (crypto : Bool) (sel : Nat) (branches : List (GammaTree k))

/-- Scalarized `k`-output `Gamma` tree with all `TupleMake` allocations eliminated. -/
inductive ScalarGammaTree (k : Nat) where
  | leaf (elems : Fin k → Int)
  | sgamma (sel : Nat) (branches : List (ScalarGammaTree k))

/-- Evaluates the original `Gamma` tree to an optional `k`-tuple. -/
def evalOrig {k : Nat} : GammaTree k → Option (Fin k → Int)
  | .make elems => some elems
  | .gamma _ sel branches =>
    match _h : branches[sel]? with
    | none => none
    | some b => evalOrig b
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? _h)
  simp only [GammaTree.gamma.sizeOf_spec]
  omega

/-- Evaluates the scalarized `k`-output `Gamma` tree directly at projection slot `s`. -/
def evalScalar {k : Nat} : ScalarGammaTree k → Fin k → Option Int
  | .leaf elems, s => some (elems s)
  | .sgamma sel branches, s =>
    match _h : branches[sel]? with
    | none => none
    | some b => evalScalar b s
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? _h)
  simp only [ScalarGammaTree.sgamma.sizeOf_spec]
  omega

/-- Returns `true` iff any node anywhere in `t` is marked `@cryptosafe`. -/
def hasCrypto {k : Nat} : GammaTree k → Bool
  | .make _ => false
  | .gamma crypto _ branches =>
    crypto || branches.attach.any (fun ⟨b, hb⟩ =>
      have : sizeOf b < sizeOf (GammaTree.gamma crypto 0 branches) := by
        have hlt := List.sizeOf_lt_of_mem hb
        simp only [GammaTree.gamma.sizeOf_spec]
        omega
      hasCrypto b)
termination_by t => sizeOf t

/-- Maximum nesting depth of `Gamma` nodes in `t`. -/
def treeDepth {k : Nat} : GammaTree k → Nat
  | .make _ => 0
  | .gamma _ _ branches =>
    1 + branches.attach.foldl (fun acc ⟨b, hb⟩ =>
      have : sizeOf b < sizeOf (GammaTree.gamma false 0 branches) := by
        have hlt := List.sizeOf_lt_of_mem hb
        simp only [GammaTree.gamma.sizeOf_spec]
        omega
      max acc (treeDepth b)) 0
termination_by t => sizeOf t

/-- Bottom-up scalarization transform eliminating all `TupleMake` nodes in `t`. -/
def toScalarTree {k : Nat} : GammaTree k → ScalarGammaTree k
  | .make elems => .leaf elems
  | .gamma _ sel branches =>
    .sgamma sel (branches.attach.map (fun ⟨b, hb⟩ =>
      have : sizeOf b < sizeOf (GammaTree.gamma false sel branches) := by
        have hlt := List.sizeOf_lt_of_mem hb
        simp only [GammaTree.gamma.sizeOf_spec]
        omega
      toScalarTree b))
termination_by t => sizeOf t

/-- Eligibility predicate mirroring `analyze_gamma_tuple` / `analyze_gamma_node`. -/
def canScalarize {k : Nat} (t : GammaTree k) : Bool :=
  (0 < k) && (k ≤ MAX_ARITY) && (treeDepth t ≤ MAX_DEPTH) && !hasCrypto t

/-- Full gated rewrite: scalarizes `t` iff `canScalarize t = true`, else leaves `t` unchanged. -/
def rewriteTree {k : Nat} (t : GammaTree k) : GammaTree k ⊕ ScalarGammaTree k :=
  if canScalarize t then Sum.inr (toScalarTree t) else Sum.inl t

/-- Evaluates the rewritten representation at projection slot `s`. -/
def evalRewritten {k : Nat} (r : GammaTree k ⊕ ScalarGammaTree k) (s : Fin k) : Option Int :=
  match r with
  | Sum.inl t => (evalOrig t).map (· s)
  | Sum.inr st => evalScalar st s

/-- Folds optional intervals with `IntInterval.hull`, failing closed (`none`) if any is `none`. -/
def foldHull : List (Option IntInterval) → Option IntInterval
  | [] => none
  | [x] => x
  | x :: xs =>
    match x, foldHull xs with
    | some a, some b => some (a.hull b)
    | _, _ => none

/-- Bottom-up slot interval hull mirroring `build_slot_fact` in `gamma_tuple_split_tree.rs`. -/
def treeSlotHull {k : Nat} (leafBound : (Fin k → Int) → Fin k → IntInterval) :
    GammaTree k → Fin k → Option IntInterval
  | .make elems, s => some (leafBound elems s)
  | .gamma _ _ branches, s =>
    foldHull (branches.attach.map (fun ⟨b, hb⟩ =>
      have : sizeOf b < sizeOf (GammaTree.gamma false 0 branches) := by
        have hlt := List.sizeOf_lt_of_mem hb
        simp only [GammaTree.gamma.sizeOf_spec]
        omega
      treeSlotHull leafBound b s))
termination_by t => sizeOf t

theorem hull_contains_left (a b : IntInterval) (v : Int) (ha : a.contains v) :
    (a.hull b).contains v := by
  simp only [IntInterval.contains, IntInterval.hull] at *
  omega
/-- info: 'ZedVerify.GammaTupleSplitTree.hull_contains_left'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.GammaTupleSplitTree.hull_contains_left

theorem hull_contains_right (a b : IntInterval) (v : Int) (hb : b.contains v) :
    (a.hull b).contains v := by
  simp only [IntInterval.contains, IntInterval.hull] at *
  omega
/-- info: 'ZedVerify.GammaTupleSplitTree.hull_contains_right'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.GammaTupleSplitTree.hull_contains_right

theorem foldHull_mem_contains (xs : List (Option IntInterval)) (iv : IntInterval)
    (hfold : foldHull xs = some iv) (o : Option IntInterval) (ho : o ∈ xs) :
    ∃ a, o = some a ∧ ∀ v, a.contains v → iv.contains v := by
  induction xs generalizing iv with
  | nil => cases ho
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [foldHull] at hfold
      rcases List.mem_cons.mp ho with rfl | hmem
      · exact ⟨iv, hfold, fun _ h => h⟩
      · cases hmem
    | cons y ys =>
      unfold foldHull at hfold
      cases hx : x with
      | none => simp [hx] at hfold
      | some a =>
        cases hr : foldHull (y :: ys) with
        | none => simp [hx, hr] at hfold
        | some b =>
          simp only [hx, hr, Option.some.injEq] at hfold
          subst hfold
          rcases List.mem_cons.mp ho with rfl | hmem
          · exact ⟨a, hx, fun v hv => hull_contains_left a b v hv⟩
          · rcases ih b hr hmem with ⟨c, hc, hsub⟩
            exact ⟨c, hc, fun v hv => hull_contains_right a b v (hsub v hv)⟩
/-- info: 'ZedVerify.GammaTupleSplitTree.foldHull_mem_contains'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.GammaTupleSplitTree.foldHull_mem_contains

/-- Denotational semantics preservation for bottom-up `toScalarTree`:
    evaluating the scalarized `k`-output tree at slot `s` equals evaluating
    the original `Gamma` tree followed by `TupleGet(s)`. -/
theorem toScalarTree_preserves_denotation {k : Nat} (t : GammaTree k) (s : Fin k) :
    evalScalar (toScalarTree t) s = (evalOrig t).map (· s) := by
  match t with
  | .make elems =>
    simp [toScalarTree, evalScalar, evalOrig]
  | .gamma crypto sel branches =>
    rw [toScalarTree, evalScalar, evalOrig]
    have hget :
        (branches.attach.map (fun x => toScalarTree x.1))[sel]? =
        (branches[sel]?).map toScalarTree := by
      rw [List.getElem?_map, List.getElem?_attach]
      simp [Option.map_pmap]
    split
    · rename_i b_none
      rw [hget] at b_none
      split
      · rfl
      · rename_i b hb
        simp [hb] at b_none
    · rename_i b_s hb_s
      rw [hget] at hb_s
      split
      · rename_i hb_none
        simp [hb_none] at hb_s
      · rename_i b hb
        simp only [hb, Option.map_some, Option.some.injEq] at hb_s
        subst hb_s
        have hmem_b : b ∈ branches := List.mem_of_getElem? hb
        have _hlt_b : sizeOf b < sizeOf (GammaTree.gamma crypto sel branches) := by
          have hlt := List.sizeOf_lt_of_mem hmem_b
          simp only [GammaTree.gamma.sizeOf_spec]
          omega
        exact toScalarTree_preserves_denotation b s
termination_by sizeOf t
/-- info: 'ZedVerify.GammaTupleSplitTree.toScalarTree_preserves_denotation'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.GammaTupleSplitTree.toScalarTree_preserves_denotation

/-- Full gated rewrite denotational semantics preservation. -/
theorem rewriteTree_preserves_denotation {k : Nat} (t : GammaTree k) (s : Fin k) :
    evalRewritten (rewriteTree t) s = (evalOrig t).map (· s) := by
  unfold rewriteTree evalRewritten
  cases canScalarize t with
  | false => rfl
  | true => exact toScalarTree_preserves_denotation t s
/-- info: 'ZedVerify.GammaTupleSplitTree.rewriteTree_preserves_denotation'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.GammaTupleSplitTree.rewriteTree_preserves_denotation

/-- Bottom-up interval-hull soundness: if leaf bounds over-approximate leaf values,
    then `treeSlotHull` over-approximates every reachable branch value at every node. -/
theorem treeSlotHull_sound {k : Nat}
    (leafBound : (Fin k → Int) → Fin k → IntInterval)
    (hleaf : ∀ elems s, (leafBound elems s).contains (elems s))
    (t : GammaTree k) (s : Fin k) (tup : Fin k → Int) (iv : IntInterval)
    (heval : evalOrig t = some tup) (hhull : treeSlotHull leafBound t s = some iv) :
    iv.contains (tup s) := by
  match t with
  | .make elems =>
    simp only [evalOrig, Option.some.injEq] at heval
    simp only [treeSlotHull, Option.some.injEq] at hhull
    subst heval; subst hhull
    exact hleaf elems s
  | .gamma crypto sel branches =>
    rw [evalOrig] at heval
    rw [treeSlotHull] at hhull
    split at heval
    · contradiction
    · rename_i b hb
      have hmem : b ∈ branches := List.mem_of_getElem? hb
      have hmem_map :
          treeSlotHull leafBound b s ∈
            branches.attach.map (fun x => treeSlotHull leafBound x.1 s) := by
        exact List.mem_map.mpr ⟨⟨b, hmem⟩, List.mem_attach branches ⟨b, hmem⟩, rfl⟩
      rcases foldHull_mem_contains _ iv hhull _ hmem_map with ⟨bi, hbi, hsub⟩
      exact hsub (tup s) (treeSlotHull_sound leafBound hleaf b s tup bi heval hbi)
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hmem
  simp only [GammaTree.gamma.sizeOf_spec]
  omega
/-- info: 'ZedVerify.GammaTupleSplitTree.treeSlotHull_sound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.GammaTupleSplitTree.treeSlotHull_sound

/-- `@cryptosafe` isolation: if any node anywhere in `t` is marked `@cryptosafe`,
    `rewriteTree` leaves `t` completely unchanged (`Sum.inl t`). -/
theorem cryptosafe_isolation {k : Nat} (t : GammaTree k) (hc : hasCrypto t = true) :
    rewriteTree t = Sum.inl t := by
  unfold rewriteTree canScalarize
  simp [hc]
/-- info: 'ZedVerify.GammaTupleSplitTree.cryptosafe_isolation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GammaTupleSplitTree.cryptosafe_isolation

/-- Arity guard isolation: arities outside `1..=64` are left unchanged. -/
theorem arity_guard_isolation {k : Nat} (t : GammaTree k) (hk : k = 0 ∨ k > MAX_ARITY) :
    rewriteTree t = Sum.inl t := by
  unfold rewriteTree canScalarize
  rcases hk with rfl | hgt
  · simp
  · have hle : ¬ (k ≤ MAX_ARITY) := by omega
    simp [hle]
/-- info: 'ZedVerify.GammaTupleSplitTree.arity_guard_isolation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GammaTupleSplitTree.arity_guard_isolation

/-- Depth guard isolation: trees exceeding `MAX_DEPTH` (256) are left unchanged. -/
theorem depth_guard_isolation {k : Nat} (t : GammaTree k) (hd : treeDepth t > MAX_DEPTH) :
    rewriteTree t = Sum.inl t := by
  unfold rewriteTree canScalarize
  have hle : ¬ (treeDepth t ≤ MAX_DEPTH) := by omega
  simp [hle]
/-- info: 'ZedVerify.GammaTupleSplitTree.depth_guard_isolation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GammaTupleSplitTree.depth_guard_isolation

/-- Singleton leaf interval bound for concrete witnesses. -/
def singletonBound {k : Nat} (elems : Fin k → Int) (s : Fin k) : IntInterval :=
  { lo := elems s, hi := elems s }

/-- Concrete 3-level nested `if / else if / else` chain returning a 2-tuple. -/
def sampleChain (sel0 sel1 : Nat) : GammaTree 2 :=
  .gamma false sel0
    [ .make (fun i => if i.val == 0 then 10 else 100)
    , .gamma false sel1
        [ .make (fun i => if i.val == 0 then 20 else 200)
        , .make (fun i => if i.val == 0 then 30 else 300) ] ]

/-- Concrete 3-level chain with an inner `@cryptosafe` node. -/
def sampleCryptoChain (sel0 sel1 : Nat) : GammaTree 2 :=
  .gamma false sel0
    [ .make (fun i => if i.val == 0 then 10 else 100)
    , .gamma true sel1
        [ .make (fun i => if i.val == 0 then 20 else 200)
        , .make (fun i => if i.val == 0 then 30 else 300) ] ]

/-- Concrete balanced 2x2 `Gamma` tree returning a 2-tuple. -/
def sampleBalanced (sel0 selL selR : Nat) : GammaTree 2 :=
  .gamma false sel0
    [ .gamma false selL
        [ .make (fun i => if i.val == 0 then 1 else 5)
        , .make (fun i => if i.val == 0 then 3 else 7) ]
    , .gamma false selR
        [ .make (fun i => if i.val == 0 then 2 else 6)
        , .make (fun i => if i.val == 0 then 4 else 8) ] ]

/-- Concrete witness verifying exact scalarized projection, bottom-up interval hulls,
    and `@cryptosafe` isolation across nested chains and balanced trees. -/
theorem nested_chain_and_balanced_witness :
    (evalRewritten (rewriteTree (sampleChain 1 1)) ⟨0, by decide⟩ = some 30) ∧
    (evalRewritten (rewriteTree (sampleChain 1 1)) ⟨1, by decide⟩ = some 300) ∧
    (treeSlotHull singletonBound (sampleChain 0 0) ⟨0, by decide⟩ = some { lo := 10, hi := 30 }) ∧
    (treeSlotHull singletonBound (sampleBalanced 0 0 0) ⟨1, by decide⟩ = some { lo := 5, hi := 8 }) ∧
    (hasCrypto (sampleCryptoChain 0 0) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rewriteTree_preserves_denotation]
    unfold sampleChain
    rw [evalOrig]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [evalOrig]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [evalOrig]; simp
  · rw [rewriteTree_preserves_denotation]
    unfold sampleChain
    rw [evalOrig]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [evalOrig]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [evalOrig]; simp
  · simp [sampleChain, treeSlotHull, foldHull, singletonBound, IntInterval.hull]; decide
  · simp [sampleBalanced, treeSlotHull, foldHull, singletonBound, IntInterval.hull]; decide
  · simp [sampleCryptoChain, hasCrypto]
/--
info: 'ZedVerify.GammaTupleSplitTree.nested_chain_and_balanced_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.GammaTupleSplitTree.nested_chain_and_balanced_witness

end ZedVerify.GammaTupleSplitTree
