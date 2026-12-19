/-
  Zero-Trust Lean 4 Proofs (Wave 4 Bug #10 & BiMap Soundness):
  (1) Compound type-cache lowering for `TypeNode::BiMap` preserves heap-boxing
      classification under union joins (`BiMap | #none` is NEVER `UnboxedScalar`)
  (2) Exact Perceus RC balance across union arms (`live_objects == 0`)
  (3) `BiMap.inv` involution, bijectivity preservation, checked inversion
      (`#collision` soundness), and overwrite-collision removal soundness
  Zero-trust Lean 4 proofs for ZedPL/zedc.
-/
namespace ZedVerify.BiMapUnionTypeCache

/-! ## 1. `ValueRepr` Join Lattice & Heap-Boxing Classification -/

inductive ValueRepr where
  | unboxedScalar | heapRc | mixed
  deriving DecidableEq, Repr

def ValueRepr.union : ValueRepr → ValueRepr → ValueRepr
  | .unboxedScalar, .unboxedScalar => .unboxedScalar
  | .heapRc, .heapRc => .heapRc
  | _, _ => .mixed

def ValueRepr.needsRc : ValueRepr → Bool
  | .unboxedScalar => false
  | .heapRc | .mixed => true

/-- Theorem 1: `ValueRepr.union` is commutative. -/
theorem repr_union_comm (a b : ValueRepr) : a.union b = b.union a := by
  cases a <;> cases b <;> rfl
/-- info: 'ZedVerify.BiMapUnionTypeCache.repr_union_comm' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.repr_union_comm
/-- Theorem 2: `ValueRepr.union` is associative. -/
theorem repr_union_assoc (a b c : ValueRepr) : (a.union b).union c = a.union (b.union c) := by
  cases a <;> cases b <;> cases c <;> rfl
/-- info: 'ZedVerify.BiMapUnionTypeCache.repr_union_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.repr_union_assoc
/-- Theorem 3: `ValueRepr.union` is idempotent. -/
theorem repr_union_idem (a : ValueRepr) : a.union a = a := by
  cases a <;> rfl
/-- info: 'ZedVerify.BiMapUnionTypeCache.repr_union_idem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.repr_union_idem
/-- Theorem 4: `ValueRepr.mixed` absorbs all representations under union join. -/
theorem repr_union_mixed_absorb (a : ValueRepr) : ValueRepr.mixed.union a = ValueRepr.mixed := by
  cases a <;> rfl
/-- info: 'ZedVerify.BiMapUnionTypeCache.repr_union_mixed_absorb' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.repr_union_mixed_absorb
/-- Theorem 5: Joining `heapRc` with `unboxedScalar` yields `mixed`. -/
theorem repr_heap_union_scalar_is_mixed :
    ValueRepr.heapRc.union ValueRepr.unboxedScalar = ValueRepr.mixed := rfl
/-- info: 'ZedVerify.BiMapUnionTypeCache.repr_heap_union_scalar_is_mixed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.repr_heap_union_scalar_is_mixed
/-- Theorem 6: Joining `heapRc` with any representation is never `unboxedScalar`. -/
theorem repr_heap_union_never_scalar (r : ValueRepr) :
    ValueRepr.heapRc.union r ≠ ValueRepr.unboxedScalar := by
  cases r <;> decide
/-- info: 'ZedVerify.BiMapUnionTypeCache.repr_heap_union_never_scalar' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.repr_heap_union_never_scalar
/-- Theorem 7: Any RC-requiring representation keeps `needsRc = true` under union join. -/
theorem repr_needs_rc_preserved_by_union (a b : ValueRepr) (h : a.needsRc = true) :
    (a.union b).needsRc = true := by
  cases a <;> cases b <;> simp_all [ValueRepr.needsRc, ValueRepr.union]
/-- info: 'ZedVerify.BiMapUnionTypeCache.repr_needs_rc_preserved_by_union' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.repr_needs_rc_preserved_by_union
/-! ## 2. Compound Type-Cache Lowering & Union Join Heap-Boxing Preservation -/

inductive TyNode where
  | unit | bool | int | atom (sym : Option Nat) | array (elem : TyNode)
  | map (key val : TyNode) | bimap (key val : TyNode) (total : Bool)
  | union (arms : List TyNode) | unknown
  deriving Repr

inductive ZirTy where
  | unit | bool | int | atom (sym : Option Nat) | array (elem : ZirTy)
  | map (key val : ZirTy) | union (arms : List ZirTy) | unknown
  deriving Repr

-- Classifies a `ZirTy` into `ValueRepr`, mirroring `ZirType::value_repr`.
mutual
  def zirTyRepr : ZirTy → ValueRepr
    | .unit | .bool | .atom (some _) => .unboxedScalar
    | .int | .atom none | .unknown => .mixed
    | .array _ | .map _ _ => .heapRc
    | .union arms => (zirUnionListRepr arms).getD .unboxedScalar

  def zirUnionListRepr : List ZirTy → Option ValueRepr
    | [] => none
    | t :: ts =>
        let r := zirTyRepr t
        match zirUnionListRepr ts with
        | none => some r
        | some acc => some (r.union acc)
end

def collapseUnion : List ZirTy → ZirTy
  | [] => .unit
  | [t] => t
  | ts => .union ts

-- Lowers a `TyNode` with node-count budget (`MAX_ZIR_TYPE_NODES`).
mutual
  def lowerTy (budget : Nat) : TyNode → ZirTy × Nat
    | .unit => (.unit, 1)
    | .bool => (.bool, 1)
    | .int => (.int, 1)
    | .atom s => (.atom s, 1)
    | .unknown => (.unknown, 1)
    | .array e =>
        let (et, esz) := lowerTy budget e
        if esz + 1 > budget then (.unknown, 1) else (.array et, esz + 1)
    | .map k v | .bimap k v _ =>
        let (kt, ksz) := lowerTy budget k
        let (vt, vsz) := lowerTy budget v
        if ksz + vsz + 1 > budget then (.unknown, 1) else (.map kt vt, ksz + vsz + 1)
    | .union arms =>
        let (ts, sz) := lowerTyList budget arms
        if sz + 1 > budget then (.unknown, 1) else (collapseUnion ts, sz + 1)

  def lowerTyList (budget : Nat) : List TyNode → List ZirTy × Nat
    | [] => ([], 0)
    | a :: rest =>
        let (at_, asz) := lowerTy budget a
        let (rts, rsz) := lowerTyList budget rest
        (at_ :: rts, asz + rsz)
end

-- Pre-fix Bug #10 lowering: `TypeNode::BiMap` pushes 0 items onto the union stack.
def lowerUnionArmsBuggy (budget : Nat) : List TyNode → List ZirTy
  | [] => []
  | .bimap _ _ _ :: rest => lowerUnionArmsBuggy budget rest
  | a :: rest => (lowerTy budget a).1 :: lowerUnionArmsBuggy budget rest

def lowerUnionBuggy (budget : Nat) (arms : List TyNode) : ZirTy :=
  collapseUnion (lowerUnionArmsBuggy budget arms)

private theorem zirUnionListRepr_mem_needsRc (arms : List ZirTy) (t : ZirTy)
    (hmem : t ∈ arms) (hrc : (zirTyRepr t).needsRc = true) :
    ∃ r, zirUnionListRepr arms = some r ∧ r.needsRc = true := by
  induction arms with
  | nil => cases hmem
  | cons a rest ih =>
      simp only [zirUnionListRepr]
      cases hmem with
      | head =>
          cases hrest : zirUnionListRepr rest with
          | none => exact ⟨zirTyRepr t, rfl, hrc⟩
          | some acc => exact ⟨(zirTyRepr t).union acc, rfl, repr_needs_rc_preserved_by_union _ _ hrc⟩
      | tail _ htail =>
          obtain ⟨r, hr, hrrc⟩ := ih htail
          rw [hr]
          refine ⟨(zirTyRepr a).union r, rfl, ?_⟩
          rw [repr_union_comm]
          exact repr_needs_rc_preserved_by_union r (zirTyRepr a) hrrc

private theorem lowerTyList_mem (budget : Nat) (arms : List TyNode) (a : TyNode)
    (hmem : a ∈ arms) : (lowerTy budget a).1 ∈ (lowerTyList budget arms).1 := by
  induction arms with
  | nil => cases hmem
  | cons _ _ ih =>
      simp only [lowerTyList]
      cases hmem with
      | head => exact List.Mem.head _
      | tail _ htail => exact List.Mem.tail _ (ih htail)

/-- Theorem 8: `TypeNode::BiMap` always lowers to `ZirTy.map` or `ZirTy.unknown`. -/
theorem bimap_lower_is_map_or_unknown (budget : Nat) (k v : TyNode) (tot : Bool) :
    (∃ kt vt, (lowerTy budget (.bimap k v tot)).1 = .map kt vt) ∨
      (lowerTy budget (.bimap k v tot)).1 = .unknown := by
  simp only [lowerTy]
  split
  · exact Or.inr rfl
  · exact Or.inl ⟨(lowerTy budget k).1, (lowerTy budget v).1, rfl⟩
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_lower_is_map_or_unknown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_lower_is_map_or_unknown
/-- Theorem 9: Lowered `TypeNode::BiMap` always requires Perceus RC (even on budget overflow). -/
theorem bimap_lower_needs_rc (budget : Nat) (k v : TyNode) (tot : Bool) :
    (zirTyRepr (lowerTy budget (.bimap k v tot)).1).needsRc = true := by
  rcases bimap_lower_is_map_or_unknown budget k v tot with ⟨kt, vt, h⟩ | h <;> (rw [h]; rfl)
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_lower_needs_rc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_lower_needs_rc
/-- Theorem 10: Lowered `TypeNode::BiMap` is never classified as `unboxedScalar`. -/
theorem bimap_lower_never_scalar (budget : Nat) (k v : TyNode) (tot : Bool) :
    zirTyRepr (lowerTy budget (.bimap k v tot)).1 ≠ ValueRepr.unboxedScalar := by
  intro h; have hrc := bimap_lower_needs_rc budget k v tot; rw [h] at hrc; exact Bool.false_ne_true hrc
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_lower_never_scalar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_lower_never_scalar
/-- Theorem 11: Collapsing any union containing an RC-requiring arm preserves `needsRc = true`. -/
theorem collapse_union_mem_needs_rc (arms : List ZirTy) (t : ZirTy)
    (hmem : t ∈ arms) (hrc : (zirTyRepr t).needsRc = true) :
    (zirTyRepr (collapseUnion arms)).needsRc = true := by
  cases arms with
  | nil => cases hmem
  | cons a rest =>
      cases rest with
      | nil =>
          cases hmem with
          | head => exact hrc
          | tail _ h => cases h
      | cons b rest' =>
          simp only [collapseUnion, zirTyRepr]
          obtain ⟨r, hr, hrrc⟩ := zirUnionListRepr_mem_needsRc (a :: b :: rest') t hmem hrc
          rw [hr]; exact hrrc
/-- info: 'ZedVerify.BiMapUnionTypeCache.collapse_union_mem_needs_rc' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.collapse_union_mem_needs_rc
/-- Theorem 12 (Wave 4 Bug #10): Any union containing a `BiMap` arm requires RC. -/
theorem bimap_in_union_needs_rc (budget : Nat) (arms : List TyNode)
    (k v : TyNode) (tot : Bool) (hmem : TyNode.bimap k v tot ∈ arms) :
    (zirTyRepr (lowerTy budget (.union arms)).1).needsRc = true := by
  simp only [lowerTy]
  split
  · rfl
  · exact collapse_union_mem_needs_rc _ _ (lowerTyList_mem budget arms _ hmem)
      (bimap_lower_needs_rc budget k v tot)
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_in_union_needs_rc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_in_union_needs_rc
/-- Theorem 13 (Wave 4 Bug #10): Any union containing a `BiMap` arm is never `unboxedScalar`. -/
theorem bimap_in_union_never_scalar (budget : Nat) (arms : List TyNode)
    (k v : TyNode) (tot : Bool) (hmem : TyNode.bimap k v tot ∈ arms) :
    zirTyRepr (lowerTy budget (.union arms)).1 ≠ ValueRepr.unboxedScalar := by
  intro h; have hrc := bimap_in_union_needs_rc budget arms k v tot hmem
  rw [h] at hrc; exact Bool.false_ne_true hrc
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_in_union_never_scalar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_in_union_never_scalar
/-- Theorem 14: Specifically, `BiMap | #none` is never `unboxedScalar` under any budget. -/
theorem bimap_union_none_never_scalar (budget : Nat) (k v : TyNode) (tot : Bool) (noneSym : Nat) :
    zirTyRepr (lowerTy budget (.union [.bimap k v tot, .atom (some noneSym)])).1 ≠
      ValueRepr.unboxedScalar :=
  bimap_in_union_never_scalar budget [.bimap k v tot, .atom (some noneSym)] k v tot (List.Mem.head _)
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_union_none_never_scalar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_union_none_never_scalar
/-- Theorem 15: Exact stack balance: `lowerTyList` pushes exactly 1 lowered type per arm. -/
theorem lower_ty_list_stack_balance (budget : Nat) (arms : List TyNode) :
    (lowerTyList budget arms).1.length = arms.length := by
  induction arms with
  | nil => rfl
  | cons _ _ ih => simp only [lowerTyList, List.length_cons, ih]
/-- info: 'ZedVerify.BiMapUnionTypeCache.lower_ty_list_stack_balance' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.lower_ty_list_stack_balance
/-- Theorem 16 (Negative Control — Bug #10): Omitting `BiMap` corrupts `BiMap | #none` to scalar. -/
theorem neg_bug10_omitted_bimap_corrupts_union_to_scalar :
    zirTyRepr (lowerUnionBuggy 2048 [.bimap .int .int true, .atom (some 0)]) =
      ValueRepr.unboxedScalar := by decide
/-- info: 'ZedVerify.BiMapUnionTypeCache.neg_bug10_omitted_bimap_corrupts_union_to_scalar' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.neg_bug10_omitted_bimap_corrupts_union_to_scalar
/-! ## 3. Exact Perceus RC Balance Across Union Arms (`live_objects == 0`) -/

inductive RuntimeVal where | heapBiMap | inlineNone deriving DecidableEq, Repr

def evalUnionBranch (cond : Bool) (live0 : Nat) : RuntimeVal × Nat :=
  if cond then (.heapBiMap, live0 + 1) else (.inlineNone, live0)

def perceusDrop (repr : ValueRepr) (v : RuntimeVal) (live : Nat) : Nat :=
  if repr.needsRc then
    match v with | .heapBiMap => live - 1 | .inlineNone => live
  else live

def runUnionScope (repr : ValueRepr) (cond : Bool) (live0 : Nat) : Nat :=
  let (v, live1) := evalUnionBranch cond live0
  perceusDrop repr v live1

/-- Theorem 17: Any RC-tracked representation preserves `live_objects` across both arms. -/
theorem perceus_rc_repr_preserves_live (repr : ValueRepr) (hrc : repr.needsRc = true)
    (cond : Bool) (live0 : Nat) : runUnionScope repr cond live0 = live0 := by
  cases cond <;> simp [runUnionScope, evalUnionBranch, perceusDrop, hrc]
/-- info: 'ZedVerify.BiMapUnionTypeCache.perceus_rc_repr_preserves_live' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.perceus_rc_repr_preserves_live
/-- Theorem 18: End-to-end `BiMap | #none` union lowering + Perceus drop achieves `live == 0`. -/
theorem perceus_bimap_union_none_zero_leak (budget : Nat) (k v : TyNode) (tot : Bool)
    (noneSym : Nat) (cond : Bool) :
    runUnionScope (zirTyRepr (lowerTy budget (.union [.bimap k v tot, .atom (some noneSym)])).1)
      cond 0 = 0 :=
  perceus_rc_repr_preserves_live _
    (bimap_in_union_needs_rc budget [.bimap k v tot, .atom (some noneSym)] k v tot (List.Mem.head _))
    cond 0
/-- info: 'ZedVerify.BiMapUnionTypeCache.perceus_bimap_union_none_zero_leak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.perceus_bimap_union_none_zero_leak
def perceusDupDropRc (dups drops : Nat) : Nat := 1 + dups - drops

/-- Theorem 19: `u` dups followed by `u + 1` drops balances RC to exact `0` with no underflow. -/
theorem perceus_multi_use_exact_balance (u : Nat) :
    perceusDupDropRc u (u + 1) = 0 ∧ 1 + u ≥ u + 1 := by
  simp only [perceusDupDropRc]; omega
/--
info: 'ZedVerify.BiMapUnionTypeCache.perceus_multi_use_exact_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.perceus_multi_use_exact_balance
/-- Theorem 20 (Negative Control — Bug #10): Misclassifying `BiMap | #none` leaks 1 heap object. -/
theorem neg_bug10_unboxed_scalar_leaks_one_object :
    runUnionScope (zirTyRepr (lowerUnionBuggy 2048 [.bimap .int .int true, .atom (some 0)]))
      true 0 = 1 := by decide
/-- info: 'ZedVerify.BiMapUnionTypeCache.neg_bug10_unboxed_scalar_leaks_one_object' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.neg_bug10_unboxed_scalar_leaks_one_object
/-! ## 4. `BiMap.inv` Involution, Injectivity & Overwrite-Collision Removal Soundness -/

def bimapInv {K V : Type} (m : List (K × V)) : List (V × K) := m.map (fun p => (p.2, p.1))
def mapKeys {K V : Type} (m : List (K × V)) : List K := m.map Prod.fst
def mapVals {K V : Type} (m : List (K × V)) : List V := m.map Prod.snd
def Bijective {K V : Type} (m : List (K × V)) : Prop := (mapKeys m).Nodup ∧ (mapVals m).Nodup

def mapLookup {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v') :: rest, k => if k' = k then some v' else mapLookup rest k

def hasDup {α : Type} [DecidableEq α] : List α → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

def mapInverseChecked {K V : Type} [DecidableEq V] (m : List (K × V)) : Option (List (V × K)) :=
  if hasDup (mapVals m) then none else some (bimapInv m)

def bimapSet {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : List (K × V)) (k : K) (v : V) : List (K × V) :=
  (k, v) :: m.filter (fun p => decide (p.1 ≠ k) && decide (p.2 ≠ v))

def naiveMapSet {K V : Type} [DecidableEq K]
    (m : List (K × V)) (k : K) (v : V) : List (K × V) :=
  (k, v) :: m.filter (fun p => decide (p.1 ≠ k))

private theorem hasDup_false_iff_nodup {α : Type} [DecidableEq α] (xs : List α) :
    hasDup xs = false ↔ xs.Nodup := by
  induction xs with
  | nil => simp [hasDup]
  | cons x rest ih => simp [hasDup, ih, List.nodup_cons]

private theorem mapLookup_some_mem {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) (v : V)
    (h : mapLookup m k = some v) : (k, v) ∈ m := by
  induction m with
  | nil => cases h
  | cons p _ ih =>
      rcases p with ⟨k', v'⟩; simp only [mapLookup] at h
      split at h
      · rename_i heq; cases h; rw [heq]; exact List.Mem.head _
      · exact List.Mem.tail _ (ih h)

private theorem mem_to_mapLookup_some {K V : Type} [DecidableEq K] (m : List (K × V))
    (hn : (mapKeys m).Nodup) (k : K) (v : V) (hmem : (k, v) ∈ m) : mapLookup m k = some v := by
  induction m with
  | nil => cases hmem
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      simp only [mapKeys, List.map_cons, List.nodup_cons] at hn
      simp only [mapLookup]
      cases hmem with
      | head => simp
      | tail _ htail =>
          have hne : k' ≠ k := fun heq => hn.1 (heq ▸ List.mem_map_of_mem htail)
          simp [hne, ih hn.2 htail]

private theorem nodup_map_filter {α β : Type} (f : α → β) (p : α → Bool) (xs : List α)
    (h : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      simp only [List.filter_cons]
      split
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih h.2⟩
        rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
        exact h.1 (hfb ▸ List.mem_map_of_mem (List.mem_filter.mp hb).1)
      · exact ih h.2

/-- Theorem 21: `BiMap.inv` is an exact involution (`m.inv.inv = m`). -/
theorem bimap_inv_involution {K V : Type} (m : List (K × V)) : bimapInv (bimapInv m) = m := by
  induction m with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨k, v⟩; simp only [bimapInv, List.map_cons]; exact congrArg _ ih
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_inv_involution' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_inv_involution
/-- Theorem 22: `BiMap.inv` preserves length (`m.inv.len = m.len`). -/
theorem bimap_inv_length {K V : Type} (m : List (K × V)) : (bimapInv m).length = m.length := by
  simp [bimapInv]
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_inv_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_inv_length
/-- Theorem 23: `BiMap.inv` preserves the `Bijective` invariant. -/
theorem bimap_inv_preserves_bijective {K V : Type} (m : List (K × V)) (h : Bijective m) :
    Bijective (bimapInv m) := by
  rcases h with ⟨hk, hv⟩
  refine ⟨?_, ?_⟩
  · have h1 : mapKeys (bimapInv m) = mapVals m := by
      simp [mapKeys, mapVals, bimapInv, List.map_map, Function.comp_def]
    rw [h1]; exact hv
  · have h2 : mapVals (bimapInv m) = mapKeys m := by
      simp [mapKeys, mapVals, bimapInv, List.map_map, Function.comp_def]
    rw [h2]; exact hk
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_inv_preserves_bijective' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_inv_preserves_bijective
/-- Theorem 24: Forward-inverse lookup equivalence for any bijective `BiMap`. -/
theorem bimap_lookup_inv_iff {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : List (K × V)) (h : Bijective m) (k : K) (v : V) :
    mapLookup m k = some v ↔ mapLookup (bimapInv m) v = some k := by
  constructor
  · intro hfwd
    exact mem_to_mapLookup_some (bimapInv m) (bimap_inv_preserves_bijective m h).1 v k
      (List.mem_map_of_mem (mapLookup_some_mem m k v hfwd))
  · intro hinv
    rcases List.mem_map.mp (mapLookup_some_mem (bimapInv m) v k hinv) with ⟨⟨k', v'⟩, hpmem, hp⟩
    have hk : k' = k := congrArg Prod.snd hp
    have hv : v' = v := congrArg Prod.fst hp
    subst hk; subst hv; exact mem_to_mapLookup_some m h.1 k' v' hpmem
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_lookup_inv_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_lookup_inv_iff
/-- Theorem 25: `mapInverseChecked` succeeds without `#collision` for every bijective `BiMap`. -/
theorem map_inverse_checked_bijective_ok {K V : Type} [DecidableEq V]
    (m : List (K × V)) (h : Bijective m) : mapInverseChecked m = some (bimapInv m) := by
  have hnd : hasDup (mapVals m) = false := (hasDup_false_iff_nodup (mapVals m)).mpr h.2
  simp [mapInverseChecked, hnd]
/-- info: 'ZedVerify.BiMapUnionTypeCache.map_inverse_checked_bijective_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.map_inverse_checked_bijective_ok
/-- Theorem 26: `bimapSet` (overwrite with bidirectional collision removal) preserves `Bijective`. -/
theorem bimap_set_preserves_bijective {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : List (K × V)) (h : Bijective m) (k : K) (v : V) : Bijective (bimapSet m k v) := by
  constructor
  · simp only [bimapSet, mapKeys, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_filter Prod.fst _ m h.1⟩
    rcases List.mem_map.mp hmem with ⟨p, hp, hpk⟩
    have hcond := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1 hpk
  · simp only [bimapSet, mapVals, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_filter Prod.snd _ m h.2⟩
    rcases List.mem_map.mp hmem with ⟨p, hp, hpv⟩
    have hcond := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2 hpv
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_set_preserves_bijective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_set_preserves_bijective
/-- Theorem 27: `bimapSet m k v` maps `k ↦ v` and its inverse maps `v ↦ k`. -/
theorem bimap_set_lookup_self_and_inv {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : List (K × V)) (h : Bijective m) (k : K) (v : V) :
    mapLookup (bimapSet m k v) k = some v ∧
      mapLookup (bimapInv (bimapSet m k v)) v = some k := by
  have hfwd : mapLookup (bimapSet m k v) k = some v := by simp [bimapSet, mapLookup]
  exact ⟨hfwd, (bimap_lookup_inv_iff _ (bimap_set_preserves_bijective m h k v) k v).mp hfwd⟩
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_set_lookup_self_and_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_set_lookup_self_and_inv
/-- Theorem 28: `bimapSet m k v` evicts any prior key `kOld ≠ k` colliding on value `v`. -/
theorem bimap_set_evicts_colliding_key {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : List (K × V)) (k kOld : K) (v : V) (hne : kOld ≠ k)
    (hval : ∀ p ∈ m, p.1 = kOld → p.2 = v) : mapLookup (bimapSet m k v) kOld = none := by
  cases hres : mapLookup (bimapSet m k v) kOld with
  | none => rfl
  | some v' =>
      have hmem := mapLookup_some_mem (bimapSet m k v) kOld v' hres
      simp only [bimapSet, List.mem_cons, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq] at hmem
      rcases hmem with heq | ⟨hpmem, _, hpv⟩
      · exact absurd (congrArg Prod.fst heq) hne
      · exact absurd (hval (kOld, v') hpmem rfl) hpv
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_set_evicts_colliding_key' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_set_evicts_colliding_key
/-- Theorem 29: `bimapSet m k v` preserves all disjoint entries `(k', v')`. -/
theorem bimap_set_preserves_disjoint {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : List (K × V)) (h : Bijective m) (k k' : K) (v v' : V) (hk : k' ≠ k) (hv : v' ≠ v)
    (hmem : mapLookup m k' = some v') : mapLookup (bimapSet m k v) k' = some v' := by
  have hfilt : (k', v') ∈ m.filter (fun p => decide (p.1 ≠ k) && decide (p.2 ≠ v)) :=
    List.mem_filter.mpr ⟨mapLookup_some_mem m k' v' hmem, by simp [hk, hv]⟩
  exact mem_to_mapLookup_some (bimapSet m k v) (bimap_set_preserves_bijective m h k v).1 k' v'
    (List.Mem.tail _ hfilt)
/-- info: 'ZedVerify.BiMapUnionTypeCache.bimap_set_preserves_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.bimap_set_preserves_disjoint
/-- Theorem 30 (Negative Control): Non-injective map triggers `#collision` (`none`). -/
theorem neg_non_injective_map_inverse_collision :
    mapInverseChecked ([(1, 10), (2, 10)] : List (Nat × Nat)) = none := by decide
/-- info: 'ZedVerify.BiMapUnionTypeCache.neg_non_injective_map_inverse_collision' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.neg_non_injective_map_inverse_collision
/-- Theorem 31 (Negative Control): Naive overwrite collides; `bimapSet` stays invertible. -/
theorem neg_naive_set_breaks_inverse_while_bimap_set_succeeds :
    mapInverseChecked (naiveMapSet ([(1, 10), (2, 20)] : List (Nat × Nat)) 2 10) = none ∧
      mapInverseChecked (bimapSet ([(1, 10), (2, 20)] : List (Nat × Nat)) 2 10) =
        some [(10, 2)] := by decide
/-- info: 'ZedVerify.BiMapUnionTypeCache.neg_naive_set_breaks_inverse_while_bimap_set_succeeds' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.BiMapUnionTypeCache.neg_naive_set_breaks_inverse_while_bimap_set_succeeds
end ZedVerify.BiMapUnionTypeCache
