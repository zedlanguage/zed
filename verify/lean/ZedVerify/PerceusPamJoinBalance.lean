/-
  ZedVerify.PerceusPamJoinBalance — Machine-checked zero-trust Lean 4 proofs (`--trust=0`):
  1. `WB(3, 2)` weight-balanced tree (`pam_join`, `pam_split`, `OriginSeq`):
     single (`rotR`/`rotL`) and double (`rotLR`/`rotRL`) rotations restore the `WB(3, 2)`
     balance invariant (`w(l) ≤ 3 * w(r) ∧ w(r) ≤ 3 * w(l)`) after `pam_join` and `pam_split`
     while preserving exact in-order key-value sequence, `sizeWf`, and BST ordering.
  2. Perceus `rc == 1` destructive in-place node reuse (`rotRightUnique`, `rotLeftUnique`,
     `reuseSpineStep`): preserves exact persistent `WBTree` semantics with `0` extra node
     allocations and exact `liveObjs` conservation.
  3. Shared `rc > 1` path-copying (`cowRotateRight`, `cowRotateLeft`, `cowSpineStep`):
     leaves all shared snapshots bit-for-bit unmodified in node slots and denotation.
  4. `OriginSeq` length/sequence preservation and fail-closed negative controls.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`, 0 sorry, 0 custom axioms).
-/

namespace ZedVerify.PerceusPamJoinBalance

/-! ## Part 1: Pure `WB(3, 2)` Tree Specification, Rotations, `pam_join`, and `pam_split` -/

/-- Pure weight-balanced binary tree storing cached subtree `size` and `(key, val)`. -/
inductive WBTree (V : Type) where
  | leaf
  | node (sz : Nat) (k : Int) (v : V) (l r : WBTree V)
  deriving DecidableEq, Repr

/-- Cached subtree node count (`0` for `leaf`). -/
def WBTree.size {V : Type} : WBTree V → Nat
  | .leaf => 0
  | .node s _ _ _ _ => s

/-- `WB(3, 2)` weight `w(t) = size(t) + 1`, matching `pam_balance.zed` and `patch_origin_tree.zed`. -/
def WBTree.weight {V : Type} (t : WBTree V) : Nat := t.size + 1

/-- Smart constructor caching `1 + l.size + r.size`. -/
def WBTree.mkNode {V : Type} (k : Int) (v : V) (l r : WBTree V) : WBTree V :=
  .node (1 + l.size + r.size) k v l r

/-- Exact in-order `(key, val)` sequence. -/
def WBTree.toList {V : Type} : WBTree V → List (Int × V)
  | .leaf => []
  | .node _ k v l r => l.toList ++ [(k, v)] ++ r.toList

/-- Structural size well-formedness: every node stores `1 + l.size + r.size`. -/
def WBTree.sizeWf {V : Type} : WBTree V → Prop
  | .leaf => True
  | .node s _ _ l r => s = 1 + l.size + r.size ∧ l.sizeWf ∧ r.sizeWf

/-- `WB(3, 2)` pair balance predicate (`Δ = 3`). -/
def wbBalancedPair (lw rw : Nat) : Prop :=
  lw ≤ 3 * rw ∧ rw ≤ 3 * lw

/-- Full recursive `WB(3, 2)` balance invariant. -/
def WBTree.isBalanced {V : Type} : WBTree V → Prop
  | .leaf => True
  | .node _ _ _ l r => wbBalancedPair l.weight r.weight ∧ l.isBalanced ∧ r.isBalanced

/-- All keys in `t` are strictly less than `k`. -/
def allKeysLt {V : Type} (k : Int) (t : WBTree V) : Prop :=
  ∀ p ∈ t.toList, p.1 < k

/-- All keys in `t` are strictly greater than `k`. -/
def allKeysGt {V : Type} (k : Int) (t : WBTree V) : Prop :=
  ∀ p ∈ t.toList, k < p.1

/-- Strict BST ordering invariant. -/
def WBTree.isBST {V : Type} : WBTree V → Prop
  | .leaf => True
  | .node _ k _ l r => allKeysLt k l ∧ allKeysGt k r ∧ l.isBST ∧ r.isBST

private theorem mkNode_weight {V : Type} (k : Int) (v : V) (l r : WBTree V) :
    (WBTree.mkNode k v l r).weight = l.weight + r.weight := by
  change (1 + l.size + r.size) + 1 = (l.size + 1) + (r.size + 1)
  omega

private theorem node_weight_eq {V : Type} {s : Nat} {k : Int} {v : V} {l r : WBTree V}
    (hwf : (WBTree.node s k v l r).sizeWf) :
    (WBTree.node s k v l r).weight = l.weight + r.weight := by
  rcases hwf with ⟨hs, _, _⟩
  change s + 1 = (l.size + 1) + (r.size + 1)
  omega

private theorem weight_pos {V : Type} (t : WBTree V) : 1 ≤ t.weight := by
  unfold WBTree.weight
  omega

private theorem sizeWf_toList_length {V : Type} (t : WBTree V) (hwf : t.sizeWf) :
    t.toList.length = t.size := by
  induction t with
  | leaf => rfl
  | node s k v l r ihl ihr =>
    rcases hwf with ⟨hs, hlwf, hrwf⟩
    simp only [WBTree.toList, List.length_append, List.length_singleton, WBTree.size]
    rw [ihl hlwf, ihr hrwf]
    omega

private theorem mkNode_sizeWf {V : Type} {k : Int} {v : V} {l r : WBTree V}
    (hl : l.sizeWf) (hr : r.sizeWf) : (WBTree.mkNode k v l r).sizeWf :=
  ⟨rfl, hl, hr⟩

private theorem allKeysLt_mkNode {V : Type} {hi k : Int} {v : V} {l r : WBTree V}
    (hl : allKeysLt hi l) (hk : k < hi) (hr : allKeysLt hi r) :
    allKeysLt hi (WBTree.mkNode k v l r) := by
  intro p hp
  simp only [WBTree.mkNode, WBTree.toList, List.mem_append, List.mem_singleton] at hp
  rcases hp with (hpl | rfl) | hpr
  · exact hl p hpl
  · exact hk
  · exact hr p hpr

private theorem allKeysGt_mkNode {V : Type} {lo k : Int} {v : V} {l r : WBTree V}
    (hl : allKeysGt lo l) (hk : lo < k) (hr : allKeysGt lo r) :
    allKeysGt lo (WBTree.mkNode k v l r) := by
  intro p hp
  simp only [WBTree.mkNode, WBTree.toList, List.mem_append, List.mem_singleton] at hp
  rcases hp with (hpl | rfl) | hpr
  · exact hl p hpl
  · exact hk
  · exact hr p hpr

private theorem allKeysLt_mono {V : Type} {k1 k2 : Int} {t : WBTree V}
    (h : k1 < k2) (ht : allKeysLt k1 t) : allKeysLt k2 t :=
  fun p hp => Int.lt_trans (ht p hp) h

private theorem allKeysGt_mono {V : Type} {k1 k2 : Int} {t : WBTree V}
    (h : k1 < k2) (ht : allKeysGt k2 t) : allKeysGt k1 t :=
  fun p hp => Int.lt_trans h (ht p hp)

/-- Single right rotation (`rotate_right_owned`). -/
def rotR {V : Type} (k : Int) (v : V) (l r : WBTree V) : WBTree V :=
  match l with
  | .node _ lk lv ll lr => WBTree.mkNode lk lv ll (WBTree.mkNode k v lr r)
  | .leaf => WBTree.mkNode k v .leaf r

/-- Single left rotation (`rotate_left_owned`). -/
def rotL {V : Type} (k : Int) (v : V) (l r : WBTree V) : WBTree V :=
  match r with
  | .node _ rk rv rl rr => WBTree.mkNode rk rv (WBTree.mkNode k v l rl) rr
  | .leaf => WBTree.mkNode k v l .leaf

/-- Double left-right rotation (`wb_balance_owned` LR branch when `lr_w >= 2 * ll_w`). -/
def rotLR {V : Type} (k : Int) (v : V) (l r : WBTree V) : WBTree V :=
  match l with
  | .node _ lk lv ll (.node _ lrk lrv lrl lrr) =>
      WBTree.mkNode lrk lrv (WBTree.mkNode lk lv ll lrl) (WBTree.mkNode k v lrr r)
  | _ => rotR k v l r

/-- Double right-left rotation (`wb_balance_owned` RL branch when `rl_w >= 2 * rr_w`). -/
def rotRL {V : Type} (k : Int) (v : V) (l r : WBTree V) : WBTree V :=
  match r with
  | .node _ rk rv (.node _ rlk rlv rll rlr) rr =>
      WBTree.mkNode rlk rlv (WBTree.mkNode k v l rll) (WBTree.mkNode rk rv rlr rr)
  | _ => rotL k v l r

/-- `WB(3, 2)` left-heavy rebalance (`Δ = 3, Γ = 2`). -/
def balanceL {V : Type} (k : Int) (v : V) (l r : WBTree V) : WBTree V :=
  if l.weight > 3 * r.weight then
    match l with
    | .node _ _ _ ll lr =>
        if lr.weight ≥ 2 * ll.weight then rotLR k v l r else rotR k v l r
    | .leaf => WBTree.mkNode k v .leaf r
  else
    WBTree.mkNode k v l r

/-- `WB(3, 2)` right-heavy rebalance (`Δ = 3, Γ = 2`). -/
def balanceR {V : Type} (k : Int) (v : V) (l r : WBTree V) : WBTree V :=
  if r.weight > 3 * l.weight then
    match r with
    | .node _ _ _ rl rr =>
        if rl.weight ≥ 2 * rr.weight then rotRL k v l r else rotL k v l r
    | .leaf => WBTree.mkNode k v l .leaf
  else
    WBTree.mkNode k v l r

/-- Full `WB(3, 2)` rebalance matching `wb_balance_owned` in `pam_balance.zed`. -/
def wbBalance {V : Type} (k : Int) (v : V) (l r : WBTree V) : WBTree V :=
  if l.weight > 3 * r.weight then balanceL k v l r
  else if r.weight > 3 * l.weight then balanceR k v l r
  else WBTree.mkNode k v l r

private theorem balanceL_toList {V : Type} (k : Int) (v : V) (l r : WBTree V) :
    (balanceL k v l r).toList = l.toList ++ [(k, v)] ++ r.toList := by
  unfold balanceL
  by_cases h : l.weight > 3 * r.weight
  · simp only [h, ↓reduceIte]
    cases l with
    | leaf => simp [WBTree.mkNode, WBTree.toList]
    | node _ lk lv ll lr =>
      by_cases h2 : lr.weight ≥ 2 * ll.weight
      · simp only [h2, ↓reduceIte, rotLR, rotR]
        cases lr <;> simp [WBTree.mkNode, WBTree.toList, List.append_assoc]
      · simp only [h2, ↓reduceIte, rotR, WBTree.mkNode, WBTree.toList, List.append_assoc]
  · simp [h, WBTree.mkNode, WBTree.toList]

private theorem balanceR_toList {V : Type} (k : Int) (v : V) (l r : WBTree V) :
    (balanceR k v l r).toList = l.toList ++ [(k, v)] ++ r.toList := by
  unfold balanceR
  by_cases h : r.weight > 3 * l.weight
  · simp only [h, ↓reduceIte]
    cases r with
    | leaf => simp [WBTree.mkNode, WBTree.toList]
    | node _ rk rv rl rr =>
      by_cases h2 : rl.weight ≥ 2 * rr.weight
      · simp only [h2, ↓reduceIte, rotRL, rotL]
        cases rl <;> simp [WBTree.mkNode, WBTree.toList, List.append_assoc]
      · simp only [h2, ↓reduceIte, rotL, WBTree.mkNode, WBTree.toList, List.append_assoc]
  · simp [h, WBTree.mkNode, WBTree.toList]

/-- Theorem 1: `wbBalance` preserves exact in-order `(key, val)` sequence across all single/double rotations. -/
theorem wbBalance_toList {V : Type} (k : Int) (v : V) (l r : WBTree V) :
    (wbBalance k v l r).toList = l.toList ++ [(k, v)] ++ r.toList := by
  unfold wbBalance
  split
  · exact balanceL_toList k v l r
  · split
    · exact balanceR_toList k v l r
    · rfl

/--
info: 'ZedVerify.PerceusPamJoinBalance.wbBalance_toList' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.wbBalance_toList

private theorem balanceL_sizeWf_weight {V : Type} (k : Int) (v : V) (l r : WBTree V)
    (hl : l.sizeWf) (hr : r.sizeWf) :
    (balanceL k v l r).sizeWf ∧ (balanceL k v l r).weight = l.weight + r.weight := by
  have hwf : (balanceL k v l r).sizeWf := by
    unfold balanceL
    by_cases h : l.weight > 3 * r.weight
    · simp only [h, ↓reduceIte]
      cases l with
      | leaf => exact mkNode_sizeWf hl hr
      | node _ lk lv ll lr =>
        rcases hl with ⟨_, hll, hlr⟩
        by_cases h2 : lr.weight ≥ 2 * ll.weight
        · simp only [h2, ↓reduceIte, rotLR, rotR]
          cases lr with
          | leaf => exact mkNode_sizeWf hll (mkNode_sizeWf hlr hr)
          | node _ lrk lrv lrl lrr =>
            rcases hlr with ⟨_, hlrl, hlrr⟩
            exact mkNode_sizeWf (mkNode_sizeWf hll hlrl) (mkNode_sizeWf hlrr hr)
        · simp only [h2, ↓reduceIte, rotR]
          exact mkNode_sizeWf hll (mkNode_sizeWf hlr hr)
    · simp only [h, ↓reduceIte]
      exact mkNode_sizeWf hl hr
  refine ⟨hwf, ?_⟩
  have h1 := sizeWf_toList_length (balanceL k v l r) hwf
  have h2 := sizeWf_toList_length l hl
  have h3 := sizeWf_toList_length r hr
  have hlen := congrArg List.length (balanceL_toList k v l r)
  simp only [List.length_append, List.length_singleton] at hlen
  unfold WBTree.weight
  omega

private theorem balanceR_sizeWf_weight {V : Type} (k : Int) (v : V) (l r : WBTree V)
    (hl : l.sizeWf) (hr : r.sizeWf) :
    (balanceR k v l r).sizeWf ∧ (balanceR k v l r).weight = l.weight + r.weight := by
  have hwf : (balanceR k v l r).sizeWf := by
    unfold balanceR
    by_cases h : r.weight > 3 * l.weight
    · simp only [h, ↓reduceIte]
      cases r with
      | leaf => exact mkNode_sizeWf hl hr
      | node _ rk rv rl rr =>
        rcases hr with ⟨_, hrl, hrr⟩
        by_cases h2 : rl.weight ≥ 2 * rr.weight
        · simp only [h2, ↓reduceIte, rotRL, rotL]
          cases rl with
          | leaf => exact mkNode_sizeWf (mkNode_sizeWf hl hrl) hrr
          | node _ rlk rlv rll rlr =>
            rcases hrl with ⟨_, hrll, hrlr⟩
            exact mkNode_sizeWf (mkNode_sizeWf hl hrll) (mkNode_sizeWf hrlr hrr)
        · simp only [h2, ↓reduceIte, rotL]
          exact mkNode_sizeWf (mkNode_sizeWf hl hrl) hrr
    · simp only [h, ↓reduceIte]
      exact mkNode_sizeWf hl hr
  refine ⟨hwf, ?_⟩
  have h1 := sizeWf_toList_length (balanceR k v l r) hwf
  have h2 := sizeWf_toList_length l hl
  have h3 := sizeWf_toList_length r hr
  have hlen := congrArg List.length (balanceR_toList k v l r)
  simp only [List.length_append, List.length_singleton] at hlen
  unfold WBTree.weight
  omega

/-- Theorem 2: `wbBalance` preserves `sizeWf` and exact total weight `l.weight + r.weight`. -/
theorem wbBalance_sizeWf_and_weight {V : Type} (k : Int) (v : V) (l r : WBTree V)
    (hl : l.sizeWf) (hr : r.sizeWf) :
    (wbBalance k v l r).sizeWf ∧ (wbBalance k v l r).weight = l.weight + r.weight := by
  unfold wbBalance
  split
  · exact balanceL_sizeWf_weight k v l r hl hr
  · split
    · exact balanceR_sizeWf_weight k v l r hl hr
    · exact ⟨mkNode_sizeWf hl hr, mkNode_weight k v l r⟩

/--
info: 'ZedVerify.PerceusPamJoinBalance.wbBalance_sizeWf_and_weight' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.wbBalance_sizeWf_and_weight

private theorem rotR_isBST {V : Type} {k : Int} {v : V} {l r : WBTree V}
    (hl : l.isBST) (hr : r.isBST) (hlt : allKeysLt k l) (hgt : allKeysGt k r) :
    (rotR k v l r).isBST := by
  cases l with
  | leaf => exact ⟨hlt, hgt, hl, hr⟩
  | node _ lk lv ll lr =>
    rcases hl with ⟨hll_lt, hlr_gt, hll_bst, hlr_bst⟩
    have hlk_lt_k : lk < k := hlt (lk, lv) (by simp [WBTree.toList])
    have hlr_lt_k : allKeysLt k lr := fun p hp => hlt p (by simp [WBTree.toList, hp])
    have hr_gt_lk : allKeysGt lk r := allKeysGt_mono hlk_lt_k hgt
    exact ⟨hll_lt, allKeysGt_mkNode hlr_gt hlk_lt_k hr_gt_lk, hll_bst, ⟨hlr_lt_k, hgt, hlr_bst, hr⟩⟩

private theorem rotL_isBST {V : Type} {k : Int} {v : V} {l r : WBTree V}
    (hl : l.isBST) (hr : r.isBST) (hlt : allKeysLt k l) (hgt : allKeysGt k r) :
    (rotL k v l r).isBST := by
  cases r with
  | leaf => exact ⟨hlt, hgt, hl, hr⟩
  | node _ rk rv rl rr =>
    rcases hr with ⟨hrl_lt, hrr_gt, hrl_bst, hrr_bst⟩
    have hk_lt_rk : k < rk := hgt (rk, rv) (by simp [WBTree.toList])
    have hrl_gt_k : allKeysGt k rl := fun p hp => hgt p (by simp [WBTree.toList, hp])
    have hl_lt_rk : allKeysLt rk l := allKeysLt_mono hk_lt_rk hlt
    exact ⟨allKeysLt_mkNode hl_lt_rk hk_lt_rk hrl_lt, hrr_gt, ⟨hlt, hrl_gt_k, hl, hrl_bst⟩, hrr_bst⟩

/-- Theorem 3: `wbBalance` preserves strict BST ordering across single and double rotations. -/
theorem wbBalance_isBST {V : Type} (k : Int) (v : V) (l r : WBTree V)
    (hl : l.isBST) (hr : r.isBST) (hlt : allKeysLt k l) (hgt : allKeysGt k r) :
    (wbBalance k v l r).isBST := by
  unfold wbBalance
  by_cases h1 : l.weight > 3 * r.weight
  · simp only [h1, ↓reduceIte, balanceL]
    cases l with
    | leaf => exact ⟨hlt, hgt, hl, hr⟩
    | node s lk lv ll lr =>
      by_cases h2 : lr.weight ≥ 2 * ll.weight
      · simp only [h2, ↓reduceIte, rotLR]
        cases lr with
        | leaf => exact rotR_isBST hl hr hlt hgt
        | node slr lrk lrv lrl lrr =>
          rcases hl with ⟨hll_lt, hlr_gt, hll_bst, hlr_bst⟩
          rcases hlr_bst with ⟨hlrl_lt, hlrr_gt, hlrl_bst, hlrr_bst⟩
          have hlk_lt_lrk : lk < lrk := hlr_gt (lrk, lrv) (by simp [WBTree.toList])
          have hlrk_lt_k : lrk < k := hlt (lrk, lrv) (by simp [WBTree.toList])
          have hlrl_gt_lk : allKeysGt lk lrl := fun p hp => hlr_gt p (by simp [WBTree.toList, hp])
          have hlrr_lt_k : allKeysLt k lrr := fun p hp => hlt p (by simp [WBTree.toList, hp])
          have hll_lt_lrk : allKeysLt lrk ll := allKeysLt_mono hlk_lt_lrk hll_lt
          have hr_gt_lrk : allKeysGt lrk r := allKeysGt_mono hlrk_lt_k hgt
          exact ⟨allKeysLt_mkNode hll_lt_lrk hlk_lt_lrk hlrl_lt,
                 allKeysGt_mkNode hlrr_gt hlrk_lt_k hr_gt_lrk,
                 ⟨hll_lt, hlrl_gt_lk, hll_bst, hlrl_bst⟩,
                 ⟨hlrr_lt_k, hgt, hlrr_bst, hr⟩⟩
      · simp only [h2, ↓reduceIte]
        exact rotR_isBST hl hr hlt hgt
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r.weight > 3 * l.weight
    · simp only [h2, ↓reduceIte, balanceR]
      cases r with
      | leaf => exact ⟨hlt, hgt, hl, hr⟩
      | node s rk rv rl rr =>
        by_cases h3 : rl.weight ≥ 2 * rr.weight
        · simp only [h3, ↓reduceIte, rotRL]
          cases rl with
          | leaf => exact rotL_isBST hl hr hlt hgt
          | node srl rlk rlv rll rlr =>
            rcases hr with ⟨hrl_lt, hrr_gt, hrl_bst, hrr_bst⟩
            rcases hrl_bst with ⟨hrll_lt, hrlr_gt, hrll_bst, hrlr_bst⟩
            have hk_lt_rlk : k < rlk := hgt (rlk, rlv) (by simp [WBTree.toList])
            have hrlk_lt_rk : rlk < rk := hrl_lt (rlk, rlv) (by simp [WBTree.toList])
            have hrll_gt_k : allKeysGt k rll := fun p hp => hgt p (by simp [WBTree.toList, hp])
            have hrlr_lt_rk : allKeysLt rk rlr := fun p hp => hrl_lt p (by simp [WBTree.toList, hp])
            have hl_lt_rlk : allKeysLt rlk l := allKeysLt_mono hk_lt_rlk hlt
            have hrr_gt_rlk : allKeysGt rlk rr := allKeysGt_mono hrlk_lt_rk hrr_gt
            exact ⟨allKeysLt_mkNode hl_lt_rlk hk_lt_rlk hrll_lt,
                   allKeysGt_mkNode hrlr_gt hrlk_lt_rk hrr_gt_rlk,
                   ⟨hlt, hrll_gt_k, hl, hrll_bst⟩,
                   ⟨hrlr_lt_rk, hrr_gt, hrlr_bst, hrr_bst⟩⟩
        · simp only [h3, ↓reduceIte]
          exact rotL_isBST hl hr hlt hgt
    · simp only [h2, ↓reduceIte]
      exact ⟨hlt, hgt, hl, hr⟩

/--
info: 'ZedVerify.PerceusPamJoinBalance.wbBalance_isBST' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.wbBalance_isBST

/-- Theorem 4: Left-heavy `WB(3, 2)` rotation restores balance whenever `3 * l.weight < 13 * r.weight`. -/
theorem balanceL_restores_wb {V : Type} (k : Int) (v : V) (l r : WBTree V)
    (hlwf : l.sizeWf) (hlb : l.isBalanced) (hrb : r.isBalanced)
    (hr_le : r.weight ≤ 3 * l.weight) (hl_bound : 3 * l.weight < 13 * r.weight) :
    (balanceL k v l r).isBalanced := by
  unfold balanceL
  by_cases hheavy : l.weight > 3 * r.weight
  · simp only [hheavy, ↓reduceIte]
    cases l with
    | leaf =>
      have hw : (WBTree.leaf : WBTree V).weight = 1 := rfl
      have hrp := weight_pos r
      omega
    | node s lk lv ll lr =>
      have hlw := node_weight_eq hlwf
      rcases hlwf with ⟨_, _, hlrwf⟩
      rcases hlb with ⟨⟨hll_le, hlr_le⟩, hllb, hlrb⟩
      have hllp := weight_pos ll
      have hlrp := weight_pos lr
      have hrp := weight_pos r
      by_cases hdouble : lr.weight ≥ 2 * ll.weight
      · simp only [hdouble, ↓reduceIte, rotLR]
        cases lr with
        | leaf =>
          have hlf : (WBTree.leaf : WBTree V).weight = 1 := rfl
          omega
        | node slr lrk lrv lrl lrr =>
          have hlrw := node_weight_eq hlrwf
          rcases hlrb with ⟨⟨hlrl_le, hlrr_le⟩, hlrlb, hlrrb⟩
          have hlrlp := weight_pos lrl
          have hlrrp := weight_pos lrr
          refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, hllb, hlrlb⟩, ⟨⟨?_, ?_⟩, hlrrb, hrb⟩⟩ <;>
            (try simp only [mkNode_weight]) <;> omega
      · simp only [hdouble, ↓reduceIte, rotR]
        refine ⟨⟨?_, ?_⟩, hllb, ⟨⟨?_, ?_⟩, hlrb, hrb⟩⟩ <;>
          (try simp only [mkNode_weight]) <;> omega
  · simp only [hheavy, ↓reduceIte]
    exact ⟨⟨by omega, hr_le⟩, hlb, hrb⟩

/--
info: 'ZedVerify.PerceusPamJoinBalance.balanceL_restores_wb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.balanceL_restores_wb

/-- Theorem 5: Right-heavy `WB(3, 2)` rotation restores balance whenever `3 * r.weight < 13 * l.weight`. -/
theorem balanceR_restores_wb {V : Type} (k : Int) (v : V) (l r : WBTree V)
    (hrwf : r.sizeWf) (hlb : l.isBalanced) (hrb : r.isBalanced)
    (hl_le : l.weight ≤ 3 * r.weight) (hr_bound : 3 * r.weight < 13 * l.weight) :
    (balanceR k v l r).isBalanced := by
  unfold balanceR
  by_cases hheavy : r.weight > 3 * l.weight
  · simp only [hheavy, ↓reduceIte]
    cases r with
    | leaf =>
      have hw : (WBTree.leaf : WBTree V).weight = 1 := rfl
      have hlp := weight_pos l
      omega
    | node s rk rv rl rr =>
      have hrw := node_weight_eq hrwf
      rcases hrwf with ⟨_, hrlwf, _⟩
      rcases hrb with ⟨⟨hrl_le, hrr_le⟩, hrlb, hrrb⟩
      have hrlp := weight_pos rl
      have hrrp := weight_pos rr
      have hlp := weight_pos l
      by_cases hdouble : rl.weight ≥ 2 * rr.weight
      · simp only [hdouble, ↓reduceIte, rotRL]
        cases rl with
        | leaf =>
          have hlf : (WBTree.leaf : WBTree V).weight = 1 := rfl
          omega
        | node srl rlk rlv rll rlr =>
          have hrlw := node_weight_eq hrlwf
          rcases hrlb with ⟨⟨hrll_le, hrlr_le⟩, hrllb, hrlrb⟩
          have hrllp := weight_pos rll
          have hrlrp := weight_pos rlr
          refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, hlb, hrllb⟩, ⟨⟨?_, ?_⟩, hrlrb, hrrb⟩⟩ <;>
            (try simp only [mkNode_weight]) <;> omega
      · simp only [hdouble, ↓reduceIte, rotL]
        refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, hlb, hrlb⟩, hrrb⟩ <;>
          (try simp only [mkNode_weight]) <;> omega
  · simp only [hheavy, ↓reduceIte]
    exact ⟨⟨hl_le, by omega⟩, hlb, hrb⟩

/--
info: 'ZedVerify.PerceusPamJoinBalance.balanceR_restores_wb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.balanceR_restores_wb

/-- Join heavy left tree `l` with lighter right tree `r` along `l`'s right spine (`join_heavy_side`). -/
def joinL {V : Type} (l : WBTree V) (k : Int) (v : V) (r : WBTree V) : WBTree V :=
  match l with
  | .leaf => WBTree.mkNode k v .leaf r
  | .node _ lk lv ll lr =>
      if l.weight ≤ 3 * r.weight then WBTree.mkNode k v l r
      else balanceR lk lv ll (joinL lr k v r)

/-- Join lighter left tree `l` with heavy right tree `r` along `r`'s left spine (`join_heavy_side`). -/
def joinR {V : Type} (l : WBTree V) (k : Int) (v : V) (r : WBTree V) : WBTree V :=
  match r with
  | .leaf => WBTree.mkNode k v l .leaf
  | .node _ rk rv rl rr =>
      if r.weight ≤ 3 * l.weight then WBTree.mkNode k v l r
      else balanceL rk rv (joinR l k v rl) rr

/-- Pure `WB(3, 2)` `pam_join` (`join_owned` in `pam_join.zed`). -/
def pamJoin {V : Type} (l : WBTree V) (k : Int) (v : V) (r : WBTree V) : WBTree V :=
  if l.weight > 3 * r.weight then joinL l k v r
  else if r.weight > 3 * l.weight then joinR l k v r
  else WBTree.mkNode k v l r

private theorem joinL_props {V : Type} (l : WBTree V) (k : Int) (v : V) (r : WBTree V)
    (hlwf : l.sizeWf) (hrwf : r.sizeWf) (hlb : l.isBalanced) (hrb : r.isBalanced)
    (hr_le : r.weight ≤ 3 * l.weight) :
    (joinL l k v r).toList = l.toList ++ [(k, v)] ++ r.toList ∧
    (joinL l k v r).sizeWf ∧
    (joinL l k v r).weight = l.weight + r.weight ∧
    (joinL l k v r).isBalanced := by
  induction l with
  | leaf =>
    unfold joinL
    refine ⟨rfl, mkNode_sizeWf hlwf hrwf, mkNode_weight k v .leaf r, ?_⟩
    have hrp := weight_pos r
    have hlw : (WBTree.leaf : WBTree V).weight = 1 := rfl
    exact ⟨⟨by omega, hr_le⟩, hlb, hrb⟩
  | node s lk lv ll lr _ ihlr =>
    unfold joinL
    split
    · rename_i hstop
      refine ⟨rfl, mkNode_sizeWf hlwf hrwf, mkNode_weight k v _ r, ⟨⟨hstop, hr_le⟩, hlb, hrb⟩⟩
    · rename_i hheavy
      have hlw := node_weight_eq hlwf
      rcases hlwf with ⟨_, hllwf, hlrwf⟩
      rcases hlb with ⟨⟨hll_le, hlr_le⟩, hllb, hlrb⟩
      have hr_le_lr : r.weight ≤ 3 * lr.weight := by omega
      rcases ihlr hlrwf hlrb hr_le_lr with ⟨htl, hswf, hw, hbal⟩
      have hbr_tl := balanceR_toList lk lv ll (joinL lr k v r)
      have hbr_sw := balanceR_sizeWf_weight lk lv ll (joinL lr k v r) hllwf hswf
      have hbr_bal := balanceR_restores_wb lk lv ll (joinL lr k v r) hswf hllb hbal
        (by omega) (by omega)
      refine ⟨?_, hbr_sw.1, ?_, hbr_bal⟩
      · rw [hbr_tl, htl]; simp [WBTree.toList, List.append_assoc]
      · omega

private theorem joinR_props {V : Type} (l : WBTree V) (k : Int) (v : V) (r : WBTree V)
    (hlwf : l.sizeWf) (hrwf : r.sizeWf) (hlb : l.isBalanced) (hrb : r.isBalanced)
    (hl_le : l.weight ≤ 3 * r.weight) :
    (joinR l k v r).toList = l.toList ++ [(k, v)] ++ r.toList ∧
    (joinR l k v r).sizeWf ∧
    (joinR l k v r).weight = l.weight + r.weight ∧
    (joinR l k v r).isBalanced := by
  induction r with
  | leaf =>
    unfold joinR
    refine ⟨rfl, mkNode_sizeWf hlwf hrwf, mkNode_weight k v l .leaf, ?_⟩
    have hlp := weight_pos l
    have hrw : (WBTree.leaf : WBTree V).weight = 1 := rfl
    exact ⟨⟨hl_le, by omega⟩, hlb, hrb⟩
  | node s rk rv rl rr ihrl _ =>
    unfold joinR
    split
    · rename_i hstop
      refine ⟨rfl, mkNode_sizeWf hlwf hrwf, mkNode_weight k v l _, ⟨⟨hl_le, hstop⟩, hlb, hrb⟩⟩
    · rename_i hheavy
      have hrw := node_weight_eq hrwf
      rcases hrwf with ⟨_, hrlwf, hrrwf⟩
      rcases hrb with ⟨⟨hrl_le, hrr_le⟩, hrlb, hrrb⟩
      have hl_le_rl : l.weight ≤ 3 * rl.weight := by omega
      rcases ihrl hrlwf hrlb hl_le_rl with ⟨htl, hswf, hw, hbal⟩
      have hbl_tl := balanceL_toList rk rv (joinR l k v rl) rr
      have hbl_sw := balanceL_sizeWf_weight rk rv (joinR l k v rl) rr hswf hrrwf
      have hbl_bal := balanceL_restores_wb rk rv (joinR l k v rl) rr hswf hbal hrrb
        (by omega) (by omega)
      refine ⟨?_, hbl_sw.1, ?_, hbl_bal⟩
      · rw [hbl_tl, htl]; simp [WBTree.toList, List.append_assoc]
      · omega

/-- Theorem 6: `pamJoin` restores `WB(3, 2)` balance, `sizeWf`, exact weight, and exact in-order sequence. -/
theorem pamJoin_sound {V : Type} (l : WBTree V) (k : Int) (v : V) (r : WBTree V)
    (hlwf : l.sizeWf) (hrwf : r.sizeWf) (hlb : l.isBalanced) (hrb : r.isBalanced) :
    (pamJoin l k v r).toList = l.toList ++ [(k, v)] ++ r.toList ∧
    (pamJoin l k v r).sizeWf ∧
    (pamJoin l k v r).weight = l.weight + r.weight ∧
    (pamJoin l k v r).isBalanced := by
  unfold pamJoin
  split
  · exact joinL_props l k v r hlwf hrwf hlb hrb (by omega)
  · split
    · exact joinR_props l k v r hlwf hrwf hlb hrb (by omega)
    · exact ⟨rfl, mkNode_sizeWf hlwf hrwf, mkNode_weight k v l r,
             ⟨⟨by omega, by omega⟩, hlb, hrb⟩⟩

/--
info: 'ZedVerify.PerceusPamJoinBalance.pamJoin_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.pamJoin_sound

/-- Result of splitting a `WB(3, 2)` tree around a pivot key (`SplitKv` in `pam_split.zed`). -/
structure SplitRes (V : Type) where
  left  : WBTree V
  found : Option (Int × V)
  right : WBTree V
  deriving DecidableEq, Repr

/-- Pure `WB(3, 2)` `pam_split` (`split_kv_borrowed` / `split_owned` in `pam_split.zed`). -/
def pamSplit {V : Type} (t : WBTree V) (pivot : Int) : SplitRes V :=
  match t with
  | .leaf => { left := .leaf, found := none, right := .leaf }
  | .node _ k v l r =>
      if pivot == k then
        { left := l, found := some (k, v), right := r }
      else if pivot < k then
        let sp := pamSplit l pivot
        { left := sp.left, found := sp.found, right := pamJoin sp.right k v r }
      else
        let sp := pamSplit r pivot
        { left := pamJoin l k v sp.left, found := sp.found, right := sp.right }

/-- Reconstruction of the in-order sequence from a `SplitRes`. -/
def SplitRes.reconstruct {V : Type} (sp : SplitRes V) : List (Int × V) :=
  match sp.found with
  | none => sp.left.toList ++ sp.right.toList
  | some kv => sp.left.toList ++ [kv] ++ sp.right.toList

/-- Theorem 7: `pamSplit` preserves `WB(3, 2)` balance, `sizeWf`, and exact in-order sequence partition. -/
theorem pamSplit_sound {V : Type} (t : WBTree V) (pivot : Int)
    (hwf : t.sizeWf) (hbal : t.isBalanced) :
    let sp := pamSplit t pivot
    sp.left.sizeWf ∧ sp.right.sizeWf ∧
    sp.left.isBalanced ∧ sp.right.isBalanced ∧
    sp.reconstruct = t.toList := by
  induction t with
  | leaf =>
    simp [pamSplit, SplitRes.reconstruct, WBTree.sizeWf, WBTree.isBalanced, WBTree.toList]
  | node s k v l r ihl ihr =>
    rcases hwf with ⟨_, hlwf, hrwf⟩
    rcases hbal with ⟨_, hlb, hrb⟩
    unfold pamSplit
    split
    · simp [SplitRes.reconstruct, WBTree.toList, hlwf, hrwf, hlb, hrb]
    · split
      · rcases ihl hlwf hlb with ⟨hll_wf, hlr_wf, hll_b, hlr_b, hl_rec⟩
        rcases pamJoin_sound (pamSplit l pivot).right k v r hlr_wf hrwf hlr_b hrb with
          ⟨hj_tl, hj_wf, _, hj_b⟩
        refine ⟨hll_wf, hj_wf, hll_b, hj_b, ?_⟩
        unfold SplitRes.reconstruct at hl_rec ⊢
        cases hfd : (pamSplit l pivot).found with
        | none =>
          simp only [hfd] at hl_rec
          simp only [hj_tl, WBTree.toList, ← hl_rec, List.append_assoc]
        | some kv =>
          simp only [hfd] at hl_rec
          simp only [hj_tl, WBTree.toList, ← hl_rec, List.append_assoc]
      · rcases ihr hrwf hrb with ⟨hrl_wf, hrr_wf, hrl_b, hrr_b, hr_rec⟩
        rcases pamJoin_sound l k v (pamSplit r pivot).left hlwf hrl_wf hlb hrl_b with
          ⟨hj_tl, hj_wf, _, hj_b⟩
        refine ⟨hj_wf, hrr_wf, hj_b, hrr_b, ?_⟩
        unfold SplitRes.reconstruct at hr_rec ⊢
        cases hfd : (pamSplit r pivot).found with
        | none =>
          simp only [hfd] at hr_rec
          simp only [hj_tl, WBTree.toList, ← hr_rec, List.append_assoc]
        | some kv =>
          simp only [hfd] at hr_rec
          simp only [hj_tl, WBTree.toList, ← hr_rec, List.append_assoc]

/--
info: 'ZedVerify.PerceusPamJoinBalance.pamSplit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.pamSplit_sound

/-- Theorem 8: `pamSplit` on a BST strictly partitions keys (`< pivot`, `= pivot`, `> pivot`). -/
theorem pamSplit_key_partition {V : Type} (t : WBTree V) (pivot : Int)
    (hwf : t.sizeWf) (hbal : t.isBalanced) (hbst : t.isBST) :
    let sp := pamSplit t pivot
    allKeysLt pivot sp.left ∧
    (∀ kv, sp.found = some kv → kv.1 = pivot) ∧
    allKeysGt pivot sp.right := by
  induction t with
  | leaf =>
    simp [pamSplit, allKeysLt, allKeysGt, WBTree.toList]
  | node s k v l r ihl ihr =>
    rcases hwf with ⟨_, hlwf, hrwf⟩
    rcases hbal with ⟨_, hlb, hrb⟩
    rcases hbst with ⟨hlt, hgt, hlbst, hrbst⟩
    unfold pamSplit
    split
    · rename_i heq
      have hpk : pivot = k := by simpa using heq
      subst hpk
      refine ⟨hlt, ?_, hgt⟩
      intro kv hkv; injection hkv with h; rw [← h]
    · split
      · rename_i _ hlt_pk
        rcases ihl hlwf hlb hlbst with ⟨hsp_lt, hsp_fd, hsp_gt⟩
        rcases pamSplit_sound l pivot hlwf hlb with ⟨_, hlr_wf, _, hlr_b, _⟩
        rcases pamJoin_sound (pamSplit l pivot).right k v r hlr_wf hrwf hlr_b hrb with
          ⟨hj_tl, _, _, _⟩
        refine ⟨hsp_lt, hsp_fd, ?_⟩
        intro p hp
        rw [hj_tl] at hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with (h1 | rfl) | h2
        · exact hsp_gt p h1
        · exact hlt_pk
        · exact Int.lt_trans hlt_pk (hgt p h2)
      · rename_i hne hnot_lt
        have hgt_pk : k < pivot := by
          have : pivot ≠ k := by simpa using hne
          omega
        rcases ihr hrwf hrb hrbst with ⟨hsp_lt, hsp_fd, hsp_gt⟩
        rcases pamSplit_sound r pivot hrwf hrb with ⟨hrl_wf, _, hrl_b, _, _⟩
        rcases pamJoin_sound l k v (pamSplit r pivot).left hlwf hrl_wf hlb hrl_b with
          ⟨hj_tl, _, _, _⟩
        refine ⟨?_, hsp_fd, hsp_gt⟩
        intro p hp
        rw [hj_tl] at hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with (h1 | rfl) | h2
        · exact Int.lt_trans (hlt p h1) hgt_pk
        · exact hgt_pk
        · exact hsp_lt p h2

/--
info: 'ZedVerify.PerceusPamJoinBalance.pamSplit_key_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.pamSplit_key_partition

/-! ## Part 2: Perceus `rc == 1` Destructive In-Place Node Reuse (`0` Allocations, `liveObjs` Conservation) -/

/-- Arena node mirroring `PamNode` / `OSeqNode` in `pam_node.zed` and `patch_origin_tree.zed`. -/
structure ArenaNode (V : Type) where
  rc    : Nat
  k     : Int
  v     : V
  sz    : Nat
  left  : Option Nat
  right : Option Nat
  deriving DecidableEq, Repr

/-- Perceus-managed node arena tracking `liveObjs`, `allocCount`, and `reuseCount`. -/
structure PamArena (V : Type) where
  nodes      : List (ArenaNode V)
  liveObjs   : Nat
  allocCount : Nat
  reuseCount : Nat
  deriving DecidableEq, Repr

/-- Read node at handle `idx`. -/
def PamArena.get? {V : Type} (a : PamArena V) (idx : Nat) : Option (ArenaNode V) :=
  a.nodes[idx]?

/-- Cached subtree size of an optional handle in `O(1)`. -/
def PamArena.nodeSz {V : Type} (a : PamArena V) : Option Nat → Nat
  | none => 0
  | some idx => match a.get? idx with | none => 0 | some n => n.sz

/-- In-place slot overwrite (`node_set` — zero allocations, `liveObjs` unchanged). -/
def PamArena.setNode {V : Type} (a : PamArena V) (idx : Nat) (n : ArenaNode V) : PamArena V :=
  { a with nodes := a.nodes.set idx n }

/-- Fresh node allocation at index `a.nodes.length` (`alloc_node`). -/
def PamArena.allocNode {V : Type} (a : PamArena V) (k : Int) (v : V)
    (l r : Option Nat) : PamArena V × Nat :=
  let sz := 1 + a.nodeSz l + a.nodeSz r
  let n : ArenaNode V := { rc := 1, k := k, v := v, sz := sz, left := l, right := r }
  let idx := a.nodes.length
  ({ nodes := a.nodes ++ [n],
     liveObjs := a.liveObjs + 1,
     allocCount := a.allocCount + 1,
     reuseCount := a.reuseCount }, idx)

/-- Denotation of an arena handle into a pure `WBTree` (fuel-bounded). -/
def denote {V : Type} : Nat → PamArena V → Option Nat → WBTree V
  | 0, _, _ => .leaf
  | _, _, none => .leaf
  | fuel + 1, a, some idx =>
      match a.get? idx with
      | none => .leaf
      | some n => .node n.sz n.k n.v (denote fuel a n.left) (denote fuel a n.right)

/-- Reachable slot indices of a handle (fuel-bounded). -/
def reachable {V : Type} : Nat → PamArena V → Option Nat → List Nat
  | 0, _, _ => []
  | _, _, none => []
  | fuel + 1, a, some idx =>
      match a.get? idx with
      | none => []
      | some n => idx :: (reachable fuel a n.left ++ reachable fuel a n.right)

/-- Handle and all transitively reachable nodes are within `a.nodes.length`. -/
def inBounds {V : Type} : Nat → PamArena V → Option Nat → Prop
  | 0, _, _ => True
  | _, _, none => True
  | fuel + 1, a, some idx =>
      idx < a.nodes.length ∧
      match a.get? idx with
      | none => False
      | some n => inBounds fuel a n.left ∧ inBounds fuel a n.right

private theorem denote_step {V : Type} (f : Nat) (a : PamArena V) (idx : Nat) (n : ArenaNode V)
    (h : a.get? idx = some n) :
    denote (f + 1) a (some idx) = .node n.sz n.k n.v (denote f a n.left) (denote f a n.right) := by
  simp [denote, h]

private theorem nodeSz_some {V : Type} (a : PamArena V) (idx : Nat) (n : ArenaNode V)
    (h : a.get? idx = some n) :
    a.nodeSz (some idx) = n.sz := by
  simp [PamArena.nodeSz, h]

private theorem get?_setNode_eq {V : Type} (a : PamArena V) (idx : Nat) (n : ArenaNode V)
    (h : idx < a.nodes.length) :
    (a.setNode idx n).get? idx = some n := by
  unfold PamArena.setNode PamArena.get?
  simp [h]

private theorem get?_setNode_ne {V : Type} (a : PamArena V) (i j : Nat) (n : ArenaNode V)
    (hne : i ≠ j) :
    (a.setNode i n).get? j = a.get? j := by
  unfold PamArena.setNode PamArena.get?
  simp [List.getElem?_set_ne hne]

private theorem get?_allocNode_old {V : Type} (a : PamArena V) (k : Int) (v : V)
    (l r : Option Nat) (idx : Nat) (h : idx < a.nodes.length) :
    (a.allocNode k v l r).1.get? idx = a.get? idx := by
  unfold PamArena.allocNode PamArena.get?
  simp [List.getElem?_append_left h]

private theorem get?_allocNode_new {V : Type} (a : PamArena V) (k : Int) (v : V)
    (l r : Option Nat) :
    let res := a.allocNode k v l r
    res.1.get? res.2 = some { rc := 1, k := k, v := v, sz := 1 + a.nodeSz l + a.nodeSz r, left := l, right := r } := by
  unfold PamArena.allocNode PamArena.get?
  simp

private theorem nodeSz_eq_denote_size {V : Type} (fuel : Nat) (a : PamArena V) (h : Option Nat) :
    a.nodeSz h = (denote (fuel + 1) a h).size := by
  cases h with
  | none => rfl
  | some idx =>
    cases hget : a.get? idx <;> simp [PamArena.nodeSz, denote, hget, WBTree.size]

private theorem denote_setNode_unreachable {V : Type} (fuel : Nat) (a : PamArena V)
    (p : Nat) (n : ArenaNode V) (h : Option Nat) (hnot : p ∉ reachable fuel a h) :
    denote fuel (a.setNode p n) h = denote fuel a h := by
  induction fuel generalizing h with
  | zero => rfl
  | succ f ih =>
    cases h with
    | none => rfl
    | some idx =>
      unfold reachable at hnot
      unfold denote
      cases hget : a.get? idx with
      | none =>
        by_cases hpi : p = idx
        · subst hpi
          have hlen : a.nodes.length ≤ p := List.getElem?_eq_none_iff.mp hget
          have hget2 : (a.setNode p n).get? p = none := by
            unfold PamArena.setNode PamArena.get?
            rw [List.getElem?_eq_none_iff, List.length_set]
            exact hlen
          rw [hget2]
        · rw [get?_setNode_ne a p idx n hpi, hget]
      | some nd =>
        rw [hget] at hnot
        have hne : p ≠ idx := fun heq => hnot (by simp [heq])
        have hnotL : p ∉ reachable f a nd.left := fun hm => hnot (by simp [hm])
        have hnotR : p ∉ reachable f a nd.right := fun hm => hnot (by simp [hm])
        rw [get?_setNode_ne a p idx n hne, hget]
        dsimp only
        rw [ih nd.left hnotL, ih nd.right hnotR]

private theorem reachable_setNode_unreachable {V : Type} (fuel : Nat) (a : PamArena V)
    (p : Nat) (n : ArenaNode V) (h : Option Nat) (hnot : p ∉ reachable fuel a h) :
    reachable fuel (a.setNode p n) h = reachable fuel a h := by
  induction fuel generalizing h with
  | zero => rfl
  | succ f ih =>
    cases h with
    | none => rfl
    | some idx =>
      unfold reachable at hnot ⊢
      cases hget : a.get? idx with
      | none =>
        by_cases hpi : p = idx
        · subst hpi
          have hlen : a.nodes.length ≤ p := List.getElem?_eq_none_iff.mp hget
          have hget2 : (a.setNode p n).get? p = none := by
            unfold PamArena.setNode PamArena.get?
            rw [List.getElem?_eq_none_iff, List.length_set]
            exact hlen
          rw [hget2]
        · rw [get?_setNode_ne a p idx n hpi, hget]
      | some nd =>
        rw [hget] at hnot
        have hne : p ≠ idx := fun heq => hnot (by simp [heq])
        have hnotL : p ∉ reachable f a nd.left := fun hm => hnot (by simp [hm])
        have hnotR : p ∉ reachable f a nd.right := fun hm => hnot (by simp [hm])
        rw [get?_setNode_ne a p idx n hne, hget]
        dsimp only
        rw [ih nd.left hnotL, ih nd.right hnotR]

private theorem denote_allocNode_inBounds {V : Type} (fuel : Nat) (a : PamArena V)
    (k : Int) (v : V) (l r : Option Nat) (h : Option Nat)
    (hb : inBounds fuel a h) :
    denote fuel (a.allocNode k v l r).1 h = denote fuel a h := by
  induction fuel generalizing h with
  | zero => rfl
  | succ f ih =>
    cases h with
    | none => rfl
    | some idx =>
      rcases hb with ⟨hlt, hrest⟩
      cases hget : a.get? idx with
      | none => simp [hget] at hrest
      | some nd =>
        rw [hget] at hrest
        rw [denote_step f (a.allocNode k v l r).1 idx nd (by rw [get?_allocNode_old a k v l r idx hlt, hget])]
        rw [denote_step f a idx nd hget]
        rw [ih nd.left hrest.1, ih nd.right hrest.2]

private theorem inBounds_allocNode_mono {V : Type} (fuel : Nat) (a : PamArena V)
    (k : Int) (v : V) (l r : Option Nat) (h : Option Nat)
    (hb : inBounds fuel a h) :
    inBounds fuel (a.allocNode k v l r).1 h := by
  induction fuel generalizing h with
  | zero => trivial
  | succ f ih =>
    cases h with
    | none => trivial
    | some idx =>
      rcases hb with ⟨hlt, hrest⟩
      have hlen : (a.allocNode k v l r).1.nodes.length = a.nodes.length + 1 := by
        unfold PamArena.allocNode; simp
      refine ⟨by omega, ?_⟩
      rw [get?_allocNode_old a k v l r idx hlt]
      cases hget : a.get? idx with
      | none => simp [hget] at hrest
      | some nd =>
        rw [hget] at hrest
        exact ⟨ih nd.left hrest.1, ih nd.right hrest.2⟩

private theorem denote_reuseCount_irrel {V : Type} (fuel : Nat) (a : PamArena V)
    (r : Nat) (h : Option Nat) :
    denote fuel { a with reuseCount := r } h = denote fuel a h := by
  induction fuel generalizing h with
  | zero => rfl
  | succ f ih =>
    cases h with
    | none => rfl
    | some idx =>
      unfold denote
      change (match a.get? idx with
        | none => WBTree.leaf
        | some n => WBTree.node n.sz n.k n.v (denote f { a with reuseCount := r } n.left)
            (denote f { a with reuseCount := r } n.right)) = _
      cases a.get? idx with
      | none => rfl
      | some nd => dsimp only; rw [ih nd.left, ih nd.right]

/-- Perceus `rc == 1` in-place right rotation mirroring `rotate_right_owned` in `pam_balance.zed`. -/
def rotRightUnique {V : Type} (a : PamArena V) (y x : Nat) : PamArena V × Nat :=
  match a.get? y, a.get? x with
  | some yb, some xb =>
      if yb.rc == 1 && xb.rc == 1 then
        let newY : ArenaNode V :=
          { yb with left := xb.right, sz := 1 + a.nodeSz xb.right + a.nodeSz yb.right }
        let a1 := a.setNode y newY
        let newX : ArenaNode V :=
          { xb with right := some y, sz := 1 + a1.nodeSz xb.left + newY.sz }
        let a2 := a1.setNode x newX
        ({ a2 with reuseCount := a2.reuseCount + 1 }, x)
      else
        (a, y)
  | _, _ => (a, y)

/-- Perceus `rc == 1` in-place left rotation mirroring `rotate_left_owned` in `pam_balance.zed`. -/
def rotLeftUnique {V : Type} (a : PamArena V) (x y : Nat) : PamArena V × Nat :=
  match a.get? x, a.get? y with
  | some xb, some yb =>
      if xb.rc == 1 && yb.rc == 1 then
        let newX : ArenaNode V :=
          { xb with right := yb.left, sz := 1 + a.nodeSz xb.left + a.nodeSz yb.left }
        let a1 := a.setNode x newX
        let newY : ArenaNode V :=
          { yb with left := some x, sz := 1 + newX.sz + a1.nodeSz yb.right }
        let a2 := a1.setNode y newY
        ({ a2 with reuseCount := a2.reuseCount + 1 }, y)
      else
        (a, x)
  | _, _ => (a, x)

/-- Perceus `rc == 1` in-place spine frame update mirroring `rebuild_join_unique_prefix`. -/
def reuseSpineStep {V : Type} (a : PamArena V) (p : Nat) (acc : Option Nat)
    (heavyIsLeft : Bool) : PamArena V × Nat :=
  match a.get? p with
  | some n =>
      if n.rc == 1 then
        let (nl, nr) := if heavyIsLeft then (n.left, acc) else (acc, n.right)
        let upd : ArenaNode V := { n with left := nl, right := nr, sz := 1 + a.nodeSz nl + a.nodeSz nr }
        let a1 := a.setNode p upd
        ({ a1 with reuseCount := a1.reuseCount + 1 }, p)
      else
        (a, p)
  | none => (a, p)

/-- Theorem 9: `rotRightUnique` with `rc(y) == 1 ∧ rc(x) == 1` performs `0` allocations and conserves `liveObjs`. -/
theorem rotRightUnique_zero_alloc_and_live_conserved {V : Type} (a : PamArena V)
    (y x : Nat) (yb xb : ArenaNode V)
    (hy : a.get? y = some yb) (hx : a.get? x = some xb)
    (hry : yb.rc = 1) (hrx : xb.rc = 1) :
    let res := rotRightUnique a y x
    res.1.allocCount = a.allocCount ∧
    res.1.nodes.length = a.nodes.length ∧
    res.1.liveObjs = a.liveObjs ∧
    res.1.reuseCount = a.reuseCount + 1 ∧
    res.2 = x := by
  unfold rotRightUnique
  simp [hy, hx, hry, hrx, PamArena.setNode]

/--
info: 'ZedVerify.PerceusPamJoinBalance.rotRightUnique_zero_alloc_and_live_conserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.rotRightUnique_zero_alloc_and_live_conserved

/-- Theorem 10: `rotRightUnique` preserves exact persistent `rotR` tree semantics. -/
theorem rotRightUnique_denote_eq_rotR {V : Type} (fuel : Nat) (a : PamArena V)
    (y x : Nat) (yb xb : ArenaNode V)
    (hy : a.get? y = some yb) (hx : a.get? x = some xb)
    (hy_lt : y < a.nodes.length) (hx_lt : x < a.nodes.length)
    (hxy : x ≠ y) (hry : yb.rc = 1) (hrx : xb.rc = 1)
    (hy_ll : y ∉ reachable (fuel + 2) a xb.left)
    (hx_ll : x ∉ reachable (fuel + 2) a xb.left)
    (hy_lr : y ∉ reachable (fuel + 1) a xb.right)
    (hx_lr : x ∉ reachable (fuel + 1) a xb.right)
    (hy_yr : y ∉ reachable (fuel + 1) a yb.right)
    (hx_yr : x ∉ reachable (fuel + 1) a yb.right) :
    let res := rotRightUnique a y x
    denote (fuel + 3) res.1 (some res.2) =
      rotR yb.k yb.v
        (WBTree.node xb.sz xb.k xb.v (denote (fuel + 2) a xb.left) (denote (fuel + 1) a xb.right))
        (denote (fuel + 1) a yb.right) := by
  unfold rotRightUnique
  have hcond : (yb.rc == 1 && xb.rc == 1) = true := by simp [hry, hrx]
  simp only [hy, hx, hcond, ↓reduceIte]
  let newY : ArenaNode V := { yb with left := xb.right, sz := 1 + a.nodeSz xb.right + a.nodeSz yb.right }
  let a1 := a.setNode y newY
  let newX : ArenaNode V := { xb with right := some y, sz := 1 + a1.nodeSz xb.left + newY.sz }
  let a2 := a1.setNode x newX
  rw [denote_reuseCount_irrel]
  have hx_lt1 : x < a1.nodes.length := by simp [a1, PamArena.setNode, hx_lt]
  have hget_x : a2.get? x = some newX := get?_setNode_eq a1 x newX hx_lt1
  have hget_y : a2.get? y = some newY := by
    rw [get?_setNode_ne a1 x y newX hxy]
    exact get?_setNode_eq a y newY hy_lt
  have hden_ll : denote (fuel + 2) a2 xb.left = denote (fuel + 2) a xb.left := by
    have hr1 : x ∉ reachable (fuel + 2) a1 xb.left := by
      rw [reachable_setNode_unreachable (fuel + 2) a y newY xb.left hy_ll]; exact hx_ll
    rw [denote_setNode_unreachable (fuel + 2) a1 x newX xb.left hr1]
    exact denote_setNode_unreachable (fuel + 2) a y newY xb.left hy_ll
  have hden_lr : denote (fuel + 1) a2 xb.right = denote (fuel + 1) a xb.right := by
    have hr1 : x ∉ reachable (fuel + 1) a1 xb.right := by
      rw [reachable_setNode_unreachable (fuel + 1) a y newY xb.right hy_lr]; exact hx_lr
    rw [denote_setNode_unreachable (fuel + 1) a1 x newX xb.right hr1]
    exact denote_setNode_unreachable (fuel + 1) a y newY xb.right hy_lr
  have hden_yr : denote (fuel + 1) a2 yb.right = denote (fuel + 1) a yb.right := by
    have hr1 : x ∉ reachable (fuel + 1) a1 yb.right := by
      rw [reachable_setNode_unreachable (fuel + 1) a y newY yb.right hy_yr]; exact hx_yr
    rw [denote_setNode_unreachable (fuel + 1) a1 x newX yb.right hr1]
    exact denote_setNode_unreachable (fuel + 1) a y newY yb.right hy_yr
  have hsz_ll : a1.nodeSz xb.left = (denote (fuel + 2) a xb.left).size := by
    rw [nodeSz_eq_denote_size (fuel + 1) a1 xb.left, denote_setNode_unreachable (fuel + 2) a y newY xb.left hy_ll]
  have hsz_lr : a.nodeSz xb.right = (denote (fuel + 1) a xb.right).size :=
    nodeSz_eq_denote_size fuel a xb.right
  have hsz_yr : a.nodeSz yb.right = (denote (fuel + 1) a yb.right).size :=
    nodeSz_eq_denote_size fuel a yb.right
  change denote (fuel + 3) a2 (some x) = _
  rw [denote_step (fuel + 2) a2 x newX hget_x]
  rw [denote_step (fuel + 1) a2 y newY hget_y]
  rw [hden_ll, hden_lr, hden_yr]
  unfold rotR WBTree.mkNode
  simp only [newX, newY, hsz_ll, hsz_lr, hsz_yr, WBTree.size]

/--
info: 'ZedVerify.PerceusPamJoinBalance.rotRightUnique_denote_eq_rotR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.rotRightUnique_denote_eq_rotR

/-- Theorem 11: `rotLeftUnique` with `rc(x) == 1 ∧ rc(y) == 1` performs `0` allocations and conserves `liveObjs`. -/
theorem rotLeftUnique_zero_alloc_and_live_conserved {V : Type} (a : PamArena V)
    (x y : Nat) (xb yb : ArenaNode V)
    (hx : a.get? x = some xb) (hy : a.get? y = some yb)
    (hrx : xb.rc = 1) (hry : yb.rc = 1) :
    let res := rotLeftUnique a x y
    res.1.allocCount = a.allocCount ∧
    res.1.nodes.length = a.nodes.length ∧
    res.1.liveObjs = a.liveObjs ∧
    res.1.reuseCount = a.reuseCount + 1 ∧
    res.2 = y := by
  unfold rotLeftUnique
  simp [hx, hy, hrx, hry, PamArena.setNode]

/--
info: 'ZedVerify.PerceusPamJoinBalance.rotLeftUnique_zero_alloc_and_live_conserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.rotLeftUnique_zero_alloc_and_live_conserved

/-- Theorem 12: `rotLeftUnique` preserves exact persistent `rotL` tree semantics. -/
theorem rotLeftUnique_denote_eq_rotL {V : Type} (fuel : Nat) (a : PamArena V)
    (x y : Nat) (xb yb : ArenaNode V)
    (hx : a.get? x = some xb) (hy : a.get? y = some yb)
    (hx_lt : x < a.nodes.length) (hy_lt : y < a.nodes.length)
    (hyx : y ≠ x) (hrx : xb.rc = 1) (hry : yb.rc = 1)
    (hx_xl : x ∉ reachable (fuel + 1) a xb.left)
    (hy_xl : y ∉ reachable (fuel + 1) a xb.left)
    (hx_yl : x ∉ reachable (fuel + 1) a yb.left)
    (hy_yl : y ∉ reachable (fuel + 1) a yb.left)
    (hx_yr : x ∉ reachable (fuel + 2) a yb.right)
    (hy_yr : y ∉ reachable (fuel + 2) a yb.right) :
    let res := rotLeftUnique a x y
    denote (fuel + 3) res.1 (some res.2) =
      rotL xb.k xb.v
        (denote (fuel + 1) a xb.left)
        (WBTree.node yb.sz yb.k yb.v (denote (fuel + 1) a yb.left) (denote (fuel + 2) a yb.right)) := by
  unfold rotLeftUnique
  have hcond : (xb.rc == 1 && yb.rc == 1) = true := by simp [hrx, hry]
  simp only [hx, hy, hcond, ↓reduceIte]
  let newX : ArenaNode V := { xb with right := yb.left, sz := 1 + a.nodeSz xb.left + a.nodeSz yb.left }
  let a1 := a.setNode x newX
  let newY : ArenaNode V := { yb with left := some x, sz := 1 + newX.sz + a1.nodeSz yb.right }
  let a2 := a1.setNode y newY
  rw [denote_reuseCount_irrel]
  have hy_lt1 : y < a1.nodes.length := by simp [a1, PamArena.setNode, hy_lt]
  have hget_y : a2.get? y = some newY := get?_setNode_eq a1 y newY hy_lt1
  have hget_x : a2.get? x = some newX := by
    rw [get?_setNode_ne a1 y x newY hyx]
    exact get?_setNode_eq a x newX hx_lt
  have hden_xl : denote (fuel + 1) a2 xb.left = denote (fuel + 1) a xb.left := by
    have hr1 : y ∉ reachable (fuel + 1) a1 xb.left := by
      rw [reachable_setNode_unreachable (fuel + 1) a x newX xb.left hx_xl]; exact hy_xl
    rw [denote_setNode_unreachable (fuel + 1) a1 y newY xb.left hr1]
    exact denote_setNode_unreachable (fuel + 1) a x newX xb.left hx_xl
  have hden_yl : denote (fuel + 1) a2 yb.left = denote (fuel + 1) a yb.left := by
    have hr1 : y ∉ reachable (fuel + 1) a1 yb.left := by
      rw [reachable_setNode_unreachable (fuel + 1) a x newX yb.left hx_yl]; exact hy_yl
    rw [denote_setNode_unreachable (fuel + 1) a1 y newY yb.left hr1]
    exact denote_setNode_unreachable (fuel + 1) a x newX yb.left hx_yl
  have hden_yr : denote (fuel + 2) a2 yb.right = denote (fuel + 2) a yb.right := by
    have hr1 : y ∉ reachable (fuel + 2) a1 yb.right := by
      rw [reachable_setNode_unreachable (fuel + 2) a x newX yb.right hx_yr]; exact hy_yr
    rw [denote_setNode_unreachable (fuel + 2) a1 y newY yb.right hr1]
    exact denote_setNode_unreachable (fuel + 2) a x newX yb.right hx_yr
  have hsz_xl : a.nodeSz xb.left = (denote (fuel + 1) a xb.left).size :=
    nodeSz_eq_denote_size fuel a xb.left
  have hsz_yl : a.nodeSz yb.left = (denote (fuel + 1) a yb.left).size :=
    nodeSz_eq_denote_size fuel a yb.left
  have hsz_yr : a1.nodeSz yb.right = (denote (fuel + 2) a yb.right).size := by
    rw [nodeSz_eq_denote_size (fuel + 1) a1 yb.right, denote_setNode_unreachable (fuel + 2) a x newX yb.right hx_yr]
  change denote (fuel + 3) a2 (some y) = _
  rw [denote_step (fuel + 2) a2 y newY hget_y]
  rw [denote_step (fuel + 1) a2 x newX hget_x]
  rw [hden_xl, hden_yl, hden_yr]
  unfold rotL WBTree.mkNode
  simp only [newX, newY, hsz_xl, hsz_yl, hsz_yr, WBTree.size]

/--
info: 'ZedVerify.PerceusPamJoinBalance.rotLeftUnique_denote_eq_rotL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.rotLeftUnique_denote_eq_rotL

/-- Theorem 13: `reuseSpineStep` with `rc(p) == 1` performs `0` allocations, conserves `liveObjs`, and denotes exact `mkNode`. -/
theorem reuseSpineStep_zero_alloc_live_and_denote {V : Type} (fuel : Nat) (a : PamArena V)
    (p : Nat) (acc : Option Nat) (heavyIsLeft : Bool) (n : ArenaNode V)
    (hp : a.get? p = some n) (hp_lt : p < a.nodes.length) (hrc : n.rc = 1)
    (hp_l : p ∉ reachable (fuel + 1) a (if heavyIsLeft then n.left else acc))
    (hp_r : p ∉ reachable (fuel + 1) a (if heavyIsLeft then acc else n.right)) :
    let res := reuseSpineStep a p acc heavyIsLeft
    res.1.allocCount = a.allocCount ∧
    res.1.liveObjs = a.liveObjs ∧
    res.1.reuseCount = a.reuseCount + 1 ∧
    denote (fuel + 2) res.1 (some res.2) =
      WBTree.mkNode n.k n.v
        (denote (fuel + 1) a (if heavyIsLeft then n.left else acc))
        (denote (fuel + 1) a (if heavyIsLeft then acc else n.right)) := by
  unfold reuseSpineStep
  have hcond : (n.rc == 1) = true := by simp [hrc]
  simp only [hp, hcond, ↓reduceIte]
  cases heavyIsLeft <;> simp only [↓reduceIte, Bool.false_eq_true] at hp_l hp_r ⊢
  · refine ⟨rfl, rfl, rfl, ?_⟩
    rw [denote_reuseCount_irrel]
    let upd : ArenaNode V := { n with left := acc, right := n.right, sz := 1 + a.nodeSz acc + a.nodeSz n.right }
    change denote (fuel + 2) (a.setNode p upd) (some p) = _
    rw [denote_step (fuel + 1) (a.setNode p upd) p upd (get?_setNode_eq a p upd hp_lt)]
    rw [denote_setNode_unreachable (fuel + 1) a p upd acc hp_l]
    rw [denote_setNode_unreachable (fuel + 1) a p upd n.right hp_r]
    simp only [upd, WBTree.mkNode, nodeSz_eq_denote_size fuel a acc, nodeSz_eq_denote_size fuel a n.right]
  · refine ⟨rfl, rfl, rfl, ?_⟩
    rw [denote_reuseCount_irrel]
    let upd : ArenaNode V := { n with left := n.left, right := acc, sz := 1 + a.nodeSz n.left + a.nodeSz acc }
    change denote (fuel + 2) (a.setNode p upd) (some p) = _
    rw [denote_step (fuel + 1) (a.setNode p upd) p upd (get?_setNode_eq a p upd hp_lt)]
    rw [denote_setNode_unreachable (fuel + 1) a p upd n.left hp_l]
    rw [denote_setNode_unreachable (fuel + 1) a p upd acc hp_r]
    simp only [upd, WBTree.mkNode, nodeSz_eq_denote_size fuel a n.left, nodeSz_eq_denote_size fuel a acc]

/--
info: 'ZedVerify.PerceusPamJoinBalance.reuseSpineStep_zero_alloc_live_and_denote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.reuseSpineStep_zero_alloc_live_and_denote

/-! ## Part 3: Shared `rc > 1` Path-Copying & Bit-for-Bit Snapshot Isolation -/

/-- Copy-on-write right rotation when `rc(y) > 1 ∨ rc(x) > 1` (`rotate_right_owned` COW branch). -/
def cowRotateRight {V : Type} (a : PamArena V) (y x : Nat) : PamArena V × Nat :=
  match a.get? y, a.get? x with
  | some yb, some xb =>
      let (a1, newY) := a.allocNode yb.k yb.v xb.right yb.right
      a1.allocNode xb.k xb.v xb.left (some newY)
  | _, _ => (a, y)

/-- Copy-on-write left rotation when `rc(x) > 1 ∨ rc(y) > 1` (`rotate_left_owned` COW branch). -/
def cowRotateLeft {V : Type} (a : PamArena V) (x y : Nat) : PamArena V × Nat :=
  match a.get? x, a.get? y with
  | some xb, some yb =>
      let (a1, newX) := a.allocNode xb.k xb.v xb.left yb.left
      a1.allocNode yb.k yb.v (some newX) yb.right
  | _, _ => (a, x)

/-- Copy-on-write spine frame rebuild (`rebuild_join_cow_step` in `pam_join.zed`). -/
def cowSpineStep {V : Type} (a : PamArena V) (p : Nat) (acc : Option Nat)
    (heavyIsLeft : Bool) : PamArena V × Nat :=
  match a.get? p with
  | some n =>
      let (nl, nr) := if heavyIsLeft then (n.left, acc) else (acc, n.right)
      a.allocNode n.k n.v nl nr
  | none => (a, p)

/-- Unified Perceus right rotation dispatching on `rc == 1` vs `rc > 1`. -/
def perceusRotateRight {V : Type} (a : PamArena V) (y x : Nat) : PamArena V × Nat :=
  match a.get? y, a.get? x with
  | some yb, some xb =>
      if yb.rc == 1 && xb.rc == 1 then rotRightUnique a y x else cowRotateRight a y x
  | _, _ => (a, y)

/-- Theorem 14: `cowRotateRight` leaves every existing slot `< a.nodes.length` and every shared snapshot bit-for-bit unmodified. -/
theorem cowRotateRight_preserves_shared_snapshot {V : Type} (fuel : Nat) (a : PamArena V)
    (y x : Nat) (snap : Option Nat) (hb : inBounds fuel a snap) :
    let res := cowRotateRight a y x
    (∀ idx, idx < a.nodes.length → res.1.get? idx = a.get? idx) ∧
    denote fuel res.1 snap = denote fuel a snap := by
  unfold cowRotateRight
  cases hy : a.get? y with
  | none => exact ⟨fun _ _ => rfl, rfl⟩
  | some yb =>
    cases hx : a.get? x with
    | none => exact ⟨fun _ _ => rfl, rfl⟩
    | some xb =>
      dsimp only
      let r1 := a.allocNode yb.k yb.v xb.right yb.right
      have hlen1 : r1.1.nodes.length = a.nodes.length + 1 := by unfold r1 PamArena.allocNode; simp
      constructor
      · intro idx hlt
        rw [get?_allocNode_old r1.1 xb.k xb.v xb.left (some r1.2) idx (by omega)]
        exact get?_allocNode_old a yb.k yb.v xb.right yb.right idx hlt
      · have hb1 : inBounds fuel r1.1 snap := inBounds_allocNode_mono fuel a yb.k yb.v xb.right yb.right snap hb
        rw [denote_allocNode_inBounds fuel r1.1 xb.k xb.v xb.left (some r1.2) snap hb1]
        exact denote_allocNode_inBounds fuel a yb.k yb.v xb.right yb.right snap hb

/--
info: 'ZedVerify.PerceusPamJoinBalance.cowRotateRight_preserves_shared_snapshot' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.cowRotateRight_preserves_shared_snapshot

/-- Theorem 15: `cowRotateRight` produces a fresh root whose denotation equals exact `rotR`. -/
theorem cowRotateRight_denote_eq_rotR {V : Type} (fuel : Nat) (a : PamArena V)
    (y x : Nat) (yb xb : ArenaNode V)
    (hy : a.get? y = some yb) (hx : a.get? x = some xb)
    (hb_ll : inBounds (fuel + 2) a xb.left)
    (hb_lr : inBounds (fuel + 1) a xb.right)
    (hb_yr : inBounds (fuel + 1) a yb.right) :
    let res := cowRotateRight a y x
    denote (fuel + 3) res.1 (some res.2) =
      rotR yb.k yb.v
        (WBTree.node xb.sz xb.k xb.v (denote (fuel + 2) a xb.left) (denote (fuel + 1) a xb.right))
        (denote (fuel + 1) a yb.right) := by
  unfold cowRotateRight
  simp only [hy, hx]
  let r1 := a.allocNode yb.k yb.v xb.right yb.right
  let r2 := r1.1.allocNode xb.k xb.v xb.left (some r1.2)
  change denote (fuel + 3) r2.1 (some r2.2) = _
  have hget2 : r2.1.get? r2.2 =
      some { rc := 1, k := xb.k, v := xb.v, sz := 1 + r1.1.nodeSz xb.left + r1.1.nodeSz (some r1.2),
             left := xb.left, right := some r1.2 } :=
    get?_allocNode_new r1.1 xb.k xb.v xb.left (some r1.2)
  have hget1_r1 : r1.1.get? r1.2 =
      some { rc := 1, k := yb.k, v := yb.v, sz := 1 + a.nodeSz xb.right + a.nodeSz yb.right,
             left := xb.right, right := yb.right } :=
    get?_allocNode_new a yb.k yb.v xb.right yb.right
  have hr1_lt : r1.2 < r1.1.nodes.length := by unfold r1 PamArena.allocNode; simp
  have hget1_r2 : r2.1.get? r1.2 =
      some { rc := 1, k := yb.k, v := yb.v, sz := 1 + a.nodeSz xb.right + a.nodeSz yb.right,
             left := xb.right, right := yb.right } := by
    rw [get?_allocNode_old r1.1 xb.k xb.v xb.left (some r1.2) r1.2 hr1_lt, hget1_r1]
  have hb_ll1 := inBounds_allocNode_mono (fuel + 2) a yb.k yb.v xb.right yb.right xb.left hb_ll
  have hb_lr1 := inBounds_allocNode_mono (fuel + 1) a yb.k yb.v xb.right yb.right xb.right hb_lr
  have hb_yr1 := inBounds_allocNode_mono (fuel + 1) a yb.k yb.v xb.right yb.right yb.right hb_yr
  have hden_ll : denote (fuel + 2) r2.1 xb.left = denote (fuel + 2) a xb.left := by
    rw [denote_allocNode_inBounds (fuel + 2) r1.1 xb.k xb.v xb.left (some r1.2) xb.left hb_ll1]
    exact denote_allocNode_inBounds (fuel + 2) a yb.k yb.v xb.right yb.right xb.left hb_ll
  have hden_lr : denote (fuel + 1) r2.1 xb.right = denote (fuel + 1) a xb.right := by
    rw [denote_allocNode_inBounds (fuel + 1) r1.1 xb.k xb.v xb.left (some r1.2) xb.right hb_lr1]
    exact denote_allocNode_inBounds (fuel + 1) a yb.k yb.v xb.right yb.right xb.right hb_lr
  have hden_yr : denote (fuel + 1) r2.1 yb.right = denote (fuel + 1) a yb.right := by
    rw [denote_allocNode_inBounds (fuel + 1) r1.1 xb.k xb.v xb.left (some r1.2) yb.right hb_yr1]
    exact denote_allocNode_inBounds (fuel + 1) a yb.k yb.v xb.right yb.right yb.right hb_yr
  have hsz_ll : r1.1.nodeSz xb.left = (denote (fuel + 2) a xb.left).size := by
    rw [nodeSz_eq_denote_size (fuel + 1) r1.1 xb.left]
    rw [denote_allocNode_inBounds (fuel + 2) a yb.k yb.v xb.right yb.right xb.left hb_ll]
  have hsz_lr : a.nodeSz xb.right = (denote (fuel + 1) a xb.right).size :=
    nodeSz_eq_denote_size fuel a xb.right
  have hsz_yr : a.nodeSz yb.right = (denote (fuel + 1) a yb.right).size :=
    nodeSz_eq_denote_size fuel a yb.right
  have hsz_newY : r1.1.nodeSz (some r1.2) = 1 + a.nodeSz xb.right + a.nodeSz yb.right :=
    nodeSz_some r1.1 r1.2 _ hget1_r1
  rw [denote_step (fuel + 2) r2.1 r2.2 _ hget2]
  rw [denote_step (fuel + 1) r2.1 r1.2 _ hget1_r2]
  rw [hden_ll, hden_lr, hden_yr]
  unfold rotR WBTree.mkNode
  simp only [hsz_newY, hsz_ll, hsz_lr, hsz_yr, WBTree.size]

/--
info: 'ZedVerify.PerceusPamJoinBalance.cowRotateRight_denote_eq_rotR' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.cowRotateRight_denote_eq_rotR

/-- Theorem 16: `cowRotateLeft` leaves every existing slot and shared snapshot bit-for-bit unmodified. -/
theorem cowRotateLeft_preserves_shared_snapshot {V : Type} (fuel : Nat) (a : PamArena V)
    (x y : Nat) (snap : Option Nat) (hb : inBounds fuel a snap) :
    let res := cowRotateLeft a x y
    (∀ idx, idx < a.nodes.length → res.1.get? idx = a.get? idx) ∧
    denote fuel res.1 snap = denote fuel a snap := by
  unfold cowRotateLeft
  cases hx : a.get? x with
  | none => exact ⟨fun _ _ => rfl, rfl⟩
  | some xb =>
    cases hy : a.get? y with
    | none => exact ⟨fun _ _ => rfl, rfl⟩
    | some yb =>
      dsimp only
      let r1 := a.allocNode xb.k xb.v xb.left yb.left
      have hlen1 : r1.1.nodes.length = a.nodes.length + 1 := by unfold r1 PamArena.allocNode; simp
      constructor
      · intro idx hlt
        rw [get?_allocNode_old r1.1 yb.k yb.v (some r1.2) yb.right idx (by omega)]
        exact get?_allocNode_old a xb.k xb.v xb.left yb.left idx hlt
      · have hb1 : inBounds fuel r1.1 snap := inBounds_allocNode_mono fuel a xb.k xb.v xb.left yb.left snap hb
        rw [denote_allocNode_inBounds fuel r1.1 yb.k yb.v (some r1.2) yb.right snap hb1]
        exact denote_allocNode_inBounds fuel a xb.k xb.v xb.left yb.left snap hb

/--
info: 'ZedVerify.PerceusPamJoinBalance.cowRotateLeft_preserves_shared_snapshot' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.cowRotateLeft_preserves_shared_snapshot

/-- Theorem 17: `cowSpineStep` leaves shared snapshots bit-for-bit unmodified and denotes exact `mkNode`. -/
theorem cowSpineStep_preserves_snapshot_and_denote {V : Type} (fuel : Nat) (a : PamArena V)
    (p : Nat) (acc : Option Nat) (heavyIsLeft : Bool) (n : ArenaNode V) (snap : Option Nat)
    (hp : a.get? p = some n)
    (hb_snap : inBounds fuel a snap)
    (hb_l : inBounds (fuel + 1) a (if heavyIsLeft then n.left else acc))
    (hb_r : inBounds (fuel + 1) a (if heavyIsLeft then acc else n.right)) :
    let res := cowSpineStep a p acc heavyIsLeft
    (∀ idx, idx < a.nodes.length → res.1.get? idx = a.get? idx) ∧
    denote fuel res.1 snap = denote fuel a snap ∧
    denote (fuel + 2) res.1 (some res.2) =
      WBTree.mkNode n.k n.v
        (denote (fuel + 1) a (if heavyIsLeft then n.left else acc))
        (denote (fuel + 1) a (if heavyIsLeft then acc else n.right)) := by
  unfold cowSpineStep
  simp only [hp]
  cases heavyIsLeft <;> simp only [↓reduceIte, Bool.false_eq_true] at hb_l hb_r ⊢
  · refine ⟨fun idx hlt => get?_allocNode_old a n.k n.v acc n.right idx hlt,
            denote_allocNode_inBounds fuel a n.k n.v acc n.right snap hb_snap, ?_⟩
    let res := a.allocNode n.k n.v acc n.right
    change denote (fuel + 2) res.1 (some res.2) = _
    rw [denote_step (fuel + 1) res.1 res.2 _ (get?_allocNode_new a n.k n.v acc n.right)]
    rw [denote_allocNode_inBounds (fuel + 1) a n.k n.v acc n.right acc hb_l]
    rw [denote_allocNode_inBounds (fuel + 1) a n.k n.v acc n.right n.right hb_r]
    simp only [WBTree.mkNode, nodeSz_eq_denote_size fuel a acc, nodeSz_eq_denote_size fuel a n.right]
  · refine ⟨fun idx hlt => get?_allocNode_old a n.k n.v n.left acc idx hlt,
            denote_allocNode_inBounds fuel a n.k n.v n.left acc snap hb_snap, ?_⟩
    let res := a.allocNode n.k n.v n.left acc
    change denote (fuel + 2) res.1 (some res.2) = _
    rw [denote_step (fuel + 1) res.1 res.2 _ (get?_allocNode_new a n.k n.v n.left acc)]
    rw [denote_allocNode_inBounds (fuel + 1) a n.k n.v n.left acc n.left hb_l]
    rw [denote_allocNode_inBounds (fuel + 1) a n.k n.v n.left acc acc hb_r]
    simp only [WBTree.mkNode, nodeSz_eq_denote_size fuel a n.left, nodeSz_eq_denote_size fuel a acc]

/--
info: 'ZedVerify.PerceusPamJoinBalance.cowSpineStep_preserves_snapshot_and_denote' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.cowSpineStep_preserves_snapshot_and_denote

/-- Theorem 18: Unified `perceusRotateRight` dispatches to `0`-alloc reuse on `rc == 1` and snapshot-preserving COW on `rc > 1`. -/
theorem perceusRotateRight_dispatch_sound {V : Type} (fuel : Nat) (a : PamArena V)
    (y x : Nat) (yb xb : ArenaNode V) (snap : Option Nat)
    (hy : a.get? y = some yb) (hx : a.get? x = some xb)
    (hb : inBounds fuel a snap) :
    (yb.rc = 1 → xb.rc = 1 →
      (perceusRotateRight a y x).1.allocCount = a.allocCount ∧
      (perceusRotateRight a y x).1.liveObjs = a.liveObjs) ∧
    ((yb.rc > 1 ∨ xb.rc > 1) →
      (∀ idx, idx < a.nodes.length → (perceusRotateRight a y x).1.get? idx = a.get? idx) ∧
      denote fuel (perceusRotateRight a y x).1 snap = denote fuel a snap) := by
  constructor
  · intro hry hrx
    unfold perceusRotateRight
    simp only [hy, hx, hry, hrx, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have h := rotRightUnique_zero_alloc_and_live_conserved a y x yb xb hy hx hry hrx
    exact ⟨h.1, h.2.2.1⟩
  · intro hshared
    unfold perceusRotateRight
    have hcond : ((yb.rc == 1) && (xb.rc == 1)) = false := by
      rcases hshared with h1 | h2
      · have : (yb.rc == 1) = false := beq_false_of_ne (by omega)
        simp [this]
      · have : (xb.rc == 1) = false := beq_false_of_ne (by omega)
        simp [this]
    simp only [hy, hx, hcond, Bool.false_eq_true, ↓reduceIte]
    exact cowRotateRight_preserves_shared_snapshot fuel a y x snap hb

/--
info: 'ZedVerify.PerceusPamJoinBalance.perceusRotateRight_dispatch_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.perceusRotateRight_dispatch_sound

/-! ## Part 4: `OriginSeq` Preservation & Fail-Closed Negative Controls -/

/-- `OriginSeq` model pairing a `WB(3, 2)` tree of `(orderKey, (origin, val))` entries. -/
abbrev OriginSeqTree := WBTree (Int × Int)

/-- `origin_seq_len` in `O(1)` (`oseq_node_size(seq, seq.root)`). -/
def originSeqLen (t : OriginSeqTree) : Nat := t.size

/-- Theorem 19: `OriginSeq` `pamJoin` and `pamSplit` preserve `WB(3, 2)` balance, `originSeqLen = toList.length`, and exact entry order. -/
theorem originSeq_join_split_sound (l r : OriginSeqTree) (orderKey : Int) (entry : Int × Int)
    (pivot : Int) (hlwf : l.sizeWf) (hrwf : r.sizeWf) (hlb : l.isBalanced) (hrb : r.isBalanced) :
    let joined := pamJoin l orderKey entry r
    let sp := pamSplit joined pivot
    joined.isBalanced ∧
    originSeqLen joined = l.toList.length + 1 + r.toList.length ∧
    sp.left.isBalanced ∧ sp.right.isBalanced ∧
    sp.reconstruct = l.toList ++ [(orderKey, entry)] ++ r.toList := by
  rcases pamJoin_sound l orderKey entry r hlwf hrwf hlb hrb with ⟨hj_tl, hj_wf, _, hj_b⟩
  rcases pamSplit_sound (pamJoin l orderKey entry r) pivot hj_wf hj_b with
    ⟨_, _, hspl_b, hspr_b, hsp_rec⟩
  have hlen_j := sizeWf_toList_length (pamJoin l orderKey entry r) hj_wf
  have hlen_eq := congrArg List.length hj_tl
  simp only [List.length_append, List.length_singleton] at hlen_eq
  refine ⟨hj_b, ?_, hspl_b, hspr_b, ?_⟩
  · unfold originSeqLen; omega
  · rw [hsp_rec, hj_tl]

/--
info: 'ZedVerify.PerceusPamJoinBalance.originSeq_join_split_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.originSeq_join_split_sound

/-- Theorem 20 (Negative Control 1): `w(l) = 4, w(r) = 1` strictly violates `wbBalancedPair` (`Δ = 3`). -/
theorem neg_unbalanced_pair_fails_wb : ¬ wbBalancedPair 4 1 := by
  unfold wbBalancedPair
  omega

/--
info: 'ZedVerify.PerceusPamJoinBalance.neg_unbalanced_pair_fails_wb' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.neg_unbalanced_pair_fails_wb

/-- Theorem 21 (Negative Control 2): Single rotation `rotR` without `Γ = 2` double rotation fails `WB(3, 2)` balance, while `balanceL` restores it. -/
theorem neg_single_rot_without_double_breaks_wb :
    let emp : WBTree Int := .leaf
    let mk (k : Int) (l r : WBTree Int) : WBTree Int := WBTree.mkNode k k l r
    let lr := mk 2 (mk 1 emp emp) emp
    let l := mk 0 emp lr
    ¬ (rotR 3 3 l emp).isBalanced ∧ (balanceL 3 3 l emp).isBalanced := by
  constructor
  · intro h
    simp only [rotR, WBTree.mkNode, WBTree.isBalanced, wbBalancedPair, WBTree.weight, WBTree.size] at h
    omega
  · simp [balanceL, rotLR, WBTree.mkNode, WBTree.isBalanced, wbBalancedPair, WBTree.weight, WBTree.size]

/--
info: 'ZedVerify.PerceusPamJoinBalance.neg_single_rot_without_double_breaks_wb' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.neg_single_rot_without_double_breaks_wb

/-- Theorem 22 (Negative Control 3): Mutating a shared `rc = 2` node in place corrupts the shared snapshot, whereas `perceusRotateRight` preserves it. -/
theorem neg_inplace_on_shared_rc2_corrupts_snapshot :
    let n0 : ArenaNode Int := { rc := 1, k := 10, v := 10, sz := 1, left := none, right := none }
    let n1 : ArenaNode Int := { rc := 2, k := 20, v := 20, sz := 2, left := some 0, right := none }
    let a : PamArena Int := { nodes := [n0, n1], liveObjs := 2, allocCount := 2, reuseCount := 0 }
    let corrupted := a.setNode 1 { n1 with left := none, sz := 1 }
    let safe := perceusRotateRight a 1 0
    (denote 4 corrupted (some 1)).toList ≠ (denote 4 a (some 1)).toList ∧
    denote 4 safe.1 (some 1) = denote 4 a (some 1) := by
  decide

/--
info: 'ZedVerify.PerceusPamJoinBalance.neg_inplace_on_shared_rc2_corrupts_snapshot' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.neg_inplace_on_shared_rc2_corrupts_snapshot

/-- Theorem 23 (Executable Witness): Concrete `pamJoin` + `pamSplit` roundtrip preserves exact in-order sequence. -/
theorem pamJoin_split_roundtrip_concrete :
    let emp : WBTree Int := .leaf
    let mk (k : Int) (l r : WBTree Int) : WBTree Int := WBTree.mkNode k (k * 10) l r
    let l := mk 2 (mk 1 emp emp) (mk 3 emp emp)
    let r := mk 6 (mk 5 emp emp) (mk 7 emp emp)
    let j := pamJoin l 4 40 r
    let sp := pamSplit j 4
    j.toList = [(1, 10), (2, 20), (3, 30), (4, 40), (5, 50), (6, 60), (7, 70)] ∧
    sp.left.toList = [(1, 10), (2, 20), (3, 30)] ∧
    sp.found = some (4, 40) ∧
    sp.right.toList = [(5, 50), (6, 60), (7, 70)] := by
  decide

/--
info: 'ZedVerify.PerceusPamJoinBalance.pamJoin_split_roundtrip_concrete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PerceusPamJoinBalance.pamJoin_split_roundtrip_concrete

end ZedVerify.PerceusPamJoinBalance
