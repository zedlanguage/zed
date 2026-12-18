/-
  Wave 9 — Algebraic-Union Tree Reuse & `#owned` Parameter Promotion (#115)
  Zero-trust Lean 4 formal soundness proofs (no sorry, no custom axioms).
-/

namespace ZedVerify.UnionReuseOwnedPromotion

/-- Tagged algebraic-union node (e.g. AST/tree node with tag + two scalar payload fields). -/
structure UnionNode where
  tag : Nat
  a   : Int
  b   : Int
  deriving DecidableEq, Repr

/-- Heap cell tracking reference count and payload. -/
structure HeapCell where
  rc   : Nat
  node : UnionNode
  deriving DecidableEq, Repr

/-- Outcome of an algebraic-union rebuild step (`#owned` in-place reuse vs fresh allocation). -/
structure ReuseResult where
  outCell     : HeapCell
  origCell    : HeapCell
  freshAllocs : Nat
  liveDrops   : Nat
  deriving DecidableEq, Repr

/-- In-place reuse when `rc == 1`, otherwise copy-on-write fresh allocation leaving original intact. -/
def rebuildUnion (c : HeapCell) (newTag : Nat) (newA newB : Int) : ReuseResult :=
  let nextNode : UnionNode := { tag := newTag, a := newA, b := newB }
  if c.rc = 1 then
    { outCell := { rc := 1, node := nextNode }
      origCell := { rc := 1, node := nextNode }
      freshAllocs := 0
      liveDrops := 0 }
  else
    { outCell := { rc := 1, node := nextNode }
      origCell := c
      freshAllocs := 1
      liveDrops := 0 }

/-- Reference pure rebuild (always allocates a fresh node with `rc = 1`). -/
def rebuildPure (newTag : Nat) (newA newB : Int) : HeapCell :=
  { rc := 1, node := { tag := newTag, a := newA, b := newB } }

/-- `#owned` parameter drop: transitions `rc = 1 -> 0` (freed once); `rc = 0` is double-free error. -/
def ownedDrop (rc : Nat) : Option Nat :=
  if rc = 0 then none else some (rc - 1)

/-- `#borrowed` parameter observation leaves `rc` strictly invariant. -/
def borrowedRead (c : HeapCell) : HeapCell × UnionNode :=
  (c, c.node)

/-- `k`-step chain of unique-owner `#owned` rebuilds. -/
def reuseChain : Nat → HeapCell → Nat → Int → Int → HeapCell × Nat
  | 0, c, _, _, _ => (c, 0)
  | k + 1, c, tag, a, b =>
      let r := rebuildUnion c tag a b
      let (finalC, restAllocs) := reuseChain k r.outCell (tag + 1) (a + 1) (b + 1)
      (finalC, r.freshAllocs + restAllocs)

/-- Heap accounting after consuming an `#owned` cell into an in-place reuse: net delta = 0. -/
def netHeapDelta (rc : Nat) : Int :=
  if rc = 1 then 0 else 1

/-- Theorem 1: Unique-owner (`rc = 1`) reuse produces the exact same output cell as pure rebuild. -/
theorem unique_reuse_obs_equiv (c : HeapCell) (h : c.rc = 1) (tag : Nat) (a b : Int) :
    (rebuildUnion c tag a b).outCell = rebuildPure tag a b := by
  simp [rebuildUnion, rebuildPure, h]

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.unique_reuse_obs_equiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.unique_reuse_obs_equiv

/-- Theorem 2: Unique-owner (`rc = 1`) reuse performs strictly zero fresh heap allocations. -/
theorem unique_reuse_zero_fresh_allocs (c : HeapCell) (h : c.rc = 1) (tag : Nat) (a b : Int) :
    (rebuildUnion c tag a b).freshAllocs = 0 := by
  simp [rebuildUnion, h]

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.unique_reuse_zero_fresh_allocs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.unique_reuse_zero_fresh_allocs

/-- Theorem 3: Shared cell (`rc > 1`) is never mutated in place; `origCell` remains intact. -/
theorem shared_rc_untouched (c : HeapCell) (h : c.rc > 1) (tag : Nat) (a b : Int) :
    (rebuildUnion c tag a b).origCell = c := by
  have hne : c.rc ≠ 1 := by omega
  simp [rebuildUnion, hne]

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.shared_rc_untouched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.shared_rc_untouched

/-- Theorem 4: Shared cell (`rc > 1`) allocates exactly one fresh cell and matches pure rebuild. -/
theorem shared_rc_cow_equiv (c : HeapCell) (h : c.rc > 1) (tag : Nat) (a b : Int) :
    (rebuildUnion c tag a b).outCell = rebuildPure tag a b ∧
    (rebuildUnion c tag a b).freshAllocs = 1 := by
  have hne : c.rc ≠ 1 := by omega
  simp [rebuildUnion, rebuildPure, hne]

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.shared_rc_cow_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.shared_rc_cow_equiv

/-- Theorem 5: `#owned` drop on a unique owner (`rc = 1`) succeeds and yields `rc = 0`. -/
theorem owned_drop_once_frees (rc : Nat) (h : rc = 1) :
    ownedDrop rc = some 0 := by
  subst h
  rfl

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.owned_drop_once_frees' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.owned_drop_once_frees

/-- Theorem 6: Double-drop after `#owned` promotion is rejected (`none`), preventing double-free. -/
theorem owned_no_double_free :
    ownedDrop 1 = some 0 ∧ ownedDrop 0 = none := by
  decide

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.owned_no_double_free' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.owned_no_double_free

/-- Theorem 7: `#borrowed` read leaves `rc` and payload strictly invariant. -/
theorem borrowed_read_rc_invariant (c : HeapCell) :
    (borrowedRead c).1 = c ∧ (borrowedRead c).2 = c.node := by
  simp [borrowedRead]

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.borrowed_read_rc_invariant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.borrowed_read_rc_invariant

/-- Theorem 8: `k`-step chain of `#owned` unique rebuilds preserves `rc = 1` and allocates 0 cells. -/
theorem reuse_chain_zero_allocs (k : Nat) :
    ∀ (c : HeapCell) (tag : Nat) (a b : Int), c.rc = 1 →
      (reuseChain k c tag a b).1.rc = 1 ∧ (reuseChain k c tag a b).2 = 0 := by
  induction k with
  | zero =>
      intro c tag a b h
      simp [reuseChain, h]
  | succ k ih =>
      intro c tag a b h
      simp only [reuseChain, rebuildUnion, h, ↓reduceIte]
      have hrec := ih { rc := 1, node := { tag := tag, a := a, b := b } } (tag + 1) (a + 1) (b + 1) rfl
      exact ⟨hrec.1, by omega⟩

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.reuse_chain_zero_allocs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.reuse_chain_zero_allocs

/-- Theorem 9: Tag-switch reuse writes the exact new tag and payload fields without stale residue. -/
theorem tag_switch_payload_exact (c : HeapCell) (tag : Nat) (a b : Int) :
    (rebuildUnion c tag a b).outCell.node = { tag := tag, a := a, b := b } := by
  unfold rebuildUnion
  split <;> rfl

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.tag_switch_payload_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.tag_switch_payload_exact

/-- Theorem 10: Drop-into-reuse on a unique `#owned` cell has net heap delta 0. -/
theorem drop_into_reuse_net_zero (c : HeapCell) (h : c.rc = 1) :
    netHeapDelta c.rc = 0 := by
  simp [netHeapDelta, h]

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.drop_into_reuse_net_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.drop_into_reuse_net_zero

/-- Theorem 11 (Negative Control): Reusing a shared cell (`rc = 2`) in place would corrupt aliases;
    `rebuildUnion` refuses in-place overwrite (`freshAllocs ≠ 0`). -/
theorem neg_shared_cell_not_reused_in_place (n : UnionNode) (tag : Nat) (a b : Int) :
    (rebuildUnion { rc := 2, node := n } tag a b).freshAllocs ≠ 0 := by
  simp [rebuildUnion]

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.neg_shared_cell_not_reused_in_place' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.neg_shared_cell_not_reused_in_place

/-- Theorem 12 (Negative Control): Dropping an already-freed cell (`rc = 0`) never yields `some _`. -/
theorem neg_freed_cell_cannot_drop (n : Nat) :
    ownedDrop 0 ≠ some n := by
  simp [ownedDrop]

/-- info: 'ZedVerify.UnionReuseOwnedPromotion.neg_freed_cell_cannot_drop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.UnionReuseOwnedPromotion.neg_freed_cell_cannot_drop

end ZedVerify.UnionReuseOwnedPromotion
