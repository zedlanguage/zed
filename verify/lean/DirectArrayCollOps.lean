/-
  Direct-Array first/last/fold/flatMap Equivalence & Empty Guard Soundness
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 13.
-/
namespace ZedVerify.DirectArrayCollOps

inductive CollResult (α : Type) where
  | ok (v : α)
  | empty
deriving DecidableEq, Repr

def seqOrderedValues (xs : List α) : List α :=
  xs.map id

def directFirst : List α → CollResult α
  | []     => .empty
  | x :: _ => .ok x

def pamSeqFirst (xs : List α) : CollResult α :=
  directFirst (seqOrderedValues xs)

def directLast : List α → CollResult α
  | []      => .empty
  | [x]     => .ok x
  | _ :: xs => directLast xs

def pamSeqLast (xs : List α) : CollResult α :=
  directLast (seqOrderedValues xs)

def directFold (f : β → α → β) (init : β) (xs : List α) : β :=
  xs.foldl f init

def pamSeqFold (f : β → α → β) (init : β) (xs : List α) : β :=
  (seqOrderedValues xs).foldl f init

def directFlatMap (f : α → List β) (xs : List α) : List β :=
  xs.flatMap f

def pamSeqFlatMap (f : α → List β) (xs : List α) : List β :=
  (seqOrderedValues xs).flatMap f

def orderedKeysFallback (entries : List (Nat × Int)) : List Nat :=
  entries.map Prod.fst

/-- Theorem 1: Direct-array `first` equals `SeqOrderedValues` -> `PamSeq` lowering. -/
theorem direct_first_equiv_pamseq (xs : List α) :
    directFirst xs = pamSeqFirst xs := by
  simp [pamSeqFirst, seqOrderedValues]

/--
info: 'ZedVerify.DirectArrayCollOps.direct_first_equiv_pamseq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.direct_first_equiv_pamseq

/-- Theorem 2: Direct-array `last` equals `SeqOrderedValues` -> `PamSeq` lowering. -/
theorem direct_last_equiv_pamseq (xs : List α) :
    directLast xs = pamSeqLast xs := by
  simp [pamSeqLast, seqOrderedValues]

/--
info: 'ZedVerify.DirectArrayCollOps.direct_last_equiv_pamseq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.direct_last_equiv_pamseq

/-- Theorem 3: Direct-array `fold` equals `SeqOrderedValues` -> `PamSeq` lowering. -/
theorem direct_fold_equiv_pamseq (f : β → α → β) (init : β) (xs : List α) :
    directFold f init xs = pamSeqFold f init xs := by
  simp [directFold, pamSeqFold, seqOrderedValues]

/--
info: 'ZedVerify.DirectArrayCollOps.direct_fold_equiv_pamseq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.direct_fold_equiv_pamseq

/-- Theorem 4: Direct-array `flatMap` equals `SeqOrderedValues` -> `PamSeq` lowering. -/
theorem direct_flatmap_equiv_pamseq (f : α → List β) (xs : List α) :
    directFlatMap f xs = pamSeqFlatMap f xs := by
  simp [directFlatMap, pamSeqFlatMap, seqOrderedValues]

/--
info: 'ZedVerify.DirectArrayCollOps.direct_flatmap_equiv_pamseq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.direct_flatmap_equiv_pamseq

/-- Theorem 5: `O(1)` empty-array guard on `first` returns `#empty` iff `xs = []`. -/
theorem direct_first_empty_iff (xs : List α) :
    directFirst xs = .empty ↔ xs = [] := by
  cases xs <;> simp [directFirst]

/--
info: 'ZedVerify.DirectArrayCollOps.direct_first_empty_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.direct_first_empty_iff

/-- Theorem 6: `O(1)` empty-array guard on `last` returns `#empty` iff `xs = []`. -/
theorem direct_last_empty_iff (xs : List α) :
    directLast xs = .empty ↔ xs = [] := by
  induction xs with
  | nil => simp [directLast]
  | cons x xs ih =>
    cases xs with
    | nil => simp [directLast]
    | cons y ys =>
      simp only [directLast]
      constructor
      · intro h
        have hnil := ih.mp h
        simp at hnil
      · intro h; simp at h

/--
info: 'ZedVerify.DirectArrayCollOps.direct_last_empty_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.direct_last_empty_iff

/-- Theorem 7: `directLast (xs ++ [x])` always returns `.ok x`. -/
theorem direct_last_snoc (xs : List α) (x : α) :
    directLast (xs ++ [x]) = .ok x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => exact ih

/--
info: 'ZedVerify.DirectArrayCollOps.direct_last_snoc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.direct_last_snoc

/-- Theorem 8: Direct `fold` distributes over array concatenation (`xs ++ ys`). -/
theorem direct_fold_append (f : β → α → β) (init : β) (xs ys : List α) :
    directFold f init (xs ++ ys) = directFold f (directFold f init xs) ys := by
  simp [directFold, List.foldl_append]

/--
info: 'ZedVerify.DirectArrayCollOps.direct_fold_append' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.direct_fold_append

/-- Theorem 9: Direct `flatMap` distributes over array concatenation (`xs ++ ys`). -/
theorem direct_flatmap_append (f : α → List β) (xs ys : List α) :
    directFlatMap f (xs ++ ys) = directFlatMap f xs ++ directFlatMap f ys := by
  simp [directFlatMap, List.flatMap_append]

/--
info: 'ZedVerify.DirectArrayCollOps.direct_flatmap_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.direct_flatmap_append

/-- Theorem 10: `Set`/`Map` fallback order preserves ordered-entry key sequence exactly. -/
theorem fallback_order_preserves_keys (e1 e2 : List (Nat × Int)) :
    orderedKeysFallback (e1 ++ e2) = orderedKeysFallback e1 ++ orderedKeysFallback e2 := by
  simp [orderedKeysFallback, List.map_append]

/--
info: 'ZedVerify.DirectArrayCollOps.fallback_order_preserves_keys' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.fallback_order_preserves_keys

/-- Theorem 11 (Negative Control 1): `first` and `last` diverge on distinct 2-element arrays. -/
theorem neg_first_ne_last_on_distinct :
    directFirst [1, 2] ≠ directLast [1, 2] := by
  decide

/--
info: 'ZedVerify.DirectArrayCollOps.neg_first_ne_last_on_distinct' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.neg_first_ne_last_on_distinct

/-- Theorem 12 (Negative Control 2): Non-commutative `fold` diverges when array order is reversed. -/
theorem neg_noncomm_fold_reversed_diverges :
    directFold (fun acc x => acc * 10 + x) 0 [1, 2, 3] ≠
    directFold (fun acc x => acc * 10 + x) 0 [3, 2, 1] := by
  decide

/--
info: 'ZedVerify.DirectArrayCollOps.neg_noncomm_fold_reversed_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DirectArrayCollOps.neg_noncomm_fold_reversed_diverges

end ZedVerify.DirectArrayCollOps
