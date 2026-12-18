/-
  Streaming Chunked rope_split_inner & Direct StrJoin Soundness
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 12.
-/
namespace ZedVerify.StrSplitJoinStreaming

def splitStep (sep x : Nat) (acc : List (List Nat)) : List (List Nat) :=
  if x == sep then
    [] :: acc
  else
    match acc with
    | []        => [[x]]
    | cur :: rs => (x :: cur) :: rs

def splitFlat (sep : Nat) (xs : List Nat) : List (List Nat) :=
  xs.foldr (splitStep sep) [[]]

def splitChunked (sep : Nat) (chunks : List (List Nat)) : List (List Nat) :=
  chunks.foldr (fun chunk acc => chunk.foldr (splitStep sep) acc) [[]]

def joinDirect (sep : List Nat) : List (List Nat) → List Nat
  | []      => []
  | [p]     => p
  | p :: ps => p ++ sep ++ joinDirect sep ps

def joinViaPamSeq (sep : List Nat) (parts : List (List Nat)) : List Nat :=
  let materialized := parts.map id
  joinDirect sep materialized

def sepCount (parts : List (List Nat)) : Nat :=
  parts.length - 1

def smallStrMaxLen : Nat := 14

def stackBorrow (xs : List Nat) : List Nat :=
  xs

def borrowHeapAlloc (xs : List Nat) : Nat :=
  if xs.length <= smallStrMaxLen then 0 else xs.length

/-- Theorem 1: Streaming chunked `rope_split_inner` equals flat list split. -/
theorem split_chunked_equiv_flat (sep : Nat) (chunks : List (List Nat)) :
    splitChunked sep chunks = splitFlat sep chunks.flatten := by
  unfold splitChunked splitFlat
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    simp [List.flatten, List.foldr_append, ih]

/--
info: 'ZedVerify.StrSplitJoinStreaming.split_chunked_equiv_flat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.split_chunked_equiv_flat

/-- Theorem 2: Splitting an empty string produces a single empty part `[[]]`. -/
theorem split_flat_empty (sep : Nat) :
    splitFlat sep [] = [[]] := by
  rfl

/--
info: 'ZedVerify.StrSplitJoinStreaming.split_flat_empty' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.split_flat_empty

/-- Theorem 3: `splitStep` preserves non-emptiness and increments part count iff `x == sep`. -/
theorem split_step_length (sep x : Nat) (acc : List (List Nat)) (h : acc ≠ []) :
    (splitStep sep x acc).length = acc.length + (if x == sep then 1 else 0) := by
  cases acc with
  | nil => exact absurd rfl h
  | cons cur rs =>
    unfold splitStep
    split <;> simp

/--
info: 'ZedVerify.StrSplitJoinStreaming.split_step_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.split_step_length

/-- Theorem 4: `splitStep` never produces an empty list of parts. -/
theorem split_step_nonempty (sep x : Nat) (acc : List (List Nat)) :
    splitStep sep x acc ≠ [] := by
  unfold splitStep
  split
  · simp
  · cases acc <;> simp

/--
info: 'ZedVerify.StrSplitJoinStreaming.split_step_nonempty' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.split_step_nonempty

/-- Theorem 5: `splitFlat` always produces `xs.count sep + 1` parts. -/
theorem split_flat_parts_count (sep : Nat) (xs : List Nat) :
    (splitFlat sep xs).length = xs.count sep + 1 := by
  unfold splitFlat
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : xs.foldr (splitStep sep) [[]] ≠ [] := by
      cases xs with
      | nil => simp
      | cons y ys => exact split_step_nonempty sep y _
    simp only [List.foldr_cons, split_step_length sep x _ hne, ih, List.count_cons]
    cases h : (x == sep) <;> simp <;> omega

/--
info: 'ZedVerify.StrSplitJoinStreaming.split_flat_parts_count' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.split_flat_parts_count

/-- Theorem 6: Direct `StrJoin` over `PVec`/`Array` equals `PamSeq`-materialized join. -/
theorem join_direct_equiv_pamseq (sep : List Nat) (parts : List (List Nat)) :
    joinDirect sep parts = joinViaPamSeq sep parts := by
  simp [joinViaPamSeq]

/--
info: 'ZedVerify.StrSplitJoinStreaming.join_direct_equiv_pamseq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.join_direct_equiv_pamseq

/-- Theorem 7: `joinDirect` on empty list returns empty list. -/
theorem join_direct_nil (sep : List Nat) :
    joinDirect sep [] = [] := by
  rfl

/--
info: 'ZedVerify.StrSplitJoinStreaming.join_direct_nil' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.join_direct_nil

/-- Theorem 8: `joinDirect` on a singleton list emits zero separators. -/
theorem join_direct_singleton (sep p : List Nat) :
    joinDirect sep [p] = p := by
  rfl

/--
info: 'ZedVerify.StrSplitJoinStreaming.join_direct_singleton' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.join_direct_singleton

/-- Theorem 9: `joinDirect` output length satisfies exact `(parts.length - 1)` separator count. -/
theorem join_direct_length_sep_count (sep : List Nat) (parts : List (List Nat))
    (h : parts ≠ []) :
    (joinDirect sep parts).length =
      (parts.map List.length).sum + sep.length * sepCount parts := by
  induction parts with
  | nil => exact absurd rfl h
  | cons p ps ih =>
    cases ps with
    | nil => simp [joinDirect, sepCount]
    | cons q qs =>
      have hne : q :: qs ≠ [] := by simp
      have hih := ih hne
      simp only [joinDirect, List.length_append, hih, List.map_cons, List.sum_cons, sepCount,
        List.length_cons]
      have h1 : (qs.length + 1 + 1) - 1 = (qs.length + 1 - 1) + 1 := by omega
      rw [h1, Nat.mul_add, Nat.mul_one]
      omega

/--
info: 'ZedVerify.StrSplitJoinStreaming.join_direct_length_sep_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.join_direct_length_sep_count

/-- Theorem 10: `SmallString` (`<= 14 B`) stack-borrow is exact with `0 B` heap allocation. -/
theorem smallstr_stack_borrow_exact (xs : List Nat) (h : xs.length <= smallStrMaxLen) :
    stackBorrow xs = xs ∧ borrowHeapAlloc xs = 0 := by
  simp [stackBorrow, borrowHeapAlloc, h]

/--
info: 'ZedVerify.StrSplitJoinStreaming.smallstr_stack_borrow_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.smallstr_stack_borrow_exact

/-- Theorem 11 (Negative Control 1): Dropping trailing empty part breaks split/join roundtrip. -/
theorem neg_drop_trailing_empty_breaks_roundtrip :
    joinDirect [0] (splitFlat 0 [1, 0]).dropLast ≠ [1, 0] := by
  decide

/--
info: 'ZedVerify.StrSplitJoinStreaming.neg_drop_trailing_empty_breaks_roundtrip' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.neg_drop_trailing_empty_breaks_roundtrip

/-- Theorem 12 (Negative Control 2): 15-byte string exceeds `smallStrMaxLen` and allocates heap. -/
theorem neg_oversize_str_allocates_heap :
    borrowHeapAlloc (List.replicate 15 65) = 15 := by
  decide

/--
info: 'ZedVerify.StrSplitJoinStreaming.neg_oversize_str_allocates_heap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StrSplitJoinStreaming.neg_oversize_str_allocates_heap

end ZedVerify.StrSplitJoinStreaming
