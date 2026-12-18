/-
  Wave 14 (#144): SeqOrderedValues Elision on Known-Array Receivers and
  O(N) ArrayMake+ArrayPush flatMap Equivalence to SeqConcat.
  Zero-trust Lean 4 formalization: complete kernel-checked proofs.
-/

namespace ZedVerify.DirectArrayFlatMapSound

inductive SeqVal where
  | arr (xs : List Nat)
  | set (xs : List Nat)
  deriving Repr, DecidableEq

/-- Canonical ordered values projection (identity on known Array). -/
def seqOrderedValues : SeqVal → List Nat
  | .arr xs => xs
  | .set xs => xs

/-- Reference quadratic flatMap via repeated SeqConcat (List.append). -/
def flatMapConcat (f : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x ++ flatMapConcat f xs

/-- Single-buffer push helper modeling ArrayPush into accumulator. -/
def pushAll (acc : List Nat) : List Nat → List Nat
  | [] => acc
  | y :: ys => pushAll (acc ++ [y]) ys

/-- O(N) ArrayMake + ArrayPush flatMap loop. -/
def flatMapPushLoop (f : Nat → List Nat) (acc : List Nat) : List Nat → List Nat
  | [] => acc
  | x :: xs => flatMapPushLoop f (pushAll acc (f x)) xs

def flatMapDirect (f : Nat → List Nat) (xs : List Nat) : List Nat :=
  flatMapPushLoop f [] xs

theorem seq_ordered_values_arr_elide (xs : List Nat) :
    seqOrderedValues (.arr xs) = xs := by
  rfl

theorem push_all_eq_append (acc ys : List Nat) :
    pushAll acc ys = acc ++ ys := by
  induction ys generalizing acc with
  | nil => simp [pushAll]
  | cons y tl ih =>
      simp only [pushAll]
      rw [ih, List.append_assoc]
      rfl

theorem flatmap_push_loop_eq (f : Nat → List Nat) (acc xs : List Nat) :
    flatMapPushLoop f acc xs = acc ++ flatMapConcat f xs := by
  induction xs generalizing acc with
  | nil => simp [flatMapPushLoop, flatMapConcat]
  | cons x tl ih =>
      simp only [flatMapPushLoop, flatMapConcat]
      rw [ih, push_all_eq_append, List.append_assoc]

theorem flatmap_direct_eq_concat (f : Nat → List Nat) (xs : List Nat) :
    flatMapDirect f xs = flatMapConcat f xs := by
  unfold flatMapDirect
  rw [flatmap_push_loop_eq]
  rfl

theorem flatmap_direct_nil (f : Nat → List Nat) :
    flatMapDirect f [] = [] := by
  rfl

theorem flatmap_direct_singleton (f : Nat → List Nat) (x : Nat) :
    flatMapDirect f [x] = f x := by
  rw [flatmap_direct_eq_concat]
  simp [flatMapConcat]

theorem flatmap_direct_append (f : Nat → List Nat) (xs ys : List Nat) :
    flatMapDirect f (xs ++ ys) = flatMapDirect f xs ++ flatMapDirect f ys := by
  rw [flatmap_direct_eq_concat, flatmap_direct_eq_concat, flatmap_direct_eq_concat]
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      simp [flatMapConcat, ih, List.append_assoc]

theorem flatmap_direct_id_singleton (xs : List Nat) :
    flatMapDirect (fun x => [x]) xs = xs := by
  rw [flatmap_direct_eq_concat]
  induction xs with
  | nil => rfl
  | cons x tl ih => simp [flatMapConcat, ih]

theorem flatmap_direct_empty_fn (xs : List Nat) :
    flatMapDirect (fun _ => []) xs = [] := by
  rw [flatmap_direct_eq_concat]
  induction xs with
  | nil => rfl
  | cons _ tl ih => simp [flatMapConcat, ih]

theorem flatmap_direct_length_const (k : Nat) (f : Nat → List Nat)
    (hf : ∀ x, (f x).length = k) (xs : List Nat) :
    (flatMapDirect f xs).length = xs.length * k := by
  rw [flatmap_direct_eq_concat]
  induction xs with
  | nil => simp [flatMapConcat]
  | cons x tl ih =>
      simp only [flatMapConcat, List.length_append, List.length_cons, ih, hf x]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Negative control 1: Reversing inner push order breaks SeqConcat equivalence. -/
theorem neg_reversed_push_breaks_order :
    let f : Nat → List Nat := fun x => [x, x + 1]
    pushAll [] (f 1).reverse ≠ flatMapConcat f [1] := by
  decide

/-- Negative control 2: Dropping empty-list accumulator init changes result. -/
theorem neg_nonzero_init_acc_mismatch :
    flatMapPushLoop (fun x => [x]) [99] [1, 2] ≠ flatMapConcat (fun x => [x]) [1, 2] := by
  decide

/-- info: 'ZedVerify.DirectArrayFlatMapSound.seq_ordered_values_arr_elide' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.seq_ordered_values_arr_elide

/-- info: 'ZedVerify.DirectArrayFlatMapSound.push_all_eq_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.push_all_eq_append

/-- info: 'ZedVerify.DirectArrayFlatMapSound.flatmap_push_loop_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.flatmap_push_loop_eq

/-- info: 'ZedVerify.DirectArrayFlatMapSound.flatmap_direct_eq_concat' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.flatmap_direct_eq_concat

/-- info: 'ZedVerify.DirectArrayFlatMapSound.flatmap_direct_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.flatmap_direct_nil

/-- info: 'ZedVerify.DirectArrayFlatMapSound.flatmap_direct_singleton' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.flatmap_direct_singleton

/-- info: 'ZedVerify.DirectArrayFlatMapSound.flatmap_direct_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.flatmap_direct_append

/-- info: 'ZedVerify.DirectArrayFlatMapSound.flatmap_direct_id_singleton' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.flatmap_direct_id_singleton

/-- info: 'ZedVerify.DirectArrayFlatMapSound.flatmap_direct_empty_fn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.flatmap_direct_empty_fn

/-- info: 'ZedVerify.DirectArrayFlatMapSound.flatmap_direct_length_const' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.flatmap_direct_length_const

/-- info: 'ZedVerify.DirectArrayFlatMapSound.neg_reversed_push_breaks_order' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.neg_reversed_push_breaks_order

/-- info: 'ZedVerify.DirectArrayFlatMapSound.neg_nonzero_init_acc_mismatch' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.DirectArrayFlatMapSound.neg_nonzero_init_acc_mismatch

end ZedVerify.DirectArrayFlatMapSound
