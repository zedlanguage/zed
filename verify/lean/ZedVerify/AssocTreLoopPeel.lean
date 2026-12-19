/-
  Zero-Trust Lean 4 Proofs:
  (1) `AssocTre` Monoid Tail-Accumulator Transformation Equivalence
  (2) `LoopPeel` Iteration-0 Peeling & First-Iteration Specialization Equivalence
  (3) PLDI 2025 `LabeledUnionFind` (`x - y = c`) Path-Compression Offset Soundness
      & Contradiction Detection
  Zero-trust Lean 4 proofs for ZedPL/zedc.
-/
namespace ZedVerify.AssocTreLoopPeel

/-! ## 1. `AssocTre` Monoid Tail-Accumulator Transformation -/
structure MonoidOp (α : Type) where
  op : α → α → α
  e : α
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  left_id : ∀ a, op e a = a
  right_id : ∀ a, op a e = a

def evalRec {S α : Type} (m : MonoidOp α)
    (isBase : S → Bool) (baseVal lhs : S → α) (step : S → S) : Nat → S → α
  | 0, x => baseVal x
  | n + 1, x => if isBase x then baseVal x
      else m.op (lhs x) (evalRec m isBase baseVal lhs step n (step x))

def evalTail {S α : Type} (m : MonoidOp α)
    (isBase : S → Bool) (baseVal lhs : S → α) (step : S → S) : Nat → S → α → α
  | 0, x, acc => m.op acc (baseVal x)
  | n + 1, x, acc => if isBase x then m.op acc (baseVal x)
      else evalTail m isBase baseVal lhs step n (step x) (m.op acc (lhs x))

def evalTailIdBase {S α : Type} (m : MonoidOp α)
    (isBase : S → Bool) (lhs : S → α) (step : S → S) : Nat → S → α → α
  | 0, _, acc => acc
  | n + 1, x, acc => if isBase x then acc
      else evalTailIdBase m isBase lhs step n (step x) (m.op acc (lhs x))

/-- Theorem 1: Generalized accumulator invariant for `AssocTre`. -/
theorem assoc_tre_acc_invariant {S α : Type} (m : MonoidOp α)
    (isBase : S → Bool) (baseVal lhs : S → α) (step : S → S) (n : Nat) (x : S) (acc : α) :
    evalTail m isBase baseVal lhs step n x acc =
      m.op acc (evalRec m isBase baseVal lhs step n x) := by
  induction n generalizing x acc with
  | zero => rfl
  | succ n ih =>
      simp only [evalTail, evalRec]
      cases isBase x
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih, m.assoc]
      · simp only [↓reduceIte]
/--
info: 'ZedVerify.AssocTreLoopPeel.assoc_tre_acc_invariant' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.assoc_tre_acc_invariant

/-- Theorem 2: Top-level `AssocTre` equivalence: initializing `acc := m.e` matches `evalRec`. -/
theorem assoc_tre_equiv {S α : Type} (m : MonoidOp α)
    (isBase : S → Bool) (baseVal lhs : S → α) (step : S → S) (n : Nat) (x : S) :
    evalTail m isBase baseVal lhs step n x m.e =
      evalRec m isBase baseVal lhs step n x := by
  rw [assoc_tre_acc_invariant, m.left_id]
/--
info: 'ZedVerify.AssocTreLoopPeel.assoc_tre_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.assoc_tre_equiv

/-- Theorem 3: When `baseVal` is `m.e`, the final `op acc e` elides via `right_id`. -/
theorem assoc_tre_id_base_equiv {S α : Type} (m : MonoidOp α)
    (isBase : S → Bool) (lhs : S → α) (step : S → S) (n : Nat) (x : S) (acc : α) :
    evalTailIdBase m isBase lhs step n x acc =
      evalTail m isBase (fun _ => m.e) lhs step n x acc := by
  induction n generalizing x acc with
  | zero => simp [evalTailIdBase, evalTail, m.right_id]
  | succ n ih =>
      simp only [evalTailIdBase, evalTail]
      cases isBase x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (step x) (m.op acc (lhs x))
      · simp [m.right_id]
/--
info: 'ZedVerify.AssocTreLoopPeel.assoc_tre_id_base_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.assoc_tre_id_base_equiv

def intAddMonoid : MonoidOp Int where
  op := (· + ·); e := 0; assoc := Int.add_assoc
  left_id := Int.zero_add; right_id := Int.add_zero

def intMulMonoid : MonoidOp Int where
  op := (· * ·); e := 1; assoc := Int.mul_assoc
  left_id := Int.one_mul; right_id := Int.mul_one

def listAppendMonoid (α : Type) : MonoidOp (List α) where
  op := (· ++ ·); e := []; assoc := List.append_assoc
  left_id := List.nil_append; right_id := List.append_nil

/-- Theorem 4: `AssocTre` holds for non-commutative monoids (order-preserving list append). -/
theorem assoc_tre_noncomm_list_equiv {S α : Type}
    (isBase : S → Bool) (baseVal lhs : S → List α) (step : S → S) (n : Nat) (x : S) :
    evalTail (listAppendMonoid α) isBase baseVal lhs step n x [] =
      evalRec (listAppendMonoid α) isBase baseVal lhs step n x :=
  assoc_tre_equiv (listAppendMonoid α) isBase baseVal lhs step n x
/--
info: 'ZedVerify.AssocTreLoopPeel.assoc_tre_noncomm_list_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.assoc_tre_noncomm_list_equiv

def evalRecRaw {S α : Type} (op : α → α → α)
    (isBase : S → Bool) (baseVal lhs : S → α) (step : S → S) : Nat → S → α
  | 0, x => baseVal x
  | n + 1, x => if isBase x then baseVal x
      else op (lhs x) (evalRecRaw op isBase baseVal lhs step n (step x))

def evalTailRaw {S α : Type} (op : α → α → α)
    (isBase : S → Bool) (baseVal lhs : S → α) (step : S → S) : Nat → S → α → α
  | 0, x, acc => op acc (baseVal x)
  | n + 1, x, acc => if isBase x then op acc (baseVal x)
      else evalTailRaw op isBase baseVal lhs step n (step x) (op acc (lhs x))

/-- Theorem 5 (Negative Control 1): Non-associative subtraction breaks `AssocTre`. -/
theorem neg_assoc_tre_non_assoc_sub_fails :
    evalTailRaw (· - ·) (fun n : Nat => n == 0) (fun _ => (3 : Int))
        (fun n => (n : Int)) (fun n => n - 1) 2 2 0 ≠
      evalRecRaw (· - ·) (fun n : Nat => n == 0) (fun _ => (3 : Int))
        (fun n => (n : Int)) (fun n => n - 1) 2 2 := by decide
/--
info: 'ZedVerify.AssocTreLoopPeel.neg_assoc_tre_non_assoc_sub_fails' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.neg_assoc_tre_non_assoc_sub_fails

/-- Theorem 6 (Negative Control 2): Non-identity initial accumulator breaks `AssocTre`. -/
theorem neg_assoc_tre_bad_init_acc_fails :
    evalTail intAddMonoid (fun n : Nat => n == 0) (fun _ => (0 : Int))
        (fun n => (n : Int)) (fun n => n - 1) 3 3 1 ≠
      evalRec intAddMonoid (fun n : Nat => n == 0) (fun _ => (0 : Int))
        (fun n => (n : Int)) (fun n => n - 1) 3 3 := by decide
/--
info: 'ZedVerify.AssocTreLoopPeel.neg_assoc_tre_bad_init_acc_fails' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.neg_assoc_tre_bad_init_acc_fails

/-! ## 2. `LoopPeel` Iteration-0 Peeling Semantic Equivalence -/
def runLoop {S : Type} (cond : S → Bool) (body : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => if cond s then runLoop cond body n (body s) else s

def runPeeled {S : Type} (cond : S → Bool) (body : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => if cond s then runLoop cond body n (body s) else s

def runFlagLoop {S : Type} (cond : S → Bool) (firstBody steadyBody : S → S) :
    Nat → Bool → S → S
  | 0, _, s => s
  | n + 1, isFirst, s => if cond s then
        runFlagLoop cond firstBody steadyBody n false (if isFirst then firstBody s else steadyBody s)
      else s

def runFlagPeeled {S : Type} (cond : S → Bool) (firstBody steadyBody : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => if cond s then runLoop cond steadyBody n (firstBody s) else s

/-- Theorem 7: Guarded iteration-0 peeling is semantically identical to `runLoop`. -/
theorem loop_peel_equiv {S : Type} (cond : S → Bool) (body : S → S) (n : Nat) (s : S) :
    runPeeled cond body n s = runLoop cond body n s := by cases n <;> rfl
/--
info: 'ZedVerify.AssocTreLoopPeel.loop_peel_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.loop_peel_equiv

/-- Theorem 8: Once `cond s = false`, `runLoop` is a fixed point for any remaining fuel. -/
theorem loop_fixed_when_cond_false {S : Type} (cond : S → Bool) (body : S → S)
    (n : Nat) (s : S) (hf : cond s = false) : runLoop cond body n s = s := by
  cases n with | zero => rfl | succ _ => simp [runLoop, hf]
/--
info: 'ZedVerify.AssocTreLoopPeel.loop_fixed_when_cond_false' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.loop_fixed_when_cond_false

/-- Theorem 9: Multi-iteration peeling composes with the residual loop. -/
theorem loop_peel_compose {S : Type} (cond : S → Bool) (body : S → S) (k m : Nat) (s : S) :
    runLoop cond body (k + m) s = runLoop cond body m (runLoop cond body k s) := by
  induction k generalizing s with
  | zero => simp [runLoop]
  | succ k ih =>
      rw [Nat.succ_add]; simp only [runLoop]
      cases h : cond s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (loop_fixed_when_cond_false cond body m s h).symm
      · simp only [↓reduceIte]; exact ih (body s)
/--
info: 'ZedVerify.AssocTreLoopPeel.loop_peel_compose' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.loop_peel_compose

/-- Theorem 10: Steady-state flag loop (`isFirst = false`) reduces to plain `runLoop`. -/
theorem loop_peel_steady_flag_false {S : Type} (cond : S → Bool)
    (firstBody steadyBody : S → S) (n : Nat) (s : S) :
    runFlagLoop cond firstBody steadyBody n false s = runLoop cond steadyBody n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      simp only [runFlagLoop, runLoop]
      cases cond s
      · simp
      · simp only [↓reduceIte, Bool.false_eq_true]; exact ih (steadyBody s)
/--
info: 'ZedVerify.AssocTreLoopPeel.loop_peel_steady_flag_false' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.loop_peel_steady_flag_false

/-- Theorem 11: Peeling iteration 0 eliminates `isFirst` from the steady-state loop. -/
theorem loop_peel_first_iter_spec_equiv {S : Type} (cond : S → Bool)
    (firstBody steadyBody : S → S) (n : Nat) (s : S) :
    runFlagPeeled cond firstBody steadyBody n s =
      runFlagLoop cond firstBody steadyBody n true s := by
  cases n with
  | zero => rfl
  | succ k =>
      simp only [runFlagPeeled, runFlagLoop]
      cases cond s
      · simp
      · simp only [↓reduceIte]
        exact (loop_peel_steady_flag_false cond firstBody steadyBody k (firstBody s)).symm
/--
info: 'ZedVerify.AssocTreLoopPeel.loop_peel_first_iter_spec_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.loop_peel_first_iter_spec_equiv

/-- Theorem 12 (Negative Control 3): Unguarded peeling breaks zero-trip loop semantics. -/
theorem neg_loop_peel_unguarded_zero_trip_unsound :
    runLoop (fun n : Nat => n > 0) (fun n => n + 1) 0 ((0 : Nat) + 1) ≠
      runLoop (fun n : Nat => n > 0) (fun n => n + 1) 1 0 := by decide
/--
info: 'ZedVerify.AssocTreLoopPeel.neg_loop_peel_unguarded_zero_trip_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.neg_loop_peel_unguarded_zero_trip_unsound

/-! ## 3. PLDI 2025 `LabeledUnionFind` (`x - y = c`) Soundness -/
structure LUF where
  parent : Nat → Nat
  offset : Nat → Int

def LUF.empty : LUF where
  parent := fun x => x
  offset := fun _ => 0

def LUF.setEdge (u : LUF) (x r : Nat) (d : Int) : LUF where
  parent := fun y => if y == x then r else u.parent y
  offset := fun y => if y == x then d else u.offset y

def Satisfies (v : Nat → Int) (u : LUF) : Prop :=
  ∀ x : Nat, v x - v (u.parent x) = u.offset x

def find (u : LUF) : Nat → Nat → Nat × Int
  | 0, x => (x, 0)
  | fuel + 1, x => if u.parent x == x then (x, 0)
      else let res := find u fuel (u.parent x); (res.1, u.offset x + res.2)

def findCompress (u : LUF) : Nat → Nat → LUF × Nat × Int
  | 0, x => (u, x, 0)
  | fuel + 1, x => if u.parent x == x then (u, x, 0)
      else
        let recRes := findCompress u fuel (u.parent x)
        let total := u.offset x + recRes.2.2
        (recRes.1.setEdge x recRes.2.1 total, recRes.2.1, total)

inductive UnionResult where
  | consistent (u : LUF)
  | merged (u : LUF)
  | contradiction

def unionDiff (u : LUF) (fuel x y : Nat) (c : Int) : UnionResult :=
  let resX := findCompress u fuel x
  let resY := findCompress resX.1 fuel y
  if resX.2.1 == resY.2.1 then
    if resX.2.2 - resY.2.2 == c then .consistent resY.1 else .contradiction
  else .merged (resY.1.setEdge resX.2.1 resY.2.1 (c - resX.2.2 + resY.2.2))

def queryDiff (u : LUF) (fuel x y : Nat) : Option Int :=
  let resX := find u fuel x
  let resY := find u fuel y
  if resX.1 == resY.1 then some (resX.2 - resY.2) else none

/-- Theorem 13: Every valuation satisfies the empty `LabeledUnionFind`. -/
theorem luf_empty_satisfies (v : Nat → Int) : Satisfies v LUF.empty := by
  intro x; simp [LUF.empty]
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_empty_satisfies' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_empty_satisfies

/-- Theorem 14: Adding a sound edge preserves `Satisfies v`. -/
theorem luf_setEdge_preserves {v : Nat → Int} {u : LUF} {x r : Nat} {d : Int}
    (hs : Satisfies v u) (he : v x - v r = d) : Satisfies v (u.setEdge x r d) := by
  intro y; simp only [LUF.setEdge]
  cases hy : (y == x)
  · simp [hs y]
  · have hyx : y = x := eq_of_beq hy; subst hyx; simp [he]
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_setEdge_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_setEdge_preserves

/-- Theorem 15: Pure `find` computes the exact semantic offset `v(x) - v(r) = d`. -/
theorem luf_find_sound {v : Nat → Int} {u : LUF} (hs : Satisfies v u) (fuel x : Nat) :
    v x - v (find u fuel x).1 = (find u fuel x).2 := by
  induction fuel generalizing x with
  | zero => simp [find]
  | succ fuel ih =>
      simp only [find]
      cases hp : (u.parent x == x)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := hs x; have h2 := ih (u.parent x); omega
      · simp
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_find_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_find_sound

/-- Theorem 16: `findCompress` preserves `Satisfies v` and computes exact offset. -/
theorem luf_findCompress_sound {v : Nat → Int} {u : LUF} (hs : Satisfies v u)
    (fuel x : Nat) :
    Satisfies v (findCompress u fuel x).1 ∧
      v x - v (findCompress u fuel x).2.1 = (findCompress u fuel x).2.2 := by
  induction fuel generalizing x with
  | zero => exact ⟨hs, by simp [findCompress]⟩
  | succ fuel ih =>
      simp only [findCompress]
      cases hp : (u.parent x == x)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hs1, h2⟩ := ih (u.parent x); have h1 := hs x
        have htot : v x - v (findCompress u fuel (u.parent x)).2.1 =
            u.offset x + (findCompress u fuel (u.parent x)).2.2 := by omega
        exact ⟨luf_setEdge_preserves hs1 htot, htot⟩
      · exact ⟨by simpa using hs, by simp⟩
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_findCompress_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_findCompress_sound

/-- Theorem 17: `findCompress` returns the identical `(root, offset)` pair as pure `find`. -/
theorem luf_findCompress_matches_find (u : LUF) (fuel x : Nat) :
    (findCompress u fuel x).2 = find u fuel x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
      simp only [findCompress, find]
      cases hp : (u.parent x == x)
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih (u.parent x)]
      · simp
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_findCompress_matches_find' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_findCompress_matches_find

/-- Theorem 18: Path compression directly attaches a non-root node `x` to its root `r`. -/
theorem luf_findCompress_attaches_root (u : LUF) (fuel x : Nat)
    (hne : (u.parent x == x) = false) :
    (findCompress u (fuel + 1) x).1.parent x = (findCompress u (fuel + 1) x).2.1 ∧
      (findCompress u (fuel + 1) x).1.offset x = (findCompress u (fuel + 1) x).2.2 := by
  simp [findCompress, hne, LUF.setEdge]
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_findCompress_attaches_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_findCompress_attaches_root

/-- Theorem 19: `unionDiff` contradiction detection is sound (no valuation can exist). -/
theorem luf_union_contradiction_sound (u : LUF) (fuel x y : Nat) (c : Int)
    (hcontra : unionDiff u fuel x y c = .contradiction) :
    ∀ v : Nat → Int, Satisfies v u → v x - v y ≠ c := by
  intro v hs heq; dsimp only [unionDiff] at hcontra
  have ⟨hs1, hx⟩ := luf_findCompress_sound hs fuel x
  have ⟨_, hy⟩ := luf_findCompress_sound hs1 fuel y
  split at hcontra
  · rename_i hsame
    have hreq : (findCompress u fuel x).2.1 =
        (findCompress (findCompress u fuel x).1 fuel y).2.1 := eq_of_beq hsame
    rw [hreq] at hx
    split at hcontra
    · cases hcontra
    · rename_i hne
      have hdiff : (findCompress u fuel x).2.2 -
          (findCompress (findCompress u fuel x).1 fuel y).2.2 = c := by omega
      exact hne (beq_iff_eq.mpr hdiff)
  · cases hcontra
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_union_contradiction_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_union_contradiction_sound

/-- Theorem 20: When `unionDiff` returns `.consistent u'`, `v(x) - v(y) = c` is entailed. -/
theorem luf_union_consistent_sound (u u' : LUF) (fuel x y : Nat) (c : Int)
    (hcons : unionDiff u fuel x y c = .consistent u')
    (v : Nat → Int) (hs : Satisfies v u) : Satisfies v u' ∧ v x - v y = c := by
  dsimp only [unionDiff] at hcons
  have ⟨hs1, hx⟩ := luf_findCompress_sound hs fuel x
  have ⟨hs2, hy⟩ := luf_findCompress_sound hs1 fuel y
  split at hcons
  · rename_i hsame
    have hreq : (findCompress u fuel x).2.1 =
        (findCompress (findCompress u fuel x).1 fuel y).2.1 := eq_of_beq hsame
    rw [hreq] at hx
    split at hcons
    · rename_i hdiff
      injection hcons with hu; subst hu
      have hdeq : (findCompress u fuel x).2.2 -
          (findCompress (findCompress u fuel x).1 fuel y).2.2 = c := eq_of_beq hdiff
      exact ⟨hs2, by omega⟩
    · cases hcons
  · cases hcons
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_union_consistent_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_union_consistent_sound

/-- Theorem 21: When `unionDiff` merges two components into `u'`, `Satisfies v u'` holds. -/
theorem luf_union_merged_sound (u u' : LUF) (fuel x y : Nat) (c : Int)
    (hmerge : unionDiff u fuel x y c = .merged u')
    (v : Nat → Int) (hs : Satisfies v u) (hxy : v x - v y = c) : Satisfies v u' := by
  dsimp only [unionDiff] at hmerge
  have ⟨hs1, hx⟩ := luf_findCompress_sound hs fuel x
  have ⟨hs2, hy⟩ := luf_findCompress_sound hs1 fuel y
  split at hmerge
  · split at hmerge <;> cases hmerge
  · injection hmerge with hu; subst hu
    apply luf_setEdge_preserves hs2; omega
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_union_merged_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_union_merged_sound

/-- Theorem 22: `queryDiff` returns only semantically entailed differences `v(x) - v(y) = c`. -/
theorem luf_queryDiff_sound (u : LUF) (fuel x y : Nat) (c : Int)
    (hq : queryDiff u fuel x y = some c)
    (v : Nat → Int) (hs : Satisfies v u) : v x - v y = c := by
  dsimp only [queryDiff] at hq
  have hx := luf_find_sound hs fuel x; have hy := luf_find_sound hs fuel y
  split at hq
  · rename_i hsame
    have hreq : (find u fuel x).1 = (find u fuel y).1 := eq_of_beq hsame
    rw [hreq] at hx; injection hq with hc; omega
  · cases hq
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_queryDiff_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_queryDiff_sound

def badCycleOutcome : Bool :=
  match unionDiff LUF.empty 4 0 1 3 with
  | .merged u1 => match unionDiff u1 4 1 2 4 with
      | .merged u2 => match unionDiff u2 4 0 2 8 with
          | .contradiction => true | _ => false
      | _ => false
  | _ => false

/-- Theorem 23 (Negative Control 4): Contradictory 3-node cycle is rejected. -/
theorem neg_luf_contradictory_cycle_rejected : badCycleOutcome = true := by decide
/--
info: 'ZedVerify.AssocTreLoopPeel.neg_luf_contradictory_cycle_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.neg_luf_contradictory_cycle_rejected

def goodChainQuery : Option Int :=
  match unionDiff LUF.empty 4 0 1 3 with
  | .merged u1 => match unionDiff u1 4 1 2 4 with
      | .merged u2 => queryDiff u2 4 0 2
      | _ => none
  | _ => none

/-- Theorem 24: Transitive chain `x0 - x1 = 3`, `x1 - x2 = 4` entails `x0 - x2 = 7`. -/
theorem luf_transitive_chain_query : goodChainQuery = some 7 := by decide
/--
info: 'ZedVerify.AssocTreLoopPeel.luf_transitive_chain_query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.AssocTreLoopPeel.luf_transitive_chain_query

end ZedVerify.AssocTreLoopPeel
