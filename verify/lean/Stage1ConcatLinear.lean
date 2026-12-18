/-
  Wave 11 — Single-Pass `.concat(sep)`, `sanitize_mod_prefix`, and `normalize_fs_path` Laws (#127)
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.Stage1ConcatLinear

/-- Single-pass `.concat(sep)` modeled over byte-list segments. -/
def concatSep (sep : List Nat) : List (List Nat) → List Nat
  | [] => []
  | [x] => x
  | x :: rest => x ++ sep ++ concatSep sep rest

/-- Iterative left-fold string join (quadratic `O(n^2)` reference). -/
def iterJoinLoop (sep : List Nat) (acc : List Nat) : List (List Nat) → List Nat
  | [] => acc
  | x :: rest => iterJoinLoop sep (acc ++ sep ++ x) rest

def iterJoin (sep : List Nat) : List (List Nat) → List Nat
  | [] => []
  | x :: rest => iterJoinLoop sep x rest

/-- Single-pass `sanitize_mod_prefix` byte mapper: `'/' (47)` and `'-' (45)` map to `'_' (95)`. -/
def sanitizeByte (b : Nat) : Nat :=
  if b = 47 ∨ b = 45 then 95 else b

def sanitizeModPrefix (xs : List Nat) : List Nat :=
  xs.map sanitizeByte

/-- Path segment algebra for `normalize_fs_path`. -/
inductive PathSeg where
  | cur
  | parent
  | name (id : Nat)
  deriving DecidableEq, Repr

/-- Canonical stack step for `normalize_fs_path` (stack stored head-is-top). -/
def pushSeg (stk : List Nat) : PathSeg → List Nat
  | .cur => stk
  | .parent => match stk with | [] => [] | _ :: rest => rest
  | .name id => id :: stk

/-- Normalize a relative path into canonical forward list of directory IDs. -/
def normalizeFsPath (segs : List PathSeg) : List Nat :=
  (segs.foldl pushSeg []).reverse

/-- Convert canonical directory IDs back into `PathSeg` list. -/
def toSegs (ids : List Nat) : List PathSeg :=
  ids.map PathSeg.name

/-- Helper: `iterJoinLoop` distributes over prefix `acc`. -/
theorem iterJoinLoop_acc (sep acc : List Nat) (rest : List (List Nat)) :
    iterJoinLoop sep acc rest = acc ++ (if rest.isEmpty then [] else sep ++ concatSep sep rest) := by
  induction rest generalizing acc with
  | nil => simp [iterJoinLoop]
  | cons x xs ih =>
      simp only [iterJoinLoop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc ++ sep ++ x)]
      cases xs with
      | nil => simp [concatSep]
      | cons y ys =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, concatSep, List.append_assoc]

/--
info: 'ZedVerify.Stage1ConcatLinear.iterJoinLoop_acc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.iterJoinLoop_acc

/-- Theorem 1: Single-pass `concatSep` equals iterative `iterJoin` on all segment lists. -/
theorem concat_sep_eq_iter_join (sep : List Nat) (parts : List (List Nat)) :
    concatSep sep parts = iterJoin sep parts := by
  cases parts with
  | nil => rfl
  | cons x rest =>
      dsimp only [iterJoin]
      rw [iterJoinLoop_acc]
      cases rest with
      | nil => simp [concatSep]
      | cons y ys => simp [concatSep, List.append_assoc]

/--
info: 'ZedVerify.Stage1ConcatLinear.concat_sep_eq_iter_join' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.concat_sep_eq_iter_join

/-- Theorem 2: `concatSep` on a singleton `[x]` is exact identity `x`. -/
theorem concat_sep_singleton (sep x : List Nat) :
    concatSep sep [x] = x := by
  rfl

/--
info: 'ZedVerify.Stage1ConcatLinear.concat_sep_singleton' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.concat_sep_singleton

/-- Theorem 3: `sanitizeModPrefix` distributes over list append (`xs ++ [47] ++ ys`). -/
theorem sanitize_mod_prefix_slash_split (xs ys : List Nat) :
    sanitizeModPrefix (xs ++ [47] ++ ys) =
    sanitizeModPrefix xs ++ [95] ++ sanitizeModPrefix ys := by
  simp [sanitizeModPrefix, sanitizeByte]

/--
info: 'ZedVerify.Stage1ConcatLinear.sanitize_mod_prefix_slash_split' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.sanitize_mod_prefix_slash_split

/-- Theorem 4: `sanitizeModPrefix` is idempotent (`sanitize (sanitize xs) = sanitize xs`). -/
theorem sanitize_mod_prefix_idempotent (xs : List Nat) :
    sanitizeModPrefix (sanitizeModPrefix xs) = sanitizeModPrefix xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      simp only [sanitizeModPrefix, List.map_cons] at ih ⊢
      have hb : sanitizeByte (sanitizeByte b) = sanitizeByte b := by
        unfold sanitizeByte
        split <;> simp
      rw [hb, ih]

/--
info: 'ZedVerify.Stage1ConcatLinear.sanitize_mod_prefix_idempotent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.sanitize_mod_prefix_idempotent

/-- Theorem 5: `sanitizeModPrefix` preserves exact byte length. -/
theorem sanitize_mod_prefix_len (xs : List Nat) :
    (sanitizeModPrefix xs).length = xs.length := by
  simp [sanitizeModPrefix]

/--
info: 'ZedVerify.Stage1ConcatLinear.sanitize_mod_prefix_len' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.sanitize_mod_prefix_len

/-- Theorem 6: `normalizeFsPath` drops `.cur` (`"."`) segments anywhere in the path. -/
theorem normalize_drops_cur (pre post : List PathSeg) :
    normalizeFsPath (pre ++ [.cur] ++ post) = normalizeFsPath (pre ++ post) := by
  simp [normalizeFsPath, List.foldl_append, pushSeg]

/--
info: 'ZedVerify.Stage1ConcatLinear.normalize_drops_cur' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.normalize_drops_cur

/-- Theorem 7: `normalizeFsPath` cancels adjacent `[.name id, .parent]` (`"a/.."`). -/
theorem normalize_cancels_name_parent (pre post : List PathSeg) (id : Nat) :
    normalizeFsPath (pre ++ [.name id, .parent] ++ post) = normalizeFsPath (pre ++ post) := by
  simp [normalizeFsPath, List.foldl_append, pushSeg]

/--
info: 'ZedVerify.Stage1ConcatLinear.normalize_cancels_name_parent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.normalize_cancels_name_parent

/-- Theorem 8: `normalizeFsPath` is exact identity on already-canonical name lists. -/
theorem normalize_canonical_id (ids : List Nat) :
    normalizeFsPath (toSegs ids) = ids := by
  unfold normalizeFsPath toSegs
  have hfold : ∀ (l stk : List Nat),
      (l.map PathSeg.name).foldl pushSeg stk = l.reverse ++ stk := by
    intro l
    induction l with
    | nil => intro stk; rfl
    | cons x xs ih =>
        intro stk
        simp only [List.map_cons, List.foldl_cons, pushSeg, ih, List.reverse_cons, List.append_assoc,
                   List.singleton_append]
  rw [hfold ids [], List.append_nil, List.reverse_reverse]

/--
info: 'ZedVerify.Stage1ConcatLinear.normalize_canonical_id' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.normalize_canonical_id

/-- Theorem 9: `normalizeFsPath` is idempotent (`normalize (toSegs (normalize s)) = normalize s`). -/
theorem normalize_idempotent (segs : List PathSeg) :
    normalizeFsPath (toSegs (normalizeFsPath segs)) = normalizeFsPath segs := by
  exact normalize_canonical_id (normalizeFsPath segs)

/--
info: 'ZedVerify.Stage1ConcatLinear.normalize_idempotent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.normalize_idempotent

/-- Theorem 10 (Negative Control 1): Different separators produce distinct `concatSep` outputs on 2+ items. -/
theorem neg_concat_distinct_separators :
    concatSep [47] [[1], [2]] ≠ concatSep [58] [[1], [2]] := by
  decide

/--
info: 'ZedVerify.Stage1ConcatLinear.neg_concat_distinct_separators' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.neg_concat_distinct_separators

/-- Theorem 11 (Negative Control 2): Non-canonical `[.name 1, .parent, .name 2]` simplifies to `[2]`. -/
theorem neg_noncanonical_path_simplifies :
    normalizeFsPath [.name 1, .parent, .name 2] ≠ [1, 2] := by
  decide

/--
info: 'ZedVerify.Stage1ConcatLinear.neg_noncanonical_path_simplifies' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Stage1ConcatLinear.neg_noncanonical_path_simplifies

end ZedVerify.Stage1ConcatLinear
