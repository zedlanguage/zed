namespace ZedVerify.CollSearch

/-!
## Collection Search, `where match`, & Parallel Temporal Short-Circuit Proofs

Machine-checked Lean 4 soundness proofs for Zed's collection search & filter
operators (`.any`, `.all`, `.none`, `.find`, `.findLast`, `.only`, `.where`,
`.whereMap`, `where match`, `.min`, `.max`, and parallel `|||` / `&&&`):
1. Quantifier De Morgan & Duality Laws
2. Parallel Temporal Short-Circuit (`|||` / `&&&`) Tree-Split Determinism
3. Ordered Witness Search & Parallel Split Determinism
4. `where`, `whereMap`, & `where match` Equivalence & Order Preservation
5. Bounded Selection & Extrema Associativity
-/

/-! ### 1. Quantifier De Morgan & Duality Laws -/

/-- Existential (`.any`), universal (`.all`), and negated existential (`.none`) quantifiers. -/
def collAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: rest => p x || collAny p rest

def collAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: rest => p x && collAll p rest

def collNone {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  collAll (fun x => !p x) xs

theorem none_eq_not_any {α : Type} (p : α → Bool) (xs : List α) :
    collNone p xs = !(collAny p xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [collNone, collAll, collAny]
      cases p x
      · exact ih
      · rfl

/--
info: 'ZedVerify.CollSearch.none_eq_not_any' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.none_eq_not_any

theorem all_eq_not_any_not {α : Type} (p : α → Bool) (xs : List α) :
    collAll p xs = !(collAny (fun x => !p x) xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [collAll, collAny]
      cases p x
      · rfl
      · exact ih

/--
info: 'ZedVerify.CollSearch.all_eq_not_any_not' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.all_eq_not_any_not

theorem any_append_eq_or {α : Type} (p : α → Bool) (a b : List α) :
    collAny p (a ++ b) = (collAny p a || collAny p b) := by
  induction a with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, collAny]
      cases p x
      · exact ih
      · rfl

/--
info: 'ZedVerify.CollSearch.any_append_eq_or' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.any_append_eq_or

theorem all_append_eq_and {α : Type} (p : α → Bool) (a b : List α) :
    collAll p (a ++ b) = (collAll p a && collAll p b) := by
  induction a with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, collAll]
      cases p x
      · rfl
      · exact ih

/--
info: 'ZedVerify.CollSearch.all_append_eq_and' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.all_append_eq_and

/-! ### 2. Parallel Temporal Short-Circuit (`|||` / `&&&`) Tree-Split Determinism -/

/-- Chunked parallel split tree: leaves hold chunks; nodes evaluate children in parallel. -/
inductive SplitTree (α : Type) where
  | leaf (chunk : List α)
  | node (left right : SplitTree α)

/-- Flatten a split tree back to its deterministic sequential order. -/
def SplitTree.flatten {α : Type} : SplitTree α → List α
  | SplitTree.leaf chunk => chunk
  | SplitTree.node l r => l.flatten ++ r.flatten

/-- Parallel temporal short-circuit disjunction (`|||`) and conjunction (`&&&`). -/
def parOr (a b : Bool) : Bool := a || b
def parAnd (a b : Bool) : Bool := a && b

/-- Parallel `.any` and `.all` tree reductions using `|||` and `&&&`. -/
def parAnyTree {α : Type} (p : α → Bool) : SplitTree α → Bool
  | SplitTree.leaf chunk => collAny p chunk
  | SplitTree.node l r => parOr (parAnyTree p l) (parAnyTree p r)

def parAllTree {α : Type} (p : α → Bool) : SplitTree α → Bool
  | SplitTree.leaf chunk => collAll p chunk
  | SplitTree.node l r => parAnd (parAllTree p l) (parAllTree p r)

theorem par_any_tree_eq_seq {α : Type} (p : α → Bool) (t : SplitTree α) :
    parAnyTree p t = collAny p t.flatten := by
  induction t with
  | leaf chunk => rfl
  | node l r ihl ihr =>
      simp only [parAnyTree, parOr, SplitTree.flatten, any_append_eq_or, ihl, ihr]

/--
info: 'ZedVerify.CollSearch.par_any_tree_eq_seq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.par_any_tree_eq_seq

theorem par_all_tree_eq_seq {α : Type} (p : α → Bool) (t : SplitTree α) :
    parAllTree p t = collAll p t.flatten := by
  induction t with
  | leaf chunk => rfl
  | node l r ihl ihr =>
      simp only [parAllTree, parAnd, SplitTree.flatten, all_append_eq_and, ihl, ihr]

/--
info: 'ZedVerify.CollSearch.par_all_tree_eq_seq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.par_all_tree_eq_seq

theorem par_any_short_circuit_witness (a b : Bool) (h : a = true ∨ b = true) :
    parOr a b = true := by
  cases h with
  | inl ha => rw [ha]; rfl
  | inr hb => rw [hb]; cases a <;> rfl

/--
info: 'ZedVerify.CollSearch.par_any_short_circuit_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.par_any_short_circuit_witness

theorem par_all_short_circuit_counterexample (a b : Bool) (h : a = false ∨ b = false) :
    parAnd a b = false := by
  cases h with
  | inl ha => rw [ha]; rfl
  | inr hb => rw [hb]; cases a <;> rfl

/--
info: 'ZedVerify.CollSearch.par_all_short_circuit_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.par_all_short_circuit_counterexample

/-! ### 3. Ordered Witness Search & Parallel Split Determinism -/

/-- Leftmost (`.find`) and rightmost (`.findLast`) witness search. -/
def findFirst {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | x :: rest => if p x then some x else findFirst p rest

def findLast {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | x :: rest =>
      match findLast p rest with
      | some y => some y
      | none => if p x then some x else none

/-- Associative `0 | 1(x) | 2+` monoid state for parallel `.only` reduction. -/
inductive OnlyAcc (α : Type) where
  | zero
  | one (val : α)
  | many

def OnlyAcc.combine {α : Type} : OnlyAcc α → OnlyAcc α → OnlyAcc α
  | OnlyAcc.zero, b => b
  | a, OnlyAcc.zero => a
  | OnlyAcc.one _, OnlyAcc.one _ => OnlyAcc.many
  | OnlyAcc.one _, OnlyAcc.many => OnlyAcc.many
  | OnlyAcc.many, OnlyAcc.one _ => OnlyAcc.many
  | OnlyAcc.many, OnlyAcc.many => OnlyAcc.many

def OnlyAcc.toOption {α : Type} : OnlyAcc α → Option α
  | OnlyAcc.one x => some x
  | _ => none

def onlyAccOf {α : Type} (p : α → Bool) : List α → OnlyAcc α
  | [] => OnlyAcc.zero
  | x :: rest =>
      OnlyAcc.combine (if p x then OnlyAcc.one x else OnlyAcc.zero) (onlyAccOf p rest)

/-- Return `some x` iff `xs` contains exactly one element satisfying `p` (`.only`). -/
def collOnly {α : Type} (p : α → Bool) (xs : List α) : Option α :=
  (onlyAccOf p xs).toOption

theorem find_append_left_biased {α : Type} (p : α → Bool) (a b : List α) :
    findFirst p (a ++ b) =
      match findFirst p a with
      | some x => some x
      | none => findFirst p b := by
  induction a with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, findFirst]
      cases p x
      · exact ih
      · rfl

/--
info: 'ZedVerify.CollSearch.find_append_left_biased' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.find_append_left_biased

theorem findLast_append_right_biased {α : Type} (p : α → Bool) (a b : List α) :
    findLast p (a ++ b) =
      match findLast p b with
      | some y => some y
      | none => findLast p a := by
  induction a with
  | nil =>
      simp only [List.nil_append, findLast]
      cases findLast p b <;> rfl
  | cons x rest ih =>
      simp only [List.cons_append, findLast, ih]
      cases findLast p b <;> rfl

/--
info: 'ZedVerify.CollSearch.findLast_append_right_biased' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.findLast_append_right_biased

theorem onlyAcc_append_hom {α : Type} (p : α → Bool) (a b : List α) :
    onlyAccOf p (a ++ b) = OnlyAcc.combine (onlyAccOf p a) (onlyAccOf p b) := by
  have h_assoc : ∀ x y z : OnlyAcc α,
      OnlyAcc.combine (OnlyAcc.combine x y) z = OnlyAcc.combine x (OnlyAcc.combine y z) := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  induction a with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, onlyAccOf, ih, h_assoc]

/--
info: 'ZedVerify.CollSearch.onlyAcc_append_hom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.onlyAcc_append_hom

theorem only_singleton_iff {α : Type} (p : α → Bool) (xs : List α) (x : α) :
    collOnly p xs = some x ↔ xs.filter p = [x] := by
  let ofList : List α → OnlyAcc α
    | [] => OnlyAcc.zero
    | [y] => OnlyAcc.one y
    | _ :: _ :: _ => OnlyAcc.many
  have hacc : ∀ l : List α, onlyAccOf p l = ofList (l.filter p) := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
        simp only [onlyAccOf, List.filter_cons, ih]
        cases p a with
        | false => rfl
        | true =>
            cases rest.filter p with
            | nil => rfl
            | cons b bs => cases bs <;> rfl
  simp only [collOnly, hacc]
  cases xs.filter p with
  | nil => constructor <;> (intro h; cases h)
  | cons a rest =>
      cases rest with
      | nil =>
          constructor
          · intro h; injection h with hax; rw [hax]
          · intro h; injection h with hax _; rw [hax]; rfl
      | cons b bs => constructor <;> (intro h; cases h)

/--
info: 'ZedVerify.CollSearch.only_singleton_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.only_singleton_iff

/-! ### 4. `where`, `whereMap`, & `where match` Equivalence & Order Preservation -/

/-- Order-preserving filter (`.where`) and combined filter-map (`.whereMap`). -/
def collWhere {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: rest => if p x then x :: collWhere p rest else collWhere p rest

def collWhereMap {α β : Type} (f : α → Option β) : List α → List β
  | [] => []
  | x :: rest =>
      match f x with
      | none => collWhereMap f rest
      | some y => y :: collWhereMap f rest

/-- Implicit `xs.where match { ... }` and explicit `xs.where(x -> match x.kind { ... })`. -/
def whereMatchImplicit {α β : Type} (pat : α → Option β) (xs : List α) : List β :=
  collWhereMap pat xs

def whereMatchExplicit {α κ β : Type} (proj : α → κ) (arm : κ → Option β) : List α → List β
  | [] => []
  | x :: rest =>
      match arm (proj x) with
      | none => whereMatchExplicit proj arm rest
      | some y => y :: whereMatchExplicit proj arm rest

theorem where_append_hom {α : Type} (p : α → Bool) (a b : List α) :
    collWhere p (a ++ b) = collWhere p a ++ collWhere p b := by
  induction a with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, collWhere]
      cases p x
      · exact ih
      · simp only [ite_true, List.cons_append, ih]

/--
info: 'ZedVerify.CollSearch.where_append_hom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.where_append_hom

theorem where_where_eq_and {α : Type} (p q : α → Bool) (xs : List α) :
    collWhere q (collWhere p xs) = collWhere (fun x => p x && q x) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rcases Bool.eq_false_or_eq_true (p x) with hp | hp <;>
        rcases Bool.eq_false_or_eq_true (q x) with hq | hq <;>
        simp [collWhere, hp, hq, ih]

/--
info: 'ZedVerify.CollSearch.where_where_eq_and' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.where_where_eq_and

theorem whereMap_eq_where_map {α β : Type} (p : α → Bool) (f : α → β) (xs : List α) :
    collWhereMap (fun x => if p x then some (f x) else none) xs = (collWhere p xs).map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [collWhereMap, collWhere]
      cases p x
      · exact ih
      · simp only [ite_true, List.map_cons, ih]

/--
info: 'ZedVerify.CollSearch.whereMap_eq_where_map' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.whereMap_eq_where_map

theorem where_match_desugar_eq {α κ β : Type}
    (proj : α → κ) (arm : κ → Option β) (xs : List α) :
    whereMatchExplicit proj arm xs = whereMatchImplicit (fun x => arm (proj x)) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [whereMatchExplicit, whereMatchImplicit, collWhereMap]
      cases arm (proj x)
      · exact ih
      · simp only [ih]; rfl

/--
info: 'ZedVerify.CollSearch.where_match_desugar_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.where_match_desugar_eq

/-! ### 5. Bounded Selection & Extrema Associativity -/

/-- Binary minimum/maximum and `Option`-lifted associative reduction. -/
def min2 {α : Type} (le : α → α → Bool) (x y : α) : α := if le x y then x else y
def max2 {α : Type} (le : α → α → Bool) (x y : α) : α := if le x y then y else x

def optCombine {α : Type} (op : α → α → α) : Option α → Option α → Option α
  | none, b => b
  | a, none => a
  | some x, some y => some (op x y)

def collReduce {α : Type} (op : α → α → α) : List α → Option α
  | [] => none
  | x :: rest => optCombine op (some x) (collReduce op rest)

def collMin {α : Type} (le : α → α → Bool) (xs : List α) : Option α := collReduce (min2 le) xs
def collMax {α : Type} (le : α → α → Bool) (xs : List α) : Option α := collReduce (max2 le) xs

theorem min_append_assoc {α : Type} (le : α → α → Bool)
    (h_total : ∀ x y, le x y = true ∨ le y x = true)
    (h_trans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (h_antisym : ∀ x y, le x y = true → le y x = true → x = y)
    (a b : List α) :
    collMin le (a ++ b) = optCombine (min2 le) (collMin le a) (collMin le b) := by
  have h_assoc : ∀ x y z, min2 le (min2 le x y) z = min2 le x (min2 le y z) := by
    intro x y z
    simp only [min2]
    rcases Bool.eq_false_or_eq_true (le x y) with hxy | hxy <;>
      rcases Bool.eq_false_or_eq_true (le y z) with hyz | hyz <;>
      rcases Bool.eq_false_or_eq_true (le x z) with hxz | hxz
    · simp [hxy, hyz, hxz]
    · have h := h_trans x y z hxy hyz; rw [hxz] at h; cases h
    · simp [hxy, hyz, hxz]
    · simp [hxy, hyz, hxz]
    · simp [hxy, hyz]
    · simp [hxy, hyz]
    · cases h_total x y with
      | inl h => rw [hxy] at h; cases h
      | inr hyx =>
          cases h_total y z with
          | inl h => rw [hyz] at h; cases h
          | inr hzy =>
              have hxeq := h_antisym x z hxz (h_trans z y x hzy hyx)
              rw [hxeq, hzy] at hxy; cases hxy
    · simp [hxy, hyz, hxz]
  have h_opt : ∀ u v w : Option α,
      optCombine (min2 le) (optCombine (min2 le) u v) w =
        optCombine (min2 le) u (optCombine (min2 le) v w) := by
    intro u v w; cases u <;> cases v <;> cases w <;> simp only [optCombine, h_assoc]
  induction a with
  | nil => rfl
  | cons x rest ih =>
      simp only [collMin] at ih ⊢
      simp only [List.cons_append, collReduce, ih, h_opt]

/--
info: 'ZedVerify.CollSearch.min_append_assoc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.min_append_assoc

theorem max_append_assoc {α : Type} (le : α → α → Bool)
    (h_total : ∀ x y, le x y = true ∨ le y x = true)
    (h_trans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (h_antisym : ∀ x y, le x y = true → le y x = true → x = y)
    (a b : List α) :
    collMax le (a ++ b) = optCombine (max2 le) (collMax le a) (collMax le b) := by
  have h_assoc : ∀ x y z, max2 le (max2 le x y) z = max2 le x (max2 le y z) := by
    intro x y z
    simp only [max2]
    rcases Bool.eq_false_or_eq_true (le x y) with hxy | hxy <;>
      rcases Bool.eq_false_or_eq_true (le y z) with hyz | hyz <;>
      rcases Bool.eq_false_or_eq_true (le x z) with hxz | hxz
    · simp [hxy, hyz, hxz]
    · have h := h_trans x y z hxy hyz; rw [hxz] at h; cases h
    · simp [hxy, hyz]
    · simp [hxy, hyz]
    · simp [hxy, hyz]
    · simp [hxy, hyz]
    · cases h_total x y with
      | inl h => rw [hxy] at h; cases h
      | inr hyx =>
          cases h_total y z with
          | inl h => rw [hyz] at h; cases h
          | inr hzy =>
              have hxeq := h_antisym x z hxz (h_trans z y x hzy hyx)
              rw [hxeq, hzy] at hxy; cases hxy
    · simp [hxy, hyz, hxz]
  have h_opt : ∀ u v w : Option α,
      optCombine (max2 le) (optCombine (max2 le) u v) w =
        optCombine (max2 le) u (optCombine (max2 le) v w) := by
    intro u v w; cases u <;> cases v <;> cases w <;> simp only [optCombine, h_assoc]
  induction a with
  | nil => rfl
  | cons x rest ih =>
      simp only [collMax] at ih ⊢
      simp only [List.cons_append, collReduce, ih, h_opt]

/--
info: 'ZedVerify.CollSearch.max_append_assoc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.CollSearch.max_append_assoc

end ZedVerify.CollSearch
