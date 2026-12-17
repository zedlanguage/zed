namespace ZedVerify.BijectiveMap

/-!
## First-Class Bijective Maps (`K <-> V`) & Total Constant Maps (`K -> V`) Proofs

Machine-checked Lean 4 soundness proofs for Zed's first-class bijective maps
and compile-time `.rodata` constant-map specialization (`docs/TODO.md` §4):
1. Bijection Well-Formedness Invariant (`BiMapWF`), Involution & Injectivity
2. Overwrite Semantics (`BiMap.set` evicting prior key & value collisions)
3. Strict Non-Colliding Insertion (`insertStrict` / `#collision`) & Deletion (`removeKey`)
4. Total Singleton-Key Constant Maps & Dense `.rodata` Table Lowering (`S0`)
-/

/-! ### 1. Bijection Well-Formedness Invariant (`BiMapWF`) -/

/-- First-class bijective map `K <-> V` pairing forward and inverse lookup tables. -/
structure BiMap (K V : Type) where
  fwd : K → Option V
  invFn : V → Option K

/-- Empty bijective map. -/
def BiMap.empty {K V : Type} : BiMap K V :=
  ⟨fun _ => none, fun _ => none⟩

/-- Forward lookup (`m.get k`). -/
def BiMap.get {K V : Type} (m : BiMap K V) (k : K) : Option V :=
  m.fwd k

/-- Inverse view (`m.inv`), swapping forward and inverse tables in `O(1)`. -/
def BiMap.inv {K V : Type} (m : BiMap K V) : BiMap V K :=
  ⟨m.invFn, m.fwd⟩

/-- Well-formedness invariant: forward and inverse tables are exact mutual inverses. -/
def BiMapWF {K V : Type} (m : BiMap K V) : Prop :=
  ∀ k v, m.fwd k = some v ↔ m.invFn v = some k

theorem empty_wf {K V : Type} : BiMapWF (BiMap.empty : BiMap K V) := by
  intro k v
  constructor <;> (intro h; cases h)

/--
info: 'ZedVerify.BijectiveMap.empty_wf' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.empty_wf

theorem inv_preserves_wf {K V : Type} (m : BiMap K V) (h : BiMapWF m) :
    BiMapWF m.inv := by
  intro v k
  exact (h k v).symm

/--
info: 'ZedVerify.BijectiveMap.inv_preserves_wf' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.inv_preserves_wf

theorem inv_involution {K V : Type} (m : BiMap K V) : m.inv.inv = m :=
  rfl

/--
info: 'ZedVerify.BijectiveMap.inv_involution' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.inv_involution

theorem lookup_iff_inv_lookup {K V : Type} (m : BiMap K V) (h : BiMapWF m) (k : K) (v : V) :
    m.get k = some v ↔ m.inv.get v = some k :=
  h k v

/--
info: 'ZedVerify.BijectiveMap.lookup_iff_inv_lookup' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.lookup_iff_inv_lookup

theorem fwd_injective {K V : Type} (m : BiMap K V) (h : BiMapWF m)
    (k1 k2 : K) (v : V) (h1 : m.get k1 = some v) (h2 : m.get k2 = some v) :
    k1 = k2 := by
  have hi1 : m.invFn v = some k1 := (h k1 v).mp h1
  have hi2 : m.invFn v = some k2 := (h k2 v).mp h2
  rw [hi1] at hi2
  injection hi2

/--
info: 'ZedVerify.BijectiveMap.fwd_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.fwd_injective

theorem inv_injective {K V : Type} (m : BiMap K V) (h : BiMapWF m)
    (v1 v2 : V) (k : K) (h1 : m.inv.get v1 = some k) (h2 : m.inv.get v2 = some k) :
    v1 = v2 := by
  have hf1 : m.fwd k = some v1 := (h k v1).mpr h1
  have hf2 : m.fwd k = some v2 := (h k v2).mpr h2
  rw [hf1] at hf2
  injection hf2

/--
info: 'ZedVerify.BijectiveMap.inv_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.inv_injective

/-! ### 2. Overwrite Semantics (Evicting Prior Key & Value Collisions Cleanly) -/

/-- Overwrite-insert `(k, v)`, evicting any prior `(k, v_old)` and any prior `(k_old, v)`. -/
def BiMap.set {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) : BiMap K V where
  fwd := fun k' =>
    if k' = k then some v
    else if m.fwd k' = some v then none
    else m.fwd k'
  invFn := fun v' =>
    if v' = v then some k
    else if m.invFn v' = some k then none
    else m.invFn v'

theorem set_overwrite_preserves_wf {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k : K) (v : V) :
    BiMapWF (m.set k v) := by
  intro k' v'
  simp only [BiMap.set]
  by_cases hk : k' = k
  · subst hk
    simp only [ite_true]
    by_cases hv : v' = v
    · subst hv
      simp only [ite_true]
    · simp only [hv, ite_false]
      constructor
      · intro heq; injection heq with heqv; exact absurd heqv.symm hv
      · intro hinv
        by_cases hm : m.invFn v' = some k'
        · simp only [hm, ite_true] at hinv; cases hinv
        · simp only [hm, ite_false] at hinv
  · simp only [hk, ite_false]
    by_cases hv : v' = v
    · subst hv
      simp only [ite_true]
      constructor
      · intro hfwd
        by_cases hm : m.fwd k' = some v'
        · simp only [hm, ite_true] at hfwd; cases hfwd
        · simp only [hm, ite_false] at hfwd
      · intro heq; injection heq with heqk; exact absurd heqk.symm hk
    · simp only [hv, ite_false]
      constructor
      · intro hfwd
        by_cases hfv : m.fwd k' = some v
        · simp only [hfv, ite_true] at hfwd; cases hfwd
        · simp only [hfv, ite_false] at hfwd
          have hinv : m.invFn v' = some k' := (h k' v').mp hfwd
          have hne : m.invFn v' ≠ some k := by
            intro heq; rw [hinv] at heq; injection heq with heqk; exact hk heqk
          simp only [hne, ite_false]
          exact hinv
      · intro hinv
        by_cases hik : m.invFn v' = some k
        · simp only [hik, ite_true] at hinv; cases hinv
        · simp only [hik, ite_false] at hinv
          have hfwd : m.fwd k' = some v' := (h k' v').mpr hinv
          have hne : m.fwd k' ≠ some v := by
            intro heq; rw [hfwd] at heq; injection heq with heqv; exact hv heqv
          simp only [hne, ite_false]
          exact hfwd

/--
info: 'ZedVerify.BijectiveMap.set_overwrite_preserves_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.set_overwrite_preserves_wf

theorem set_overwrite_get_self {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) :
    (m.set k v).get k = some v := by
  simp [BiMap.get, BiMap.set]

/--
info: 'ZedVerify.BijectiveMap.set_overwrite_get_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.set_overwrite_get_self

theorem set_overwrite_inv_self {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) :
    (m.set k v).inv.get v = some k := by
  simp [BiMap.get, BiMap.inv, BiMap.set]

/--
info: 'ZedVerify.BijectiveMap.set_overwrite_inv_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.set_overwrite_inv_self

theorem set_overwrite_evicts_old_value {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k : K) (vOld v : V)
    (hold : m.get k = some vOld) (hne : vOld ≠ v) :
    (m.set k v).inv.get vOld = none := by
  have hinv : m.invFn vOld = some k := (h k vOld).mp hold
  simp [BiMap.get, BiMap.inv, BiMap.set, hne, hinv]

/--
info: 'ZedVerify.BijectiveMap.set_overwrite_evicts_old_value' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.set_overwrite_evicts_old_value

theorem set_overwrite_evicts_old_key {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (kOld k : K) (v : V)
    (hold : m.inv.get v = some kOld) (hne : kOld ≠ k) :
    (m.set k v).get kOld = none := by
  have hfwd : m.fwd kOld = some v := (h kOld v).mpr hold
  simp [BiMap.get, BiMap.set, hne, hfwd]

/--
info: 'ZedVerify.BijectiveMap.set_overwrite_evicts_old_key' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.set_overwrite_evicts_old_key

theorem set_overwrite_preserves_other {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k k' : K) (v : V)
    (hk : k' ≠ k) (hv : m.get k' ≠ some v) :
    (m.set k v).get k' = m.get k' := by
  simp only [BiMap.get] at hv ⊢
  simp [BiMap.set, hk, hv]

/--
info: 'ZedVerify.BijectiveMap.set_overwrite_preserves_other' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.set_overwrite_preserves_other

/-! ### 3. Strict Non-Colliding Insertion (`#collision`) & Deletion (`removeKey`) -/

/-- Error tag returned by strict bijective insertion on key or value collision. -/
inductive InsertErr where
  | collision
  deriving DecidableEq

/-- Strict non-colliding insertion: rejects existing `k` or `v` with `#collision`. -/
def BiMap.insertStrict {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) : Except InsertErr (BiMap K V) :=
  match m.fwd k, m.invFn v with
  | none, none => Except.ok (m.set k v)
  | _, _ => Except.error InsertErr.collision

/-- Delete key `k` and its paired value (if any) from both forward and inverse tables. -/
def BiMap.removeKey {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) : BiMap K V where
  fwd := fun k' => if k' = k then none else m.fwd k'
  invFn := fun v' =>
    match m.fwd k with
    | some vOld => if v' = vOld then none else m.invFn v'
    | none => m.invFn v'

theorem insertStrict_ok_preserves_wf {K V : Type} [DecidableEq K] [DecidableEq V]
    (m m' : BiMap K V) (h : BiMapWF m) (k : K) (v : V)
    (hok : m.insertStrict k v = Except.ok m') :
    BiMapWF m' := by
  simp only [BiMap.insertStrict] at hok
  cases hfk : m.fwd k with
  | some _ => rw [hfk] at hok; cases hok
  | none =>
      rw [hfk] at hok
      cases hiv : m.invFn v with
      | some _ => rw [hiv] at hok; cases hok
      | none =>
          rw [hiv] at hok
          injection hok with hm'
          rw [← hm']
          exact set_overwrite_preserves_wf m h k v

/--
info: 'ZedVerify.BijectiveMap.insertStrict_ok_preserves_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.insertStrict_ok_preserves_wf

theorem insertStrict_rejects_value_collision {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k kOld : K) (v : V) (hcol : m.inv.get v = some kOld) :
    m.insertStrict k v = Except.error InsertErr.collision := by
  simp only [BiMap.insertStrict, BiMap.get, BiMap.inv] at hcol ⊢
  rw [hcol]
  cases m.fwd k <;> rfl

/--
info: 'ZedVerify.BijectiveMap.insertStrict_rejects_value_collision' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.insertStrict_rejects_value_collision

theorem removeKey_preserves_wf {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k : K) :
    BiMapWF (m.removeKey k) := by
  intro k' v'
  simp only [BiMap.removeKey]
  cases hfk : m.fwd k with
  | none =>
      by_cases hk : k' = k
      · subst hk
        simp only [ite_true]
        constructor
        · intro hn; cases hn
        · intro hinv
          have hf := (h k' v').mpr hinv
          rw [hfk] at hf; cases hf
      · simp only [hk, ite_false]
        exact h k' v'
  | some vOld =>
      by_cases hk : k' = k
      · subst hk
        simp only [ite_true]
        constructor
        · intro hn; cases hn
        · intro hinv
          by_cases hv : v' = vOld
          · simp only [hv, ite_true] at hinv; cases hinv
          · simp only [hv, ite_false] at hinv
            have hf := (h k' v').mpr hinv
            rw [hfk] at hf; injection hf with heq; exact absurd heq.symm hv
      · simp only [hk, ite_false]
        by_cases hv : v' = vOld
        · subst hv
          simp only [ite_true]
          constructor
          · intro hf
            have hk' := fwd_injective m h k' k v' hf hfk
            exact absurd hk' hk
          · intro hn; cases hn
        · simp only [hv, ite_false]
          exact h k' v'

/--
info: 'ZedVerify.BijectiveMap.removeKey_preserves_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.removeKey_preserves_wf

theorem removeKey_clears_inv {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) (hkv : m.get k = some v) :
    (m.removeKey k).get k = none ∧ (m.removeKey k).inv.get v = none := by
  simp only [BiMap.get] at hkv
  exact ⟨by simp [BiMap.get, BiMap.removeKey], by simp [BiMap.get, BiMap.inv, BiMap.removeKey, hkv]⟩

/--
info: 'ZedVerify.BijectiveMap.removeKey_clears_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.removeKey_clears_inv

/-! ### 4. Total Singleton-Key Constant Maps & `.rodata` Table Lowering (`S0`) -/

/-- Literal lookup over a static singleton-key constant map `K -> V`. -/
def constLookup {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v') :: rest, k => if k' = k then some v' else constLookup rest k

theorem total_const_map_never_none {K V : Type} [DecidableEq K]
    (dom : List K) (entries : List (K × V))
    (h_covers : ∀ k, k ∈ dom → k ∈ entries.map Prod.fst)
    (k : K) (hk : k ∈ dom) :
    ∃ v, constLookup entries k = some v := by
  have hmem : k ∈ entries.map Prod.fst := h_covers k hk
  clear h_covers hk dom
  induction entries with
  | nil => cases hmem
  | cons kv rest ih =>
      simp only [List.map_cons, List.mem_cons] at hmem
      by_cases heq : kv.1 = k
      · exact ⟨kv.2, by simp [constLookup, heq]⟩
      · cases hmem with
        | inl hhead => exact absurd hhead.symm heq
        | inr htail =>
            have ⟨v, hv⟩ := ih htail
            exact ⟨v, by simp [constLookup, heq, hv]⟩

/--
info: 'ZedVerify.BijectiveMap.total_const_map_never_none' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.total_const_map_never_none

/-- Materialize a dense static `.rodata` table of length `n` from a pure total function. -/
def tabulate {α : Type} : (n : Nat) → (Fin n → α) → List α
  | 0, _ => []
  | n + 1, f =>
      f ⟨0, Nat.zero_lt_succ n⟩ :: tabulate n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Direct `O(1)`-indexed lookup in a dense `.rodata` slot table (0 B heap). -/
def rodataLookup {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | x :: _, 0 => x
  | _ :: rest, i + 1 => rodataLookup rest i

/-- Lowered `.rodata` forward and inverse tables for a static finite-domain `BiMap`. -/
structure RodataBiTable (n m : Nat) where
  fwdTable : List (Option (Fin m))
  invTable : List (Option (Fin n))

/-- Lower a static `BiMap (Fin n) (Fin m)` into dense `.rodata` lookup tables. -/
def lowerToRodata {n m : Nat} (bm : BiMap (Fin n) (Fin m)) : RodataBiTable n m where
  fwdTable := tabulate n bm.fwd
  invTable := tabulate m bm.invFn

theorem rodata_table_eq_bimap_lookup {n m : Nat} (bm : BiMap (Fin n) (Fin m))
    (k : Fin n) (v : Fin m) :
    rodataLookup (lowerToRodata bm).fwdTable k.val = bm.get k ∧
      rodataLookup (lowerToRodata bm).invTable v.val = bm.inv.get v := by
  have htab : ∀ {α : Type} (len : Nat) (f : Fin len → Option α) (i : Fin len),
      rodataLookup (tabulate len f) i.val = f i := by
    intro α len
    induction len with
    | zero => intro _ i; exact Fin.elim0 i
    | succ len ih =>
        intro f i
        cases i with
        | mk idx hlt =>
            cases idx with
            | zero => rfl
            | succ idx' =>
                exact ih (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
                  ⟨idx', Nat.lt_of_succ_lt_succ hlt⟩
  exact ⟨htab n bm.fwd k, htab m bm.invFn v⟩

/--
info: 'ZedVerify.BijectiveMap.rodata_table_eq_bimap_lookup' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BijectiveMap.rodata_table_eq_bimap_lookup

end ZedVerify.BijectiveMap
