/-
  ZedVerify.BiMapInvolutionSubtype — Machine-checked Lean 4 soundness proofs for
  bijective maps (`BiMap K V`, `K <-> V`), involution, total-lookup safety, and
  `BiMap <: Morphism` subtyping:
  * Finite `Morphism K V` (distinct keys) and `BiMap K V` (distinct keys AND
    distinct values),
  * Exact structural involution `inv (inv m) = m` and `len (inv m) = len m`,
  * Exact lookup round-trip `lookup m k = some v ↔ lookup (inv m) v = some k`,
  * Total lookup safety: when `m` is total on `(dom, cod)`, every `k ∈ dom`
    yields `some v` with `v ∈ cod` (never `#notFound`) and every `v ∈ cod`
    yields `some k` with `k ∈ dom` under `m.inv` (never `#notFound`),
  * Subtype embedding `toMorphism : BiMap K V → Morphism K V` preserving
    `lookup`, `contains`, `len`, plus identity composition `m.inv[m[k]] = k`
    and `m[m.inv[v]] = v`,
  * Fail-closed negative control proving duplicate value insertion returns
    `InsertResult.collision` rather than corrupting bijectivity.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.BiMapInvolutionSubtype

/-- Linear association lookup on key-value entry lists. -/
def listLookup {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v') :: rest, k => if k' = k then some v' else listLookup rest k

/-- Finite functional map (`Morphism K V`) with pairwise distinct keys. -/
structure Morphism (K V : Type) where
  entries : List (K × V)
  keysDistinct : List.Pairwise (· ≠ ·) (entries.map Prod.fst)

/-- Finite bijective map (`BiMap K V`) with pairwise distinct keys AND values. -/
structure BiMap (K V : Type) where
  entries : List (K × V)
  keysDistinct : List.Pairwise (· ≠ ·) (entries.map Prod.fst)
  valsDistinct : List.Pairwise (· ≠ ·) (entries.map Prod.snd)

/-- Lookup in a `Morphism`. -/
def Morphism.lookup {K V : Type} [DecidableEq K] (m : Morphism K V) (k : K) : Option V :=
  listLookup m.entries k

/-- Membership predicate on keys for a `Morphism`. -/
def Morphism.contains {K V : Type} [DecidableEq K] (m : Morphism K V) (k : K) : Bool :=
  (m.lookup k).isSome

/-- Cardinality of a `Morphism`. -/
def Morphism.len {K V : Type} (m : Morphism K V) : Nat :=
  m.entries.length

/-- Lookup in a `BiMap`. -/
def BiMap.lookup {K V : Type} [DecidableEq K] (m : BiMap K V) (k : K) : Option V :=
  listLookup m.entries k

/-- Membership predicate on keys for a `BiMap`. -/
def BiMap.contains {K V : Type} [DecidableEq K] (m : BiMap K V) (k : K) : Bool :=
  (m.lookup k).isSome

/-- Cardinality of a `BiMap`. -/
def BiMap.len {K V : Type} (m : BiMap K V) : Nat :=
  m.entries.length

/-- Swap a pair `(k, v)` to `(v, k)`. -/
def swapPair {K V : Type} (p : K × V) : V × K := (p.2, p.1)

/-- Helper: `map fst (map swapPair xs) = map snd xs`. -/
theorem map_fst_swap {K V : Type} (xs : List (K × V)) :
    (xs.map swapPair).map Prod.fst = xs.map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons p rest ih => simp [swapPair, ih]
/--
info: 'ZedVerify.BiMapInvolutionSubtype.map_fst_swap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.map_fst_swap

/-- Helper: `map snd (map swapPair xs) = map fst xs`. -/
theorem map_snd_swap {K V : Type} (xs : List (K × V)) :
    (xs.map swapPair).map Prod.snd = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons p rest ih => simp [swapPair, ih]
/--
info: 'ZedVerify.BiMapInvolutionSubtype.map_snd_swap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.map_snd_swap

/-- Helper: `(xs.map swapPair).map swapPair = xs`. -/
theorem map_swap_swap {K V : Type} (xs : List (K × V)) :
    (xs.map swapPair).map swapPair = xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp [swapPair, ih]
/--
info: 'ZedVerify.BiMapInvolutionSubtype.map_swap_swap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.map_swap_swap

/-- Inverse bijection `inv : BiMap K V → BiMap V K`. -/
def BiMap.inv {K V : Type} (m : BiMap K V) : BiMap V K where
  entries := m.entries.map swapPair
  keysDistinct := by rw [map_fst_swap]; exact m.valsDistinct
  valsDistinct := by rw [map_snd_swap]; exact m.keysDistinct

/-- Subtype coercion `BiMap K V <: Morphism K V`. -/
def BiMap.toMorphism {K V : Type} (m : BiMap K V) : Morphism K V where
  entries := m.entries
  keysDistinct := m.keysDistinct

/-- Totality of a `BiMap` on finite domain `dom` and codomain `cod`. -/
def BiMap.totalOn {K V : Type} (m : BiMap K V) (dom : List K) (cod : List V) : Prop :=
  (∀ k ∈ dom, k ∈ m.entries.map Prod.fst) ∧
  (∀ v ∈ cod, v ∈ m.entries.map Prod.snd) ∧
  (∀ p ∈ m.entries, p.1 ∈ dom ∧ p.2 ∈ cod)

/-- Fail-closed insertion outcome for `BiMap`. -/
inductive InsertResult (K V : Type) where
  | ok (m : BiMap K V)
  | collision

/-- Fail-closed bijective insert rejecting key or value collisions. -/
def BiMap.tryInsert {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) : InsertResult K V :=
  if hk : k ∈ m.entries.map Prod.fst then
    .collision
  else if hv : v ∈ m.entries.map Prod.snd then
    .collision
  else
    .ok {
      entries := (k, v) :: m.entries
      keysDistinct := by
        simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, m.keysDistinct⟩
        intro k' hk' heq
        subst heq
        exact hk hk'
      valsDistinct := by
        simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, m.valsDistinct⟩
        intro v' hv' heq
        subst heq
        exact hv hv'
    }

/-- Helper: `listLookup` agrees with membership when keys are pairwise distinct. -/
theorem listLookup_some_iff_mem {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (hnd : List.Pairwise (· ≠ ·) (xs.map Prod.fst)) (k : K) (v : V) :
    listLookup xs k = some v ↔ (k, v) ∈ xs := by
  induction xs with
  | nil => simp [listLookup]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.map_cons, List.pairwise_cons] at hnd
    rcases hnd with ⟨hhead, htail⟩
    simp only [listLookup, List.mem_cons]
    by_cases hkk : k' = k
    · subst hkk
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro hv; subst hv; exact Or.inl rfl
      · rintro (hv | hmem)
        · exact hv.symm
        · exfalso
          have hkIn : k' ∈ rest.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hmem
          exact hhead k' hkIn rfl
    · simp only [hkk, ↓reduceIte]
      rw [ih htail]
      constructor
      · exact Or.inr
      · rintro (heq | hmem)
        · cases heq; exact absurd rfl hkk
        · exact hmem
/--
info: 'ZedVerify.BiMapInvolutionSubtype.listLookup_some_iff_mem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.listLookup_some_iff_mem

/-- Helper: `(k, v) ∈ xs ↔ (v, k) ∈ xs.map swapPair`. -/
theorem mem_swap_iff {K V : Type} (xs : List (K × V)) (k : K) (v : V) :
    (k, v) ∈ xs ↔ (v, k) ∈ xs.map swapPair := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.map_cons, swapPair, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | hmem)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (ih.mp hmem)
    · rintro (⟨rfl, rfl⟩ | hmem)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (ih.mpr hmem)
/--
info: 'ZedVerify.BiMapInvolutionSubtype.mem_swap_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.mem_swap_iff

/-- Theorem 1: Exact structural involution: `inv (inv m) = m`. -/
theorem inv_inv_eq {K V : Type} (m : BiMap K V) : m.inv.inv = m := by
  cases m with
  | mk entries hkd hvd =>
    simp only [BiMap.inv]
    congr 1
    exact map_swap_swap entries
/--
info: 'ZedVerify.BiMapInvolutionSubtype.inv_inv_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.inv_inv_eq

/-- Theorem 2: Inversion preserves cardinality: `len (inv m) = len m`. -/
theorem inv_len_eq {K V : Type} (m : BiMap K V) : m.inv.len = m.len := by
  simp [BiMap.inv, BiMap.len]
/--
info: 'ZedVerify.BiMapInvolutionSubtype.inv_len_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.inv_len_eq

/-- Theorem 3: `BiMap.lookup` agrees exactly with entry membership. -/
theorem lookup_some_iff_mem {K V : Type} [DecidableEq K] (m : BiMap K V) (k : K) (v : V) :
    m.lookup k = some v ↔ (k, v) ∈ m.entries :=
  listLookup_some_iff_mem m.entries m.keysDistinct k v
/--
info: 'ZedVerify.BiMapInvolutionSubtype.lookup_some_iff_mem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.lookup_some_iff_mem

/-- Theorem 4: Exact lookup round-trip equivalence:
    `lookup m k = some v ↔ lookup (inv m) v = some k`. -/
theorem lookup_inv_iff {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) :
    m.lookup k = some v ↔ m.inv.lookup v = some k := by
  rw [lookup_some_iff_mem, lookup_some_iff_mem]
  exact mem_swap_iff m.entries k v
/--
info: 'ZedVerify.BiMapInvolutionSubtype.lookup_inv_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.lookup_inv_iff

/-- Theorem 5: Forward lookup round-trip: `m.lookup k = some v → m.inv.lookup v = some k`. -/
theorem lookup_roundtrip_fwd {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) (h : m.lookup k = some v) :
    m.inv.lookup v = some k :=
  (lookup_inv_iff m k v).mp h
/--
info: 'ZedVerify.BiMapInvolutionSubtype.lookup_roundtrip_fwd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.lookup_roundtrip_fwd

/-- Theorem 6: Backward lookup round-trip: `m.inv.lookup v = some k → m.lookup k = some v`. -/
theorem lookup_roundtrip_bwd {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) (h : m.inv.lookup v = some k) :
    m.lookup k = some v :=
  (lookup_inv_iff m k v).mpr h
/--
info: 'ZedVerify.BiMapInvolutionSubtype.lookup_roundtrip_bwd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.lookup_roundtrip_bwd

/-- Theorem 7: Total domain lookup safety: every `k ∈ dom` yields `some v` with `v ∈ cod`
    (never `#notFound`). -/
theorem total_dom_lookup_some {K V : Type} [DecidableEq K]
    (m : BiMap K V) (dom : List K) (cod : List V)
    (htot : m.totalOn dom cod) (k : K) (hk : k ∈ dom) :
    ∃ v : V, v ∈ cod ∧ m.lookup k = some v := by
  rcases htot with ⟨hdom, _, hrange⟩
  have hmem := hdom k hk
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨k', v⟩, hpMem, hkfst⟩
  simp only at hkfst
  subst hkfst
  exact ⟨v, (hrange (k', v) hpMem).2, (lookup_some_iff_mem m k' v).mpr hpMem⟩
/--
info: 'ZedVerify.BiMapInvolutionSubtype.total_dom_lookup_some' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.total_dom_lookup_some

/-- Theorem 8: Total codomain inverse lookup safety: every `v ∈ cod` yields `some k` with
    `k ∈ dom` under `m.inv` (never `#notFound`). -/
theorem total_cod_inv_lookup_some {K V : Type} [DecidableEq V]
    (m : BiMap K V) (dom : List K) (cod : List V)
    (htot : m.totalOn dom cod) (v : V) (hv : v ∈ cod) :
    ∃ k : K, k ∈ dom ∧ m.inv.lookup v = some k := by
  rcases htot with ⟨_, hcod, hrange⟩
  have hmem := hcod v hv
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨k, v'⟩, hpMem, hvsnd⟩
  simp only at hvsnd
  subst hvsnd
  have hswap : (v', k) ∈ m.inv.entries := (mem_swap_iff m.entries k v').mp hpMem
  exact ⟨k, (hrange (k, v') hpMem).1, (lookup_some_iff_mem m.inv v' k).mpr hswap⟩
/--
info: 'ZedVerify.BiMapInvolutionSubtype.total_cod_inv_lookup_some' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.total_cod_inv_lookup_some

/-- Theorem 9: Subtype embedding `toMorphism` preserves `lookup` identically. -/
theorem toMorphism_preserves_lookup {K V : Type} [DecidableEq K] (m : BiMap K V) (k : K) :
    m.toMorphism.lookup k = m.lookup k := by
  rfl
/--
info: 'ZedVerify.BiMapInvolutionSubtype.toMorphism_preserves_lookup' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.toMorphism_preserves_lookup

/-- Theorem 10: Subtype embedding `toMorphism` preserves `contains` and `len`. -/
theorem toMorphism_preserves_contains_and_len {K V : Type} [DecidableEq K] (m : BiMap K V) (k : K) :
    m.toMorphism.contains k = m.contains k ∧ m.toMorphism.len = m.len := by
  exact ⟨rfl, rfl⟩
/--
info: 'ZedVerify.BiMapInvolutionSubtype.toMorphism_preserves_contains_and_len' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.toMorphism_preserves_contains_and_len

/-- Theorem 11: Composition `m.inv ∘ m` is the identity on every `k ∈ dom`
    (`m.inv[m[k]] = k`). -/
theorem total_compose_inv_id_dom {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (dom : List K) (cod : List V)
    (htot : m.totalOn dom cod) (k : K) (hk : k ∈ dom) :
    (m.lookup k).bind m.inv.lookup = some k := by
  rcases total_dom_lookup_some m dom cod htot k hk with ⟨v, _, hlk⟩
  rw [hlk]
  exact lookup_roundtrip_fwd m k v hlk
/--
info: 'ZedVerify.BiMapInvolutionSubtype.total_compose_inv_id_dom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.total_compose_inv_id_dom

/-- Theorem 12: Composition `m ∘ m.inv` is the identity on every `v ∈ cod`
    (`m[m.inv[v]] = v`). -/
theorem total_compose_inv_id_cod {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (dom : List K) (cod : List V)
    (htot : m.totalOn dom cod) (v : V) (hv : v ∈ cod) :
    (m.inv.lookup v).bind m.lookup = some v := by
  rcases total_cod_inv_lookup_some m dom cod htot v hv with ⟨k, _, hlk⟩
  rw [hlk]
  exact lookup_roundtrip_bwd m k v hlk
/--
info: 'ZedVerify.BiMapInvolutionSubtype.total_compose_inv_id_cod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.total_compose_inv_id_cod

/-- Theorem 13 (Negative Control): Inserting a duplicate value `v` (even with a fresh
    key `k`) is rejected fail-closed with `InsertResult.collision`. -/
theorem neg_ctrl_dup_val_collision {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) (hv : v ∈ m.entries.map Prod.snd) :
    m.tryInsert k v = InsertResult.collision := by
  unfold BiMap.tryInsert
  split
  · rfl
  · simp
/--
info: 'ZedVerify.BiMapInvolutionSubtype.neg_ctrl_dup_val_collision' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvolutionSubtype.neg_ctrl_dup_val_collision

end ZedVerify.BiMapInvolutionSubtype
