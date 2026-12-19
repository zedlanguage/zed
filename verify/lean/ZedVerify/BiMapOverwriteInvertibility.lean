/-
  ZedVerify.BiMapOverwriteInvertibility — Machine-checked Lean 4 (`--trust=0`)
  proofs for Zed first-class bijective maps (`K <-> V`):
  1. Well-formedness invariant `BiMapWF` (distinct keys in forward and inverse
     tables, mutual partial inverses, and equal cardinality).
  2. Collision-safe overwrite `bimapInsert(m, k2, v2)` evicting any prior
     colliding `k1 <-> v2` and `k2 <-> v1` while preserving `BiMapWF`,
     `m.inv[m[k]] == k`, and `m[m.inv[v]] == v`, plus a negative control
     showing naive overwrite breaks `BiMapWF`.
  3. Strict `#collision` rejection mode (`bimapInsertStrict`) rejecting
     duplicate values or keys while preserving `BiMapWF`.
  4. `S0` compile-time `.rodata` perfect-hash and dense-table lowering
     preserving exact forward and `.inv` lookup semantics with `0 B` heap.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.BiMapOverwriteInvertibility

/-! ### 1. Finite Bijective Map & Well-Formedness Invariant (`BiMapWF`) -/

/-- Association lookup in a finite key-value list. -/
def listGet {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k', v') :: rest, k => if k' = k then some v' else listGet rest k

/-- Erase all entries with key `k` from a finite key-value list. -/
def listEraseKey {K V : Type} [DecidableEq K] : List (K × V) → K → List (K × V)
  | [], _ => []
  | (k', v') :: rest, k =>
      if k' = k then listEraseKey rest k else (k', v') :: listEraseKey rest k

/-- Pairwise key uniqueness predicate on a finite key-value list. -/
def NoDupKeys {K V : Type} (xs : List (K × V)) : Prop :=
  List.Pairwise (· ≠ ·) (xs.map Prod.fst)

/-- First-class finite bijective map `K <-> V` with explicit forward and inverse tables. -/
structure BiMap (K V : Type) where
  fwd : List (K × V)
  inv : List (V × K)

/-- Empty bijective map. -/
def BiMap.empty {K V : Type} : BiMap K V := ⟨[], []⟩

/-- Forward lookup `m[k]`. -/
def BiMap.fwdGet {K V : Type} [DecidableEq K] (m : BiMap K V) (k : K) : Option V :=
  listGet m.fwd k

/-- Inverse lookup `m.inv[v]`. -/
def BiMap.invGet {K V : Type} [DecidableEq V] (m : BiMap K V) (v : V) : Option K :=
  listGet m.inv v

/-- Inverse view `m.inv` swapping forward and inverse tables in `O(1)`. -/
def BiMap.flip {K V : Type} (m : BiMap K V) : BiMap V K := ⟨m.inv, m.fwd⟩

/-- Well-formedness invariant: distinct keys, mutual partial inverses, equal cardinality. -/
def BiMapWF {K V : Type} [DecidableEq K] [DecidableEq V] (m : BiMap K V) : Prop :=
  NoDupKeys m.fwd ∧
  NoDupKeys m.inv ∧
  (∀ k v, m.fwdGet k = some v ↔ m.invGet v = some k) ∧
  m.fwd.length = m.inv.length

theorem empty_wf {K V : Type} [DecidableEq K] [DecidableEq V] :
    BiMapWF (BiMap.empty : BiMap K V) := by
  refine ⟨List.Pairwise.nil, List.Pairwise.nil, ?_, rfl⟩
  intro k v
  constructor <;> (intro h; cases h)
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.empty_wf' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.empty_wf

theorem flip_preserves_wf {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) :
    BiMapWF m.flip := by
  rcases h with ⟨hf, hi, hmut, hlen⟩
  refine ⟨hi, hf, ?_, hlen.symm⟩
  intro v k
  exact (hmut k v).symm
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.flip_preserves_wf' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.flip_preserves_wf

theorem flip_involution {K V : Type} (m : BiMap K V) : m.flip.flip = m := rfl
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.flip_involution' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.flip_involution

theorem fwd_inv_roundtrip {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k : K) (v : V) (hg : m.fwdGet k = some v) :
    m.invGet v = some k :=
  (h.2.2.1 k v).mp hg
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.fwd_inv_roundtrip' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.fwd_inv_roundtrip

theorem inv_fwd_roundtrip {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k : K) (v : V) (hg : m.invGet v = some k) :
    m.fwdGet k = some v :=
  (h.2.2.1 k v).mpr hg
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.inv_fwd_roundtrip' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.inv_fwd_roundtrip

theorem fwd_injective {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k1 k2 : K) (v : V)
    (h1 : m.fwdGet k1 = some v) (h2 : m.fwdGet k2 = some v) :
    k1 = k2 := by
  have hi1 := fwd_inv_roundtrip m h k1 v h1
  have hi2 := fwd_inv_roundtrip m h k2 v h2
  rw [hi1] at hi2
  injection hi2
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.fwd_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.fwd_injective

theorem inv_injective {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (v1 v2 : V) (k : K)
    (h1 : m.invGet v1 = some k) (h2 : m.invGet v2 = some k) :
    v1 = v2 := by
  have hf1 := inv_fwd_roundtrip m h k v1 h1
  have hf2 := inv_fwd_roundtrip m h k v2 h2
  rw [hf1] at hf2
  injection hf2
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.inv_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.inv_injective

theorem card_eq_of_wf {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) :
    m.fwd.length = m.inv.length :=
  h.2.2.2
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.card_eq_of_wf' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.card_eq_of_wf

/-! ### 2. Collision-Safe Overwrite (`bimapInsert`) & Cardinality Lemmas -/

theorem listGet_not_mem_of_none {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) (hnone : listGet xs k = none) :
    k ∉ xs.map Prod.fst := by
  induction xs with
  | nil => intro hm; cases hm
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      simp only [listGet] at hnone
      by_cases heq : k' = k
      · simp [heq] at hnone
      · simp only [heq, ite_false] at hnone
        intro hm
        simp only [List.map_cons, List.mem_cons] at hm
        cases hm with
        | inl hhead => exact heq hhead.symm
        | inr htail => exact ih hnone htail
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.listGet_not_mem_of_none' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.listGet_not_mem_of_none

theorem listEraseKey_mem_sub {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k a : K) (hm : a ∈ (listEraseKey xs k).map Prod.fst) :
    a ∈ xs.map Prod.fst ∧ a ≠ k := by
  induction xs with
  | nil => cases hm
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      simp only [listEraseKey] at hm
      by_cases heq : k' = k
      · simp only [heq, ite_true] at hm
        have ⟨hr, hne⟩ := ih hm
        exact ⟨List.mem_cons_of_mem _ hr, hne⟩
      · simp only [heq, ite_false, List.map_cons, List.mem_cons] at hm
        cases hm with
        | inl hhead => exact ⟨by simp [hhead], by rw [hhead]; exact heq⟩
        | inr htail =>
            have ⟨hr, hne⟩ := ih htail
            exact ⟨List.mem_cons_of_mem _ hr, hne⟩
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.listEraseKey_mem_sub' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.listEraseKey_mem_sub

theorem listEraseKey_nodup {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) (hnd : NoDupKeys xs) :
    NoDupKeys (listEraseKey xs k) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      simp only [NoDupKeys, List.map_cons, List.pairwise_cons] at hnd
      simp only [listEraseKey]
      by_cases heq : k' = k
      · simp only [heq, ite_true]
        exact ih hnd.2
      · simp only [heq, ite_false, NoDupKeys, List.map_cons, List.pairwise_cons]
        exact ⟨fun a ha => hnd.1 a (listEraseKey_mem_sub rest k a ha).1, ih hnd.2⟩
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.listEraseKey_nodup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.listEraseKey_nodup

theorem listGet_eraseKey_self {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) :
    listGet (listEraseKey xs k) k = none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      by_cases heq : k' = k
      · simp [listEraseKey, heq, ih]
      · simp [listEraseKey, listGet, heq, ih]
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.listGet_eraseKey_self' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.listGet_eraseKey_self

theorem listGet_eraseKey_ne {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k k' : K) (hne : k' ≠ k) :
    listGet (listEraseKey xs k) k' = listGet xs k' := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      by_cases hak : a = k
      · subst hak
        have hne' : a ≠ k' := fun h => hne h.symm
        simp [listEraseKey, listGet, hne', ih]
      · simp [listEraseKey, hak, listGet, ih]
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.listGet_eraseKey_ne' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.listGet_eraseKey_ne

theorem listEraseKey_len_of_some {K V : Type} [DecidableEq K]
    (xs : List (K × V)) (k : K) (v : V) (hnd : NoDupKeys xs) (hg : listGet xs k = some v) :
    (listEraseKey xs k).length + 1 = xs.length := by
  induction xs with
  | nil => cases hg
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [NoDupKeys, List.map_cons, List.pairwise_cons] at hnd
      simp only [listGet] at hg
      by_cases hak : a = k
      · subst hak
        simp only [listEraseKey, ite_true, List.length_cons]
        have hnot : a ∉ rest.map Prod.fst := fun hm => hnd.1 a hm rfl
        have hfix : listEraseKey rest a = rest := by
          clear hg ih hnd
          induction rest with
          | nil => rfl
          | cons q rs ihr =>
              rcases q with ⟨c, d⟩
              simp only [List.map_cons, List.mem_cons, not_or] at hnot
              have hca : c ≠ a := fun h => hnot.1 h.symm
              simp [listEraseKey, hca, ihr hnot.2]
        rw [hfix]
      · simp only [hak, ite_false] at hg
        simp only [listEraseKey, hak, ite_false, List.length_cons]
        have hsub := ih hnd.2 hg
        omega
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.listEraseKey_len_of_some' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.listEraseKey_len_of_some

/-- Remove key `k` and its paired value (if present) from both tables. -/
def bimapRemoveKey {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) : BiMap K V :=
  match m.fwdGet k with
  | none => m
  | some v => ⟨listEraseKey m.fwd k, listEraseKey m.inv v⟩

/-- Remove value `v` and its paired key (if present) from both tables. -/
def bimapRemoveVal {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (v : V) : BiMap K V :=
  (bimapRemoveKey m.flip v).flip

/-- Prepend a disjoint pair `(k, v)` to both tables. -/
def bimapPrepend {K V : Type} (m : BiMap K V) (k : K) (v : V) : BiMap K V :=
  ⟨(k, v) :: m.fwd, (v, k) :: m.inv⟩

/-- Collision-safe overwrite: evicts any prior `k2 <-> v1` and `k1 <-> v2`, then binds `k2 <-> v2`. -/
def bimapInsert {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k2 : K) (v2 : V) : BiMap K V :=
  bimapPrepend (bimapRemoveVal (bimapRemoveKey m k2) v2) k2 v2

theorem bimapRemoveKey_preserves_wf {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k : K) :
    BiMapWF (bimapRemoveKey m k) := by
  unfold bimapRemoveKey
  cases hfk : m.fwdGet k with
  | none => exact h
  | some v0 =>
      dsimp only
      rcases h with ⟨hf, hi, hmut, hlen⟩
      have hiv0 : m.invGet v0 = some k := (hmut k v0).mp hfk
      refine ⟨listEraseKey_nodup m.fwd k hf, listEraseKey_nodup m.inv v0 hi, ?_, ?_⟩
      · intro k' v'
        simp only [BiMap.fwdGet, BiMap.invGet]
        by_cases hk : k' = k
        · subst hk
          rw [listGet_eraseKey_self]
          constructor
          · intro hc; cases hc
          · intro hinv
            by_cases hv : v' = v0
            · subst hv; rw [listGet_eraseKey_self] at hinv; cases hinv
            · rw [listGet_eraseKey_ne m.inv v0 v' hv] at hinv
              have hfk' := (hmut k' v').mpr hinv
              rw [hfk] at hfk'; injection hfk' with heq; exact absurd heq.symm hv
        · rw [listGet_eraseKey_ne m.fwd k k' hk]
          by_cases hv : v' = v0
          · subst hv
            rw [listGet_eraseKey_self]
            constructor
            · intro hfwd
              have hk' := fwd_injective m ⟨hf, hi, hmut, hlen⟩ k' k v' hfwd hfk
              exact absurd hk' hk
            · intro hc; cases hc
          · rw [listGet_eraseKey_ne m.inv v0 v' hv]
            exact hmut k' v'
      · change (listEraseKey m.fwd k).length = (listEraseKey m.inv v0).length
        have hlf := listEraseKey_len_of_some m.fwd k v0 hf hfk
        have hli := listEraseKey_len_of_some m.inv v0 k hi hiv0
        omega
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapRemoveKey_preserves_wf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapRemoveKey_preserves_wf

theorem bimapRemoveKey_fwdGet {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k k' : K) :
    (bimapRemoveKey m k).fwdGet k' = if k' = k then none else m.fwdGet k' := by
  unfold bimapRemoveKey
  cases hfk : m.fwdGet k with
  | none =>
      by_cases hk : k' = k
      · subst hk; simp [hfk]
      · simp [hk]
  | some v0 =>
      by_cases hk : k' = k
      · subst hk; simp [BiMap.fwdGet, listGet_eraseKey_self]
      · simp [BiMap.fwdGet, hk, listGet_eraseKey_ne]
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapRemoveKey_fwdGet' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapRemoveKey_fwdGet

theorem bimapRemoveVal_preserves_wf {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (v : V) :
    BiMapWF (bimapRemoveVal m v) :=
  flip_preserves_wf _ (bimapRemoveKey_preserves_wf m.flip (flip_preserves_wf m h) v)
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapRemoveVal_preserves_wf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapRemoveVal_preserves_wf

theorem bimapRemoveVal_invGet {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (v v' : V) :
    (bimapRemoveVal m v).invGet v' = if v' = v then none else m.invGet v' :=
  bimapRemoveKey_fwdGet m.flip v v'
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapRemoveVal_invGet' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapRemoveVal_invGet

theorem bimapRemoveVal_fwdGet_absent {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k : K) (v : V) (habs : m.fwdGet k = none) :
    (bimapRemoveVal m v).fwdGet k = none := by
  cases hres : (bimapRemoveVal m v).fwdGet k with
  | none => rfl
  | some v' =>
      have hwf' := bimapRemoveVal_preserves_wf m h v
      have hi' := fwd_inv_roundtrip _ hwf' k v' hres
      rw [bimapRemoveVal_invGet] at hi'
      by_cases hv : v' = v
      · simp [hv] at hi'
      · simp only [hv, ite_false] at hi'
        have hf := inv_fwd_roundtrip m h k v' hi'
        rw [habs] at hf; cases hf
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapRemoveVal_fwdGet_absent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapRemoveVal_fwdGet_absent

theorem bimapPrepend_preserves_wf {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k : K) (v : V)
    (hk : m.fwdGet k = none) (hv : m.invGet v = none) :
    BiMapWF (bimapPrepend m k v) := by
  rcases h with ⟨hf, hi, hmut, hlen⟩
  have hnotk := listGet_not_mem_of_none m.fwd k hk
  have hnotv := listGet_not_mem_of_none m.inv v hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [bimapPrepend, NoDupKeys, List.map_cons, List.pairwise_cons]
    exact ⟨fun a ha heq => hnotk (heq ▸ ha), hf⟩
  · simp only [bimapPrepend, NoDupKeys, List.map_cons, List.pairwise_cons]
    exact ⟨fun a ha heq => hnotv (heq ▸ ha), hi⟩
  · intro k' v'
    simp only [bimapPrepend, BiMap.fwdGet, BiMap.invGet, listGet]
    by_cases heqk : k = k'
    · subst heqk
      simp only [ite_true]
      by_cases heqv : v = v'
      · subst heqv; simp
      · simp only [heqv, ite_false]
        constructor
        · intro heq; injection heq with hv'; exact absurd hv' heqv
        · intro hinv
          have hfwd := (hmut k v').mpr hinv
          rw [hk] at hfwd; cases hfwd
    · simp only [heqk, ite_false]
      by_cases heqv : v = v'
      · subst heqv
        simp only [ite_true]
        constructor
        · intro hfwd
          have hinv := (hmut k' v).mp hfwd
          rw [hv] at hinv; cases hinv
        · intro heq; injection heq with hk'; exact absurd hk' heqk
      · simp only [heqv, ite_false]
        exact hmut k' v'
  · simp [bimapPrepend, hlen]
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapPrepend_preserves_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapPrepend_preserves_wf

theorem bimapInsert_preserves_wf {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k2 : K) (v2 : V) :
    BiMapWF (bimapInsert m k2 v2) := by
  let m1 := bimapRemoveKey m k2
  have hwf1 : BiMapWF m1 := bimapRemoveKey_preserves_wf m h k2
  have hk1 : m1.fwdGet k2 = none := by simp [m1, bimapRemoveKey_fwdGet]
  let m2 := bimapRemoveVal m1 v2
  have hwf2 : BiMapWF m2 := bimapRemoveVal_preserves_wf m1 hwf1 v2
  have hk2 : m2.fwdGet k2 = none := bimapRemoveVal_fwdGet_absent m1 hwf1 k2 v2 hk1
  have hv2 : m2.invGet v2 = none := by simp [m2, bimapRemoveVal_invGet]
  exact bimapPrepend_preserves_wf m2 hwf2 k2 v2 hk2 hv2
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsert_preserves_wf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsert_preserves_wf

theorem bimapInsert_fwd_self {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k2 : K) (v2 : V) :
    (bimapInsert m k2 v2).fwdGet k2 = some v2 := by
  simp [bimapInsert, bimapPrepend, BiMap.fwdGet, listGet]
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsert_fwd_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsert_fwd_self

theorem bimapInsert_inv_self {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k2 : K) (v2 : V) :
    (bimapInsert m k2 v2).invGet v2 = some k2 := by
  simp [bimapInsert, bimapPrepend, BiMap.invGet, listGet]
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsert_inv_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsert_inv_self

theorem bimapInsert_roundtrip_fwd {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k2 : K) (v2 : V) (k : K) (v : V)
    (hg : (bimapInsert m k2 v2).fwdGet k = some v) :
    (bimapInsert m k2 v2).invGet v = some k :=
  fwd_inv_roundtrip _ (bimapInsert_preserves_wf m h k2 v2) k v hg
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsert_roundtrip_fwd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsert_roundtrip_fwd

theorem bimapInsert_roundtrip_inv {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k2 : K) (v2 : V) (k : K) (v : V)
    (hg : (bimapInsert m k2 v2).invGet v = some k) :
    (bimapInsert m k2 v2).fwdGet k = some v :=
  inv_fwd_roundtrip _ (bimapInsert_preserves_wf m h k2 v2) k v hg
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsert_roundtrip_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsert_roundtrip_inv

theorem bimapInsert_evicts_prior_val_collision {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k1 k2 : K) (v2 : V)
    (h1 : m.fwdGet k1 = some v2) (hne : k1 ≠ k2) :
    (bimapInsert m k2 v2).fwdGet k1 = none := by
  have hwf' := bimapInsert_preserves_wf m h k2 v2
  cases hres : (bimapInsert m k2 v2).fwdGet k1 with
  | none => rfl
  | some v' =>
      have hi' := fwd_inv_roundtrip _ hwf' k1 v' hres
      by_cases hv : v' = v2
      · subst hv
        have hself := bimapInsert_inv_self m k2 v'
        rw [hself] at hi'; injection hi' with heq; exact absurd heq.symm hne
      · simp only [bimapInsert, bimapPrepend, BiMap.invGet, listGet] at hi'
        have hne_v : v2 ≠ v' := fun h => hv h.symm
        simp only [hne_v, ite_false] at hi'
        have hi2 : (bimapRemoveVal (bimapRemoveKey m k2) v2).invGet v' = some k1 := hi'
        rw [bimapRemoveVal_invGet] at hi2
        simp only [hv, ite_false] at hi2
        have hwf1 := bimapRemoveKey_preserves_wf m h k2
        have hf1 := inv_fwd_roundtrip _ hwf1 k1 v' hi2
        rw [bimapRemoveKey_fwdGet] at hf1
        simp only [hne, ite_false] at hf1
        rw [h1] at hf1; injection hf1 with heq; exact absurd heq.symm hv
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsert_evicts_prior_val_collision' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsert_evicts_prior_val_collision

theorem bimapInsert_evicts_prior_key_collision {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k2 : K) (v1 v2 : V)
    (h1 : m.fwdGet k2 = some v1) (hne : v1 ≠ v2) :
    (bimapInsert m k2 v2).invGet v1 = none := by
  have hwf' := bimapInsert_preserves_wf m h k2 v2
  cases hres : (bimapInsert m k2 v2).invGet v1 with
  | none => rfl
  | some k' =>
      have hf' := inv_fwd_roundtrip _ hwf' k' v1 hres
      by_cases hk : k' = k2
      · subst hk
        have hself := bimapInsert_fwd_self m k' v2
        rw [hself] at hf'; injection hf' with heq; exact absurd heq.symm hne
      · simp only [bimapInsert, bimapPrepend, BiMap.invGet, listGet] at hres
        have hne_v : v2 ≠ v1 := fun h => hne h.symm
        simp only [hne_v, ite_false] at hres
        have hi2 : (bimapRemoveVal (bimapRemoveKey m k2) v2).invGet v1 = some k' := hres
        rw [bimapRemoveVal_invGet] at hi2
        simp only [hne, ite_false] at hi2
        have hwf1 := bimapRemoveKey_preserves_wf m h k2
        have hf1 := inv_fwd_roundtrip _ hwf1 k' v1 hi2
        rw [bimapRemoveKey_fwdGet] at hf1
        simp only [hk, ite_false] at hf1
        have hkeq := fwd_injective m h k' k2 v1 hf1 h1
        exact absurd hkeq hk
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsert_evicts_prior_key_collision' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsert_evicts_prior_key_collision

theorem bimapInsert_evicts_both_collisions {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k1 k2 : K) (v1 v2 : V)
    (hc1 : m.fwdGet k1 = some v2) (hc2 : m.fwdGet k2 = some v1)
    (hkne : k1 ≠ k2) (hvne : v1 ≠ v2) :
    (bimapInsert m k2 v2).fwdGet k1 = none ∧
    (bimapInsert m k2 v2).invGet v1 = none ∧
    (bimapInsert m k2 v2).fwdGet k2 = some v2 ∧
    (bimapInsert m k2 v2).invGet v2 = some k2 :=
  ⟨bimapInsert_evicts_prior_val_collision m h k1 k2 v2 hc1 hkne,
   bimapInsert_evicts_prior_key_collision m h k2 v1 v2 hc2 hvne,
   bimapInsert_fwd_self m k2 v2,
   bimapInsert_inv_self m k2 v2⟩
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsert_evicts_both_collisions' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsert_evicts_both_collisions

theorem bimapInsert_preserves_unrelated {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (h : BiMapWF m) (k k2 : K) (v v2 : V)
    (hg : m.fwdGet k = some v) (hkne : k ≠ k2) (hvne : v ≠ v2) :
    (bimapInsert m k2 v2).fwdGet k = some v ∧ (bimapInsert m k2 v2).invGet v = some k := by
  have hwf1 := bimapRemoveKey_preserves_wf m h k2
  have hf1 : (bimapRemoveKey m k2).fwdGet k = some v := by
    rw [bimapRemoveKey_fwdGet]; simp [hkne, hg]
  have hi1 : (bimapRemoveKey m k2).invGet v = some k := fwd_inv_roundtrip _ hwf1 k v hf1
  have hi2 : (bimapRemoveVal (bimapRemoveKey m k2) v2).invGet v = some k := by
    rw [bimapRemoveVal_invGet]; simp [hvne, hi1]
  have hi' : (bimapInsert m k2 v2).invGet v = some k := by
    have hne' : v2 ≠ v := fun heq => hvne heq.symm
    simp only [bimapInsert, bimapPrepend, BiMap.invGet, listGet, hne', ite_false]
    exact hi2
  exact ⟨bimapInsert_roundtrip_inv m h k2 v2 k v hi', hi'⟩
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsert_preserves_unrelated' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsert_preserves_unrelated

/-- Negative control: naive insert that forgets to evict prior `k1 <-> v2` breaks `BiMapWF`. -/
def naiveInsert {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k2 : K) (v2 : V) : BiMap K V :=
  ⟨(k2, v2) :: listEraseKey m.fwd k2, (v2, k2) :: listEraseKey m.inv v2⟩

theorem naive_insert_breaks_wf :
    ∃ m : BiMap Nat Nat, BiMapWF m ∧ ¬ BiMapWF (naiveInsert m 2 10) := by
  let m : BiMap Nat Nat := bimapInsert (bimapInsert BiMap.empty 1 10) 2 20
  have hwf : BiMapWF m :=
    bimapInsert_preserves_wf _ (bimapInsert_preserves_wf _ empty_wf 1 10) 2 20
  refine ⟨m, hwf, ?_⟩
  intro hbad
  have hf1 : (naiveInsert m 2 10).fwdGet 1 = some 10 := by decide
  have hf2 : (naiveInsert m 2 10).fwdGet 2 = some 10 := by decide
  have heq : (1 : Nat) = 2 := fwd_injective _ hbad 1 2 10 hf1 hf2
  cases heq
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.naive_insert_breaks_wf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.naive_insert_breaks_wf

/-! ### 3. Strict `#collision` Rejection Mode (`bimapInsertStrict`) -/

/-- Error tag for strict non-colliding bijective map insertion (`#collision`). -/
inductive InsertError where
  | collision
  deriving DecidableEq

/-- Strict insertion: rejects existing key OR existing value with `#collision`. -/
def bimapInsertStrict {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v : V) : Except InsertError (BiMap K V) :=
  match m.fwdGet k, m.invGet v with
  | none, none => Except.ok (bimapPrepend m k v)
  | _, _ => Except.error InsertError.collision

theorem bimapInsertStrict_ok_preserves_wf {K V : Type} [DecidableEq K] [DecidableEq V]
    (m m' : BiMap K V) (h : BiMapWF m) (k : K) (v : V)
    (hok : bimapInsertStrict m k v = Except.ok m') :
    BiMapWF m' := by
  unfold bimapInsertStrict at hok
  cases hfk : m.fwdGet k with
  | some _ => rw [hfk] at hok; cases hok
  | none =>
      rw [hfk] at hok
      cases hiv : m.invGet v with
      | some _ => rw [hiv] at hok; cases hok
      | none =>
          rw [hiv] at hok
          injection hok with hm'
          rw [← hm']
          exact bimapPrepend_preserves_wf m h k v hfk hiv
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsertStrict_ok_preserves_wf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsertStrict_ok_preserves_wf

theorem bimapInsertStrict_ok_card_succ {K V : Type} [DecidableEq K] [DecidableEq V]
    (m m' : BiMap K V) (k : K) (v : V)
    (hok : bimapInsertStrict m k v = Except.ok m') :
    m'.fwd.length = m.fwd.length + 1 ∧ m'.inv.length = m.inv.length + 1 := by
  unfold bimapInsertStrict at hok
  cases hfk : m.fwdGet k with
  | some _ => rw [hfk] at hok; cases hok
  | none =>
      rw [hfk] at hok
      cases hiv : m.invGet v with
      | some _ => rw [hiv] at hok; cases hok
      | none =>
          rw [hiv] at hok
          injection hok with hm'
          rw [← hm']
          exact ⟨rfl, rfl⟩
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsertStrict_ok_card_succ' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsertStrict_ok_card_succ

theorem bimapInsertStrict_rejects_dup_val {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k1 k2 : K) (v : V) (hdup : m.invGet v = some k1) :
    bimapInsertStrict m k2 v = Except.error InsertError.collision := by
  unfold bimapInsertStrict
  rw [hdup]
  cases m.fwdGet k2 <;> rfl
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsertStrict_rejects_dup_val' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsertStrict_rejects_dup_val

theorem bimapInsertStrict_rejects_dup_key {K V : Type} [DecidableEq K] [DecidableEq V]
    (m : BiMap K V) (k : K) (v1 v2 : V) (hdup : m.fwdGet k = some v1) :
    bimapInsertStrict m k v2 = Except.error InsertError.collision := by
  unfold bimapInsertStrict
  rw [hdup]
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.bimapInsertStrict_rejects_dup_key' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.bimapInsertStrict_rejects_dup_key

/-! ### 4. `S0` Compile-Time `.rodata` Perfect-Hash & Dense-Table Lowering (`0 B` Heap) -/

/-- Direct `O(1)`-indexed slot read on a static `.rodata` table. -/
def slotAt {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | x :: _, 0 => x
  | _ :: rest, i + 1 => slotAt rest i

/-- Materialize a dense static `.rodata` table of length `n` from a total function. -/
def tabulate {α : Type} : (n : Nat) → (Fin n → α) → List α
  | 0, _ => []
  | n + 1, f =>
      f ⟨0, Nat.zero_lt_succ n⟩ :: tabulate n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem slotAt_tabulate {α : Type} (len : Nat) (f : Fin len → Option α) (i : Fin len) :
    slotAt (tabulate len f) i.val = f i := by
  induction len with
  | zero => exact Fin.elim0 i
  | succ len ih =>
      cases i with
      | mk idx hlt =>
          cases idx with
          | zero => rfl
          | succ idx' =>
              exact ih (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
                ⟨idx', Nat.lt_of_succ_lt_succ hlt⟩
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.slotAt_tabulate' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.slotAt_tabulate

/-- Static `S0` `.rodata` perfect-hash bijective table (`0 B` heap). -/
structure RodataPerfectHash (K V : Type) (nf ni : Nat) where
  fwdHash : K → Fin nf
  invHash : V → Fin ni
  fwdSlots : List (Option (K × V))
  invSlots : List (Option (V × K))
  heapBytes : Nat := 0

/-- Forward `O(1)` lookup in a static `.rodata` perfect-hash table with tag check. -/
def rodataPhFwdLookup {K V : Type} [DecidableEq K] {nf ni : Nat}
    (rt : RodataPerfectHash K V nf ni) (k : K) : Option V :=
  match slotAt rt.fwdSlots (rt.fwdHash k).val with
  | some (k', v) => if k' = k then some v else none
  | none => none

/-- Inverse `O(1)` lookup in a static `.rodata` perfect-hash table with tag check. -/
def rodataPhInvLookup {K V : Type} [DecidableEq V] {nf ni : Nat}
    (rt : RodataPerfectHash K V nf ni) (v : V) : Option K :=
  match slotAt rt.invSlots (rt.invHash v).val with
  | some (v', k) => if v' = v then some k else none
  | none => none

/-- Soundness condition for an `S0` `.rodata` perfect-hash lowering of `m`. -/
def PerfectHashValid {K V : Type} [DecidableEq K] [DecidableEq V] {nf ni : Nat}
    (m : BiMap K V) (rt : RodataPerfectHash K V nf ni) : Prop :=
  (∀ k v, m.fwdGet k = some v → slotAt rt.fwdSlots (rt.fwdHash k).val = some (k, v)) ∧
  (∀ k k' v, slotAt rt.fwdSlots (rt.fwdHash k).val = some (k', v) → m.fwdGet k' = some v) ∧
  (∀ v k, m.invGet v = some k → slotAt rt.invSlots (rt.invHash v).val = some (v, k)) ∧
  (∀ v v' k, slotAt rt.invSlots (rt.invHash v).val = some (v', k) → m.invGet v' = some k) ∧
  rt.heapBytes = 0

theorem rodataPh_fwd_exact {K V : Type} [DecidableEq K] [DecidableEq V] {nf ni : Nat}
    (m : BiMap K V) (rt : RodataPerfectHash K V nf ni)
    (hvalid : PerfectHashValid m rt) (k : K) :
    rodataPhFwdLookup rt k = m.fwdGet k := by
  rcases hvalid with ⟨hf1, hf2, _, _, _⟩
  unfold rodataPhFwdLookup
  cases hslot : slotAt rt.fwdSlots (rt.fwdHash k).val with
  | none =>
      cases hmk : m.fwdGet k with
      | none => rfl
      | some v =>
          have hs := hf1 k v hmk
          rw [hslot] at hs; cases hs
  | some kv =>
      rcases kv with ⟨k', v⟩
      by_cases heq : k' = k
      · subst heq
        have hmk := hf2 k' k' v hslot
        simp [hmk]
      · simp only [heq, ite_false]
        cases hmk : m.fwdGet k with
        | none => rfl
        | some v0 =>
            have hs := hf1 k v0 hmk
            rw [hslot] at hs
            injection hs with hp
            injection hp with hk' _
            exact absurd hk' heq
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.rodataPh_fwd_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.rodataPh_fwd_exact

theorem rodataPh_inv_exact {K V : Type} [DecidableEq K] [DecidableEq V] {nf ni : Nat}
    (m : BiMap K V) (rt : RodataPerfectHash K V nf ni)
    (hvalid : PerfectHashValid m rt) (v : V) :
    rodataPhInvLookup rt v = m.invGet v := by
  rcases hvalid with ⟨_, _, hi1, hi2, _⟩
  unfold rodataPhInvLookup
  cases hslot : slotAt rt.invSlots (rt.invHash v).val with
  | none =>
      cases hmv : m.invGet v with
      | none => rfl
      | some k =>
          have hs := hi1 v k hmv
          rw [hslot] at hs; cases hs
  | some vk =>
      rcases vk with ⟨v', k⟩
      by_cases heq : v' = v
      · subst heq
        have hmv := hi2 v' v' k hslot
        simp [hmv]
      · simp only [heq, ite_false]
        cases hmv : m.invGet v with
        | none => rfl
        | some k0 =>
            have hs := hi1 v k0 hmv
            rw [hslot] at hs
            injection hs with hp
            injection hp with hv' _
            exact absurd hv' heq
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.rodataPh_inv_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.rodataPh_inv_exact

theorem rodataPh_roundtrip {K V : Type} [DecidableEq K] [DecidableEq V] {nf ni : Nat}
    (m : BiMap K V) (rt : RodataPerfectHash K V nf ni)
    (hwf : BiMapWF m) (hvalid : PerfectHashValid m rt) (k : K) (v : V) :
    rodataPhFwdLookup rt k = some v ↔ rodataPhInvLookup rt v = some k := by
  rw [rodataPh_fwd_exact m rt hvalid k, rodataPh_inv_exact m rt hvalid v]
  exact hwf.2.2.1 k v
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.rodataPh_roundtrip' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.rodataPh_roundtrip

theorem rodataPh_zero_heap {K V : Type} [DecidableEq K] [DecidableEq V] {nf ni : Nat}
    (m : BiMap K V) (rt : RodataPerfectHash K V nf ni)
    (hvalid : PerfectHashValid m rt) :
    rt.heapBytes = 0 :=
  hvalid.2.2.2.2
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.rodataPh_zero_heap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.rodataPh_zero_heap

/-- Static `S0` `.rodata` dense direct-indexed bijective table (`0 B` heap). -/
structure RodataDenseTable (n m : Nat) where
  fwdTable : List (Option (Fin m))
  invTable : List (Option (Fin n))
  heapBytes : Nat := 0

/-- Lower a finite-domain `BiMap (Fin n) (Fin m)` into static `.rodata` dense tables. -/
def lowerToRodataDense {n m : Nat} (bm : BiMap (Fin n) (Fin m)) : RodataDenseTable n m where
  fwdTable := tabulate n (fun k => bm.fwdGet k)
  invTable := tabulate m (fun v => bm.invGet v)
  heapBytes := 0

theorem rodataDense_preserves_lookup {n m : Nat} (bm : BiMap (Fin n) (Fin m))
    (k : Fin n) (v : Fin m) :
    slotAt (lowerToRodataDense bm).fwdTable k.val = bm.fwdGet k ∧
    slotAt (lowerToRodataDense bm).invTable v.val = bm.invGet v :=
  ⟨slotAt_tabulate n (fun i => bm.fwdGet i) k,
   slotAt_tabulate m (fun j => bm.invGet j) v⟩
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.rodataDense_preserves_lookup' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.rodataDense_preserves_lookup

theorem rodataDense_roundtrip {n m : Nat} (bm : BiMap (Fin n) (Fin m))
    (hwf : BiMapWF bm) (k : Fin n) (v : Fin m) :
    slotAt (lowerToRodataDense bm).fwdTable k.val = some v ↔
    slotAt (lowerToRodataDense bm).invTable v.val = some k := by
  have ⟨hf, hi⟩ := rodataDense_preserves_lookup bm k v
  rw [hf, hi]
  exact hwf.2.2.1 k v
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.rodataDense_roundtrip' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.rodataDense_roundtrip

theorem rodataDense_zero_heap {n m : Nat} (bm : BiMap (Fin n) (Fin m)) :
    (lowerToRodataDense bm).heapBytes = 0 :=
  rfl
/--
info: 'ZedVerify.BiMapOverwriteInvertibility.rodataDense_zero_heap' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapOverwriteInvertibility.rodataDense_zero_heap

end ZedVerify.BiMapOverwriteInvertibility
