/-
  Wave 4 Bug #1/#6 Soundness Formalization for `const_map_lower`:
  (1) `MapSet` / `MapMake` duplicate-key last-write-wins overwrite equivalence,
  (2) fail-closed dynamic lowering bailout on compound `ConstKey::Tuple` keys,
  (3) `O(1)` contiguous-range `MapContains` & affine `MapGet` exactness, and
  (4) dead `MapInverse` `NodeRemapInfo` pruning consistency.
  Zero-trust Lean 4 proofs (`lean --trust=0 -DwarningAsError=true`).
-/
namespace ZedVerify.ConstMapTupleKey

inductive ScalarKey where
  | int (n : Int) | bool (b : Bool) | atom (sym : Nat) | str (s : String)
deriving DecidableEq, Repr
inductive ConstKey where
  | scalar (s : ScalarKey) | tuple (elems : List ScalarKey)
deriving DecidableEq, Repr
abbrev ConstMap := List (ConstKey × Int)
def mapLookup : ConstMap → ConstKey → Option Int
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else mapLookup rest q
def mapContains (m : ConstMap) (q : ConstKey) : Bool := (mapLookup m q).isSome
def keysNodup (m : ConstMap) : Prop := (m.map Prod.fst).Nodup
def mapSetUpdate : ConstMap → ConstKey → Int → ConstMap
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
    if k' == k then (k, v) :: rest else (k', v') :: mapSetUpdate rest k v
def dedupMapMakeAux : ConstMap → ConstMap → ConstMap
  | acc, [] => acc
  | acc, (k, v) :: rest => dedupMapMakeAux (mapSetUpdate acc k v) rest
def dedupMapMake (raw : ConstMap) : ConstMap := dedupMapMakeAux [] raw

-- Part 1: MapSet / MapMake Duplicate-Key Last-Write-Wins Overwrite Equivalence
private theorem mapSetUpdate_keys_mem (m : ConstMap) (k q : ConstKey) (v : Int) :
    q ∈ (mapSetUpdate m k v).map Prod.fst ↔ q = k ∨ q ∈ m.map Prod.fst := by
  induction m with
  | nil => simp [mapSetUpdate]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [mapSetUpdate]
    by_cases hk : (k' == k) = true
    · have hkeq : k' = k := beq_iff_eq.mp hk; subst hkeq; simp
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | hr <;> simp [*],
             fun h => by rcases h with rfl | rfl | hr <;> simp [*]⟩

/-- Theorem 1: `mapSetUpdate` preserves key uniqueness (`keysNodup`). -/
theorem mapSetUpdate_preserves_keysNodup (m : ConstMap) (k : ConstKey) (v : Int)
    (hnd : keysNodup m) : keysNodup (mapSetUpdate m k v) := by
  induction m with
  | nil => simp [keysNodup, mapSetUpdate]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [keysNodup, List.map_cons, List.nodup_cons] at hnd; simp only [mapSetUpdate]
    by_cases hk : (k' == k) = true
    · have hkeq : k' = k := beq_iff_eq.mp hk; subst hkeq; simpa [keysNodup, hk] using hnd
    · have hne : k' ≠ k := fun h => hk (beq_iff_eq.mpr h)
      simp only [hk, Bool.false_eq_true, ↓reduceIte, keysNodup, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnd.2⟩
      rcases (mapSetUpdate_keys_mem rest k k' v).mp hmem with rfl | hrest
      · exact hne rfl
      · exact hnd.1 hrest
/-- info: 'ZedVerify.ConstMapTupleKey.mapSetUpdate_preserves_keysNodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.mapSetUpdate_preserves_keysNodup
/-- Theorem 2: Looking up the overwritten key after `mapSetUpdate` always returns `some v`. -/
theorem mapSetUpdate_lookup_eq (m : ConstMap) (k : ConstKey) (v : Int) :
    mapLookup (mapSetUpdate m k v) k = some v := by
  induction m with
  | nil => simp [mapSetUpdate, mapLookup]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [mapSetUpdate]
    by_cases hk : (k' == k) = true <;> simp [hk, mapLookup, ih]
/-- info: 'ZedVerify.ConstMapTupleKey.mapSetUpdate_lookup_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.mapSetUpdate_lookup_eq
/-- Theorem 3: Looking up any distinct key `q ≠ k` after `mapSetUpdate` is unchanged. -/
theorem mapSetUpdate_lookup_ne (m : ConstMap) (k q : ConstKey) (v : Int) (hne : q ≠ k) :
    mapLookup (mapSetUpdate m k v) q = mapLookup m q := by
  induction m with
  | nil => simp [mapSetUpdate, mapLookup, beq_false_of_ne hne.symm]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [mapSetUpdate]
    by_cases hk : (k' == k) = true
    · have hkeq : k' = k := beq_iff_eq.mp hk; subst hkeq
      simp [mapLookup, beq_false_of_ne hne.symm]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, mapLookup]
      by_cases hkq : (k' == q) = true <;> simp [hkq, ih]
/-- info: 'ZedVerify.ConstMapTupleKey.mapSetUpdate_lookup_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.mapSetUpdate_lookup_ne
/-- Theorem 4: Consecutive `mapSetUpdate` overwrites on the same key collapse to the last write. -/
theorem mapSetUpdate_overwrite_idempotent (m : ConstMap) (k : ConstKey) (v1 v2 : Int) :
    mapSetUpdate (mapSetUpdate m k v1) k v2 = mapSetUpdate m k v2 := by
  induction m with
  | nil => simp [mapSetUpdate]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [mapSetUpdate]
    by_cases hk : (k' == k) = true <;> simp [hk, mapSetUpdate, ih]
/-- info: 'ZedVerify.ConstMapTupleKey.mapSetUpdate_overwrite_idempotent' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.mapSetUpdate_overwrite_idempotent
/-- Theorem 5: Overwriting an existing key preserves `MapLen` (`length`). -/
theorem mapSetUpdate_len_mem (m : ConstMap) (k : ConstKey) (v : Int)
    (hmem : k ∈ m.map Prod.fst) : (mapSetUpdate m k v).length = m.length := by
  induction m with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [List.map_cons, List.mem_cons] at hmem; simp only [mapSetUpdate]
    by_cases hk : (k' == k) = true
    · simp [hk]
    · have hne : k ≠ k' := fun h => hk (beq_iff_eq.mpr h.symm)
      rcases hmem with rfl | hrest
      · exact absurd rfl hne
      · simp [hk, ih hrest]
/-- info: 'ZedVerify.ConstMapTupleKey.mapSetUpdate_len_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.mapSetUpdate_len_mem
/-- Theorem 6: Inserting a fresh key increases `MapLen` (`length`) by exactly 1. -/
theorem mapSetUpdate_len_not_mem (m : ConstMap) (k : ConstKey) (v : Int)
    (hnot : k ∉ m.map Prod.fst) : (mapSetUpdate m k v).length = m.length + 1 := by
  induction m with
  | nil => simp [mapSetUpdate]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp [mapSetUpdate, beq_false_of_ne (Ne.symm hnot.1), ih hnot.2]
/-- info: 'ZedVerify.ConstMapTupleKey.mapSetUpdate_len_not_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.mapSetUpdate_len_not_mem
private theorem dedupMapMakeAux_keysNodup (acc raw : ConstMap) (hnd : keysNodup acc) :
    keysNodup (dedupMapMakeAux acc raw) := by
  induction raw generalizing acc with
  | nil => exact hnd
  | cons p rest ih => exact ih (mapSetUpdate acc p.1 p.2) (mapSetUpdate_preserves_keysNodup acc p.1 p.2 hnd)

/-- Theorem 7: `dedupMapMake` always yields a duplicate-free entry list (`keysNodup`). -/
theorem dedupMapMake_keysNodup (raw : ConstMap) : keysNodup (dedupMapMake raw) :=
  dedupMapMakeAux_keysNodup [] raw List.nodup_nil
/-- info: 'ZedVerify.ConstMapTupleKey.dedupMapMake_keysNodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.dedupMapMake_keysNodup
private theorem mapLookup_append (xs ys : ConstMap) (q : ConstKey) :
    mapLookup (xs ++ ys) q = (mapLookup xs q).or (mapLookup ys q) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; simp only [List.cons_append, mapLookup]
    by_cases hk : (k == q) = true <;> simp [hk, ih]
private theorem dedupMapMakeAux_lookup (acc raw : ConstMap) (q : ConstKey) :
    mapLookup (dedupMapMakeAux acc raw) q = (mapLookup raw.reverse q).or (mapLookup acc q) := by
  induction raw generalizing acc with
  | nil => simp [dedupMapMakeAux, mapLookup]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [dedupMapMakeAux, List.reverse_cons, mapLookup_append]; rw [ih (mapSetUpdate acc k v)]
    by_cases hqk : q = k
    · subst hqk; rw [mapSetUpdate_lookup_eq]; cases mapLookup rest.reverse q <;> simp [mapLookup]
    · rw [mapSetUpdate_lookup_ne acc k q v hqk]
      have hkq : (k == q) = false := beq_false_of_ne (Ne.symm hqk)
      cases mapLookup rest.reverse q <;> simp [mapLookup, hkq]

/-- Theorem 8: `dedupMapMake` has exact last-write-wins lookup semantics (`mapLookup raw.reverse`). -/
theorem dedupMapMake_last_write_wins (raw : ConstMap) (q : ConstKey) :
    mapLookup (dedupMapMake raw) q = mapLookup raw.reverse q := by
  unfold dedupMapMake; rw [dedupMapMakeAux_lookup [] raw q]; cases mapLookup raw.reverse q <;> rfl
/-- info: 'ZedVerify.ConstMapTupleKey.dedupMapMake_last_write_wins' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.dedupMapMake_last_write_wins
/-- Theorem 9: Independent `MapSet` updates on distinct keys commute under lookup. -/
theorem mapSetUpdate_comm_ne (m : ConstMap) (k1 k2 q : ConstKey) (v1 v2 : Int) (hne : k1 ≠ k2) :
    mapLookup (mapSetUpdate (mapSetUpdate m k1 v1) k2 v2) q =
    mapLookup (mapSetUpdate (mapSetUpdate m k2 v2) k1 v1) q := by
  by_cases h1 : q = k1
  · subst h1; rw [mapSetUpdate_lookup_ne _ k2 q v2 hne, mapSetUpdate_lookup_eq, mapSetUpdate_lookup_eq]
  · by_cases h2 : q = k2
    · subst h2; rw [mapSetUpdate_lookup_eq, mapSetUpdate_lookup_ne _ k1 q v1 hne.symm, mapSetUpdate_lookup_eq]
    · rw [mapSetUpdate_lookup_ne _ k2 q v2 h2, mapSetUpdate_lookup_ne _ k1 q v1 h1,
          mapSetUpdate_lookup_ne _ k1 q v1 h1, mapSetUpdate_lookup_ne _ k2 q v2 h2]
/-- info: 'ZedVerify.ConstMapTupleKey.mapSetUpdate_comm_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.mapSetUpdate_comm_ne

-- Part 2: Fail-Closed Dynamic Lowering Bailout on Compound `ConstKey.tuple`
def isTupleKey : ConstKey → Bool | .tuple _ => true | .scalar _ => false
def hasTupleKey (m : ConstMap) : Bool := m.any (fun p => isTupleKey p.1)
inductive DynamicLowerDecision where | bailout | lowerGamma deriving DecidableEq, Repr
def decideDynamicContains (m : ConstMap) (crypto : Bool) : DynamicLowerDecision :=
  if crypto || hasTupleKey m then .bailout else .lowerGamma
def decideDynamicGet (m : ConstMap) (crypto _canMiss : Bool) : DynamicLowerDecision :=
  if crypto || hasTupleKey m then .bailout else .lowerGamma

/-- Theorem 10: Dynamic `MapContains` fails closed whenever any map key is a compound tuple. -/
theorem dynamic_contains_tuple_bailout (m : ConstMap) (crypto : Bool)
    (ht : hasTupleKey m = true) : decideDynamicContains m crypto = .bailout := by
  cases crypto <;> simp [decideDynamicContains, ht]
/-- info: 'ZedVerify.ConstMapTupleKey.dynamic_contains_tuple_bailout' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.dynamic_contains_tuple_bailout
/-- Theorem 11: Dynamic `MapGet` fails closed whenever any map key is a compound tuple. -/
theorem dynamic_get_tuple_bailout (m : ConstMap) (crypto canMiss : Bool)
    (ht : hasTupleKey m = true) : decideDynamicGet m crypto canMiss = .bailout := by
  cases crypto <;> simp [decideDynamicGet, ht]
/-- info: 'ZedVerify.ConstMapTupleKey.dynamic_get_tuple_bailout' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.dynamic_get_tuple_bailout
private theorem all_non_tuple_of_hasTupleKey_false (m : ConstMap)
    (hf : hasTupleKey m = false) : ∀ p, p ∈ m → isTupleKey p.1 = false := by
  intro p hp; unfold hasTupleKey at hf
  cases ht : isTupleKey p.1 with
  | false => rfl
  | true => exact absurd (hf.symm.trans (List.any_eq_true.mpr ⟨p, hp, ht⟩)) Bool.false_ne_true

/-- Theorem 12: Every entry lowered to a `MapContains` `Gamma` chain has a scalar key. -/
theorem dynamic_contains_gamma_all_scalar (m : ConstMap) (crypto : Bool)
    (h : decideDynamicContains m crypto = .lowerGamma) : ∀ p, p ∈ m → isTupleKey p.1 = false := by
  cases crypto
  · cases ht : hasTupleKey m
    · exact all_non_tuple_of_hasTupleKey_false m ht
    · simp [decideDynamicContains, ht] at h
  · simp [decideDynamicContains] at h
/-- info: 'ZedVerify.ConstMapTupleKey.dynamic_contains_gamma_all_scalar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.dynamic_contains_gamma_all_scalar
/-- Theorem 13: Every entry lowered to a `MapGet` `Gamma` chain has a scalar key. -/
theorem dynamic_get_gamma_all_scalar (m : ConstMap) (crypto canMiss : Bool)
    (h : decideDynamicGet m crypto canMiss = .lowerGamma) : ∀ p, p ∈ m → isTupleKey p.1 = false := by
  cases crypto
  · cases ht : hasTupleKey m
    · exact all_non_tuple_of_hasTupleKey_false m ht
    · simp [decideDynamicGet, ht] at h
  · simp [decideDynamicGet] at h
/-- info: 'ZedVerify.ConstMapTupleKey.dynamic_get_gamma_all_scalar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.dynamic_get_gamma_all_scalar
/-- Theorem 14: Constant-key folding on compound `ConstKey.tuple` keys after `MapSet` is exact. -/
theorem const_fold_tuple_key_exact (m : ConstMap) (ks : List ScalarKey) (v : Int) :
    mapLookup (mapSetUpdate m (.tuple ks) v) (.tuple ks) = some v ∧
    mapContains (mapSetUpdate m (.tuple ks) v) (.tuple ks) = true := by
  have h := mapSetUpdate_lookup_eq m (.tuple ks) v
  exact ⟨h, by simp [mapContains, h]⟩
/-- info: 'ZedVerify.ConstMapTupleKey.const_fold_tuple_key_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.const_fold_tuple_key_exact
def naivePredTag : ConstKey → Option ScalarKey | .tuple _ => none | .scalar s => some s

/-- Theorem 15 (Negative Control): Distinct tuple keys collide under the `Unit` fallback (`naivePredTag`). -/
theorem neg_unprotected_tuple_key_pred_collides :
    ConstKey.tuple [.int 1, .int 2] ≠ ConstKey.tuple [.int 1, .int 3] ∧
    naivePredTag (.tuple [.int 1, .int 2]) = naivePredTag (.tuple [.int 1, .int 3]) :=
  ⟨by decide, rfl⟩
/-- info: 'ZedVerify.ConstMapTupleKey.neg_unprotected_tuple_key_pred_collides' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.neg_unprotected_tuple_key_pred_collides

-- Part 3: O(1) Contiguous-Range MapContains & Affine MapGet Exactness
def allIntKeysInRange (m : ConstMap) (lo hi : Int) : Prop :=
  ∀ p, p ∈ m → ∃ n : Int, p.1 = .scalar (.int n) ∧ lo ≤ n ∧ n ≤ hi
def allIntAffine (m : ConstMap) (delta : Int) : Prop :=
  ∀ p, p ∈ m → ∃ n : Int, p.1 = .scalar (.int n) ∧ p.2 = n + delta
private theorem mapLookup_some_mem (m : ConstMap) (k : ConstKey) (v : Int)
    (h : mapLookup m k = some v) : (k, v) ∈ m := by
  induction m with
  | nil => simp [mapLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [mapLookup] at h
    by_cases hk : (k' == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      have hkeq : k' = k := beq_iff_eq.mp hk; subst hkeq; subst h; exact List.mem_cons_self ..
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem (k', v') (ih h)
private theorem mapContains_iff_mem_keys (m : ConstMap) (q : ConstKey) :
    mapContains m q = true ↔ q ∈ m.map Prod.fst := by
  induction m with
  | nil => simp [mapContains, mapLookup]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; simp only [mapContains, mapLookup, List.map_cons, List.mem_cons]
    by_cases hk : (k == q) = true
    · have hkeq : k = q := beq_iff_eq.mp hk; subst hkeq; simp
    · have hne : k ≠ q := fun heq => hk (beq_iff_eq.mpr heq)
      simp only [hk, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h => Or.inr (ih.mp h), fun h => h.elim (fun e => absurd e.symm hne) ih.mpr⟩
private theorem ne_of_mem_erase_nodup (xs : List Nat) (a b : Nat)
    (hnd : xs.Nodup) (hm : a ∈ xs.erase b) : a ≠ b := by
  induction xs with
  | nil => simp at hm
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd; simp only [List.erase_cons] at hm
    by_cases hxb : (x == b) = true
    · simp only [hxb, ↓reduceIte] at hm
      have heq : x = b := beq_iff_eq.mp hxb; subst heq; intro hab; subst hab; exact hnd.1 hm
    · simp only [hxb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · intro hab; subst hab; exact hxb (beq_iff_eq.mpr rfl)
      · exact ih hnd.2 hrest
private theorem nat_nodup_len_le (n : Nat) (ys : List Nat)
    (hnd : ys.Nodup) (hlt : ∀ z, z ∈ ys → z < n) : ys.length ≤ n := by
  induction n generalizing ys with
  | zero => cases ys with | nil => simp | cons a _ => exact absurd (hlt a (List.mem_cons_self ..)) (by omega)
  | succ j ih =>
    by_cases hjm : j ∈ ys
    · have := List.length_erase_of_mem hjm
      have := ih (ys.erase j) (hnd.erase j) (fun z hz => by
        have := ne_of_mem_erase_nodup ys z j hnd hz
        have := hlt z (List.mem_of_mem_erase hz); omega)
      omega
    · have := ih ys hnd (fun z hz => by
        have := hlt z hz; have : z ≠ j := fun h => hjm (h ▸ hz); omega)
      omega
private theorem nat_nodup_surj (n : Nat) (xs : List Nat)
    (hnd : xs.Nodup) (hb : ∀ x, x ∈ xs → x < n) (hlen : xs.length = n) : ∀ y, y < n → y ∈ xs := by
  induction n generalizing xs with
  | zero => intro y hy; omega
  | succ m ih =>
    intro y hy
    by_cases hm_in : m ∈ xs
    · by_cases hym : y = m
      · exact hym ▸ hm_in
      · have hlen_er : (xs.erase m).length = m := by have := List.length_erase_of_mem hm_in; omega
        have hb_er : ∀ x, x ∈ xs.erase m → x < m := fun x hx => by
          have := ne_of_mem_erase_nodup xs x m hnd hx
          have := hb x (List.mem_of_mem_erase hx); omega
        exact List.mem_of_mem_erase (ih (xs.erase m) (hnd.erase m) hb_er hlen_er y (by omega))
    · exfalso
      have := nat_nodup_len_le m xs hnd (fun x hx => by
        have := hb x hx; have : x ≠ m := fun h => hm_in (h ▸ hx); omega)
      omega
private theorem nodup_map_inj_on {α β : Type} (f : α → β) (xs : List α)
    (hnd : xs.Nodup) (hinj : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hnd.2 (fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx)
      (List.mem_cons_of_mem a hy))⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    have heq := hinj b a (List.mem_cons_of_mem a hb) (List.mem_cons_self ..) hfab
    subst heq; exact hnd.1 hb

/-- Theorem 16: `O(1)` contiguous-range `MapContains` (`lo ≤ q ∧ q ≤ hi`) is exact on `ConstMap`. -/
theorem contiguous_range_contains_exact (m : ConstMap) (lo hi : Int)
    (hnd : keysNodup m) (hb : allIntKeysInRange m lo hi)
    (hlen : (m.length : Int) = hi - lo + 1) (q : Int) :
    mapContains m (.scalar (.int q)) = decide (lo ≤ q ∧ q ≤ hi) := by
  apply Bool.eq_iff_iff.mpr; rw [mapContains_iff_mem_keys, decide_eq_true_iff]
  constructor
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨p, hpm, hpq⟩
    rcases hb p hpm with ⟨n, hpn, hlo, hhi⟩; rw [hpn] at hpq; cases hpq; exact ⟨hlo, hhi⟩
  · intro ⟨hlo, hhi⟩
    let keys := m.map Prod.fst
    let f : ConstKey → Nat := fun k => match k with | .scalar (.int z) => (z - lo).toNat | _ => 0
    let shifted : List Nat := keys.map f
    have hkeys_int : ∀ k, k ∈ keys → ∃ z : Int, k = .scalar (.int z) ∧ lo ≤ z ∧ z ≤ hi :=
      fun k hk => by rcases List.mem_map.mp hk with ⟨p, hpm, rfl⟩; exact hb p hpm
    have hsh_nd : shifted.Nodup := nodup_map_inj_on f keys hnd fun a b ha hb' hfab => by
      rcases hkeys_int a ha with ⟨za, rfl, hloa, _⟩; rcases hkeys_int b hb' with ⟨zb, rfl, hlob, _⟩
      have : (za - lo).toNat = (zb - lo).toNat := hfab; have : za = zb := by omega
      subst this; rfl
    let n : Nat := (hi - lo + 1).toNat
    have hsh_lt : ∀ x, x ∈ shifted → x < n := fun x hx => by
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      rcases hkeys_int k hk with ⟨z, rfl, hloz, hhiz⟩; dsimp only [f, n]; omega
    have hsh_len : shifted.length = n := by
      have hl : shifted.length = m.length := by simp [shifted, keys]
      dsimp only [n]; omega
    have hq_in := nat_nodup_surj n shifted hsh_nd hsh_lt hsh_len (q - lo).toNat (by dsimp only [n]; omega)
    rcases List.mem_map.mp hq_in with ⟨k, hk, hkeq⟩
    rcases hkeys_int k hk with ⟨z, rfl, hloz, _⟩
    have : z = q := by dsimp only [f] at hkeq; omega
    subst this; exact hk
/-- info: 'ZedVerify.ConstMapTupleKey.contiguous_range_contains_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.contiguous_range_contains_exact
/-- Theorem 17: An all-integer-range map never contains a compound tuple key. -/
theorem contiguous_range_rejects_tuple_key (m : ConstMap) (lo hi : Int)
    (hb : allIntKeysInRange m lo hi) (elems : List ScalarKey) :
    mapContains m (.tuple elems) = false := by
  cases hc : mapContains m (.tuple elems) with
  | false => rfl
  | true =>
    rcases List.mem_map.mp ((mapContains_iff_mem_keys m (.tuple elems)).mp hc) with ⟨p, hpm, hpeq⟩
    rcases hb p hpm with ⟨_, hpn, _, _⟩; rw [hpn] at hpeq; cases hpeq
/-- info: 'ZedVerify.ConstMapTupleKey.contiguous_range_rejects_tuple_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.contiguous_range_rejects_tuple_key
/-- Theorem 18: `O(1)` affine `MapGet` (`q + delta`) is exact on every matching integer key. -/
theorem affine_map_get_exact (m : ConstMap) (delta q v : Int)
    (haff : allIntAffine m delta) (hget : mapLookup m (.scalar (.int q)) = some v) :
    v = q + delta := by
  rcases haff (.scalar (.int q), v) (mapLookup_some_mem m (.scalar (.int q)) v hget) with ⟨_, hn, hv⟩
  cases hn; exact hv
/-- info: 'ZedVerify.ConstMapTupleKey.affine_map_get_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.affine_map_get_exact
/-- Theorem 19: Contiguous-range + affine `MapGet` lowers to `if lo ≤ q ≤ hi then some (q + delta) else none`. -/
theorem contiguous_affine_get_exact (m : ConstMap) (lo hi delta : Int)
    (hnd : keysNodup m) (hb : allIntKeysInRange m lo hi)
    (hlen : (m.length : Int) = hi - lo + 1) (haff : allIntAffine m delta) (q : Int) :
    mapLookup m (.scalar (.int q)) = if lo ≤ q ∧ q ≤ hi then some (q + delta) else none := by
  have hc := contiguous_range_contains_exact m lo hi hnd hb hlen q
  by_cases hq : lo ≤ q ∧ q ≤ hi
  · simp only [hq, and_self, ↓reduceIte]
    have hsome : (mapLookup m (.scalar (.int q))).isSome = true := by simpa [mapContains, hq] using hc
    cases hg : mapLookup m (.scalar (.int q)) with
    | none => simp [hg] at hsome
    | some v => rw [affine_map_get_exact m delta q v haff hg]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hq)]
    have hnone : (mapLookup m (.scalar (.int q))).isSome = false := by simpa [mapContains, hq] using hc
    cases hg : mapLookup m (.scalar (.int q)) with | none => rfl | some v => simp [hg] at hnone
/-- info: 'ZedVerify.ConstMapTupleKey.contiguous_affine_get_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.contiguous_affine_get_exact
/-- Theorem 20 (Negative Control): A gapped integer map disagrees with `lo ≤ q ∧ q ≤ hi` at the gap. -/
theorem neg_gapped_int_range_fails :
    mapContains [(.scalar (.int 0), 10), (.scalar (.int 2), 12)] (.scalar (.int 1)) ≠
      decide ((0 : Int) ≤ 1 ∧ (1 : Int) ≤ 2) := by decide
/-- info: 'ZedVerify.ConstMapTupleKey.neg_gapped_int_range_fails' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.neg_gapped_int_range_fails
/-- Theorem 21 (Negative Control): Non-affine entries admit no single constant offset `delta`. -/
theorem neg_non_affine_fails :
    ¬ ∃ delta : Int, allIntAffine [(.scalar (.int 0), 5), (.scalar (.int 1), 7)] delta := by
  rintro ⟨delta, h⟩
  rcases h (.scalar (.int 0), 5) (by simp) with ⟨_, hn0, hv0⟩
  rcases h (.scalar (.int 1), 7) (by simp) with ⟨_, hn1, hv1⟩
  cases hn0; cases hn1; omega
/-- info: 'ZedVerify.ConstMapTupleKey.neg_non_affine_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.neg_non_affine_fails

-- Part 4: Dead `MapInverse` `NodeRemapInfo` Pruning Consistency (Wave 4 Bug #1)

inductive ZirNodeKind where | constUnit | primMapMake | primMapInverse | primMapSet | other
deriving DecidableEq, Repr
inductive RemapOp where | mapInverse | mapSet | otherOp deriving DecidableEq, Repr
def expectedPrim : RemapOp → ZirNodeKind
  | .mapInverse => .primMapInverse | .mapSet => .primMapSet | .otherOp => .other
structure RemapInfo where
  node : Nat
  op : RemapOp
deriving DecidableEq, Repr
abbrev NodeTable := Nat → Option ZirNodeKind
def remapEntryValid (nodes : NodeTable) (info : RemapInfo) : Prop :=
  nodes info.node = some (expectedPrim info.op)
def remapsWellFormed (nodes : NodeTable) (remaps : List RemapInfo) : Prop :=
  ∀ info, info ∈ remaps → remapEntryValid nodes info
def killNode (nodes : NodeTable) (dead : Nat) : NodeTable :=
  fun id => if id == dead then some .constUnit else nodes id
def pruneRemaps (nodes : NodeTable) (remaps : List RemapInfo) : List RemapInfo :=
  remaps.filter (fun info => nodes info.node == some (expectedPrim info.op))

/-- Theorem 22: `pruneRemaps` unconditionally restores `remapsWellFormed`. -/
theorem pruneRemaps_restores_wellFormed (nodes : NodeTable) (remaps : List RemapInfo) :
    remapsWellFormed nodes (pruneRemaps nodes remaps) := by
  intro info hmem; exact beq_iff_eq.mp (List.mem_filter.mp hmem).2
/-- info: 'ZedVerify.ConstMapTupleKey.pruneRemaps_restores_wellFormed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.pruneRemaps_restores_wellFormed
/-- Theorem 23: Pruning after killing `dead` preserves every valid remap on surviving nodes. -/
theorem pruneRemaps_preserves_live_entries (nodes : NodeTable) (remaps : List RemapInfo)
    (dead : Nat) (info : RemapInfo) (hmem : info ∈ remaps) (hne : info.node ≠ dead)
    (hval : remapEntryValid nodes info) : info ∈ pruneRemaps (killNode nodes dead) remaps := by
  apply List.mem_filter.mpr; refine ⟨hmem, ?_⟩
  have hbeq : (info.node == dead) = false := beq_false_of_ne hne
  simp only [killNode, hbeq, Bool.false_eq_true, ↓reduceIte]; exact beq_iff_eq.mpr hval
/--
info: 'ZedVerify.ConstMapTupleKey.pruneRemaps_preserves_live_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.pruneRemaps_preserves_live_entries
/-- Theorem 24: Every remap attached to a killed `constUnit` node is removed by `pruneRemaps`. -/
theorem pruneRemaps_removes_killed_node (nodes : NodeTable) (remaps : List RemapInfo)
    (dead : Nat) (info : RemapInfo) (heq : info.node = dead) :
    info ∉ pruneRemaps (killNode nodes dead) remaps := by
  rcases info with ⟨node, op⟩; dsimp only at heq; subst heq; intro hmem
  have hval := pruneRemaps_restores_wellFormed (killNode nodes node) remaps ⟨node, op⟩ hmem
  unfold remapEntryValid killNode at hval
  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hval
  cases op <;> simp [expectedPrim] at hval
/-- info: 'ZedVerify.ConstMapTupleKey.pruneRemaps_removes_killed_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.pruneRemaps_removes_killed_node
/-- Theorem 25: `pruneRemaps` is idempotent. -/
theorem pruneRemaps_idempotent (nodes : NodeTable) (remaps : List RemapInfo) :
    pruneRemaps nodes (pruneRemaps nodes remaps) = pruneRemaps nodes remaps := by
  unfold pruneRemaps
  induction remaps with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter]
    cases hp : (nodes x.node == some (expectedPrim x.op)) <;> simp [List.filter, hp, ih]
/-- info: 'ZedVerify.ConstMapTupleKey.pruneRemaps_idempotent' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.pruneRemaps_idempotent
/-- Theorem 26 (Negative Control — Wave 4 Bug #1): Killing a dead `MapInverse` node without
    pruning `module.remaps` violates `remapsWellFormed`. -/
theorem neg_unpruned_dead_map_inverse_violates_wf :
    let nodes : NodeTable := fun id => if id == 7 then some .primMapInverse else none
    let remaps : List RemapInfo := [⟨7, .mapInverse⟩]
    remapsWellFormed nodes remaps ∧ ¬ remapsWellFormed (killNode nodes 7) remaps := by
  constructor
  · intro info hmem; simp only [List.mem_singleton] at hmem; subst hmem; rfl
  · intro hwf; have h7 := hwf ⟨7, .mapInverse⟩ (by simp)
    simp [remapEntryValid, killNode, expectedPrim] at h7
/--
info: 'ZedVerify.ConstMapTupleKey.neg_unpruned_dead_map_inverse_violates_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.ConstMapTupleKey.neg_unpruned_dead_map_inverse_violates_wf

end ZedVerify.ConstMapTupleKey
