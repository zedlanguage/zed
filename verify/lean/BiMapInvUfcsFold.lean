/-
  BiMap<K, V> Inverse Involution, UFCS Precedence & Constant Lookup Folding
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 13.
-/
namespace ZedVerify.BiMapInvUfcsFold

abbrev BiMapPairs := List (Nat × Nat)

def bimapInv (m : BiMapPairs) : BiMapPairs :=
  m.map (fun p => (p.2, p.1))

def bimapGet : BiMapPairs → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else bimapGet rest q

def keysNodup (m : BiMapPairs) : Prop :=
  (m.map Prod.fst).Nodup

def valsNodup (m : BiMapPairs) : Prop :=
  (m.map Prod.snd).Nodup

inductive MemberTarget where
  | builtinInv
  | ufcsFn
deriving DecidableEq, Repr

def resolveDotMember (isBiMap : Bool) (memberName : String) (hasUfcs : Bool) : MemberTarget :=
  if isBiMap && memberName == "inv" then .builtinInv
  else if hasUfcs then .ufcsFn
  else .builtinInv

def constFoldLookup (m : BiMapPairs) (k : Nat) : Option Nat :=
  bimapGet m k

/-- Theorem 1: `bimapInv` is an exact involution (`m.inv.inv = m`). -/
theorem bimap_inv_involution (m : BiMapPairs) :
    bimapInv (bimapInv m) = m := by
  induction m with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp [bimapInv] at ih ⊢
    exact ih

/--
info: 'ZedVerify.BiMapInvUfcsFold.bimap_inv_involution' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.bimap_inv_involution

/-- Theorem 2: `bimapInv` preserves the exact pair count. -/
theorem bimap_inv_length (m : BiMapPairs) :
    (bimapInv m).length = m.length := by
  simp [bimapInv]

/--
info: 'ZedVerify.BiMapInvUfcsFold.bimap_inv_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.bimap_inv_length

/-- Theorem 3: `bimapInv` swaps keys and values (`(bimapInv m).map fst = m.map snd`). -/
theorem bimap_inv_keys_eq_vals (m : BiMapPairs) :
    (bimapInv m).map Prod.fst = m.map Prod.snd := by
  induction m with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp [bimapInv]

/--
info: 'ZedVerify.BiMapInvUfcsFold.bimap_inv_keys_eq_vals' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.bimap_inv_keys_eq_vals

/-- Theorem 4: For any bijective pair `(k, v)` with distinct values, `m.inv[v] = some k`. -/
theorem bimap_inv_get_of_mem (m : BiMapPairs) (k v : Nat)
    (hnd : valsNodup m) (hmem : (k, v) ∈ m) :
    bimapGet (bimapInv m) v = some k := by
  induction m with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [valsNodup, List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotin, htl⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmemtl
    · injection heq with hk hv
      subst hk; subst hv
      simp [bimapInv, bimapGet]
    · have hne : v0 ≠ v := by
        intro hv
        subst hv
        exact hnotin (List.mem_map.mpr ⟨(k, v0), hmemtl, rfl⟩)
      have hf : (v0 == v) = false := beq_eq_false_iff_ne.mpr hne
      simp [bimapInv, bimapGet, hf]
      exact ih htl hmemtl

/--
info: 'ZedVerify.BiMapInvUfcsFold.bimap_inv_get_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.bimap_inv_get_of_mem

/-- Theorem 5: If `bimapGet m k = some v`, then `(k, v) ∈ m`. -/
theorem bimap_get_mem (m : BiMapPairs) (k v : Nat) (h : bimapGet m k = some v) :
    (k, v) ∈ m := by
  induction m with
  | nil => simp [bimapGet] at h
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [bimapGet] at h
    by_cases heq : k0 = k
    · subst heq
      simp at h
      subst h
      exact List.mem_cons_self
    · have hf : (k0 == k) = false := beq_eq_false_iff_ne.mpr heq
      simp [hf] at h
      exact List.mem_cons_of_mem _ (ih h)

/--
info: 'ZedVerify.BiMapInvUfcsFold.bimap_get_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.bimap_get_mem

/-- Theorem 6: Bijective forward-then-inverse roundtrip (`m.inv[m[k]] = some k`). -/
theorem bimap_roundtrip_fwd_inv (m : BiMapPairs) (k v : Nat)
    (hnd : valsNodup m) (hget : bimapGet m k = some v) :
    bimapGet (bimapInv m) v = some k :=
  bimap_inv_get_of_mem m k v hnd (bimap_get_mem m k v hget)

/--
info: 'ZedVerify.BiMapInvUfcsFold.bimap_roundtrip_fwd_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.bimap_roundtrip_fwd_inv

/-- Theorem 7: Bijective inverse-then-forward roundtrip (`m[m.inv[v]] = some v`). -/
theorem bimap_roundtrip_inv_fwd (m : BiMapPairs) (k v : Nat)
    (hnd : keysNodup m) (hget : bimapGet (bimapInv m) v = some k) :
    bimapGet m k = some v := by
  have hval : valsNodup (bimapInv m) := by
    unfold valsNodup
    have hswap : (bimapInv m).map Prod.snd = m.map Prod.fst := by
      induction m with
      | nil => rfl
      | cons p ps ih => rcases p with ⟨a, b⟩; simp [bimapInv]
    rw [hswap]
    exact hnd
  have hback := bimap_roundtrip_fwd_inv (bimapInv m) v k hval hget
  rw [bimap_inv_involution] at hback
  exact hback

/--
info: 'ZedVerify.BiMapInvUfcsFold.bimap_roundtrip_inv_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.bimap_roundtrip_inv_fwd

/-- Theorem 8: Built-in `.inv` on `BiMap` always takes precedence over UFCS shadowing. -/
theorem builtin_inv_precedence_over_ufcs (hasUfcs : Bool) :
    resolveDotMember true "inv" hasUfcs = .builtinInv := by
  cases hasUfcs <;> rfl

/--
info: 'ZedVerify.BiMapInvUfcsFold.builtin_inv_precedence_over_ufcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.builtin_inv_precedence_over_ufcs

/-- Theorem 9: Compile-time constant lookup fold equals runtime `bimapGet`. -/
theorem const_fold_lookup_equiv (m : BiMapPairs) (k : Nat) :
    constFoldLookup m k = bimapGet m k := by
  rfl

/--
info: 'ZedVerify.BiMapInvUfcsFold.const_fold_lookup_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.const_fold_lookup_equiv

/-- Theorem 10: Constant lookup on `m.inv` equals runtime inverse lookup. -/
theorem const_fold_inv_lookup_equiv (m : BiMapPairs) (v : Nat) :
    constFoldLookup (bimapInv m) v = bimapGet (bimapInv m) v := by
  rfl

/--
info: 'ZedVerify.BiMapInvUfcsFold.const_fold_inv_lookup_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.const_fold_inv_lookup_equiv

/-- Theorem 11 (Negative Control 1): Duplicate values break `m.inv[m[k]] = some k`. -/
theorem neg_dup_val_breaks_roundtrip :
    let m : BiMapPairs := [(1, 10), (2, 10)]
    bimapGet m 2 = some 10 ∧ bimapGet (bimapInv m) 10 ≠ some 2 := by
  decide

/--
info: 'ZedVerify.BiMapInvUfcsFold.neg_dup_val_breaks_roundtrip' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.neg_dup_val_breaks_roundtrip

/-- Theorem 12 (Negative Control 2): Non-BiMap receiver falls through to UFCS `inv`. -/
theorem neg_non_bimap_uses_ufcs :
    resolveDotMember false "inv" true = .ufcsFn := by
  decide

/--
info: 'ZedVerify.BiMapInvUfcsFold.neg_non_bimap_uses_ufcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.BiMapInvUfcsFold.neg_non_bimap_uses_ufcs

end ZedVerify.BiMapInvUfcsFold
