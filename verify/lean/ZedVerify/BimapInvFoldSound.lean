/-
  Wave 14 (#143): BiMap .inv Double-Inverse Involution, Total Constant-Map
  Lookup Folding, and UFCS Precedence Soundness.
  Zero-trust Lean 4 formalization: complete kernel-checked proofs.
-/

namespace ZedVerify.BimapInvFoldSound

abbrev BiEntry := Nat × Nat
abbrev BiMap := List BiEntry

def swapPair (p : BiEntry) : BiEntry := (p.2, p.1)

def bimapInv (m : BiMap) : BiMap := m.map swapPair

def bimapGet (m : BiMap) (k : Nat) : Option Nat :=
  match m with
  | [] => none
  | (k', v') :: rest => if k = k' then some v' else bimapGet rest k

def bimapKeys (m : BiMap) : List Nat := m.map Prod.fst
def bimapVals (m : BiMap) : List Nat := m.map Prod.snd

def distinctList : List Nat → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && distinctList xs

def isValidBiMap (m : BiMap) : Bool :=
  distinctList (bimapKeys m) && distinctList (bimapVals m)

/-- Constant-map total lookup fold when key is statically present. -/
def constFoldGet (m : BiMap) (k : Nat) (fallback : Nat) : Nat :=
  match bimapGet m k with
  | some v => v
  | none => fallback

inductive MemberTarget where
  | builtinInv
  | ufcsCall (fnId : Nat)
  deriving Repr, DecidableEq

/-- Member resolution prioritizes builtin `.inv` on BiMap over UFCS functions. -/
def resolveBiMapMember (isInvField : Bool) (ufcsCandidate : Option Nat) :
    Option MemberTarget :=
  if isInvField then some .builtinInv
  else match ufcsCandidate with
    | some fid => some (.ufcsCall fid)
    | none => none

theorem swap_pair_involutive (p : BiEntry) :
    swapPair (swapPair p) = p := by
  cases p
  rfl

theorem bimap_inv_involution (m : BiMap) :
    bimapInv (bimapInv m) = m := by
  induction m with
  | nil => rfl
  | cons p tl ih =>
      cases p
      simp [bimapInv, swapPair] at ih ⊢
      exact ih

theorem bimap_inv_length (m : BiMap) :
    (bimapInv m).length = m.length := by
  simp [bimapInv]

theorem bimap_inv_keys_eq_vals (m : BiMap) :
    bimapKeys (bimapInv m) = bimapVals m := by
  induction m with
  | nil => rfl
  | cons p tl ih =>
      cases p
      simp [bimapInv, bimapKeys, bimapVals, swapPair]

theorem bimap_inv_vals_eq_keys (m : BiMap) :
    bimapVals (bimapInv m) = bimapKeys m := by
  induction m with
  | nil => rfl
  | cons p tl ih =>
      cases p
      simp [bimapInv, bimapKeys, bimapVals, swapPair]

theorem bimap_inv_preserves_valid (m : BiMap) :
    isValidBiMap (bimapInv m) = isValidBiMap m := by
  unfold isValidBiMap
  rw [bimap_inv_keys_eq_vals, bimap_inv_vals_eq_keys]
  exact Bool.and_comm _ _

theorem bimap_inv_get_head (k v : Nat) (tl : BiMap) :
    bimapGet (bimapInv ((k, v) :: tl)) v = some k := by
  simp [bimapInv, swapPair, bimapGet]

theorem bimap_const_fold_hit (m : BiMap) (k v fb : Nat)
    (h : bimapGet m k = some v) :
    constFoldGet m k fb = v := by
  simp [constFoldGet, h]

theorem bimap_const_fold_miss (m : BiMap) (k fb : Nat)
    (h : bimapGet m k = none) :
    constFoldGet m k fb = fb := by
  simp [constFoldGet, h]

theorem bimap_ufcs_inv_precedence (ufcs : Option Nat) :
    resolveBiMapMember true ufcs = some .builtinInv := by
  rfl

/-- Negative control 1: Non-inv field falls back to UFCS instead of builtinInv. -/
theorem neg_non_inv_uses_ufcs :
    resolveBiMapMember false (some 42) ≠ some .builtinInv := by
  decide

/-- Negative control 2: Duplicate values break BiMap validity even with unique keys. -/
theorem neg_dup_values_invalid_bimap :
    isValidBiMap [(1, 10), (2, 10)] = false := by
  decide

/-- info: 'ZedVerify.BimapInvFoldSound.swap_pair_involutive' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.swap_pair_involutive

/-- info: 'ZedVerify.BimapInvFoldSound.bimap_inv_involution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.bimap_inv_involution

/-- info: 'ZedVerify.BimapInvFoldSound.bimap_inv_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.bimap_inv_length

/-- info: 'ZedVerify.BimapInvFoldSound.bimap_inv_keys_eq_vals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.bimap_inv_keys_eq_vals

/-- info: 'ZedVerify.BimapInvFoldSound.bimap_inv_vals_eq_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.bimap_inv_vals_eq_keys

/-- info: 'ZedVerify.BimapInvFoldSound.bimap_inv_preserves_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.bimap_inv_preserves_valid

/-- info: 'ZedVerify.BimapInvFoldSound.bimap_inv_get_head' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.bimap_inv_get_head

/-- info: 'ZedVerify.BimapInvFoldSound.bimap_const_fold_hit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.bimap_const_fold_hit

/-- info: 'ZedVerify.BimapInvFoldSound.bimap_const_fold_miss' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.bimap_const_fold_miss

/-- info: 'ZedVerify.BimapInvFoldSound.bimap_ufcs_inv_precedence' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.bimap_ufcs_inv_precedence

/-- info: 'ZedVerify.BimapInvFoldSound.neg_non_inv_uses_ufcs' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.neg_non_inv_uses_ufcs

/-- info: 'ZedVerify.BimapInvFoldSound.neg_dup_values_invalid_bimap' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BimapInvFoldSound.neg_dup_values_invalid_bimap

end ZedVerify.BimapInvFoldSound
