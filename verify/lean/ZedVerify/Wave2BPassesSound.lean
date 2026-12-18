/-
  Wave 20A: Wave 2B Optimizer Passes Zero-Trust Soundness Proofs
  (`GammaConstFold`, `UnionTagSroa`, `MapQueryFuse`, `StringBuilderFuse`, `DeadArgElim`, `FastDivConst`)
  Zero-trust Lean 4 proofs for ZedPL/zedc.
-/
namespace ZedVerify.W2B

/-! ## 1. GammaConstFold -/
inductive Scrutinee where
  | constBool (b : Bool)
  | dynBool (b : Bool)
  | impure (b : Bool) (eff : Nat)
deriving DecidableEq, Repr

def Scrutinee.pureConst : Scrutinee → Option Bool
  | .constBool b => some b
  | _ => none

def evalGamma (s : Scrutinee) (t e : Int) : Int × Nat :=
  match s with
  | .constBool b | .dynBool b => (if b then t else e, 0)
  | .impure b eff => (if b then t else e, eff)

def foldGamma (s : Scrutinee) (t e : Int) : Option Int :=
  match s.pureConst with
  | some true => some t
  | some false => some e
  | none => none

/-- Theorem 1: `GammaConstFold` on `true` selects the then-arm with zero side effects. -/
theorem gamma_const_fold_true_sound (t e : Int) :
    foldGamma (.constBool true) t e = some t ∧ evalGamma (.constBool true) t e = (t, 0) :=
  ⟨rfl, rfl⟩
/--
info: 'ZedVerify.W2B.gamma_const_fold_true_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.gamma_const_fold_true_sound

/-- Theorem 2: `GammaConstFold` on `false` selects the else-arm with zero side effects. -/
theorem gamma_const_fold_false_sound (t e : Int) :
    foldGamma (.constBool false) t e = some e ∧ evalGamma (.constBool false) t e = (e, 0) :=
  ⟨rfl, rfl⟩
/--
info: 'ZedVerify.W2B.gamma_const_fold_false_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.gamma_const_fold_false_sound

/-- Theorem 3: Whenever `foldGamma` succeeds, it preserves exact branch semantics and purity. -/
theorem gamma_const_fold_sound (s : Scrutinee) (t e r : Int) (h : foldGamma s t e = some r) :
    evalGamma s t e = (r, 0) := by
  cases s with
  | constBool b => cases b <;> simp_all [foldGamma, Scrutinee.pureConst, evalGamma]
  | dynBool _ => simp [foldGamma, Scrutinee.pureConst] at h
  | impure _ _ => simp [foldGamma, Scrutinee.pureConst] at h
/--
info: 'ZedVerify.W2B.gamma_const_fold_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.gamma_const_fold_sound

/-- Theorem 4 (Negative Control 1): `GammaConstFold` fails closed on non-constant scrutinees. -/
theorem neg_gamma_dyn_scrutinee_rejected (b : Bool) (t e : Int) :
    foldGamma (.dynBool b) t e = none := rfl
/--
info: 'ZedVerify.W2B.neg_gamma_dyn_scrutinee_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_gamma_dyn_scrutinee_rejected

/-- Theorem 5 (Negative Control 2): `GammaConstFold` fails closed on impure scrutinees. -/
theorem neg_gamma_impure_scrutinee_rejected (b : Bool) (eff : Nat) (t e : Int) (he : eff > 0) :
    foldGamma (.impure b eff) t e = none ∧ (evalGamma (.impure b eff) t e).2 ≠ 0 := by
  exact ⟨rfl, by simp [evalGamma]; omega⟩
/--
info: 'ZedVerify.W2B.neg_gamma_impure_scrutinee_rejected' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_gamma_impure_scrutinee_rejected

/-! ## 2. UnionTagSroa -/
structure TaggedVal where
  tag : Nat
  payload : Int
deriving DecidableEq, Repr

structure UnionSite where
  knownTag : Option Nat
  escapes : Bool
deriving DecidableEq, Repr

def canSroa (u : UnionSite) : Bool := u.knownTag.isSome && !u.escapes

def sroaUnbox (u : UnionSite) (tv : TaggedVal) : Option Int :=
  if canSroa u && u.knownTag == some tv.tag then some tv.payload else none

def evalUnionMatch (expectedTag : Nat) (tv : TaggedVal) (fb : Int) : Int :=
  if tv.tag == expectedTag then tv.payload else fb

/-- Theorem 6: `UnionTagSroa` unboxes the exact payload for non-escaping known-tag unions. -/
theorem union_sroa_payload (u : UnionSite) (tv : TaggedVal) (k : Nat)
    (hc : canSroa u = true) (hk : u.knownTag = some k) (ht : tv.tag = k) :
    sroaUnbox u tv = some tv.payload := by
  simp [sroaUnbox, hc, hk, ht]
/--
info: 'ZedVerify.W2B.union_sroa_payload' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.union_sroa_payload

/-- Theorem 7: Successful `UnionTagSroa` unboxing agrees identically with tagged union matching. -/
theorem union_sroa_match_sound (u : UnionSite) (tv : TaggedVal) (k : Nat) (v fb : Int)
    (hs : sroaUnbox u tv = some v) (hk : u.knownTag = some k) :
    evalUnionMatch k tv fb = v := by
  unfold sroaUnbox at hs
  split at hs
  · rename_i hcond; simp [hk] at hcond; injection hs with hv; simp [evalUnionMatch, hcond.2, hv]
  · cases hs
/--
info: 'ZedVerify.W2B.union_sroa_match_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.union_sroa_match_sound

/-- Theorem 8: Successful `UnionTagSroa` implies non-escape and exact payload equality. -/
theorem union_sroa_no_escape (u : UnionSite) (tv : TaggedVal) (v : Int)
    (hs : sroaUnbox u tv = some v) : u.escapes = false ∧ v = tv.payload := by
  unfold sroaUnbox at hs
  split at hs
  · rename_i hcond; injection hs with hv; simp [canSroa] at hcond; exact ⟨hcond.1.2, hv.symm⟩
  · cases hs
/--
info: 'ZedVerify.W2B.union_sroa_no_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.union_sroa_no_escape

/-- Theorem 9 (Negative Control 3): `UnionTagSroa` fails closed on escaping union handles. -/
theorem neg_union_sroa_escaping_rejected (u : UnionSite) (tv : TaggedVal) (he : u.escapes = true) :
    sroaUnbox u tv = none := by simp [sroaUnbox, canSroa, he]
/--
info: 'ZedVerify.W2B.neg_union_sroa_escaping_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_union_sroa_escaping_rejected

/-- Theorem 10 (Negative Control 4): `UnionTagSroa` fails closed when the variant tag is unknown. -/
theorem neg_union_sroa_unknown_tag_rejected (u : UnionSite) (tv : TaggedVal)
    (hu : u.knownTag = none) : sroaUnbox u tv = none := by simp [sroaUnbox, canSroa, hu]
/--
info: 'ZedVerify.W2B.neg_union_sroa_unknown_tag_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_union_sroa_unknown_tag_rejected

/-! ## 3. MapQueryFuse -/
abbrev KVMap := List (Int × Int)

def kvGet : KVMap → Int → Option Int
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else kvGet rest k

def kvHas (m : KVMap) (k : Int) : Bool := (kvGet m k).isSome
def kvSet (m : KVMap) (k v : Int) : KVMap := (k, v) :: m
def unfusedHasGet (m : KVMap) (k fb : Int) : Int := if kvHas m k then (kvGet m k).getD fb else fb
def fusedGetD (m : KVMap) (k fb : Int) : Int := (kvGet m k).getD fb
def canFuseMapQuery (aliased : Bool) : Bool := !aliased
def fusedHasGetUpdate (m : KVMap) (k : Int) (f : Int → Int) (fb : Int) : KVMap :=
  kvSet m k (f (fusedGetD m k fb))

/-- Theorem 11: Fusing sequential `has(k)` + `get(k)` into a single lookup preserves exact value. -/
theorem map_fuse_has_get (m : KVMap) (k fb : Int) :
    fusedGetD m k fb = unfusedHasGet m k fb := by
  unfold fusedGetD unfusedHasGet kvHas; cases kvGet m k <;> rfl
/--
info: 'ZedVerify.W2B.map_fuse_has_get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.map_fuse_has_get

/-- Theorem 12: Fused `has`/`get`/update stores `f` applied to the exact unfused lookup result. -/
theorem map_fuse_update_get (m : KVMap) (k fb : Int) (f : Int → Int) :
    kvGet (fusedHasGetUpdate m k f fb) k = some (f (unfusedHasGet m k fb)) := by
  simp [fusedHasGetUpdate, kvSet, kvGet, map_fuse_has_get]
/--
info: 'ZedVerify.W2B.map_fuse_update_get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.map_fuse_update_get

/-- Theorem 13: Fused `has`/`get`/update on key `k` leaves every other key `k' ≠ k` untouched. -/
theorem map_fuse_other_keys (m : KVMap) (k k' fb : Int) (f : Int → Int)
    (hne : k ≠ k') : kvGet (fusedHasGetUpdate m k f fb) k' = kvGet m k' := by
  simp [fusedHasGetUpdate, kvSet, kvGet, beq_iff_eq, hne]
/--
info: 'ZedVerify.W2B.map_fuse_other_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.map_fuse_other_keys

/-- Theorem 14 (Negative Control 5): `MapQueryFuse` fails closed when aliasing mutation is possible. -/
theorem neg_map_query_fuse_aliasing_rejected : canFuseMapQuery true = false := rfl
/--
info: 'ZedVerify.W2B.neg_map_query_fuse_aliasing_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_map_query_fuse_aliasing_rejected

/-- Theorem 15 (Negative Control 6): An intervening aliasing write invalidates a cached `get`. -/
theorem neg_map_alias_breaks :
    kvGet (kvSet [(1, 10)] 1 99) 1 ≠ kvGet [(1, 10)] 1 := by decide
/--
info: 'ZedVerify.W2B.neg_map_alias_breaks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_map_alias_breaks

/-! ## 4. StringBuilderFuse -/
def leftAppend (chunks : List (List Nat)) : List Nat := chunks.foldl (· ++ ·) []

def sumLen : List (List Nat) → Nat
  | [] => 0
  | c :: cs => c.length + sumLen cs

def fuseChunks (maxLen : Nat) (chunks : List (List Nat)) : Option (List Nat) :=
  if sumLen chunks ≤ maxLen then some chunks.flatten else none

private theorem foldl_append_eq (acc : List Nat) (chunks : List (List Nat)) :
    chunks.foldl (· ++ ·) acc = acc ++ chunks.flatten := by
  induction chunks generalizing acc with
  | nil => simp
  | cons c cs ih => simp [List.foldl, ih, List.append_assoc]

/-- Theorem 16: Left-associated string append equals single-buffer flattened concatenation. -/
theorem string_builder_left_append_eq_flatten (chunks : List (List Nat)) :
    leftAppend chunks = chunks.flatten := by simpa [leftAppend] using foldl_append_eq [] chunks
/--
info: 'ZedVerify.W2B.string_builder_left_append_eq_flatten' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.string_builder_left_append_eq_flatten

/-- Theorem 17: Precomputed `sumLen` equals the exact length of left-associated concatenation. -/
theorem string_builder_sum_len_exact (chunks : List (List Nat)) :
    (leftAppend chunks).length = sumLen chunks := by
  rw [string_builder_left_append_eq_flatten]
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [sumLen, List.flatten, ih]
/--
info: 'ZedVerify.W2B.string_builder_sum_len_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.string_builder_sum_len_exact

/-- Theorem 18: Within `maxLen`, `StringBuilderFuse` yields the exact left-associated string. -/
theorem string_builder_fuse_sound (maxLen : Nat) (chunks : List (List Nat))
    (h : sumLen chunks ≤ maxLen) : fuseChunks maxLen chunks = some (leftAppend chunks) := by
  simp [fuseChunks, h, string_builder_left_append_eq_flatten]
/--
info: 'ZedVerify.W2B.string_builder_fuse_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.string_builder_fuse_sound

/-- Theorem 19 (Negative Control 7): `StringBuilderFuse` fails closed on buffer length overflow. -/
theorem neg_string_builder_overflow_rejected (maxLen : Nat) (chunks : List (List Nat))
    (hov : maxLen < sumLen chunks) : fuseChunks maxLen chunks = none := by
  simp [fuseChunks, Nat.not_le.mpr hov]
/--
info: 'ZedVerify.W2B.neg_string_builder_overflow_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_string_builder_overflow_rejected

/-- Theorem 20 (Negative Control 8): Concrete overflow witness (`2 + 2 > 3`) fails closed. -/
theorem neg_string_builder_overflow_witness : fuseChunks 3 [[1, 2], [3, 4]] = none := by decide
/--
info: 'ZedVerify.W2B.neg_string_builder_overflow_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_string_builder_overflow_witness

/-! ## 5. DeadArgElim -/
structure ArgInfo where
  used : Bool
  pure : Bool
  escapes : Bool
deriving DecidableEq, Repr

structure CallEval where
  ret : Int
  eff : Nat
deriving DecidableEq, Repr

def canDropArg (a : ArgInfo) : Bool := !a.used && a.pure && !a.escapes
def evalCallWithArg (body : Int → Int) (liveArg deadVal : Int) (argEff : Nat)
    (used : Bool) : CallEval := ⟨if used then body deadVal else body liveArg, argEff⟩
def evalCallDropped (body : Int → Int) (liveArg : Int) : CallEval := ⟨body liveArg, 0⟩

/-- Theorem 21: Dropping an unused pure non-escaping argument preserves exact call semantics. -/
theorem dead_arg_elim_sound (a : ArgInfo) (body : Int → Int) (liveArg deadVal : Int)
    (hc : canDropArg a = true) :
    evalCallWithArg body liveArg deadVal 0 a.used = evalCallDropped body liveArg := by
  cases a with | mk u p e => cases u <;> simp [canDropArg, evalCallWithArg, evalCallDropped] at hc ⊢
/--
info: 'ZedVerify.W2B.dead_arg_elim_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.dead_arg_elim_sound

/-- Theorem 22: Call result is completely independent of any dropped pure dead argument value. -/
theorem dead_arg_elim_independent_of_val (a : ArgInfo) (body : Int → Int) (liveArg v1 v2 : Int)
    (hc : canDropArg a = true) :
    evalCallWithArg body liveArg v1 0 a.used = evalCallWithArg body liveArg v2 0 a.used := by
  rw [dead_arg_elim_sound a body liveArg v1 hc, dead_arg_elim_sound a body liveArg v2 hc]
/--
info: 'ZedVerify.W2B.dead_arg_elim_independent_of_val' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.dead_arg_elim_independent_of_val

/-- Theorem 23: `canDropArg` strictly implies unused, pure, and non-escaping. -/
theorem dead_arg_elim_preserves_purity (a : ArgInfo) (hc : canDropArg a = true) :
    a.used = false ∧ a.pure = true ∧ a.escapes = false := by
  cases a with | mk u p e => cases u <;> cases p <;> cases e <;> simp_all [canDropArg]
/--
info: 'ZedVerify.W2B.dead_arg_elim_preserves_purity' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.dead_arg_elim_preserves_purity

/-- Theorem 24 (Negative Control 9): `DeadArgElim` fails closed on arguments with effects. -/
theorem neg_dead_arg_impure_rejected (a : ArgInfo) (hp : a.pure = false) :
    canDropArg a = false := by simp [canDropArg, hp]
/--
info: 'ZedVerify.W2B.neg_dead_arg_impure_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_dead_arg_impure_rejected

/-- Theorem 25 (Negative Control 10): `DeadArgElim` fails closed on escaping arguments. -/
theorem neg_dead_arg_escaping_rejected (a : ArgInfo) (he : a.escapes = true) :
    canDropArg a = false := by simp [canDropArg, he]
/--
info: 'ZedVerify.W2B.neg_dead_arg_escaping_rejected' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_dead_arg_escaping_rejected

/-! ## 6. FastDivConst (Granlund-Montgomery Magic Multiplier) -/
def gmDiv (x m s : Nat) : Nat := (x * m) / 2 ^ s
def gmMod (x d m s : Nat) : Nat := x - gmDiv x m s * d
def gmValid (d m s bound : Nat) : Prop :=
  0 < d ∧ 2 ^ s ≤ d * m ∧ bound * (d * m - 2 ^ s) < 2 ^ s
def fastDivChecked (d m s x : Nat) : Option Nat := if d == 0 then none else some (gmDiv x m s)

/-- Theorem 26: Granlund-Montgomery magic-multiplier division equals exact Euclidean `x / d`
    for every `x ≤ bound` under `gmValid d m s bound`. -/
theorem fast_div_gm_nat (d m s bound x : Nat)
    (hv : gmValid d m s bound) (hx : x ≤ bound) : gmDiv x m s = x / d := by
  rcases hv with ⟨hd, hlo, hhi⟩
  have hpow : 0 < 2 ^ s := Nat.pow_pos (by decide : 0 < 2)
  let q := x / d
  let r := x % d
  have hdiv : d * q + r = x := Nat.div_add_mod x d
  have hrem : r < d := Nat.mod_lt x hd
  have hge : q * 2 ^ s ≤ x * m := by
    calc q * 2 ^ s ≤ q * (d * m) := Nat.mul_le_mul_left q hlo
      _ = (d * q) * m := by rw [← Nat.mul_assoc, Nat.mul_comm q d]
      _ ≤ (d * q + r) * m := Nat.mul_le_mul_right m (Nat.le_add_right _ _)
      _ = x * m := by rw [hdiv]
  have herr : x * (d * m - 2 ^ s) < 2 ^ s :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) hhi
  have hsplit : x * (d * m) = x * 2 ^ s + x * (d * m - 2 ^ s) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hlo]
  have hstep : d * (x * m) < d * ((q + 1) * 2 ^ s) := by
    have hx1 : x + 1 ≤ d * (q + 1) := by rw [Nat.mul_add, Nat.mul_one, ← hdiv]; omega
    calc d * (x * m) = x * (d * m) := by rw [← Nat.mul_assoc, Nat.mul_comm d x, Nat.mul_assoc]
      _ = x * 2 ^ s + x * (d * m - 2 ^ s) := hsplit
      _ < x * 2 ^ s + 2 ^ s := Nat.add_lt_add_left herr _
      _ = (x + 1) * 2 ^ s := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (d * (q + 1)) * 2 ^ s := Nat.mul_le_mul_right _ hx1
      _ = d * ((q + 1) * 2 ^ s) := Nat.mul_assoc _ _ _
  have hlt : x * m < (q + 1) * 2 ^ s := Nat.lt_of_mul_lt_mul_left hstep
  have h1 : q ≤ (x * m) / 2 ^ s := (Nat.le_div_iff_mul_le hpow).mpr hge
  have h2 : (x * m) / 2 ^ s < q + 1 := (Nat.div_lt_iff_lt_mul hpow).mpr hlt
  exact Nat.le_antisymm (Nat.le_of_lt_succ h2) h1
/--
info: 'ZedVerify.W2B.fast_div_gm_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.fast_div_gm_nat

/-- Theorem 27: Granlund-Montgomery remainder `x - gmDiv x m s * d` equals exact `x % d`. -/
theorem fast_div_gm_mod (d m s bound x : Nat)
    (hv : gmValid d m s bound) (hx : x ≤ bound) : gmMod x d m s = x % d := by
  unfold gmMod; rw [fast_div_gm_nat d m s bound x hv hx, Nat.mul_comm]
  have h := Nat.div_add_mod x d; omega
/--
info: 'ZedVerify.W2B.fast_div_gm_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.fast_div_gm_mod

/-- Theorem 28: Power-of-two specialization (`m = 1`) lowers directly to logical right shift. -/
theorem fast_div_gm_pow2_exact (k x : Nat) : gmDiv x 1 k = x / 2 ^ k := by simp [gmDiv]
/--
info: 'ZedVerify.W2B.fast_div_gm_pow2_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.fast_div_gm_pow2_exact

/-- Theorem 29: Non-negative signed `Int.tdiv` matches `gmDiv` across `[0, bound]`. -/
theorem fast_div_gm_tdiv (d m s bound x : Nat)
    (hv : gmValid d m s bound) (hx : x ≤ bound) :
    (gmDiv x m s : Int) = Int.tdiv (x : Int) (d : Int) := by
  rw [fast_div_gm_nat d m s bound x hv hx]; rfl
/--
info: 'ZedVerify.W2B.fast_div_gm_tdiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.fast_div_gm_tdiv

/-- Theorem 30: Negative signed `Int.tdiv` matches sign-negated `gmDiv` across `[-bound, 0]`. -/
theorem fast_div_gm_neg_tdiv (d m s bound x : Nat)
    (hv : gmValid d m s bound) (hx : x ≤ bound) :
    -(gmDiv x m s : Int) = Int.tdiv (-(x : Int)) (d : Int) := by
  rw [fast_div_gm_nat d m s bound x hv hx, Int.neg_tdiv]; rfl
/--
info: 'ZedVerify.W2B.fast_div_gm_neg_tdiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W2B.fast_div_gm_neg_tdiv

/-- Theorem 31 (Negative Control 11): `FastDivConst` fails closed on `d = 0`. -/
theorem neg_fast_div_zero_divisor_rejected (m s x : Nat) : fastDivChecked 0 m s x = none := rfl
/--
info: 'ZedVerify.W2B.neg_fast_div_zero_divisor_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_fast_div_zero_divisor_rejected

/-- Theorem 32 (Negative Control 12): Zero divisor can never satisfy `gmValid`. -/
theorem neg_fast_div_zero_invalid (m s bound : Nat) : ¬ gmValid 0 m s bound := by
  intro hv; exact Nat.lt_irrefl 0 hv.1
/--
info: 'ZedVerify.W2B.neg_fast_div_zero_invalid' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_fast_div_zero_invalid

/-- Theorem 33 (Negative Control 13): Exceeding `bound` (`x = 8 > 7`) breaks `gmDiv` (`3 ≠ 2`). -/
theorem neg_fast_div_overbound_breaks_gm : gmDiv 8 3 3 ≠ 8 / 3 := by decide
/--
info: 'ZedVerify.W2B.neg_fast_div_overbound_breaks_gm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.W2B.neg_fast_div_overbound_breaks_gm

end ZedVerify.W2B
