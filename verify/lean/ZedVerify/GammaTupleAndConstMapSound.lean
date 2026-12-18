/-
  Wave 2A-1 (#182): Unified Tuple+Record Gamma Scalarization, Trivial Gamma Collapse,
  Collision-Free BiMap.inv Inversion, Contiguous-Range MapContains & Affine MapGet Soundness
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 18B.
-/
namespace ZedVerify.W18Gamma

inductive AggKind | tuple | record deriving DecidableEq, Repr

structure AggShape where
  kind : AggKind
  arity : Nat
deriving DecidableEq, Repr

inductive GammaTree where
  | leaf (shape : AggShape) (elems : List Int)
  | branch (cond : Bool) (thenArm elseArm : GammaTree)
deriving DecidableEq, Repr

structure AggVal where
  shape : AggShape
  elems : List Int
deriving DecidableEq, Repr

def evalAgg : GammaTree → AggVal
  | .leaf s es => ⟨s, es⟩
  | .branch c t f => if c then evalAgg t else evalAgg f

def projAgg (slot : Nat) (agg : AggVal) : Option Int := agg.elems[slot]?

def evalScalarSlot (slot : Nat) : GammaTree → Option Int
  | .leaf _ es => es[slot]?
  | .branch c t f => if c then evalScalarSlot slot t else evalScalarSlot slot f

def evalGammaN (sel : Nat) (arms : List GammaTree) : Option AggVal :=
  match arms[sel]? with
  | some arm => some (evalAgg arm)
  | none => none

def uniformShape (s : AggShape) : GammaTree → Prop
  | .leaf sh es => sh = s ∧ es.length = s.arity
  | .branch _ t f => uniformShape s t ∧ uniformShape s f

def slotInBounds (slot : Nat) (lo hi : Int) : GammaTree → Prop
  | .leaf _ es => ∀ v, es[slot]? = some v → lo ≤ v ∧ v ≤ hi
  | .branch _ t f => slotInBounds slot lo hi t ∧ slotInBounds slot lo hi f

/-- Theorem 1: Unified tuple+record `Gamma` scalarization preserves every slot projection
    across arbitrarily nested `if / else if / else` `Gamma` trees. -/
theorem gamma_tuple_record_scalarize_sound (slot : Nat) (t : GammaTree) :
    projAgg slot (evalAgg t) = evalScalarSlot slot t := by
  induction t with
  | leaf _ _ => rfl
  | branch c l r ihl ihr =>
    cases c <;> simp [evalAgg, evalScalarSlot, projAgg] at ihl ihr ⊢ <;> assumption
/--
info: 'ZedVerify.W18Gamma.gamma_tuple_record_scalarize_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.gamma_tuple_record_scalarize_sound

/-- Theorem 2: Under `uniformShape s t`, every evaluated aggregate has shape `s` and length `s.arity`. -/
theorem gamma_uniform_shape_preserved (s : AggShape) (t : GammaTree)
    (hu : uniformShape s t) :
    (evalAgg t).shape = s ∧ (evalAgg t).elems.length = s.arity := by
  induction t with
  | leaf _ _ => exact hu
  | branch c l r ihl ihr =>
    cases c
    · exact ihr hu.2
    · exact ihl hu.1
/--
info: 'ZedVerify.W18Gamma.gamma_uniform_shape_preserved' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.gamma_uniform_shape_preserved

/-- Theorem 3: Constant-selector `Gamma` collapse (`sel = c < arms.length`) is exact. -/
theorem gamma_const_selector_collapse_sound (c : Nat) (arms : List GammaTree)
    (arm : GammaTree) (h : arms[c]? = some arm) :
    evalGammaN c arms = some (evalAgg arm) := by
  simp [evalGammaN, h]
/--
info: 'ZedVerify.W18Gamma.gamma_const_selector_collapse_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.gamma_const_selector_collapse_sound

/-- Theorem 4: Identical-arm `Gamma` collapse is exact for every in-bounds selector. -/
theorem gamma_identical_arms_collapse_sound (sel : Nat) (arms : List GammaTree)
    (common : GammaTree) (hsel : sel < arms.length)
    (hall : ∀ a, a ∈ arms → a = common) :
    evalGammaN sel arms = some (evalAgg common) := by
  have hget : arms[sel]? = some arms[sel] := List.getElem?_eq_getElem hsel
  have heq : arms[sel] = common := hall arms[sel] (List.getElem_mem hsel)
  simp [evalGammaN, hget, heq]
/--
info: 'ZedVerify.W18Gamma.gamma_identical_arms_collapse_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.gamma_identical_arms_collapse_sound

/-- Theorem 5: Bottom-up per-slot interval hull propagation across scalarized `Gamma` trees is sound. -/
theorem gamma_scalarize_interval_hull_sound (slot : Nat) (lo hi : Int) (t : GammaTree)
    (hb : slotInBounds slot lo hi t) (v : Int) (hv : evalScalarSlot slot t = some v) :
    lo ≤ v ∧ v ≤ hi := by
  induction t with
  | leaf _ _ => exact hb v hv
  | branch c l r ihl ihr =>
    cases c
    · exact ihr hb.2 hv
    · exact ihl hb.1 hv
/--
info: 'ZedVerify.W18Gamma.gamma_scalarize_interval_hull_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.gamma_scalarize_interval_hull_sound

abbrev IntMap := List (Int × Int)

def mapGet : IntMap → Int → Option Int
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else mapGet rest q

def mapContains (m : IntMap) (q : Int) : Bool := (mapGet m q).isSome

def keysNodup (m : IntMap) : Prop := (m.map Prod.fst).Nodup

def valsNodup (m : IntMap) : Prop := (m.map Prod.snd).Nodup

def invertLoop : IntMap → List Int → IntMap → Option IntMap
  | [], _, acc => some acc.reverse
  | (k, v) :: rest, seen, acc =>
    if seen.contains v then none
    else invertLoop rest (v :: seen) ((v, k) :: acc)

def invertConstEntries (m : IntMap) : Option IntMap := invertLoop m [] []

private theorem invertLoop_some_iff (m : IntMap) (seen : List Int) (acc : IntMap) :
    invertLoop m seen acc = some (acc.reverse ++ m.map (fun p => (p.2, p.1))) ↔
      (valsNodup m ∧ ∀ v, v ∈ m.map Prod.snd → v ∉ seen) := by
  induction m generalizing seen acc with
  | nil => simp [invertLoop, valsNodup]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [invertLoop, List.map_cons, valsNodup, List.nodup_cons]
    by_cases hmem : v ∈ seen
    · have hc : seen.contains v = true := List.contains_iff_mem.mpr hmem
      simp only [hc, ↓reduceIte, reduceCtorEq, false_iff]
      intro ⟨_, hdisj⟩
      exact hdisj v (List.mem_cons_self ..) hmem
    · have hc : seen.contains v = false := by
        cases h : seen.contains v
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hmem
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hrew : ((v, k) :: acc).reverse ++ rest.map (fun p => (p.2, p.1)) =
          acc.reverse ++ (v, k) :: rest.map (fun p => (p.2, p.1)) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [← hrew, ih (v :: seen) ((v, k) :: acc)]
      constructor
      · intro ⟨hnodup, hdisj⟩
        refine ⟨⟨fun hvin => hdisj v hvin (List.mem_cons_self ..), hnodup⟩, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hwr
        · exact hmem
        · intro hws
          exact hdisj w hwr (List.mem_cons_of_mem v hws)
      · intro ⟨⟨hvnot, hnodup⟩, hdisj⟩
        refine ⟨hnodup, ?_⟩
        intro w hw hws
        rcases List.mem_cons.mp hws with rfl | hws'
        · exact hvnot hw
        · exact hdisj w (List.mem_cons_of_mem v hw) hws'

private theorem invertLoop_valsNodup_of_some (m : IntMap) (seen : List Int) (acc res : IntMap)
    (h : invertLoop m seen acc = some res) :
    valsNodup m ∧ ∀ w, w ∈ m.map Prod.snd → w ∉ seen := by
  induction m generalizing seen acc with
  | nil => exact ⟨List.nodup_nil, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [invertLoop] at h
    cases hc : seen.contains v with
    | true => rw [hc] at h; simp at h
    | false =>
      rw [hc] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hnd, hdis⟩ := ih (v :: seen) ((v, k) :: acc) h
      refine ⟨?_, ?_⟩
      · simp only [valsNodup, List.map_cons, List.nodup_cons]
        exact ⟨fun hin => hdis v hin (List.mem_cons_self ..), hnd⟩
      · intro w hw hws
        rcases List.mem_cons.mp hw with rfl | hwr
        · exact Bool.false_ne_true (hc.symm.trans (List.contains_iff_mem.mpr hws))
        · exact hdis w hwr (List.mem_cons_of_mem v hws)

/-- Theorem 6: Collision-free `invertConstEntries` succeeds with exact swapped pairs
    if and only if all map values are pairwise distinct (`valsNodup m`). -/
theorem invert_iff_vals_nodup (m : IntMap) :
    invertConstEntries m = some (m.map (fun p => (p.2, p.1))) ↔ valsNodup m := by
  unfold invertConstEntries; have h := invertLoop_some_iff m [] []; simpa using h
/--
info: 'ZedVerify.W18Gamma.invert_iff_vals_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.invert_iff_vals_nodup

private theorem mapGet_some_mem (m : IntMap) (k v : Int) (h : mapGet m k = some v) :
    (k, v) ∈ m := by
  induction m with
  | nil => simp [mapGet] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [mapGet] at h
    by_cases hk : (k' == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      have hkeq : k' = k := beq_iff_eq.mp hk
      subst hkeq; subst h
      exact List.mem_cons_self ..
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem (k', v') (ih h)

private theorem mapGet_mem_of_keysNodup (m : IntMap) (k v : Int)
    (hn : keysNodup m) (hmem : (k, v) ∈ m) :
    mapGet m k = some v := by
  induction m with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [keysNodup, List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      simp [mapGet]
    · have hne : k' ≠ k := by
        intro heq; subst heq
        exact hn.1 (List.mem_map.mpr ⟨(k', v), htail, rfl⟩)
      have hbeq : (k' == k) = false := beq_false_of_ne hne
      simp only [mapGet, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih hn.2 htail

/-- Theorem 7: When `invertConstEntries m = some inv`, every lookup `mapGet m k = some v`
    inverts cleanly (`mapGet inv v = some k`). -/
theorem invert_roundtrip_sound (m inv : IntMap) (k v : Int)
    (hinv : invertConstEntries m = some inv) (hget : mapGet m k = some v) :
    mapGet inv v = some k := by
  have hval : valsNodup m := (invertLoop_valsNodup_of_some m [] [] inv hinv).1
  have hok := (invert_iff_vals_nodup m).mpr hval
  rw [hok] at hinv; cases hinv
  have hkn : keysNodup (m.map (fun p => (p.2, p.1))) := by
    have hmap : (m.map (fun p => (p.2, p.1))).map Prod.fst = m.map Prod.snd := by
      induction m with | nil => rfl | cons _ _ _ => simp
    unfold keysNodup; rw [hmap]; exact hval
  have hmem : (v, k) ∈ m.map (fun p => (p.2, p.1)) :=
    List.mem_map.mpr ⟨(k, v), mapGet_some_mem m k v hget, rfl⟩
  exact mapGet_mem_of_keysNodup _ v k hkn hmem
/--
info: 'ZedVerify.W18Gamma.invert_roundtrip_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.invert_roundtrip_sound

private theorem mapContains_iff_mem_keys (m : IntMap) (q : Int) :
    mapContains m q = true ↔ q ∈ m.map Prod.fst := by
  induction m with
  | nil => simp [mapContains, mapGet]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [mapContains, mapGet, List.map_cons, List.mem_cons]
    by_cases hk : (k == q) = true
    · have hkeq : k = q := beq_iff_eq.mp hk
      subst hkeq; simp
    · have hne : k ≠ q := fun heq => hk (beq_iff_eq.mpr heq)
      simp only [hk, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact Or.inr (ih.mp h)
      · intro h; rcases h with rfl | hr
        · exact absurd rfl hne
        · exact ih.mpr hr

private theorem ne_of_mem_erase_nodup (xs : List Nat) (a b : Nat)
    (hnd : xs.Nodup) (hm : a ∈ xs.erase b) : a ≠ b := by
  induction xs with
  | nil => simp at hm
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.erase_cons] at hm
    by_cases hxb : (x == b) = true
    · simp only [hxb, ↓reduceIte] at hm
      have heq : x = b := beq_iff_eq.mp hxb
      subst heq
      intro hab; subst hab
      exact hnd.1 hm
    · simp only [hxb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · intro hab; subst hab
        exact hxb (beq_iff_eq.mpr rfl)
      · exact ih hnd.2 hrest

private theorem nat_nodup_len_le (n : Nat) (ys : List Nat)
    (hnd : ys.Nodup) (hlt : ∀ z, z ∈ ys → z < n) : ys.length ≤ n := by
  induction n generalizing ys with
  | zero =>
    cases ys with
    | nil => simp
    | cons a _ => exact absurd (hlt a (List.mem_cons_self ..)) (by omega)
  | succ j ih =>
    by_cases hjm : j ∈ ys
    · have hlen_er := List.length_erase_of_mem hjm
      have hnd_er := hnd.erase j
      have hlt_er : ∀ z, z ∈ ys.erase j → z < j := by
        intro z hz
        have hnez := ne_of_mem_erase_nodup ys z j hnd hz
        have := hlt z (List.mem_of_mem_erase hz)
        omega
      have := ih (ys.erase j) hnd_er hlt_er
      omega
    · have hlt_j : ∀ z, z ∈ ys → z < j := by
        intro z hz
        have := hlt z hz
        have hne : z ≠ j := fun heq => hjm (heq ▸ hz)
        omega
      have := ih ys hnd hlt_j
      omega

private theorem nat_nodup_subset_len_eq (n : Nat) (xs : List Nat)
    (hnd : xs.Nodup) (hb : ∀ x, x ∈ xs → x < n) (hlen : xs.length = n) :
    ∀ y, y < n → y ∈ xs := by
  induction n generalizing xs with
  | zero => intro y hy; omega
  | succ m ih =>
    intro y hy
    by_cases hm_in : m ∈ xs
    · by_cases hym : y = m
      · exact hym ▸ hm_in
      · have hlen_er : (xs.erase m).length = m := by
          have := List.length_erase_of_mem hm_in; omega
        have hb_er : ∀ x, x ∈ xs.erase m → x < m := by
          intro x hx
          have hnex := ne_of_mem_erase_nodup xs x m hnd hx
          have := hb x (List.mem_of_mem_erase hx)
          omega
        exact List.mem_of_mem_erase (ih (xs.erase m) (hnd.erase m) hb_er hlen_er y (by omega))
    · exfalso
      have hb' : ∀ x, x ∈ xs → x < m := by
        intro x hx
        have := hb x hx
        have hne : x ≠ m := fun heq => hm_in (heq ▸ hx)
        omega
      have := nat_nodup_len_le m xs hnd hb'
      omega

private theorem nodup_map_inj_on {α β : Type} (f : α → β) (xs : List α)
    (hnd : xs.Nodup) (hinj : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx)
      (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    have heq := hinj b a (List.mem_cons_of_mem a hb) (List.mem_cons_self ..) hfab
    subst heq
    exact hnd.1 hb

/-- Theorem 8: Contiguous-range `MapContains` lowering (`lo <= q && q <= hi`) is exact
    whenever `keysNodup m`, all keys lie in `[lo, hi]`, and `m.length = hi - lo + 1`. -/
theorem range_contains_sound (m : IntMap) (lo hi : Int)
    (hnd : keysNodup m)
    (hb : ∀ p, p ∈ m → lo ≤ p.1 ∧ p.1 ≤ hi)
    (hlen : (m.length : Int) = hi - lo + 1) (q : Int) :
    mapContains m q = decide (lo ≤ q ∧ q ≤ hi) := by
  apply Bool.eq_iff_iff.mpr
  rw [mapContains_iff_mem_keys, decide_eq_true_iff]
  constructor
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨p, hpm, rfl⟩
    exact hb p hpm
  · intro ⟨hlo, hhi⟩
    let keys := m.map Prod.fst
    let f : Int → Nat := fun k => (k - lo).toNat
    let shifted : List Nat := keys.map f
    have hkeys_ge : ∀ k, k ∈ keys → lo ≤ k ∧ k ≤ hi := fun k hk => by
      rcases List.mem_map.mp hk with ⟨p, hpm, rfl⟩; exact hb p hpm
    have hsh_nd : shifted.Nodup := nodup_map_inj_on f keys hnd fun a b ha hb' hfab => by
      have := (hkeys_ge a ha).1; have := (hkeys_ge b hb').1
      have : (a - lo).toNat = (b - lo).toNat := hfab; omega
    let n : Nat := (hi - lo + 1).toNat
    have hsh_lt : ∀ x, x ∈ shifted → x < n := fun x hx => by
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      have := hkeys_ge k hk; dsimp only [f, n]; omega
    have hsh_len : shifted.length = n := by
      have hl : shifted.length = m.length := by simp [shifted, keys]
      dsimp only [n]; omega
    have hq_lt : (q - lo).toNat < n := by dsimp only [n]; omega
    have hq_in := nat_nodup_subset_len_eq n shifted hsh_nd hsh_lt hsh_len (q - lo).toNat hq_lt
    rcases List.mem_map.mp hq_in with ⟨k, hk, hkeq⟩
    have := (hkeys_ge k hk).1; have : k = q := by dsimp only [f] at hkeq; omega
    exact this ▸ hk
/--
info: 'ZedVerify.W18Gamma.range_contains_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.range_contains_sound

/-- Theorem 9: Affine `MapGet` lowering (`k + delta`) is exact on every matching key. -/
theorem affine_map_get_sound (m : IntMap) (delta q v : Int)
    (haff : ∀ p, p ∈ m → p.2 = p.1 + delta) (hget : mapGet m q = some v) :
    v = q + delta :=
  haff (q, v) (mapGet_some_mem m q v hget)
/--
info: 'ZedVerify.W18Gamma.affine_map_get_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.affine_map_get_sound

/-- Theorem 10: Contiguous-range + affine `MapGet` lowers to `some (q + delta)` on `[lo, hi]`. -/
theorem range_affine_get_sound (m : IntMap) (lo hi delta : Int)
    (hnd : keysNodup m)
    (hb : ∀ p, p ∈ m → lo ≤ p.1 ∧ p.1 ≤ hi)
    (hlen : (m.length : Int) = hi - lo + 1)
    (haff : ∀ p, p ∈ m → p.2 = p.1 + delta) (q : Int) :
    mapGet m q = if lo ≤ q ∧ q ≤ hi then some (q + delta) else none := by
  have hc := range_contains_sound m lo hi hnd hb hlen q
  by_cases hq : lo ≤ q ∧ q ≤ hi
  · simp only [hq, and_self, ↓reduceIte]
    have hsome : (mapGet m q).isSome = true := by simpa [mapContains, hq] using hc
    cases hg : mapGet m q with
    | none => simp [hg] at hsome
    | some v => rw [affine_map_get_sound m delta q v haff hg]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hq)]
    have hnone : (mapGet m q).isSome = false := by simpa [mapContains, hq] using hc
    cases hg : mapGet m q with
    | none => rfl
    | some v => simp [hg] at hnone
/--
info: 'ZedVerify.W18Gamma.range_affine_get_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.range_affine_get_sound

/-- Theorem 11 (Negative Control 1): Mixing tuple and record arms fails `uniformShape`. -/
theorem neg_mismatched_agg_kind_rejected :
    ¬ uniformShape ⟨.tuple, 2⟩
        (.branch true (.leaf ⟨.tuple, 2⟩ [1, 2]) (.leaf ⟨.record, 2⟩ [3, 4])) := by
  intro hu
  cases hu.2.1
/--
info: 'ZedVerify.W18Gamma.neg_mismatched_agg_kind_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.neg_mismatched_agg_kind_rejected

/-- Theorem 12 (Negative Control 2): Duplicate values cause `invertConstEntries` to fail closed (`none`). -/
theorem neg_dup_val_fails : invertConstEntries [(1, 42), (2, 42)] = none := by decide
/--
info: 'ZedVerify.W18Gamma.neg_dup_val_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.neg_dup_val_fails

/-- Theorem 13 (Negative Control 3): A gapped key set breaks contiguous-range `MapContains` at the gap. -/
theorem neg_gap_breaks_range :
    mapContains [(0, 10), (2, 12)] 1 ≠ decide ((0 : Int) ≤ 1 ∧ (1 : Int) ≤ 2) := by decide
/--
info: 'ZedVerify.W18Gamma.neg_gap_breaks_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.neg_gap_breaks_range

/-- Theorem 14 (Negative Control 4): Non-affine entries disagree with any single constant `delta`. -/
theorem neg_non_affine_map_rejected :
    ¬ ∃ delta : Int, ∀ p, p ∈ ([(0, 5), (1, 7)] : IntMap) → p.2 = p.1 + delta := by
  rintro ⟨delta, h⟩
  have h0 := h (0, 5) (by simp)
  have h1 := h (1, 7) (by simp)
  omega
/--
info: 'ZedVerify.W18Gamma.neg_non_affine_map_rejected' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.W18Gamma.neg_non_affine_map_rejected

end ZedVerify.W18Gamma
