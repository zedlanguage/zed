/-
  ZedVerify.Utf8ReadFacetSlice — Machine-checked zero-trust Lean 4 proofs (`--trust=0`):
  1. RFC 3629 UTF-8 leading/continuation byte validity, disjointness, and rejection of
     overlong encodings (`0xC0..0xC1`, `0xE0 <0xA0`, `0xF0 <0x90`), UTF-16 surrogates
     (`0xED >=0xA0`), and out-of-range codepoints (`0xF4 >=0x90`, `>=0xF5`).
  2. Codepoint boundary preservation under slice composition `[lo, hi)` and full
     `ValidUtf8` preservation when splitting or slicing on valid boundaries.
  3. `O(1)` `SliceView` bounds totality (`0 <= lo <= hi <= len`) and fail-closed
     out-of-bounds / non-boundary rejection.
  4. Immutable `ReadFacet` read-only aliasing soundness: non-mutation preserves the
     backing UTF-8 invariant, exact Perceus RC balance (`rc = 1 + facets.length`),
     open/close round-trip identity, and write-barrier isolation (`rc >= 2` blocks
     in-place mutation while any `ReadFacet` is live).
  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`, 0 sorry, 0 custom axioms).
-/

namespace ZedVerify.Utf8ReadFacetSlice

/-! ## Part 1: RFC 3629 UTF-8 Leading & Continuation Byte Validity -/
def isAscii (b : Nat) : Bool := decide (b < 0x80)
def isCont (b : Nat) : Bool := decide (0x80 ≤ b ∧ b < 0xC0)
def isLead2 (b : Nat) : Bool := decide (0xC2 ≤ b ∧ b ≤ 0xDF)
def isLead3 (b : Nat) : Bool := decide (0xE0 ≤ b ∧ b ≤ 0xEF)
def isLead4 (b : Nat) : Bool := decide (0xF0 ≤ b ∧ b ≤ 0xF4)
def isLead (b : Nat) : Bool :=
  isAscii b || isLead2 b || isLead3 b || isLead4 b
def leadWidth (b : Nat) : Nat :=
  if isAscii b then 1 else if isLead2 b then 2 else if isLead3 b then 3
  else if isLead4 b then 4 else 0
def validSeq : List Nat → Prop
  | [b0] => isAscii b0 = true
  | [b0, b1] => isLead2 b0 = true ∧ isCont b1 = true
  | [b0, b1, b2] =>
      isLead3 b0 = true ∧ isCont b1 = true ∧ isCont b2 = true ∧
      (b0 = 0xE0 → 0xA0 ≤ b1) ∧ (b0 = 0xED → b1 < 0xA0)
  | [b0, b1, b2, b3] =>
      isLead4 b0 = true ∧ isCont b1 = true ∧ isCont b2 = true ∧ isCont b3 = true ∧
      (b0 = 0xF0 → 0x90 ≤ b1) ∧ (b0 = 0xF4 → b1 < 0x90)
  | _ => False
inductive ValidUtf8 : List Nat → Prop where
  | nil : ValidUtf8 []
  | cons {cp rest : List Nat} : validSeq cp → ValidUtf8 rest → ValidUtf8 (cp ++ rest)
theorem lead_cont_disjoint (b : Nat) (h : isLead b = true) : isCont b = false := by
  simp only [isLead, isAscii, isLead2, isLead3, isLead4, isCont, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
theorem cont_not_lead (b : Nat) (h : isCont b = true) : isLead b = false := by
  simp only [isLead, isAscii, isLead2, isLead3, isLead4, isCont, Bool.or_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
theorem lead_width_bounds (b : Nat) :
    (0 < leadWidth b ↔ isLead b = true) ∧ leadWidth b ≤ 4 := by
  unfold leadWidth isLead
  cases h1 : isAscii b <;> cases h2 : isLead2 b <;>
    cases h3 : isLead3 b <;> cases h4 : isLead4 b <;> simp
theorem valid_seq_head_not_cont (b : Nat) (bs : List Nat) (h : validSeq (b :: bs)) :
    isLead b = true ∧ isCont b = false ∧ (b :: bs).length = leadWidth b := by
  match bs with
  | [] =>
      simp only [validSeq, isAscii, decide_eq_true_eq] at h
      simp only [isLead, isAscii, isLead2, isLead3, isLead4, isCont, leadWidth,
        List.length_cons, List.length_nil]
      simp [decide_eq_true h, decide_eq_false (show ¬(0x80 ≤ b ∧ b < 0xC0) by omega)]
  | [_] =>
      rcases h with ⟨h0, _⟩; simp only [isLead2, decide_eq_true_eq] at h0
      simp only [isLead, isAscii, isLead2, isLead3, isLead4, isCont, leadWidth,
        List.length_cons, List.length_nil]
      simp [decide_eq_false (show ¬(b < 0x80) by omega), decide_eq_true h0,
        decide_eq_false (show ¬(0x80 ≤ b ∧ b < 0xC0) by omega)]
  | [_, _] =>
      rcases h with ⟨h0, _⟩; simp only [isLead3, decide_eq_true_eq] at h0
      simp only [isLead, isAscii, isLead2, isLead3, isLead4, isCont, leadWidth,
        List.length_cons, List.length_nil]
      simp [decide_eq_false (show ¬(b < 0x80) by omega),
        decide_eq_false (show ¬(0xC2 ≤ b ∧ b ≤ 0xDF) by omega), decide_eq_true h0,
        decide_eq_false (show ¬(0x80 ≤ b ∧ b < 0xC0) by omega)]
  | [_, _, _] =>
      rcases h with ⟨h0, _⟩; simp only [isLead4, decide_eq_true_eq] at h0
      simp only [isLead, isAscii, isLead2, isLead3, isLead4, isCont, leadWidth,
        List.length_cons, List.length_nil]
      simp [decide_eq_false (show ¬(b < 0x80) by omega),
        decide_eq_false (show ¬(0xC2 ≤ b ∧ b ≤ 0xDF) by omega),
        decide_eq_false (show ¬(0xE0 ≤ b ∧ b ≤ 0xEF) by omega), decide_eq_true h0,
        decide_eq_false (show ¬(0x80 ≤ b ∧ b < 0xC0) by omega)]
  | _ :: _ :: _ :: _ :: _ => exact False.elim h
theorem valid_seq_tail_all_cont (b : Nat) (bs : List Nat) (h : validSeq (b :: bs)) :
    ∀ c ∈ bs, isCont c = true := by
  match bs with
  | [] => intro c hc; cases hc
  | [_] =>
      rcases h with ⟨_, h1⟩; intro c hc
      simp only [List.mem_singleton] at hc; subst hc; exact h1
  | [_, _] =>
      rcases h with ⟨_, h1, h2, _, _⟩; intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
  | [_, _, _] =>
      rcases h with ⟨_, h1, h2, h3, _, _⟩; intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> assumption
  | _ :: _ :: _ :: _ :: _ => exact False.elim h
theorem valid_utf8_append {xs ys : List Nat} (hx : ValidUtf8 xs) (hy : ValidUtf8 ys) :
    ValidUtf8 (xs ++ ys) := by
  induction hx with
  | nil => simpa using hy
  | cons hcp _ ih => rw [List.append_assoc]; exact ValidUtf8.cons hcp ih
theorem valid_utf8_no_overlong_c0_c1 (b : Nat) (h : b = 0xC0 ∨ b = 0xC1) :
    isLead b = false ∧ isCont b = false := by
  simp only [isLead, isAscii, isLead2, isLead3, isLead4, isCont, Bool.or_eq_false_iff,
    decide_eq_false_iff_not]; omega
theorem valid_utf8_no_surrogate_ed (b1 b2 : Nat) (h : validSeq [0xED, b1, b2]) :
    b1 < 0xA0 := h.2.2.2.2 rfl
theorem valid_utf8_no_above_max_f4 (b1 b2 b3 : Nat) (h : validSeq [0xF4, b1, b2, b3]) :
    b1 < 0x90 := h.2.2.2.2.2 rfl
/-! ## Part 2: Codepoint Boundary Preservation & Slice Composition `[lo, hi)` -/
def isBoundaryDec (xs : List Nat) (pos : Nat) : Bool :=
  if pos = xs.length then true
  else match xs[pos]? with | some b => !isCont b | none => false
def isBoundary (xs : List Nat) (pos : Nat) : Prop :=
  pos ≤ xs.length ∧ (pos = xs.length ∨ ∀ b, xs[pos]? = some b → isCont b = false)
def sliceBytes (xs : List Nat) (lo hi : Nat) : List Nat :=
  (xs.drop lo).take (hi - lo)
theorem is_boundary_dec_iff (xs : List Nat) (pos : Nat) :
    isBoundaryDec xs pos = true ↔ isBoundary xs pos := by
  unfold isBoundaryDec isBoundary
  by_cases heq : pos = xs.length
  · subst heq; simp
  · simp only [heq, ↓reduceIte, false_or]
    cases hget : xs[pos]? with
    | none =>
        have hge : xs.length ≤ pos := List.getElem?_eq_none_iff.mp hget
        constructor
        · intro h; cases h
        · intro ⟨hle, _⟩; omega
    | some b =>
        have hlt : pos < xs.length := (List.getElem?_eq_some_iff.mp hget).1
        constructor
        · intro h
          refine ⟨Nat.le_of_lt hlt, fun b' hb' => ?_⟩
          cases hb'; simpa using h
        · intro ⟨_, hfn⟩
          have hc := hfn b rfl
          simp [hc]
theorem valid_utf8_zero_boundary {xs : List Nat} (h : ValidUtf8 xs) : isBoundary xs 0 := by
  cases h with
  | nil => exact ⟨Nat.le_refl 0, Or.inl rfl⟩
  | @cons cp _ hcp _ =>
      cases cp with
      | nil => exact False.elim hcp
      | cons b bs =>
          refine ⟨Nat.zero_le _, Or.inr fun b' hb' => ?_⟩
          simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hb'
          subst hb'; exact (valid_seq_head_not_cont b bs hcp).2.1
theorem boundary_end (xs : List Nat) : isBoundary xs xs.length :=
  ⟨Nat.le_refl _, Or.inl rfl⟩
theorem slice_bytes_length (xs : List Nat) (lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ xs.length) :
    (sliceBytes xs lo hi).length = hi - lo := by
  unfold sliceBytes; rw [List.length_take, List.length_drop]; omega
theorem slice_bytes_getElem? (xs : List Nat) (lo hi i : Nat) (hi_lt : i < hi - lo) :
    (sliceBytes xs lo hi)[i]? = xs[lo + i]? := by
  unfold sliceBytes; rw [List.getElem?_take_of_lt hi_lt, List.getElem?_drop]
theorem slice_bytes_compose (xs : List Nat) (lo1 hi1 lo2 hi2 : Nat)
    (h1 : lo1 ≤ hi1) (h2 : hi1 ≤ xs.length) (h3 : lo2 ≤ hi2) (h4 : hi2 ≤ hi1 - lo1) :
    sliceBytes (sliceBytes xs lo1 hi1) lo2 hi2 = sliceBytes xs (lo1 + lo2) (lo1 + hi2) := by
  apply List.ext_getElem?
  intro i
  have hlen1 := slice_bytes_length xs lo1 hi1 h1 h2
  by_cases hi_lt : i < hi2 - lo2
  · rw [slice_bytes_getElem? _ lo2 hi2 i hi_lt,
        slice_bytes_getElem? xs lo1 hi1 (lo2 + i) (by omega),
        slice_bytes_getElem? xs (lo1 + lo2) (lo1 + hi2) i (by omega), Nat.add_assoc]
  · have hlenL := slice_bytes_length (sliceBytes xs lo1 hi1) lo2 hi2 h3 (by omega)
    have hlenR := slice_bytes_length xs (lo1 + lo2) (lo1 + hi2) (by omega) (by omega)
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
theorem slice_preserves_boundary (xs : List Nat) (lo hi pos : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ xs.length) (hpos : pos ≤ hi - lo)
    (hb : pos = hi - lo ∨ isBoundary xs (lo + pos)) :
    isBoundary (sliceBytes xs lo hi) pos := by
  have hlen := slice_bytes_length xs lo hi hlo hhi
  refine ⟨by omega, ?_⟩
  rcases hb with rfl | ⟨_, hxs⟩
  · exact Or.inl hlen.symm
  · by_cases heq : pos = hi - lo
    · exact Or.inl (by omega)
    · refine Or.inr fun b hget => ?_
      rw [slice_bytes_getElem? xs lo hi pos (by omega)] at hget
      rcases hxs with _ | hfn
      · omega
      · exact hfn b hget
theorem valid_utf8_split_at_boundary {xs : List Nat} (h : ValidUtf8 xs) :
    ∀ k, isBoundary xs k → ValidUtf8 (xs.take k) ∧ ValidUtf8 (xs.drop k) := by
  induction h with
  | nil =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk.1
      subst hk0; exact ⟨ValidUtf8.nil, ValidUtf8.nil⟩
  | @cons cp rest hcp hrest ih =>
      intro k hk
      cases cp with
      | nil => exact False.elim hcp
      | cons b bs =>
          by_cases hk0 : k = 0
          · subst hk0; exact ⟨ValidUtf8.nil, ValidUtf8.cons hcp hrest⟩
          · by_cases hkge : (b :: bs).length ≤ k
            · have hk_rest : isBoundary rest (k - (b :: bs).length) := by
                rcases hk with ⟨hle, hdisj⟩; rw [List.length_append] at hle
                refine ⟨by omega, ?_⟩
                rcases hdisj with heq | hfn
                · rw [List.length_append] at heq; exact Or.inl (by omega)
                · refine Or.inr fun c hc => hfn c ?_
                  rw [List.getElem?_append_right hkge]; exact hc
              rcases ih (k - (b :: bs).length) hk_rest with ⟨htake, hdrop⟩
              rw [List.take_append, List.take_of_length_le hkge,
                  List.drop_append, List.drop_eq_nil_of_le hkge, List.nil_append]
              exact ⟨ValidUtf8.cons hcp htake, hdrop⟩
            · exfalso
              have hklt : k < (b :: bs).length := Nat.lt_of_not_le hkge
              have hmem : (b :: bs)[k]'hklt ∈ bs := by
                cases k with
                | zero => exact False.elim (hk0 rfl)
                | succ j =>
                    simp only [List.getElem_cons_succ]
                    exact List.getElem_mem (Nat.lt_of_succ_lt_succ hklt)
              have hcont := valid_seq_tail_all_cont b bs hcp _ hmem
              rcases hk.2 with heq | hfn
              · rw [List.length_append] at heq; omega
              · have hget : ((b :: bs) ++ rest)[k]? = some ((b :: bs)[k]'hklt) :=
                  (List.getElem?_append_left hklt).trans (List.getElem?_eq_getElem hklt)
                have hnc := hfn _ hget; rw [hcont] at hnc; cases hnc
theorem valid_utf8_slice_sound {xs : List Nat} (h : ValidUtf8 xs) (lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ xs.length)
    (hblo : isBoundary xs lo) (hbhi : isBoundary xs hi) :
    ValidUtf8 (sliceBytes xs lo hi) := by
  have hdrop : ValidUtf8 (xs.drop lo) := (valid_utf8_split_at_boundary h lo hblo).2
  have hb_drop : isBoundary (xs.drop lo) (hi - lo) := by
    rw [isBoundary, List.length_drop]; refine ⟨by omega, ?_⟩
    rcases hbhi.2 with heq | hfn
    · exact Or.inl (by omega)
    · refine Or.inr fun b hb => ?_
      rw [List.getElem?_drop, show lo + (hi - lo) = hi by omega] at hb; exact hfn b hb
  exact (valid_utf8_split_at_boundary hdrop (hi - lo) hb_drop).1
/-! ## Part 3: `O(1)` `SliceView` Bounds Totality & Chained Composition -/
inductive SliceRes (α : Type) where
  | ok (val : α) | outOfBounds | nonBoundary
  deriving DecidableEq, Repr
structure SliceView where
  bufId : Nat
  lo    : Nat
  hi    : Nat
  deriving DecidableEq, Repr
def SliceView.len (v : SliceView) : Nat := v.hi - v.lo
def SliceView.boundsWf (n : Nat) (v : SliceView) : Prop := v.lo ≤ v.hi ∧ v.hi ≤ n
def SliceView.utf8Wf (xs : List Nat) (v : SliceView) : Prop :=
  v.boundsWf xs.length ∧ ValidUtf8 xs ∧ isBoundary xs v.lo ∧ isBoundary xs v.hi
def sliceViewChecked (xs : List Nat) (v : SliceView) (subLo subHi : Nat) : SliceRes SliceView :=
  if subLo ≤ subHi ∧ subHi ≤ v.len then
    if isBoundaryDec xs (v.lo + subLo) && isBoundaryDec xs (v.lo + subHi) then
      .ok { bufId := v.bufId, lo := v.lo + subLo, hi := v.lo + subHi }
    else .nonBoundary
  else .outOfBounds
theorem slice_view_bounds_total (xs : List Nat) (v v' : SliceView) (subLo subHi : Nat)
    (hwf : v.boundsWf xs.length) (hok : sliceViewChecked xs v subLo subHi = .ok v') :
    v'.boundsWf xs.length ∧ v'.bufId = v.bufId ∧
    v'.lo = v.lo + subLo ∧ v'.hi = v.lo + subHi ∧ v'.len = subHi - subLo := by
  unfold sliceViewChecked at hok
  split at hok
  · rename_i hbounds; split at hok
    · cases hok
      rcases hwf with ⟨h1, h2⟩; rcases hbounds with ⟨h3, h4⟩
      dsimp only [SliceView.boundsWf, SliceView.len] at h4 ⊢
      exact ⟨⟨by omega, by omega⟩, rfl, rfl, rfl, by omega⟩
    · cases hok
  · cases hok
theorem slice_view_utf8_preserved (xs : List Nat) (v v' : SliceView) (subLo subHi : Nat)
    (hwf : v.utf8Wf xs) (hok : sliceViewChecked xs v subLo subHi = .ok v') :
    v'.utf8Wf xs ∧ ValidUtf8 (sliceBytes xs v'.lo v'.hi) := by
  unfold sliceViewChecked at hok
  split at hok
  · rename_i hbounds; split at hok
    · rename_i hbd; cases hok
      simp only [Bool.and_eq_true, is_boundary_dec_iff] at hbd
      rcases hwf with ⟨⟨h1, h2⟩, hutf8, _, _⟩; rcases hbounds with ⟨h3, h4⟩
      dsimp only [SliceView.len] at h4
      have hbwf : SliceView.boundsWf xs.length
          { bufId := v.bufId, lo := v.lo + subLo, hi := v.lo + subHi } := by
        dsimp only [SliceView.boundsWf]; exact ⟨by omega, by omega⟩
      exact ⟨⟨hbwf, hutf8, hbd.1, hbd.2⟩,
        valid_utf8_slice_sound hutf8 (v.lo + subLo) (v.lo + subHi) hbwf.1 hbwf.2 hbd.1 hbd.2⟩
    · cases hok
  · cases hok
theorem slice_view_compose_exact (xs : List Nat) (v v' : SliceView) (subLo subHi : Nat)
    (hwf : v.boundsWf xs.length) (hok : sliceViewChecked xs v subLo subHi = .ok v') :
    sliceBytes xs v'.lo v'.hi = sliceBytes (sliceBytes xs v.lo v.hi) subLo subHi := by
  rcases slice_view_bounds_total xs v v' subLo subHi hwf hok with ⟨_, _, hlo, hhi, _⟩
  unfold sliceViewChecked at hok
  split at hok
  · rename_i hbounds; rw [hlo, hhi]
    exact (slice_bytes_compose xs v.lo v.hi subLo subHi hwf.1 hwf.2 hbounds.1 hbounds.2).symm
  · cases hok
theorem slice_view_oob_fail_closed (xs : List Nat) (v : SliceView) (subLo subHi : Nat)
    (hoob : ¬ (subLo ≤ subHi ∧ subHi ≤ v.len)) :
    sliceViewChecked xs v subLo subHi = .outOfBounds := by
  unfold sliceViewChecked; simp [hoob]
theorem slice_view_non_boundary_fail_closed (xs : List Nat) (v : SliceView) (subLo subHi : Nat)
    (hbounds : subLo ≤ subHi ∧ subHi ≤ v.len)
    (hbad : isBoundaryDec xs (v.lo + subLo) = false ∨ isBoundaryDec xs (v.lo + subHi) = false) :
    sliceViewChecked xs v subLo subHi = .nonBoundary := by
  unfold sliceViewChecked; simp only [hbounds, and_self, ↓reduceIte]
  rcases hbad with h | h <;> simp [h]
/-! ## Part 4: Immutable `ReadFacet` Non-Aliasing Slice Safety & RC Balance -/
structure BackingBuf where
  id    : Nat
  bytes : List Nat
  rc    : Nat
  deriving DecidableEq, Repr
structure ReadFacet where
  bufId : Nat
  view  : SliceView
  deriving DecidableEq, Repr
structure FacetState where
  buf    : BackingBuf
  facets : List ReadFacet
  deriving DecidableEq, Repr
def FacetState.wf (st : FacetState) : Prop :=
  ValidUtf8 st.buf.bytes ∧ st.buf.rc = 1 + st.facets.length ∧
  ∀ f ∈ st.facets, f.bufId = st.buf.id ∧ f.view.bufId = st.buf.id ∧ f.view.utf8Wf st.buf.bytes
def readFacetBytes (st : FacetState) (f : ReadFacet) : List Nat :=
  sliceBytes st.buf.bytes f.view.lo f.view.hi
def openReadFacet (st : FacetState) (lo hi : Nat) : SliceRes (FacetState × ReadFacet) :=
  match sliceViewChecked st.buf.bytes { bufId := st.buf.id, lo := 0, hi := st.buf.bytes.length } lo hi with
  | .ok v =>
      let f : ReadFacet := { bufId := st.buf.id, view := v }
      .ok ({ buf := { st.buf with rc := st.buf.rc + 1 }, facets := f :: st.facets }, f)
  | .outOfBounds => .outOfBounds
  | .nonBoundary => .nonBoundary
def subsliceReadFacet (st : FacetState) (f : ReadFacet) (subLo subHi : Nat) :
    SliceRes (FacetState × ReadFacet) :=
  match sliceViewChecked st.buf.bytes f.view subLo subHi with
  | .ok v' =>
      let f' : ReadFacet := { bufId := f.bufId, view := v' }
      .ok ({ buf := { st.buf with rc := st.buf.rc + 1 }, facets := f' :: st.facets }, f')
  | .outOfBounds => .outOfBounds
  | .nonBoundary => .nonBoundary
def closeReadFacet (st : FacetState) : FacetState :=
  match st.facets with
  | [] => st
  | _ :: rest => { buf := { st.buf with rc := st.buf.rc - 1 }, facets := rest }
def canMutateInPlace (st : FacetState) : Bool := decide (st.buf.rc = 1)
def tryMutateBacking (st : FacetState) (newBytes : List Nat) : Option FacetState :=
  if canMutateInPlace st then some { st with buf := { st.buf with bytes := newBytes } } else none
theorem open_read_facet_preserves_wf (st st' : FacetState) (f : ReadFacet) (lo hi : Nat)
    (hwf : st.wf) (hok : openReadFacet st lo hi = .ok (st', f)) :
    st'.wf ∧ st'.buf.bytes = st.buf.bytes ∧ st'.buf.rc = st.buf.rc + 1 ∧
    ValidUtf8 (readFacetBytes st' f) := by
  unfold openReadFacet at hok
  cases hsv : sliceViewChecked st.buf.bytes { bufId := st.buf.id, lo := 0, hi := st.buf.bytes.length } lo hi with
  | outOfBounds => rw [hsv] at hok; cases hok
  | nonBoundary => rw [hsv] at hok; cases hok
  | ok v =>
      rw [hsv] at hok; cases hok
      rcases hwf with ⟨hutf8, hrc, hfacets⟩
      have hroot : SliceView.utf8Wf st.buf.bytes { bufId := st.buf.id, lo := 0, hi := st.buf.bytes.length } :=
        ⟨⟨Nat.zero_le _, Nat.le_refl _⟩, hutf8, valid_utf8_zero_boundary hutf8, boundary_end _⟩
      have hv := slice_view_utf8_preserved st.buf.bytes _ v lo hi hroot hsv
      have hvb := slice_view_bounds_total st.buf.bytes _ v lo hi hroot.1 hsv
      refine ⟨⟨hutf8, by simp [hrc]; omega, ?_⟩, rfl, rfl, hv.2⟩
      intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hmem
      · exact ⟨rfl, hvb.2.1, hv.1⟩
      · exact hfacets g hmem
theorem subslice_read_facet_preserves_wf (st st' : FacetState) (f f' : ReadFacet) (subLo subHi : Nat)
    (hwf : st.wf) (hmem : f ∈ st.facets) (hok : subsliceReadFacet st f subLo subHi = .ok (st', f')) :
    st'.wf ∧ st'.buf.bytes = st.buf.bytes ∧
    readFacetBytes st' f' = sliceBytes (readFacetBytes st f) subLo subHi := by
  unfold subsliceReadFacet at hok
  cases hsv : sliceViewChecked st.buf.bytes f.view subLo subHi with
  | outOfBounds => rw [hsv] at hok; cases hok
  | nonBoundary => rw [hsv] at hok; cases hok
  | ok v' =>
      rw [hsv] at hok; cases hok
      rcases hwf with ⟨hutf8, hrc, hfacets⟩
      rcases hfacets f hmem with ⟨hfid, hvid, hfwf⟩
      have hv := slice_view_utf8_preserved st.buf.bytes f.view v' subLo subHi hfwf hsv
      have hvb := slice_view_bounds_total st.buf.bytes f.view v' subLo subHi hfwf.1 hsv
      have hcomp := slice_view_compose_exact st.buf.bytes f.view v' subLo subHi hfwf.1 hsv
      refine ⟨⟨hutf8, by simp [hrc]; omega, ?_⟩, rfl, hcomp⟩
      intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hgmem
      · exact ⟨hfid, hvb.2.1.trans hvid, hv.1⟩
      · exact hfacets g hgmem
theorem close_read_facet_restores_rc (st : FacetState) (f : ReadFacet) (rest : List ReadFacet)
    (hwf : st.wf) (hcons : st.facets = f :: rest) :
    (closeReadFacet st).wf ∧ (closeReadFacet st).buf.rc + 1 = st.buf.rc ∧
    (closeReadFacet st).buf.bytes = st.buf.bytes := by
  rcases hwf with ⟨hutf8, hrc, hfacets⟩
  simp only [closeReadFacet, hcons, List.length_cons] at hrc ⊢
  refine ⟨⟨hutf8, ?_, ?_⟩, by omega, trivial⟩
  · dsimp only; omega
  · intro g hg; exact hfacets g (by rw [hcons]; exact List.mem_cons_of_mem f hg)
theorem open_then_close_rc_balanced (st st' : FacetState) (f : ReadFacet) (lo hi : Nat)
    (hok : openReadFacet st lo hi = .ok (st', f)) : closeReadFacet st' = st := by
  unfold openReadFacet at hok
  cases hsv : sliceViewChecked st.buf.bytes { bufId := st.buf.id, lo := 0, hi := st.buf.bytes.length } lo hi with
  | outOfBounds => rw [hsv] at hok; cases hok
  | nonBoundary => rw [hsv] at hok; cases hok
  | ok v => rw [hsv] at hok; cases hok; simp [closeReadFacet]
theorem read_facet_blocks_in_place_mutation (st : FacetState) (newBytes : List Nat)
    (hwf : st.wf) (hne : st.facets ≠ []) :
    canMutateInPlace st = false ∧ tryMutateBacking st newBytes = none := by
  rcases hwf with ⟨_, hrc, _⟩
  cases hfs : st.facets with
  | nil => exact False.elim (hne hfs)
  | cons _ _ =>
      rw [hfs, List.length_cons] at hrc
      have hcan : canMutateInPlace st = false := decide_eq_false (by omega)
      exact ⟨hcan, by simp [tryMutateBacking, hcan]⟩
theorem read_facet_aliasing_deterministic (st st' : FacetState) (f g : ReadFacet) (lo hi : Nat)
    (hwf : st.wf) (hok : openReadFacet st lo hi = .ok (st', f)) :
    readFacetBytes st' g = readFacetBytes st g := by
  have hbytes := (open_read_facet_preserves_wf st st' f lo hi hwf hok).2.1
  unfold readFacetBytes; rw [hbytes]
/-! ## Axiom Guards (Zero Custom Axioms, Zero `sorryAx`) -/
#print axioms ZedVerify.Utf8ReadFacetSlice.lead_cont_disjoint
#print axioms ZedVerify.Utf8ReadFacetSlice.cont_not_lead
#print axioms ZedVerify.Utf8ReadFacetSlice.lead_width_bounds
#print axioms ZedVerify.Utf8ReadFacetSlice.valid_seq_head_not_cont
#print axioms ZedVerify.Utf8ReadFacetSlice.valid_seq_tail_all_cont
#print axioms ZedVerify.Utf8ReadFacetSlice.valid_utf8_append
#print axioms ZedVerify.Utf8ReadFacetSlice.valid_utf8_no_overlong_c0_c1
#print axioms ZedVerify.Utf8ReadFacetSlice.valid_utf8_no_surrogate_ed
#print axioms ZedVerify.Utf8ReadFacetSlice.valid_utf8_no_above_max_f4
#print axioms ZedVerify.Utf8ReadFacetSlice.is_boundary_dec_iff
#print axioms ZedVerify.Utf8ReadFacetSlice.valid_utf8_zero_boundary
#print axioms ZedVerify.Utf8ReadFacetSlice.boundary_end
#print axioms ZedVerify.Utf8ReadFacetSlice.slice_bytes_length
#print axioms ZedVerify.Utf8ReadFacetSlice.slice_bytes_getElem?
#print axioms ZedVerify.Utf8ReadFacetSlice.slice_bytes_compose
#print axioms ZedVerify.Utf8ReadFacetSlice.slice_preserves_boundary
#print axioms ZedVerify.Utf8ReadFacetSlice.valid_utf8_split_at_boundary
#print axioms ZedVerify.Utf8ReadFacetSlice.valid_utf8_slice_sound
#print axioms ZedVerify.Utf8ReadFacetSlice.slice_view_bounds_total
#print axioms ZedVerify.Utf8ReadFacetSlice.slice_view_utf8_preserved
#print axioms ZedVerify.Utf8ReadFacetSlice.slice_view_compose_exact
#print axioms ZedVerify.Utf8ReadFacetSlice.slice_view_oob_fail_closed
#print axioms ZedVerify.Utf8ReadFacetSlice.slice_view_non_boundary_fail_closed
#print axioms ZedVerify.Utf8ReadFacetSlice.open_read_facet_preserves_wf
#print axioms ZedVerify.Utf8ReadFacetSlice.subslice_read_facet_preserves_wf
#print axioms ZedVerify.Utf8ReadFacetSlice.close_read_facet_restores_rc
#print axioms ZedVerify.Utf8ReadFacetSlice.open_then_close_rc_balanced
#print axioms ZedVerify.Utf8ReadFacetSlice.read_facet_blocks_in_place_mutation
#print axioms ZedVerify.Utf8ReadFacetSlice.read_facet_aliasing_deterministic

end ZedVerify.Utf8ReadFacetSlice
