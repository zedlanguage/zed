/-
  Wave 9 — `IntDomain` Hull-Based Subset Check Soundness & Two-Pointer Sorted-Span Union (#118)
  Zero-trust Lean 4 formal soundness proofs (no sorry, no custom axioms).
-/

namespace ZedVerify.IntDomainHullSpanUnion

/-- Closed integer interval `[lo, hi]` with `lo ≤ hi`. -/
structure Span where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Membership of `x` in a single closed span. -/
def inSpan (x : Int) (s : Span) : Prop :=
  s.lo ≤ x ∧ x ≤ s.hi

/-- Membership of `x` in a list of spans. -/
def inSpans (x : Int) (ss : List Span) : Prop :=
  ∃ s ∈ ss, inSpan x s

/-- Hull of a list of spans (explicit `[minLo, maxHi]` bounding interval). -/
def hullContains (hull : Span) (ss : List Span) : Prop :=
  ∀ s ∈ ss, hull.lo ≤ s.lo ∧ s.hi ≤ hull.hi

/-- Fast hull-based subset check for `(Some(s1), None)`: `hull1 ⊆ hull2`. -/
def hullSubset (h1 h2 : Span) : Prop :=
  h2.lo ≤ h1.lo ∧ h1.hi ≤ h2.hi

/-- Merge two overlapping or adjacent spans into their bounding span. -/
def mergeTwo (s1 s2 : Span) : Span :=
  { lo := min s1.lo s2.lo, hi := max s1.hi s2.hi }

/-- Insert a span into a sorted, disjoint span list, coalescing touching/overlapping spans. -/
def insertSpan (s : Span) : List Span → List Span
  | [] => [s]
  | h :: t =>
      if s.hi + 1 < h.lo then
        s :: h :: t
      else if h.hi + 1 < s.lo then
        h :: insertSpan s t
      else
        insertSpan (mergeTwo s h) t

/-- Two-pointer union of two sorted span lists via `insertSpan` fold. -/
def unionSpans (xs ys : List Span) : List Span :=
  xs.foldr insertSpan ys

/-- Theorem 1: `(Some(s1), None)` hull subsumption: if `s1`'s hull is inside `hull2`, every `x ∈ s1` lies in `hull2`. -/
theorem hull_subset_sound (hull1 hull2 : Span) (s1 : List Span)
    (hh : hullContains hull1 s1) (hsub : hullSubset hull1 hull2) :
    ∀ x, inSpans x s1 → inSpan x hull2 := by
  intro x ⟨s, hmem, hlo, hhi⟩
  have ⟨hsLo, hsHi⟩ := hh s hmem
  have ⟨h2lo, h2hi⟩ := hsub
  exact ⟨by omega, by omega⟩

/-- info: 'ZedVerify.IntDomainHullSpanUnion.hull_subset_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.hull_subset_sound

/-- Theorem 2: Empty span set is vacuously contained in any hull. -/
theorem empty_spans_subset_any_hull (hull : Span) :
    ∀ x, inSpans x [] → inSpan x hull := by
  intro x ⟨_, hmem, _⟩
  exact absurd hmem List.not_mem_nil

/-- info: 'ZedVerify.IntDomainHullSpanUnion.empty_spans_subset_any_hull' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.empty_spans_subset_any_hull

/-- Theorem 3: Hull subset relation is reflexive. -/
theorem hull_subset_refl (h : Span) :
    hullSubset h h := by
  exact ⟨Int.le_refl h.lo, Int.le_refl h.hi⟩

/-- info: 'ZedVerify.IntDomainHullSpanUnion.hull_subset_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.hull_subset_refl

/-- Theorem 4: Hull subset relation is transitive. -/
theorem hull_subset_trans (h1 h2 h3 : Span)
    (h12 : hullSubset h1 h2) (h23 : hullSubset h2 h3) :
    hullSubset h1 h3 := by
  have ⟨a1, a2⟩ := h12
  have ⟨b1, b2⟩ := h23
  exact ⟨by omega, by omega⟩

/-- info: 'ZedVerify.IntDomainHullSpanUnion.hull_subset_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.hull_subset_trans

/-- Theorem 5: Merging two touching or overlapping spans preserves exact integer membership. -/
theorem mergeTwo_mem_iff (s1 s2 : Span)
    (ht : s1.lo ≤ s2.hi + 1 ∧ s2.lo ≤ s1.hi + 1) (x : Int) :
    inSpan x (mergeTwo s1 s2) ↔ (inSpan x s1 ∨ inSpan x s2) := by
  simp only [inSpan, mergeTwo]
  constructor
  · intro ⟨hlo, hhi⟩
    by_cases hx : x ≤ s1.hi
    · by_cases hx2 : s1.lo ≤ x
      · exact Or.inl ⟨hx2, hx⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · intro h
    cases h with
    | inl h => exact ⟨by omega, by omega⟩
    | inr h => exact ⟨by omega, by omega⟩

/-- info: 'ZedVerify.IntDomainHullSpanUnion.mergeTwo_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.mergeTwo_mem_iff

/-- Theorem 6: `insertSpan` preserves exact integer membership (`x ∈ insertSpan s ys ↔ x ∈ s ∨ x ∈ ys`). -/
theorem insertSpan_mem_iff (ys : List Span) :
    ∀ (s : Span) (x : Int),
      (inSpans x (insertSpan s ys) ↔ inSpan x s ∨ inSpans x ys) := by
  induction ys with
  | nil =>
      intro s x
      simp [insertSpan, inSpans]
  | cons h t ih =>
      intro s x
      unfold insertSpan
      by_cases hlt : s.hi + 1 < h.lo
      · simp only [hlt, ↓reduceIte, inSpans]
        constructor
        · rintro ⟨u, hu, hxu⟩
          cases hu with
          | head => exact Or.inl hxu
          | tail _ hu' => exact Or.inr ⟨u, hu', hxu⟩
        · rintro (hx | ⟨u, hu, hxu⟩)
          · exact ⟨s, List.mem_cons_self, hx⟩
          · exact ⟨u, List.mem_cons_of_mem s hu, hxu⟩
      · by_cases hgt : h.hi + 1 < s.lo
        · simp only [hlt, hgt, ↓reduceIte, inSpans]
          have hrec := ih s x
          simp only [inSpans] at hrec
          constructor
          · rintro ⟨u, hu, hxu⟩
            cases hu with
            | head => exact Or.inr ⟨h, List.mem_cons_self, hxu⟩
            | tail _ hu' =>
                rcases hrec.mp ⟨u, hu', hxu⟩ with hx | ⟨v, hv, hxv⟩
                · exact Or.inl hx
                · exact Or.inr ⟨v, List.mem_cons_of_mem h hv, hxv⟩
          · rintro (hx | ⟨u, hu, hxu⟩)
            · rcases hrec.mpr (Or.inl hx) with ⟨u, hu, hxu⟩
              exact ⟨u, List.mem_cons_of_mem h hu, hxu⟩
            · cases hu with
              | head => exact ⟨h, List.mem_cons_self, hxu⟩
              | tail _ hu' =>
                  rcases hrec.mpr (Or.inr ⟨u, hu', hxu⟩) with ⟨v, hv, hxv⟩
                  exact ⟨v, List.mem_cons_of_mem h hv, hxv⟩
        · simp only [hlt, hgt, ↓reduceIte]
          have htouch : s.lo ≤ h.hi + 1 ∧ h.lo ≤ s.hi + 1 := ⟨by omega, by omega⟩
          rw [ih (mergeTwo s h) x, mergeTwo_mem_iff s h htouch x]
          simp only [inSpans]
          constructor
          · rintro ((hxs | hxh) | ⟨u, hu, hxu⟩)
            · exact Or.inl hxs
            · exact Or.inr ⟨h, List.mem_cons_self, hxh⟩
            · exact Or.inr ⟨u, List.mem_cons_of_mem h hu, hxu⟩
          · rintro (hxs | ⟨u, hu, hxu⟩)
            · exact Or.inl (Or.inl hxs)
            · cases hu with
              | head => exact Or.inl (Or.inr hxu)
              | tail _ hu' => exact Or.inr ⟨u, hu', hxu⟩

/-- info: 'ZedVerify.IntDomainHullSpanUnion.insertSpan_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.insertSpan_mem_iff

/-- Theorem 7: `unionSpans` preserves exact integer membership (`x ∈ unionSpans xs ys ↔ x ∈ xs ∨ x ∈ ys`). -/
theorem unionSpans_mem_iff (xs ys : List Span) (x : Int) :
    inSpans x (unionSpans xs ys) ↔ inSpans x xs ∨ inSpans x ys := by
  induction xs with
  | nil =>
      simp [unionSpans, inSpans]
  | cons s rest ih =>
      show inSpans x (insertSpan s (unionSpans rest ys)) ↔ inSpans x (s :: rest) ∨ inSpans x ys
      rw [insertSpan_mem_iff (unionSpans rest ys) s x, ih]
      simp only [inSpans]
      constructor
      · rintro (hxs | ⟨u, hu, hxu⟩ | hxy)
        · exact Or.inl ⟨s, List.mem_cons_self, hxs⟩
        · exact Or.inl ⟨u, List.mem_cons_of_mem s hu, hxu⟩
        · exact Or.inr hxy
      · rintro (⟨u, hu, hxu⟩ | hxy)
        · cases hu with
          | head => exact Or.inl hxu
          | tail _ hu' => exact Or.inr (Or.inl ⟨u, hu', hxu⟩)
        · exact Or.inr (Or.inr hxy)

/-- info: 'ZedVerify.IntDomainHullSpanUnion.unionSpans_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.unionSpans_mem_iff

/-- Theorem 8: `unionSpans` is extensionally commutative on span lists. -/
theorem unionSpans_comm (xs ys : List Span) (x : Int) :
    inSpans x (unionSpans xs ys) ↔ inSpans x (unionSpans ys xs) := by
  rw [unionSpans_mem_iff xs ys x, unionSpans_mem_iff ys xs x, or_comm]

/-- info: 'ZedVerify.IntDomainHullSpanUnion.unionSpans_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.unionSpans_comm

/-- Theorem 9: Empty left identity for `unionSpans`. -/
theorem unionSpans_nil_left (ys : List Span) :
    unionSpans [] ys = ys := by
  rfl

/-- info: 'ZedVerify.IntDomainHullSpanUnion.unionSpans_nil_left' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.unionSpans_nil_left

/-- Theorem 10: Adjacent spans `[0, 3]` and `[4, 7]` coalesce into a single canonical span `[0, 7]`. -/
theorem adjacent_spans_coalesce :
    unionSpans [{ lo := 0, hi := 3 }] [{ lo := 4, hi := 7 }] = [{ lo := 0, hi := 7 }] := by
  decide

/-- info: 'ZedVerify.IntDomainHullSpanUnion.adjacent_spans_coalesce' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.adjacent_spans_coalesce

/-- Theorem 11 (Negative Control): Disjoint spans with gap ≥ 2 (`[0, 3]` and `[5, 7]`) do NOT coalesce. -/
theorem neg_disjoint_spans_not_merged :
    unionSpans [{ lo := 0, hi := 3 }] [{ lo := 5, hi := 7 }] =
      [{ lo := 0, hi := 3 }, { lo := 5, hi := 7 }] := by
  decide

/-- info: 'ZedVerify.IntDomainHullSpanUnion.neg_disjoint_spans_not_merged' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.neg_disjoint_spans_not_merged

/-- Theorem 12 (Negative Control): When `hull1` extends outside `hull2`, `hullSubset` is false. -/
theorem neg_hull_not_subset :
    ¬ hullSubset { lo := 0, hi := 10 } { lo := 0, hi := 9 } := by
  simp [hullSubset]

/-- info: 'ZedVerify.IntDomainHullSpanUnion.neg_hull_not_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.IntDomainHullSpanUnion.neg_hull_not_subset

end ZedVerify.IntDomainHullSpanUnion
