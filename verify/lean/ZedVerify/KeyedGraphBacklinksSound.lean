/-
  KeyedGraph(K, V) Backlink Invariant Preservation & Total Lookup Soundness
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 18A.
-/
namespace ZedVerify.KeyedGraphBacklinksSound

/-- A node entry stored in a `KeyedGraph` with payload `val`, outgoing `targets`, and `backlinks`. -/
structure NodeEntry where
  val : Int
  targets : List Nat
  backlinks : List Nat

/-- Pure collection-scoped `KeyedGraph(Nat, Int)` keyed by `Nat` node identifiers. -/
structure KeyedGraph where
  nodes : Nat → Option NodeEntry

/-- Key `k` is live in `g`'s domain. -/
def inDom (g : KeyedGraph) (k : Nat) : Prop := ∃ e, g.nodes k = some e

/-- Directed edge `(u -> c)` exists in `g`. -/
def hasEdge (g : KeyedGraph) (u c : Nat) : Prop := ∃ e, g.nodes u = some e ∧ c ∈ e.targets

/-- Reverse backlink `u ∈ G[c].backlinks` exists in `g`. -/
def hasBacklink (g : KeyedGraph) (c u : Nat) : Prop := ∃ e, g.nodes c = some e ∧ u ∈ e.backlinks

/-- Structural invariant: outgoing edges target live nodes, and `u ∈ G[c].backlinks ↔ (u -> c) ∈ E(G)`. -/
structure BacklinkInv (g : KeyedGraph) : Prop where
  edge_closed : ∀ u c, hasEdge g u c → inDom g c
  backlink_iff : ∀ c u, hasBacklink g c u ↔ hasEdge g u c

/-- Removes all occurrences of `u` from a `Nat` list via structural recursion. -/
def eraseAll (u : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = u then eraseAll u xs else x :: eraseAll u xs

private theorem mem_eraseAll_iff (u x : Nat) (xs : List Nat) :
    x ∈ eraseAll u xs ↔ x ∈ xs ∧ x ≠ u := by
  induction xs with
  | nil => simp [eraseAll]
  | cons y ys ih =>
    unfold eraseAll
    by_cases hy : y = u
    · subst hy; simp [ih]; intro hne hEq; exact False.elim (hne hEq)
    · simp [hy, ih]
      exact ⟨fun h => h.elim (fun r => ⟨Or.inl r, r ▸ hy⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩),
        fun ⟨h, b⟩ => h.elim Or.inl (fun a => Or.inr ⟨a, b⟩)⟩

/-- Constructive membership test on `List Nat`. -/
def elemNat (u : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if x = u then true else elemNat u xs

private theorem elemNat_eq_true_iff (u : Nat) (xs : List Nat) :
    elemNat u xs = true ↔ u ∈ xs := by
  induction xs with
  | nil => simp [elemNat]
  | cons y ys ih =>
    unfold elemNat
    by_cases hy : y = u
    · subst hy; simp
    · simp [hy, ih]; intro h; exact False.elim (hy h.symm)

/-- Inserts `u` at the head of `xs` if not already present (idempotent set insert). -/
def addUnique (u : Nat) (xs : List Nat) : List Nat :=
  if elemNat u xs then xs else u :: xs

private theorem mem_addUnique_iff (u x : Nat) (xs : List Nat) :
    x ∈ addUnique u xs ↔ x = u ∨ x ∈ xs := by
  unfold addUnique
  cases hu : elemNat u xs
  · simp
  · simp only [ite_true]
    have hMem : u ∈ xs := (elemNat_eq_true_iff u xs).mp hu
    exact ⟨Or.inr, fun h => h.elim (fun r => r ▸ hMem) id⟩

/-- Updates a backlink list for child `c` when node `u`'s target set becomes `newTargets`. -/
def syncBacklink (u c : Nat) (newTargets : List Nat) (bls : List Nat) : List Nat :=
  if elemNat c newTargets then addUnique u bls else eraseAll u bls

private theorem mem_syncBacklink_iff (u c x : Nat) (newTargets bls : List Nat) :
    x ∈ syncBacklink u c newTargets bls ↔
      (x = u ∧ c ∈ newTargets) ∨ (x ≠ u ∧ x ∈ bls) := by
  unfold syncBacklink
  cases hc : elemNat c newTargets
  · have hNot : c ∉ newTargets := fun hm => by
      have := (elemNat_eq_true_iff c newTargets).mpr hm; rw [hc] at this; cases this
    simp [hNot, mem_eraseAll_iff, and_comm]
  · have hMem : c ∈ newTargets := (elemNat_eq_true_iff c newTargets).mp hc
    simp only [ite_true, mem_addUnique_iff, hMem, and_true]
    exact ⟨fun h => h.elim Or.inl (fun hbl => if hx : x = u then Or.inl hx else Or.inr ⟨hx, hbl⟩),
      fun h => h.elim Or.inl (fun ⟨_, hbl⟩ => Or.inr hbl)⟩

/-- Empty `KeyedGraph`. -/
def emptyGraph : KeyedGraph := ⟨fun _ => none⟩

/-- Inserts a fresh node `u` with payload `val` and outgoing `targets`, updating backlinks. -/
def insertNode (g : KeyedGraph) (u : Nat) (val : Int) (targets : List Nat) : KeyedGraph :=
  ⟨fun k => if k = u then some ⟨val, targets, []⟩ else match g.nodes k with
    | none => none | some e => some ⟨e.val, e.targets, syncBacklink u k targets e.backlinks⟩⟩

/-- Updates an existing node `u` with `newVal` and `newTargets`, preserving incoming backlinks. -/
def updateNode (g : KeyedGraph) (u : Nat) (newVal : Int) (newTargets : List Nat) : KeyedGraph :=
  ⟨fun k => match g.nodes k with
    | none => none
    | some e =>
      if k = u then some ⟨newVal, newTargets, syncBacklink u u newTargets e.backlinks⟩
      else some ⟨e.val, e.targets, syncBacklink u k newTargets e.backlinks⟩⟩

/-- Removes node `u`, erasing `u` from every remaining node's `targets` and `backlinks`. -/
def removeNode (g : KeyedGraph) (u : Nat) : KeyedGraph :=
  ⟨fun k => if k = u then none else match g.nodes k with
    | none => none | some e => some ⟨e.val, eraseAll u e.targets, eraseAll u e.backlinks⟩⟩

/-- O(1) dense-slot `swapRemove`: overwrites slot `idx` with the tail element and pops the tail. -/
def swapRemove (xs : List Nat) (idx : Nat) : List Nat :=
  if h : idx < xs.length then
    if idx + 1 = xs.length then xs.dropLast
    else (xs.set idx (xs[xs.length - 1]'(by omega))).dropLast
  else xs

private theorem inDom_updateNode_of_inDom {g : KeyedGraph} {u c : Nat} {v : Int} {ts : List Nat}
    (hc : inDom g c) : inDom (updateNode g u v ts) c := by
  rcases hc with ⟨ec, hec⟩
  by_cases hcu : c = u
  · subst hcu
    exact ⟨⟨v, ts, syncBacklink c c ts ec.backlinks⟩, by simp [updateNode, hec]⟩
  · exact ⟨⟨ec.val, ec.targets, syncBacklink u c ts ec.backlinks⟩, by simp [updateNode, hec, hcu]⟩

private theorem inDom_insertNode_of_inDom {g : KeyedGraph} {u c : Nat} {v : Int} {ts : List Nat}
    (hFresh : ¬ inDom g u) (hc : inDom g c) : inDom (insertNode g u v ts) c := by
  rcases hc with ⟨ec, hec⟩
  have hcu : c ≠ u := fun hEq => hFresh (hEq ▸ ⟨ec, hec⟩)
  exact ⟨⟨ec.val, ec.targets, syncBacklink u c ts ec.backlinks⟩, by simp [insertNode, hcu, hec]⟩

private theorem nodup_getElem_inj {xs : List Nat} (hNd : xs.Nodup) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hEq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons y ys ih =>
    rw [List.nodup_cons] at hNd
    cases i <;> cases j
    · rfl
    · simp at hEq; exact False.elim (hNd.1 (hEq ▸ List.getElem_mem (by simp at hj; omega)))
    · simp at hEq; exact False.elim (hNd.1 (hEq.symm ▸ List.getElem_mem (by simp at hi; omega)))
    · simp at hEq; have := ih hNd.2 (by simp at hi; omega) (by simp at hj; omega) hEq; omega

/-- Theorem 1: The empty `KeyedGraph` satisfies `BacklinkInv`. -/
theorem empty_preserves_inv : BacklinkInv emptyGraph := by
  constructor
  · intro u c ⟨e, he, _⟩; simp [emptyGraph] at he
  · intro c u; simp [hasBacklink, hasEdge, emptyGraph]
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.empty_preserves_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.empty_preserves_inv

/-- Theorem 2: Inserting a fresh node `u` with targets in `dom(g)` preserves `BacklinkInv`. -/
theorem insert_preserves_inv (g : KeyedGraph) (u : Nat) (val : Int) (targets : List Nat)
    (hInv : BacklinkInv g) (hFresh : ¬ inDom g u) (hTgt : ∀ c ∈ targets, inDom g c) :
    BacklinkInv (insertNode g u val targets) := by
  constructor
  · intro w c ⟨ew, hew, hc⟩
    unfold insertNode at hew
    by_cases hwu : w = u
    · subst hwu; simp at hew; subst hew
      exact inDom_insertNode_of_inDom hFresh (hTgt c hc)
    · simp [hwu] at hew
      cases hgw : g.nodes w with
      | none => simp [hgw] at hew
      | some e0 =>
        simp [hgw] at hew; subst hew
        exact inDom_insertNode_of_inDom hFresh (hInv.edge_closed w c ⟨e0, hgw, hc⟩)
  · intro c w
    constructor
    · rintro ⟨ec, hec, hw⟩
      unfold insertNode at hec
      by_cases hcu : c = u
      · subst hcu; simp at hec; subst hec; simp at hw
      · simp [hcu] at hec
        cases hgc : g.nodes c with
        | none => simp [hgc] at hec
        | some e0 =>
          simp [hgc] at hec; subst hec
          rw [mem_syncBacklink_iff] at hw
          rcases hw with ⟨rfl, hcTgt⟩ | ⟨hne, hbl0⟩
          · exact ⟨⟨val, targets, []⟩, by simp [insertNode], hcTgt⟩
          · rcases (hInv.backlink_iff c w).mp ⟨e0, hgc, hbl0⟩ with ⟨ew0, hew0, hcMem⟩
            exact ⟨⟨ew0.val, ew0.targets, syncBacklink u w targets ew0.backlinks⟩,
              by simp [insertNode, hne, hew0], hcMem⟩
    · rintro ⟨ew, hew, hc⟩
      unfold insertNode at hew
      by_cases hwu : w = u
      · subst hwu; simp at hew; subst hew
        rcases hTgt c hc with ⟨ec, hec⟩
        have hcu : c ≠ w := fun hEq => hFresh (hEq ▸ ⟨ec, hec⟩)
        refine ⟨⟨ec.val, ec.targets, syncBacklink w c targets ec.backlinks⟩,
          by simp [insertNode, hcu, hec], ?_⟩
        rw [mem_syncBacklink_iff]; exact Or.inl ⟨rfl, hc⟩
      · simp [hwu] at hew
        cases hgw : g.nodes w with
        | none => simp [hgw] at hew
        | some e0 =>
          simp [hgw] at hew; subst hew
          rcases (hInv.backlink_iff c w).mpr ⟨e0, hgw, hc⟩ with ⟨ec, hec, hblMem⟩
          have hcu : c ≠ u := fun hEq => hFresh (hEq ▸ hInv.edge_closed w c ⟨e0, hgw, hc⟩)
          refine ⟨⟨ec.val, ec.targets, syncBacklink u c targets ec.backlinks⟩,
            by simp [insertNode, hcu, hec], ?_⟩
          rw [mem_syncBacklink_iff]; exact Or.inr ⟨hwu, hblMem⟩
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.insert_preserves_inv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.insert_preserves_inv

/-- Theorem 3: Updating a live node `u` with targets in `dom(g)` preserves `BacklinkInv`. -/
theorem update_preserves_inv (g : KeyedGraph) (u : Nat) (newVal : Int) (newTargets : List Nat)
    (hInv : BacklinkInv g) (hLiveU : inDom g u) (hTgt : ∀ c ∈ newTargets, inDom g c) :
    BacklinkInv (updateNode g u newVal newTargets) := by
  constructor
  · intro w c ⟨ew, hew, hc⟩
    unfold updateNode at hew
    cases hgw : g.nodes w with
    | none => simp [hgw] at hew
    | some e0 =>
      simp [hgw] at hew
      by_cases hwu : w = u
      · subst hwu; simp at hew; subst hew
        exact inDom_updateNode_of_inDom (hTgt c hc)
      · simp [hwu] at hew; subst hew
        exact inDom_updateNode_of_inDom (hInv.edge_closed w c ⟨e0, hgw, hc⟩)
  · intro c w
    constructor
    · rintro ⟨ec, hec, hw⟩
      unfold updateNode at hec
      cases hgc : g.nodes c with
      | none => simp [hgc] at hec
      | some ec0 =>
        simp [hgc] at hec
        have hBlEq : ec.backlinks = syncBacklink u c newTargets ec0.backlinks := by
          by_cases hcu : c = u
          · subst hcu; simp at hec; subst hec; rfl
          · simp [hcu] at hec; subst hec; rfl
        rw [hBlEq, mem_syncBacklink_iff] at hw
        rcases hw with ⟨rfl, hcTgt⟩ | ⟨hne, hbl0⟩
        · rcases hLiveU with ⟨eu0, heu0⟩
          exact ⟨⟨newVal, newTargets, syncBacklink w w newTargets eu0.backlinks⟩,
            by simp [updateNode, heu0], hcTgt⟩
        · rcases (hInv.backlink_iff c w).mp ⟨ec0, hgc, hbl0⟩ with ⟨ew0, hew0, hcMem⟩
          exact ⟨⟨ew0.val, ew0.targets, syncBacklink u w newTargets ew0.backlinks⟩,
            by simp [updateNode, hew0, hne], hcMem⟩
    · rintro ⟨ew, hew, hc⟩
      unfold updateNode at hew
      cases hgw : g.nodes w with
      | none => simp [hgw] at hew
      | some ew0 =>
        simp [hgw] at hew
        by_cases hwu : w = u
        · subst hwu; simp at hew; subst hew
          rcases hTgt c hc with ⟨ec0, hec0⟩
          by_cases hcw : c = w
          · subst hcw
            refine ⟨⟨newVal, newTargets, syncBacklink c c newTargets ec0.backlinks⟩,
              by simp [updateNode, hec0], ?_⟩
            rw [mem_syncBacklink_iff]; exact Or.inl ⟨rfl, hc⟩
          · refine ⟨⟨ec0.val, ec0.targets, syncBacklink w c newTargets ec0.backlinks⟩,
              by simp [updateNode, hec0, hcw], ?_⟩
            rw [mem_syncBacklink_iff]; exact Or.inl ⟨rfl, hc⟩
        · simp [hwu] at hew; subst hew
          rcases (hInv.backlink_iff c w).mpr ⟨ew0, hgw, hc⟩ with ⟨ec0, hec0, hblMem⟩
          by_cases hcu : c = u
          · subst hcu
            refine ⟨⟨newVal, newTargets, syncBacklink c c newTargets ec0.backlinks⟩,
              by simp [updateNode, hec0], ?_⟩
            rw [mem_syncBacklink_iff]; exact Or.inr ⟨hwu, hblMem⟩
          · refine ⟨⟨ec0.val, ec0.targets, syncBacklink u c newTargets ec0.backlinks⟩,
              by simp [updateNode, hec0, hcu], ?_⟩
            rw [mem_syncBacklink_iff]; exact Or.inr ⟨hwu, hblMem⟩
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.update_preserves_inv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.update_preserves_inv

/-- Theorem 4: Removing any node `u` preserves `BacklinkInv`. -/
theorem remove_preserves_inv (g : KeyedGraph) (u : Nat) (hInv : BacklinkInv g) :
    BacklinkInv (removeNode g u) := by
  constructor
  · intro w c ⟨ew, hew, hc⟩
    unfold removeNode at hew
    by_cases hwu : w = u
    · simp [hwu] at hew
    · simp [hwu] at hew
      cases hgw : g.nodes w with
      | none => simp [hgw] at hew
      | some e0 =>
        simp [hgw] at hew; subst hew
        rw [mem_eraseAll_iff] at hc
        rcases hInv.edge_closed w c ⟨e0, hgw, hc.1⟩ with ⟨ec, hec⟩
        exact ⟨⟨ec.val, eraseAll u ec.targets, eraseAll u ec.backlinks⟩,
          by simp [removeNode, hc.2, hec]⟩
  · intro c w
    constructor
    · rintro ⟨ec, hec, hw⟩
      unfold removeNode at hec
      by_cases hcu : c = u
      · simp [hcu] at hec
      · simp [hcu] at hec
        cases hgc : g.nodes c with
        | none => simp [hgc] at hec
        | some ec0 =>
          simp [hgc] at hec; subst hec
          rw [mem_eraseAll_iff] at hw
          rcases (hInv.backlink_iff c w).mp ⟨ec0, hgc, hw.1⟩ with ⟨ew0, hew0, hcMem⟩
          refine ⟨⟨ew0.val, eraseAll u ew0.targets, eraseAll u ew0.backlinks⟩,
            by simp [removeNode, hw.2, hew0], ?_⟩
          rw [mem_eraseAll_iff]; exact ⟨hcMem, hcu⟩
    · rintro ⟨ew, hew, hc⟩
      unfold removeNode at hew
      by_cases hwu : w = u
      · simp [hwu] at hew
      · simp [hwu] at hew
        cases hgw : g.nodes w with
        | none => simp [hgw] at hew
        | some ew0 =>
          simp [hgw] at hew; subst hew
          rw [mem_eraseAll_iff] at hc
          rcases (hInv.backlink_iff c w).mpr ⟨ew0, hgw, hc.1⟩ with ⟨ec0, hec0, hwMem⟩
          refine ⟨⟨ec0.val, eraseAll u ec0.targets, eraseAll u ec0.backlinks⟩,
            by simp [removeNode, hc.2, hec0], ?_⟩
          rw [mem_eraseAll_iff]; exact ⟨hwMem, hwu⟩
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.remove_preserves_inv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.remove_preserves_inv

/-- Theorem 5: Removing `u` completely erases `u` from the domain and every node's backlinks. -/
theorem remove_erases_node_and_backlinks (g : KeyedGraph) (u : Nat) :
    ¬ inDom (removeNode g u) u ∧ ∀ c, ¬ hasBacklink (removeNode g u) c u := by
  constructor
  · rintro ⟨e, he⟩; simp [removeNode] at he
  · intro c ⟨ec, hec, hu⟩
    unfold removeNode at hec
    by_cases hcu : c = u
    · simp [hcu] at hec
    · simp [hcu] at hec
      cases hgc : g.nodes c with
      | none => simp [hgc] at hec
      | some ec0 =>
        simp [hgc] at hec; subst hec
        rw [mem_eraseAll_iff] at hu; exact hu.2 rfl
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.remove_erases_node_and_backlinks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.remove_erases_node_and_backlinks

/-- Theorem 6: Totality of backlink lookup — every backlink key `u ∈ G[c].backlinks` is live. -/
theorem backlink_lookup_total_in_dom (g : KeyedGraph) (hInv : BacklinkInv g) (c u : Nat)
    (hBl : hasBacklink g c u) : inDom g u := by
  rcases (hInv.backlink_iff c u).mp hBl with ⟨eu, heu, _⟩
  exact ⟨eu, heu⟩
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.backlink_lookup_total_in_dom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.backlink_lookup_total_in_dom

/-- Theorem 7: Zero `#notFound` — following any backlink key `u` never yields `none`. -/
theorem backlink_lookup_zero_not_found (g : KeyedGraph) (hInv : BacklinkInv g) (c u : Nat)
    (hBl : hasBacklink g c u) : g.nodes u ≠ none := by
  rcases backlink_lookup_total_in_dom g hInv c u hBl with ⟨eu, heu⟩
  simp [heu]
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.backlink_lookup_zero_not_found' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.backlink_lookup_zero_not_found

/-- Statically total backlink dereference returning `NodeEntry` directly (zero `#notFound`). -/
def followBacklinkTotal (g : KeyedGraph) (hInv : BacklinkInv g) (c u : Nat)
    (hBl : hasBacklink g c u) : NodeEntry :=
  match h : g.nodes u with
  | some e => e
  | none => False.elim (backlink_lookup_zero_not_found g hInv c u hBl h)

/-- Theorem 8: Total backlink dereference agrees identically with `g.nodes u`. -/
theorem follow_backlink_total_sound (g : KeyedGraph) (hInv : BacklinkInv g) (c u : Nat)
    (hBl : hasBacklink g c u) :
    g.nodes u = some (followBacklinkTotal g hInv c u hBl) := by
  unfold followBacklinkTotal
  split
  · rename_i e he; exact he
  · rename_i hnone; exact False.elim (backlink_lookup_zero_not_found g hInv c u hBl hnone)
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.follow_backlink_total_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.follow_backlink_total_sound

/-- Theorem 9: Outgoing edge target lookup is also statically total (zero `#notFound`). -/
theorem edge_target_lookup_zero_not_found (g : KeyedGraph) (hInv : BacklinkInv g) (u c : Nat)
    (hEdge : hasEdge g u c) : g.nodes c ≠ none := by
  rcases hInv.edge_closed u c hEdge with ⟨ec, hec⟩
  simp [hec]
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.edge_target_lookup_zero_not_found' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.edge_target_lookup_zero_not_found

/-- Theorem 10: Dense-slot `swapRemove` reduces length by exactly 1 for any valid slot `idx`. -/
theorem swap_remove_length (xs : List Nat) (idx : Nat) (h : idx < xs.length) :
    (swapRemove xs idx).length = xs.length - 1 := by
  unfold swapRemove
  simp only [dite_eq_left h]
  by_cases hLast : idx + 1 = xs.length
  · simp [hLast, List.length_dropLast]
  · simp [hLast, List.length_dropLast, List.length_set]
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.swap_remove_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.swap_remove_length

/-- Theorem 11: Dense-slot `swapRemove` places the tail element at slot `idx` (O(1) back-patch). -/
theorem swap_remove_moved_elem (xs : List Nat) (idx : Nat) (h : idx + 1 < xs.length) :
    (swapRemove xs idx)[idx]? = xs[xs.length - 1]? := by
  have hLt : idx < xs.length := by omega
  have hNe : idx + 1 ≠ xs.length := by omega
  unfold swapRemove
  simp only [dite_eq_left hLt, ite_eq_right hNe]
  have hIdxDrop : idx < (xs.set idx (xs[xs.length - 1]'(by omega))).dropLast.length := by
    simp [List.length_dropLast, List.length_set]; omega
  rw [List.getElem?_eq_getElem hIdxDrop, List.getElem_dropLast]
  rw [List.getElem_set_self (by rw [List.length_set]; omega), List.getElem?_eq_getElem (by omega)]
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.swap_remove_moved_elem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.swap_remove_moved_elem

/-- Theorem 12: Dense-slot `swapRemove` preserves exact membership on `Nodup` backlink arrays. -/
theorem swap_remove_mem_iff (xs : List Nat) (idx : Nat) (hNd : xs.Nodup) (h : idx < xs.length)
    (x : Nat) : x ∈ swapRemove xs idx ↔ x ∈ xs ∧ x ≠ xs[idx] := by
  unfold swapRemove
  simp only [dite_eq_left h]
  by_cases hLast : idx + 1 = xs.length
  · simp only [ite_eq_left hLast]
    constructor
    · intro hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
      rw [List.length_dropLast] at hi; rw [List.getElem_dropLast]
      refine ⟨List.getElem_mem (by omega), fun hEq => ?_⟩
      have := nodup_getElem_inj hNd (by omega) h hEq; omega
    · rintro ⟨hx, hne⟩; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
      have hiLt : i < xs.length - 1 := by
        have : i ≠ idx := fun hEq => hne (by subst hEq; rfl)
        omega
      rw [List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_dropLast]; exact hiLt, by rw [List.getElem_dropLast]⟩
  · simp only [ite_eq_right hLast]
    have hLastLt : xs.length - 1 < xs.length := by omega
    constructor
    · intro hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
      rw [List.length_dropLast, List.length_set] at hi; rw [List.getElem_dropLast]
      by_cases hiIdx : i = idx
      · subst hiIdx; rw [List.getElem_set_self (by rw [List.length_set]; exact h)]
        refine ⟨List.getElem_mem hLastLt, fun hEq => ?_⟩
        have := nodup_getElem_inj hNd hLastLt h hEq; omega
      · rw [List.getElem_set_ne (Ne.symm hiIdx)]
        refine ⟨List.getElem_mem (by omega), fun hEq => ?_⟩
        exact hiIdx (nodup_getElem_inj hNd (by omega) h hEq)
    · rintro ⟨hx, hne⟩; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
      have hiNeIdx : i ≠ idx := fun hEq => hne (by subst hEq; rfl)
      by_cases hiLast : i = xs.length - 1
      · subst hiLast; rw [List.mem_iff_getElem]
        exact ⟨idx, by rw [List.length_dropLast, List.length_set]; omega,
          by rw [List.getElem_dropLast, List.getElem_set_self (by rw [List.length_set]; exact h)]⟩
      · rw [List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_dropLast, List.length_set]; omega,
          by rw [List.getElem_dropLast, List.getElem_set_ne (Ne.symm hiNeIdx)]⟩
/--
info: 'ZedVerify.KeyedGraphBacklinksSound.swap_remove_mem_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.KeyedGraphBacklinksSound.swap_remove_mem_iff

end ZedVerify.KeyedGraphBacklinksSound
