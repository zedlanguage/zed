/-
  Zero-Trust Lean 4 Proofs (`--trust=0 -DwarningAsError=true`):
  (1) 8-Byte Nullable Pointer-Niche Encoding: strict bijection between
      `#leaf | (Tree, Tree)` (and general 1-unit + 1-pointer algebraic unions)
      and 8-byte aligned nullable pointer words (`0` = `#leaf`, non-zero
      8-byte-aligned 64-bit address = heap pair) with zero tag collision.
  (2) 16-Byte Fixed-Size Slab Allocation: 8-byte alignment preservation,
      strict 16-byte byte-range disjointness of live tree nodes, bump
      allocation non-interference, and Perceus `rc == 1` in-place reuse
      soundness without use-after-free (plus fail-closed rejection of
      shared `rc >= 2` and free slots).
  (3) Structural Tree Equality, Size, and Checksum Preservation across
      boxed `BoxedTree` vs 8-byte pointer-niche slab representations.
-/
namespace ZedVerify.NichePointerSlabSound

/-! ## 1. 8-Byte Nullable Pointer-Niche Bijection & Zero Tag Collision -/

def word64Limit : Nat := 2 ^ 64
def ptrAlign : Nat := 8
def slabNodeBytes : Nat := 16
def nullNiche : Nat := 0

/-- Pure-core bijection predicate (no external library dependency). -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- General 1-unit + 1-pointer algebraic union (`#leaf | Ptr`). -/
inductive UnitPtrUnion (Ptr : Type) where
  | unit : UnitPtrUnion Ptr
  | ptr : Ptr → UnitPtrUnion Ptr
  deriving DecidableEq, Repr

/-- Valid non-null 8-byte-aligned 64-bit heap pointer. -/
structure NonNullAlignedPtr where
  addr : Nat
  neZero : addr ≠ 0
  aligned8 : addr % 8 = 0
  inRange64 : addr < word64Limit
  deriving DecidableEq

/-- Valid 8-byte nullable pointer-niche word (`0` = unit/leaf, non-zero = aligned ptr). -/
structure NicheWord where
  raw : Nat
  aligned8 : raw % 8 = 0
  inRange64 : raw < word64Limit
  deriving DecidableEq

/-- Encode a 1-unit + 1-pointer union into an 8-byte nullable pointer-niche word. -/
def encodeNiche : UnitPtrUnion NonNullAlignedPtr → NicheWord
  | .unit => ⟨0, by decide, by decide⟩
  | .ptr p => ⟨p.addr, p.aligned8, p.inRange64⟩

/-- Decode an 8-byte nullable pointer-niche word back to a 1-unit + 1-pointer union. -/
def decodeNiche (w : NicheWord) : UnitPtrUnion NonNullAlignedPtr :=
  if h : w.raw = 0 then
    .unit
  else
    .ptr ⟨w.raw, h, w.aligned8, w.inRange64⟩

theorem encodeNiche_unit_is_zero :
    (encodeNiche .unit).raw = nullNiche := rfl

theorem encodeNiche_ptr_nonzero (p : NonNullAlignedPtr) :
    (encodeNiche (.ptr p)).raw ≠ nullNiche := p.neZero

theorem encodeNiche_ptr_aligned8 (p : NonNullAlignedPtr) :
    (encodeNiche (.ptr p)).raw % ptrAlign = 0 := p.aligned8

theorem encodeNiche_zero_tag_collision (p : NonNullAlignedPtr) :
    encodeNiche .unit ≠ encodeNiche (.ptr p) := by
  intro h
  have hraw : (encodeNiche .unit).raw = (encodeNiche (.ptr p)).raw := congrArg NicheWord.raw h
  exact p.neZero hraw.symm

theorem decodeNiche_encodeNiche (u : UnitPtrUnion NonNullAlignedPtr) :
    decodeNiche (encodeNiche u) = u := by
  cases u with
  | unit => simp [encodeNiche, decodeNiche]
  | ptr p =>
    simp [encodeNiche, decodeNiche, p.neZero]

theorem encodeNiche_decodeNiche (w : NicheWord) :
    encodeNiche (decodeNiche w) = w := by
  unfold decodeNiche
  split
  · rename_i h
    cases w
    simp [encodeNiche] at h ⊢
    exact h.symm
  · rfl

theorem encodeNiche_injective {u1 u2 : UnitPtrUnion NonNullAlignedPtr}
    (h : encodeNiche u1 = encodeNiche u2) : u1 = u2 := by
  have h' := congrArg decodeNiche h
  rw [decodeNiche_encodeNiche, decodeNiche_encodeNiche] at h'
  exact h'

theorem encodeNiche_surjective (w : NicheWord) :
    ∃ u : UnitPtrUnion NonNullAlignedPtr, encodeNiche u = w :=
  ⟨decodeNiche w, encodeNiche_decodeNiche w⟩

theorem encodeNiche_bijective :
    IsBijective encodeNiche :=
  ⟨fun _ _ h => encodeNiche_injective h, encodeNiche_surjective⟩

theorem niche_discriminator_exact (u : UnitPtrUnion NonNullAlignedPtr) :
    (encodeNiche u).raw = nullNiche ↔ u = .unit := by
  cases u with
  | unit => simp [encodeNiche, nullNiche]
  | ptr p =>
    simp [encodeNiche, nullNiche, p.neZero]

theorem niche_word_fits_8_bytes (w : NicheWord) :
    w.raw < 2 ^ (8 * 8) := w.inRange64

theorem neg_null_and_unaligned_cannot_be_ptr :
    (¬ ∃ p : NonNullAlignedPtr, p.addr = 0) ∧
    (¬ ∃ p : NonNullAlignedPtr, p.addr = 12) := by
  constructor
  · rintro ⟨p, hp⟩
    exact p.neZero hp
  · rintro ⟨p, hp⟩
    have ha := p.aligned8
    rw [hp] at ha
    omega

/-! ## 2. 16-Byte Fixed-Size Slab Allocation, Disjointness & Perceus `rc == 1` Reuse -/

/-- Byte address of slot `s` in a 16-byte fixed-size slab rooted at `base`. -/
def slotAddr (base s : Nat) : Nat := base + s * slabNodeBytes

/-- Recover slot index from a slab address (valid when `addr >= base`). -/
def addrToSlot (base addr : Nat) : Nat := (addr - base) / slabNodeBytes

/-- 16-byte fixed-size tree node stored in a slab slot (two 8-byte niche words + Perceus rc). -/
structure SlabNode where
  left : Nat
  right : Nat
  rc : Nat
  deriving DecidableEq, Repr

/-- Fixed-size 16-byte node slab with bump allocator watermark and Perceus reference counts. -/
structure Slab where
  base : Nat
  baseNeZero : base ≠ 0
  baseAligned16 : base % slabNodeBytes = 0
  capacity : Nat
  inRange : base + capacity * slabNodeBytes < word64Limit
  nodes : Nat → Option SlabNode
  nextFree : Nat
  nextFreeLeCap : nextFree ≤ capacity
  liveBelowBump : ∀ s, nodes s ≠ none → s < nextFree

theorem slotAddr_ne_zero {base : Nat} (hb : base ≠ 0) (s : Nat) :
    slotAddr base s ≠ 0 := by
  unfold slotAddr slabNodeBytes
  omega

theorem slotAddr_aligned16 {base : Nat} (ha : base % slabNodeBytes = 0) (s : Nat) :
    slotAddr base s % slabNodeBytes = 0 := by
  unfold slotAddr slabNodeBytes at *
  omega

theorem slotAddr_aligned8 {base : Nat} (ha : base % slabNodeBytes = 0) (s : Nat) :
    slotAddr base s % ptrAlign = 0 := by
  unfold slotAddr slabNodeBytes ptrAlign at *
  omega

theorem slotAddr_inRange64 {base cap s : Nat}
    (hr : base + cap * slabNodeBytes < word64Limit) (hs : s < cap) :
    slotAddr base s < word64Limit := by
  unfold slotAddr slabNodeBytes at *
  have hmul : s * 16 ≤ cap * 16 := Nat.mul_le_mul_right 16 (Nat.le_of_lt hs)
  omega

theorem slotAddr_injective {base s1 s2 : Nat}
    (h : slotAddr base s1 = slotAddr base s2) : s1 = s2 := by
  unfold slotAddr slabNodeBytes at h
  omega

theorem addrToSlot_slotAddr (base s : Nat) :
    addrToSlot base (slotAddr base s) = s := by
  unfold addrToSlot slotAddr slabNodeBytes
  omega

theorem slotAddr_disjoint_16b_ranges {base s1 s2 o1 o2 : Nat}
    (hne : s1 ≠ s2) (ho1 : o1 < slabNodeBytes) (ho2 : o2 < slabNodeBytes) :
    slotAddr base s1 + o1 ≠ slotAddr base s2 + o2 := by
  unfold slotAddr slabNodeBytes at *
  omega

/-- Construct a valid 8-byte-aligned non-null pointer for any in-bounds slab slot. -/
def slotToPtr (st : Slab) (s : Nat) (hs : s < st.capacity) : NonNullAlignedPtr :=
  ⟨slotAddr st.base s,
   slotAddr_ne_zero st.baseNeZero s,
   slotAddr_aligned8 st.baseAligned16 s,
   slotAddr_inRange64 st.inRange hs⟩

theorem slotToNiche_never_collides_leaf (st : Slab) (s : Nat) (hs : s < st.capacity) :
    encodeNiche (.ptr (slotToPtr st s hs)) ≠ encodeNiche .unit := by
  intro h
  exact encodeNiche_zero_tag_collision (slotToPtr st s hs) h.symm

/-- Fresh bump allocation of a 16-byte slab node with `rc = 1`. -/
def slabAllocFresh (st : Slab) (l r : Nat) (hcap : st.nextFree < st.capacity) : Slab :=
  { base := st.base
    baseNeZero := st.baseNeZero
    baseAligned16 := st.baseAligned16
    capacity := st.capacity
    inRange := st.inRange
    nodes := fun s => if s = st.nextFree then some ⟨l, r, 1⟩ else st.nodes s
    nextFree := st.nextFree + 1
    nextFreeLeCap := hcap
    liveBelowBump := by
      intro s hs
      by_cases heq : s = st.nextFree
      · omega
      · simp [heq] at hs
        have hlt := st.liveBelowBump s hs
        omega }

theorem slabAllocFresh_slot_was_free (st : Slab) :
    st.nodes st.nextFree = none := by
  cases h : st.nodes st.nextFree with
  | none => rfl
  | some v =>
    have hlt := st.liveBelowBump st.nextFree (by simp [h])
    omega

theorem slabAllocFresh_writes_rc1 (st : Slab) (l r : Nat) (hcap : st.nextFree < st.capacity) :
    (slabAllocFresh st l r hcap).nodes st.nextFree = some ⟨l, r, 1⟩ := by
  simp [slabAllocFresh]

theorem slabAllocFresh_preserves_other_slots (st : Slab) (l r : Nat)
    (hcap : st.nextFree < st.capacity) {s : Nat} (hne : s ≠ st.nextFree) :
    (slabAllocFresh st l r hcap).nodes s = st.nodes s := by
  simp [slabAllocFresh, hne]

/-- Uniqueness invariant for Perceus `rc == 1` reuse: no other live slab node points to `s`. -/
def noExternalRefsTo (st : Slab) (s : Nat) : Prop :=
  ∀ s' n', s' ≠ s → st.nodes s' = some n' → n'.rc ≥ 1 →
    n'.left ≠ slotAddr st.base s ∧ n'.right ≠ slotAddr st.base s

/-- In-place update of an already-allocated slot (used by Perceus `rc == 1` reuse). -/
def slabUpdateSlot (st : Slab) (s : Nat) (hs : s < st.nextFree) (newNode : SlabNode) : Slab :=
  { base := st.base
    baseNeZero := st.baseNeZero
    baseAligned16 := st.baseAligned16
    capacity := st.capacity
    inRange := st.inRange
    nodes := fun k => if k = s then some newNode else st.nodes k
    nextFree := st.nextFree
    nextFreeLeCap := st.nextFreeLeCap
    liveBelowBump := by
      intro k hk
      by_cases heq : k = s
      · omega
      · simp [heq] at hk
        exact st.liveBelowBump k hk }

/-- Perceus `rc == 1` in-place reuse: succeeds iff slot `s` is live with `rc = 1`. -/
def tryReuseUnique (st : Slab) (s : Nat) (l' r' : Nat) : Option Slab :=
  if hs : s < st.nextFree then
    match st.nodes s with
    | none => none
    | some n =>
      if n.rc = 1 then
        some (slabUpdateSlot st s hs ⟨l', r', 1⟩)
      else
        none
  else
    none

theorem perceus_reuse_rc1_succeeds {st : Slab} {s l' r' : Nat} {n : SlabNode}
    (hslot : st.nodes s = some n) (hrc : n.rc = 1) :
    ∃ st', tryReuseUnique st s l' r' = some st' ∧
      st'.nodes s = some ⟨l', r', 1⟩ ∧
      st'.nextFree = st.nextFree ∧
      st'.base = st.base ∧
      st'.capacity = st.capacity := by
  have hs : s < st.nextFree := st.liveBelowBump s (by simp [hslot])
  refine ⟨slabUpdateSlot st s hs ⟨l', r', 1⟩, ?_, ?_, rfl, rfl, rfl⟩
  · simp [tryReuseUnique, hs, hslot, hrc]
  · simp [slabUpdateSlot]

theorem perceus_reuse_preserves_other_slots {st st' : Slab} {s s' l' r' : Nat}
    (hreuse : tryReuseUnique st s l' r' = some st') (hne : s' ≠ s) :
    st'.nodes s' = st.nodes s' := by
  unfold tryReuseUnique at hreuse
  split at hreuse
  · split at hreuse
    · contradiction
    · split at hreuse
      · injection hreuse with hst
        rw [← hst]
        simp [slabUpdateSlot, hne]
      · contradiction
  · contradiction

theorem perceus_reuse_no_uaf {st st' : Slab} {s l' r' : Nat}
    (hreuse : tryReuseUnique st s l' r' = some st')
    (huniq : noExternalRefsTo st s) :
    noExternalRefsTo st' s := by
  have hbase : st'.base = st.base := by
    unfold tryReuseUnique at hreuse
    split at hreuse
    · split at hreuse
      · contradiction
      · split at hreuse
        · injection hreuse with hst; rw [← hst]; rfl
        · contradiction
    · contradiction
  intro s' n' hne hslot' hrc'
  have hslot : st.nodes s' = some n' := by
    rw [← perceus_reuse_preserves_other_slots hreuse hne]
    exact hslot'
  rw [hbase]
  exact huniq s' n' hne hslot hrc'

theorem perceus_reuse_rejects_shared {st : Slab} {s l' r' : Nat} {n : SlabNode}
    (hslot : st.nodes s = some n) (hshared : n.rc ≥ 2) :
    tryReuseUnique st s l' r' = none := by
  unfold tryReuseUnique
  have hne1 : n.rc ≠ 1 := by omega
  by_cases hs : s < st.nextFree
  · simp [hs, hslot, hne1]
  · simp [hs]

theorem perceus_reuse_rejects_free {st : Slab} {s l' r' : Nat}
    (hfree : st.nodes s = none) :
    tryReuseUnique st s l' r' = none := by
  unfold tryReuseUnique
  by_cases hs : s < st.nextFree
  · simp [hs, hfree]
  · simp [hs]

/-! ## 3. Structural Tree Equality, Size & Checksum Preservation (Boxed vs Niche) -/

/-- Reference boxed algebraic binary tree (`#leaf | (Tree, Tree)`). -/
inductive BoxedTree where
  | leaf : BoxedTree
  | node : BoxedTree → BoxedTree → BoxedTree
  deriving DecidableEq, Repr

/-- Number of internal 16B slab nodes required for a `BoxedTree`. -/
def BoxedTree.internalCount : BoxedTree → Nat
  | .leaf => 0
  | .node l r => 1 + l.internalCount + r.internalCount

/-- Total structural size (leaves + internal nodes). -/
def BoxedTree.treeSize : BoxedTree → Nat
  | .leaf => 1
  | .node l r => 1 + l.treeSize + r.treeSize

/-- Tree height (`leaf => 0`, `node l r => 1 + max l.height r.height`). -/
def BoxedTree.height : BoxedTree → Nat
  | .leaf => 0
  | .node l r => 1 + max l.height r.height

/-- Order-sensitive structural checksum distinguishing left vs right subtrees. -/
def BoxedTree.checksum : BoxedTree → Nat
  | .leaf => 1
  | .node l r => 1 + 3 * l.checksum + 7 * r.checksum

/-- Relational specification: 8-byte niche word `w` in `slab` represents `BoxedTree` `t`. -/
inductive Represents (st : Slab) : Nat → BoxedTree → Prop where
  | leaf : Represents st nullNiche .leaf
  | node {s : Nat} {n : SlabNode} {l r : BoxedTree}
      (hs : s < st.capacity)
      (hslot : st.nodes s = some n)
      (hrc : n.rc ≥ 1)
      (hl : Represents st n.left l)
      (hr : Represents st n.right r) :
      Represents st (slotAddr st.base s) (.node l r)

theorem represents_inv_leaf {st : Slab} {t : BoxedTree}
    (h : Represents st nullNiche t) : t = .leaf := by
  generalize hw : nullNiche = w at h
  cases h with
  | leaf => rfl
  | @node s _ _ _ _ _ _ _ _ =>
    exact False.elim (slotAddr_ne_zero st.baseNeZero s hw.symm)

theorem represents_inv_node {st : Slab} {s : Nat} {t : BoxedTree}
    (h : Represents st (slotAddr st.base s) t) :
    ∃ n l r, s < st.capacity ∧ st.nodes s = some n ∧ n.rc ≥ 1 ∧
      t = .node l r ∧ Represents st n.left l ∧ Represents st n.right r := by
  generalize hw : slotAddr st.base s = w at h
  cases h with
  | leaf =>
    exact False.elim (slotAddr_ne_zero st.baseNeZero s hw)
  | @node s' n l r hs hslot hrc hl hr =>
    have hsEq : s = s' := slotAddr_injective hw
    subst hsEq
    exact ⟨n, l, r, hs, hslot, hrc, rfl, hl, hr⟩

theorem represents_deterministic {st : Slab} {w : Nat} {t1 t2 : BoxedTree}
    (h1 : Represents st w t1) (h2 : Represents st w t2) : t1 = t2 := by
  induction h1 generalizing t2 with
  | leaf => exact (represents_inv_leaf h2).symm
  | @node s1 n1 l1 r1 hs1 hslot1 hrc1 hl1 hr1 ihl ihr =>
    rcases represents_inv_node h2 with ⟨n2, l2, r2, _, hslot2, _, ht2, hl2, hr2⟩
    rw [hslot1] at hslot2
    injection hslot2 with hnEq
    subst hnEq
    rw [ht2, ihl hl2, ihr hr2]

theorem represents_valid_niche_word {st : Slab} {w : Nat} {t : BoxedTree}
    (h : Represents st w t) : w % ptrAlign = 0 ∧ w < word64Limit := by
  cases h with
  | leaf => exact ⟨by decide, by decide⟩
  | node hs _ _ _ _ =>
    exact ⟨slotAddr_aligned8 st.baseAligned16 _, slotAddr_inRange64 st.inRange hs⟩

theorem represents_leaf_iff_zero {st : Slab} {w : Nat} {t : BoxedTree}
    (h : Represents st w t) : w = nullNiche ↔ t = .leaf := by
  cases h with
  | leaf => simp [nullNiche]
  | node _ _ _ _ _ =>
    constructor
    · intro hz
      exact False.elim (slotAddr_ne_zero st.baseNeZero _ hz)
    · intro hEq
      cases hEq

theorem represents_monotone_alloc {st : Slab} {w l r : Nat} {t : BoxedTree}
    (hrep : Represents st w t) (hcap : st.nextFree < st.capacity) :
    Represents (slabAllocFresh st l r hcap) w t := by
  induction hrep with
  | leaf => exact .leaf
  | @node s n lt rt hs hslot hrc hl hr ihl ihr =>
    have hlt : s < st.nextFree := st.liveBelowBump s (by simp [hslot])
    have hne : s ≠ st.nextFree := by omega
    have hslot' : (slabAllocFresh st l r hcap).nodes s = some n := by
      rw [slabAllocFresh_preserves_other_slots st l r hcap hne]
      exact hslot
    exact .node hs hslot' hrc ihl ihr

/-- Predicate stating that slot `target` is NOT used anywhere in the representation of `t` at `w`. -/
inductive DisjointFromSlot (st : Slab) (target : Nat) : Nat → BoxedTree → Prop where
  | leaf : DisjointFromSlot st target nullNiche .leaf
  | node {s : Nat} {n : SlabNode} {l r : BoxedTree}
      (hs : s < st.capacity)
      (hne : s ≠ target)
      (hslot : st.nodes s = some n)
      (hrc : n.rc ≥ 1)
      (hl : DisjointFromSlot st target n.left l)
      (hr : DisjointFromSlot st target n.right r) :
      DisjointFromSlot st target (slotAddr st.base s) (.node l r)

theorem represents_preserved_by_disjoint_reuse {st st' : Slab} {target w l' r' : Nat}
    {t : BoxedTree}
    (hdisj : DisjointFromSlot st target w t)
    (hreuse : tryReuseUnique st target l' r' = some st') :
    Represents st' w t := by
  have hbase : st'.base = st.base := by
    unfold tryReuseUnique at hreuse
    split at hreuse
    · split at hreuse
      · contradiction
      · split at hreuse
        · injection hreuse with hst; rw [← hst]; rfl
        · contradiction
    · contradiction
  have hcap : st'.capacity = st.capacity := by
    unfold tryReuseUnique at hreuse
    split at hreuse
    · split at hreuse
      · contradiction
      · split at hreuse
        · injection hreuse with hst; rw [← hst]; rfl
        · contradiction
    · contradiction
  induction hdisj with
  | leaf => exact .leaf
  | @node s n lt rt hs hne hslot hrc hl hr ihl ihr =>
    have hslot' : st'.nodes s = some n := by
      rw [perceus_reuse_preserves_other_slots hreuse hne]
      exact hslot
    rw [← hbase]
    exact .node (hcap ▸ hs) hslot' hrc ihl ihr

/-- Look up a slab node from a non-zero niche word. -/
def lookupNicheNode (st : Slab) (w : Nat) : Option SlabNode :=
  if w < st.base then
    none
  else
    let s := addrToSlot st.base w
    if s < st.capacity && slotAddr st.base s == w then
      st.nodes s
    else
      none

theorem lookupNicheNode_slotAddr {st : Slab} {s : Nat} {n : SlabNode}
    (hs : s < st.capacity) (hslot : st.nodes s = some n) :
    lookupNicheNode st (slotAddr st.base s) = some n := by
  unfold lookupNicheNode
  have hge : ¬ (slotAddr st.base s < st.base) := by
    unfold slotAddr slabNodeBytes; omega
  simp [hge, addrToSlot_slotAddr, hs, hslot]

/-- Fuel-bounded decoder from an 8-byte niche word + slab to `BoxedTree`. -/
def decodeTree (st : Slab) : Nat → Nat → Option BoxedTree
  | 0, _ => none
  | fuel + 1, w =>
    if w = nullNiche then
      some .leaf
    else
      match lookupNicheNode st w with
      | none => none
      | some n =>
        match decodeTree st fuel n.left, decodeTree st fuel n.right with
        | some l, some r => some (.node l r)
        | _, _ => none

/-- Fuel-bounded structural tree size directly over 8-byte niche words. -/
def nicheTreeSize (st : Slab) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, w =>
    if w = nullNiche then
      some 1
    else
      match lookupNicheNode st w with
      | none => none
      | some n =>
        match nicheTreeSize st fuel n.left, nicheTreeSize st fuel n.right with
        | some sl, some sr => some (1 + sl + sr)
        | _, _ => none

/-- Fuel-bounded order-sensitive checksum directly over 8-byte niche words. -/
def nicheChecksum (st : Slab) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, w =>
    if w = nullNiche then
      some 1
    else
      match lookupNicheNode st w with
      | none => none
      | some n =>
        match nicheChecksum st fuel n.left, nicheChecksum st fuel n.right with
        | some cl, some cr => some (1 + 3 * cl + 7 * cr)
        | _, _ => none

/-- Fuel-bounded structural equality directly over 8-byte niche words. -/
def nicheStructEq (st : Slab) : Nat → Nat → Nat → Option Bool
  | 0, _, _ => none
  | fuel + 1, w1, w2 =>
    if w1 = nullNiche && w2 = nullNiche then
      some true
    else if w1 = nullNiche || w2 = nullNiche then
      some false
    else
      match lookupNicheNode st w1, lookupNicheNode st w2 with
      | some n1, some n2 =>
        match nicheStructEq st fuel n1.left n2.left, nicheStructEq st fuel n1.right n2.right with
        | some el, some er => some (el && er)
        | _, _ => none
      | _, _ => none

theorem decodeTree_of_represents {st : Slab} {w : Nat} {t : BoxedTree}
    (hrep : Represents st w t) :
    ∀ fuel, t.height < fuel → decodeTree st fuel w = some t := by
  induction hrep with
  | leaf =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [BoxedTree.height] at hfuel
    | succ f => simp [decodeTree]
  | @node s n lt rt hs hslot hrc hl hr ihl ihr =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [BoxedTree.height] at hfuel
    | succ f =>
      have hltL : lt.height < f := by simp [BoxedTree.height] at hfuel; omega
      have hltR : rt.height < f := by simp [BoxedTree.height] at hfuel; omega
      have hnz : slotAddr st.base s ≠ nullNiche := slotAddr_ne_zero st.baseNeZero s
      simp [decodeTree, hnz, lookupNicheNode_slotAddr hs hslot, ihl f hltL, ihr f hltR]

theorem nicheTreeSize_preserves_boxed {st : Slab} {w : Nat} {t : BoxedTree}
    (hrep : Represents st w t) :
    ∀ fuel, t.height < fuel → nicheTreeSize st fuel w = some t.treeSize := by
  induction hrep with
  | leaf =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [BoxedTree.height] at hfuel
    | succ f => simp [nicheTreeSize, BoxedTree.treeSize]
  | @node s n lt rt hs hslot hrc hl hr ihl ihr =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [BoxedTree.height] at hfuel
    | succ f =>
      have hltL : lt.height < f := by simp [BoxedTree.height] at hfuel; omega
      have hltR : rt.height < f := by simp [BoxedTree.height] at hfuel; omega
      have hnz : slotAddr st.base s ≠ nullNiche := slotAddr_ne_zero st.baseNeZero s
      simp [nicheTreeSize, BoxedTree.treeSize, hnz, lookupNicheNode_slotAddr hs hslot,
        ihl f hltL, ihr f hltR]

theorem nicheChecksum_preserves_boxed {st : Slab} {w : Nat} {t : BoxedTree}
    (hrep : Represents st w t) :
    ∀ fuel, t.height < fuel → nicheChecksum st fuel w = some t.checksum := by
  induction hrep with
  | leaf =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [BoxedTree.height] at hfuel
    | succ f => simp [nicheChecksum, BoxedTree.checksum]
  | @node s n lt rt hs hslot hrc hl hr ihl ihr =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [BoxedTree.height] at hfuel
    | succ f =>
      have hltL : lt.height < f := by simp [BoxedTree.height] at hfuel; omega
      have hltR : rt.height < f := by simp [BoxedTree.height] at hfuel; omega
      have hnz : slotAddr st.base s ≠ nullNiche := slotAddr_ne_zero st.baseNeZero s
      simp [nicheChecksum, BoxedTree.checksum, hnz, lookupNicheNode_slotAddr hs hslot,
        ihl f hltL, ihr f hltR]

theorem nicheStructEq_preserves_boxed {st : Slab} {w1 w2 : Nat} {t1 t2 : BoxedTree}
    (h1 : Represents st w1 t1) (h2 : Represents st w2 t2) :
    ∀ fuel, max t1.height t2.height < fuel →
      nicheStructEq st fuel w1 w2 = some (decide (t1 = t2)) := by
  induction h1 generalizing w2 t2 with
  | leaf =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      cases h2 with
      | leaf => simp [nicheStructEq, nullNiche]
      | @node s2 _ _ _ _ _ _ _ _ =>
        have hnz : slotAddr st.base s2 ≠ nullNiche := slotAddr_ne_zero st.baseNeZero s2
        simp [nicheStructEq, hnz]
  | @node s1 n1 l1 r1 hs1 hslot1 hrc1 hl1 hr1 ihl ihr =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      cases h2 with
      | leaf =>
        have hnz1 : slotAddr st.base s1 ≠ nullNiche := slotAddr_ne_zero st.baseNeZero s1
        simp [nicheStructEq, hnz1]
      | @node s2 n2 l2 r2 hs2 hslot2 hrc2 hl2 hr2 =>
        have hnz1 : slotAddr st.base s1 ≠ nullNiche := slotAddr_ne_zero st.baseNeZero s1
        have hnz2 : slotAddr st.base s2 ≠ nullNiche := slotAddr_ne_zero st.baseNeZero s2
        have hfL : max l1.height l2.height < f := by simp [BoxedTree.height] at hfuel; omega
        have hfR : max r1.height r2.height < f := by simp [BoxedTree.height] at hfuel; omega
        simp [nicheStructEq, hnz1, hnz2,
          lookupNicheNode_slotAddr hs1 hslot1,
          lookupNicheNode_slotAddr hs2 hslot2,
          ihl hl2 f hfL, ihr hr2 f hfR]

/-- Bottom-up allocator from `BoxedTree` to 16-byte slab + 8-byte niche word. -/
def allocBoxedTree (st : Slab) : BoxedTree → Option (Slab × Nat)
  | .leaf => some (st, nullNiche)
  | .node l r =>
    match allocBoxedTree st l with
    | none => none
    | some (st1, wL) =>
      match allocBoxedTree st1 r with
      | none => none
      | some (st2, wR) =>
        if hfresh : st2.nextFree < st2.capacity then
          let st3 := slabAllocFresh st2 wL wR hfresh
          some (st3, slotAddr st3.base st2.nextFree)
        else
          none

theorem allocBoxedTree_spec (t : BoxedTree) :
    ∀ (st : Slab), st.nextFree + t.internalCount ≤ st.capacity →
      ∃ st' w,
        allocBoxedTree st t = some (st', w) ∧
        st'.base = st.base ∧
        st'.capacity = st.capacity ∧
        st'.nextFree = st.nextFree + t.internalCount ∧
        Represents st' w t ∧
        (∀ w0 t0, Represents st w0 t0 → Represents st' w0 t0) := by
  induction t with
  | leaf =>
    intro st _
    exact ⟨st, nullNiche, rfl, rfl, rfl, by simp [BoxedTree.internalCount], .leaf, fun _ _ h => h⟩
  | node l r ihl ihr =>
    intro st hcap
    have hcapL : st.nextFree + l.internalCount ≤ st.capacity := by
      simp [BoxedTree.internalCount] at hcap; omega
    rcases ihl st hcapL with ⟨st1, wL, hallocL, hbase1, hcap1, hnf1, hrepL1, hmono1⟩
    have hcapR : st1.nextFree + r.internalCount ≤ st1.capacity := by
      simp [BoxedTree.internalCount] at hcap; omega
    rcases ihr st1 hcapR with ⟨st2, wR, hallocR, hbase2, hcap2, hnf2, hrepR2, hmono2⟩
    have hfresh : st2.nextFree < st2.capacity := by
      simp [BoxedTree.internalCount] at hcap; omega
    let st3 := slabAllocFresh st2 wL wR hfresh
    let wNode := slotAddr st3.base st2.nextFree
    have hrepL2 : Represents st2 wL l := hmono2 wL l hrepL1
    have hrepL3 : Represents st3 wL l := represents_monotone_alloc hrepL2 hfresh
    have hrepR3 : Represents st3 wR r := represents_monotone_alloc hrepR2 hfresh
    have hrepNode : Represents st3 wNode (.node l r) :=
      .node hfresh (slabAllocFresh_writes_rc1 st2 wL wR hfresh) (Nat.le_refl 1) hrepL3 hrepR3
    refine ⟨st3, wNode, ?_, ?_, ?_, ?_, hrepNode, ?_⟩
    · simp [allocBoxedTree, hallocL, hallocR, hfresh, st3, wNode]
    · exact hbase2.trans hbase1
    · exact hcap2.trans hcap1
    · change st2.nextFree + 1 = st.nextFree + (BoxedTree.node l r).internalCount
      simp [BoxedTree.internalCount]
      omega
    · intro w0 t0 h0
      exact represents_monotone_alloc (hmono2 w0 t0 (hmono1 w0 t0 h0)) hfresh

theorem allocBoxedTree_roundtrip_exact (st : Slab) (t : BoxedTree)
    (hcap : st.nextFree + t.internalCount ≤ st.capacity) :
    ∃ st' w,
      allocBoxedTree st t = some (st', w) ∧
      decodeTree st' (t.height + 1) w = some t ∧
      nicheTreeSize st' (t.height + 1) w = some t.treeSize ∧
      nicheChecksum st' (t.height + 1) w = some t.checksum := by
  rcases allocBoxedTree_spec t st hcap with ⟨st', w, halloc, _, _, _, hrep, _⟩
  exact ⟨st', w, halloc,
         decodeTree_of_represents hrep (t.height + 1) (Nat.lt_succ_self _),
         nicheTreeSize_preserves_boxed hrep (t.height + 1) (Nat.lt_succ_self _),
         nicheChecksum_preserves_boxed hrep (t.height + 1) (Nat.lt_succ_self _)⟩

theorem allocBoxedTree_exact_slab_usage (st : Slab) (t : BoxedTree)
    (hcap : st.nextFree + t.internalCount ≤ st.capacity) :
    ∃ st' w,
      allocBoxedTree st t = some (st', w) ∧
      st'.nextFree = st.nextFree + t.internalCount := by
  rcases allocBoxedTree_spec t st hcap with ⟨st', w, halloc, _, _, hnf, _, _⟩
  exact ⟨st', w, halloc, hnf⟩

theorem allocBoxedTree_pair_eq_preserves_boxed (st : Slab) (t1 t2 : BoxedTree)
    (hcap : st.nextFree + t1.internalCount + t2.internalCount ≤ st.capacity) :
    ∃ st1 w1 st2 w2,
      allocBoxedTree st t1 = some (st1, w1) ∧
      allocBoxedTree st1 t2 = some (st2, w2) ∧
      nicheStructEq st2 (max t1.height t2.height + 1) w1 w2 = some (decide (t1 = t2)) := by
  rcases allocBoxedTree_spec t1 st (by omega) with ⟨st1, w1, ha1, _, hcap1, hnf1, hrep1, _⟩
  rcases allocBoxedTree_spec t2 st1 (by omega) with ⟨st2, w2, ha2, _, _, _, hrep2, hmono2⟩
  have hrep1' : Represents st2 w1 t1 := hmono2 w1 t1 hrep1
  exact ⟨st1, w1, st2, w2, ha1, ha2,
         nicheStructEq_preserves_boxed hrep1' hrep2
           (max t1.height t2.height + 1) (Nat.lt_succ_self _)⟩

/-! ## 4. 1:1 Zero-Trust Axiom Guards (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.NichePointerSlabSound.encodeNiche_unit_is_zero' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.encodeNiche_unit_is_zero
/-- info: 'ZedVerify.NichePointerSlabSound.encodeNiche_ptr_nonzero' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.encodeNiche_ptr_nonzero
/-- info: 'ZedVerify.NichePointerSlabSound.encodeNiche_ptr_aligned8' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.encodeNiche_ptr_aligned8
/-- info: 'ZedVerify.NichePointerSlabSound.encodeNiche_zero_tag_collision' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.encodeNiche_zero_tag_collision
/-- info: 'ZedVerify.NichePointerSlabSound.decodeNiche_encodeNiche' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.decodeNiche_encodeNiche
/-- info: 'ZedVerify.NichePointerSlabSound.encodeNiche_decodeNiche' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.encodeNiche_decodeNiche
/-- info: 'ZedVerify.NichePointerSlabSound.encodeNiche_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.encodeNiche_injective
/-- info: 'ZedVerify.NichePointerSlabSound.encodeNiche_surjective' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.encodeNiche_surjective
/-- info: 'ZedVerify.NichePointerSlabSound.encodeNiche_bijective' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.encodeNiche_bijective
/-- info: 'ZedVerify.NichePointerSlabSound.niche_discriminator_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.niche_discriminator_exact
/-- info: 'ZedVerify.NichePointerSlabSound.niche_word_fits_8_bytes' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.niche_word_fits_8_bytes
/-- info: 'ZedVerify.NichePointerSlabSound.neg_null_and_unaligned_cannot_be_ptr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.neg_null_and_unaligned_cannot_be_ptr
/-- info: 'ZedVerify.NichePointerSlabSound.slotAddr_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.slotAddr_ne_zero
/-- info: 'ZedVerify.NichePointerSlabSound.slotAddr_aligned16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.slotAddr_aligned16
/-- info: 'ZedVerify.NichePointerSlabSound.slotAddr_aligned8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.slotAddr_aligned8
/-- info: 'ZedVerify.NichePointerSlabSound.slotAddr_inRange64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.slotAddr_inRange64
/-- info: 'ZedVerify.NichePointerSlabSound.slotAddr_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.slotAddr_injective
/-- info: 'ZedVerify.NichePointerSlabSound.addrToSlot_slotAddr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.addrToSlot_slotAddr
/-- info: 'ZedVerify.NichePointerSlabSound.slotAddr_disjoint_16b_ranges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.slotAddr_disjoint_16b_ranges
/-- info: 'ZedVerify.NichePointerSlabSound.slotToNiche_never_collides_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.slotToNiche_never_collides_leaf
/-- info: 'ZedVerify.NichePointerSlabSound.slabAllocFresh_slot_was_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.slabAllocFresh_slot_was_free
/-- info: 'ZedVerify.NichePointerSlabSound.slabAllocFresh_writes_rc1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.slabAllocFresh_writes_rc1
/-- info: 'ZedVerify.NichePointerSlabSound.slabAllocFresh_preserves_other_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.slabAllocFresh_preserves_other_slots
/-- info: 'ZedVerify.NichePointerSlabSound.perceus_reuse_rc1_succeeds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.perceus_reuse_rc1_succeeds
/-- info: 'ZedVerify.NichePointerSlabSound.perceus_reuse_preserves_other_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.perceus_reuse_preserves_other_slots
/-- info: 'ZedVerify.NichePointerSlabSound.perceus_reuse_no_uaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.perceus_reuse_no_uaf
/-- info: 'ZedVerify.NichePointerSlabSound.perceus_reuse_rejects_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.perceus_reuse_rejects_shared
/-- info: 'ZedVerify.NichePointerSlabSound.perceus_reuse_rejects_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.perceus_reuse_rejects_free
/-- info: 'ZedVerify.NichePointerSlabSound.represents_inv_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.represents_inv_leaf
/-- info: 'ZedVerify.NichePointerSlabSound.represents_inv_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.represents_inv_node
/-- info: 'ZedVerify.NichePointerSlabSound.represents_deterministic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.represents_deterministic
/-- info: 'ZedVerify.NichePointerSlabSound.represents_valid_niche_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.represents_valid_niche_word
/-- info: 'ZedVerify.NichePointerSlabSound.represents_leaf_iff_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.represents_leaf_iff_zero
/-- info: 'ZedVerify.NichePointerSlabSound.represents_monotone_alloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.represents_monotone_alloc
/-- info: 'ZedVerify.NichePointerSlabSound.represents_preserved_by_disjoint_reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.represents_preserved_by_disjoint_reuse
/-- info: 'ZedVerify.NichePointerSlabSound.lookupNicheNode_slotAddr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.lookupNicheNode_slotAddr
/-- info: 'ZedVerify.NichePointerSlabSound.decodeTree_of_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.decodeTree_of_represents
/--
info: 'ZedVerify.NichePointerSlabSound.nicheTreeSize_preserves_boxed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.nicheTreeSize_preserves_boxed
/--
info: 'ZedVerify.NichePointerSlabSound.nicheChecksum_preserves_boxed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.nicheChecksum_preserves_boxed
/--
info: 'ZedVerify.NichePointerSlabSound.nicheStructEq_preserves_boxed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.nicheStructEq_preserves_boxed
/-- info: 'ZedVerify.NichePointerSlabSound.allocBoxedTree_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.allocBoxedTree_spec
/--
info: 'ZedVerify.NichePointerSlabSound.allocBoxedTree_roundtrip_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.allocBoxedTree_roundtrip_exact
/-- info: 'ZedVerify.NichePointerSlabSound.allocBoxedTree_exact_slab_usage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.allocBoxedTree_exact_slab_usage
/--
info: 'ZedVerify.NichePointerSlabSound.allocBoxedTree_pair_eq_preserves_boxed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.NichePointerSlabSound.allocBoxedTree_pair_eq_preserves_boxed

end ZedVerify.NichePointerSlabSound
