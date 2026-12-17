/-
  ZedVerify.FlatSlabBorrowedRetain — Machine-checked Lean 4 soundness proofs
  for the `FlatSlab` allocator's intrusive freelist and Retain-on-Borrowed-Escape:
  * Per-slot raw header words (`rc` when live, 8-byte-aligned intrusive `next`
    pointer when freed), `live` set, `freelist` queue, and active `liveRefs`,
  * Negative control: escaping a borrowed value without `RcInc` allows caller
    `release` to drop `rc` to 0 and enqueue the slot onto `freelist` while a
    live reference persists, corrupting 8-byte-aligned `next` via `±1` RC ops,
  * Converse Retain-on-Borrowed-Escape soundness across arbitrary sequences of
    `allocFresh`, `retainBorrowedEscape`, `releaseSlot`, `recycleSlot`, and
    `drainFreelists`: `rc ≥ liveRefs > 0`, `live ∩ freelist = ∅`, and every
    freelist `next` pointer stays 8-byte aligned.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.FlatSlabBorrowedRetain

/-- Functional map update at a single slot address `k`. -/
def upd (f : Nat → Nat) (k v : Nat) : Nat → Nat :=
  fun x => if x == k then v else f x

/-- Abstract state of a `FlatSlab` allocator with intrusive freelist headers. -/
structure SlabState where
  header : Nat → Nat
  liveRefs : Nat → Nat
  live : List Nat
  freelist : List Nat
  nextFresh : Nat

/-- Empty initial `FlatSlab` state (first bump address is 8, 8-byte aligned). -/
def initSlab : SlabState :=
  { header := fun _ => 0, liveRefs := fun _ => 0, live := [], freelist := [], nextFresh := 8 }

/-- Head of the freelist as an intrusive `next` pointer (0 = null sentinel). -/
def freelistHeadPtr (fl : List Nat) : Nat :=
  match fl with | [] => 0 | p :: _ => p

/-- Core `FlatSlab` memory-safety invariant. -/
structure SlabInv (st : SlabState) : Prop where
  liveRcEqRefs : ∀ p ∈ st.live, st.header p = st.liveRefs p ∧ st.liveRefs p > 0
  disjoint : ∀ p ∈ st.live, p ∉ st.freelist
  freeNextAligned : ∀ p ∈ st.freelist, st.header p % 8 = 0
  freeNoRefs : ∀ p ∈ st.freelist, st.liveRefs p = 0
  liveAligned : ∀ p ∈ st.live, p % 8 = 0
  freeAligned : ∀ p ∈ st.freelist, p % 8 = 0
  liveNodup : st.live.Nodup
  freeNodup : st.freelist.Nodup
  nextFreshAligned : st.nextFresh % 8 = 0 ∧ st.nextFresh > 0
  freshDisjoint : ∀ p, p ≥ st.nextFresh → p ∉ st.live ∧ p ∉ st.freelist

/-- Allocate a fresh 8-byte-aligned slot from the bump frontier (`rc = 1, liveRefs = 1`). -/
def allocFresh (st : SlabState) : SlabState :=
  let p := st.nextFresh
  { header := upd st.header p 1, liveRefs := upd st.liveRefs p 1
    live := p :: st.live, freelist := st.freelist, nextFresh := p + 8 }

/-- Retain a borrowed live slot before it escapes (increments both `rc` and `liveRefs`). -/
def retainBorrowedEscape (st : SlabState) (p : Nat) : SlabState :=
  if p ∈ st.live then
    { st with
      header := upd st.header p (st.header p + 1)
      liveRefs := upd st.liveRefs p (st.liveRefs p + 1) }
  else st

/-- Release one reference to a live slot `p`. When `rc` drops to 0, moves `p` onto
    `freelist` and stores the previous freelist head as its intrusive `next` pointer. -/
def releaseSlot (st : SlabState) (p : Nat) : SlabState :=
  if p ∈ st.live then
    let newRc := st.header p - 1
    let newRefs := st.liveRefs p - 1
    if newRc == 0 then
      { st with
        header := upd st.header p (freelistHeadPtr st.freelist)
        liveRefs := upd st.liveRefs p newRefs
        live := st.live.erase p, freelist := p :: st.freelist }
    else
      { st with header := upd st.header p newRc, liveRefs := upd st.liveRefs p newRefs }
  else st

/-- Recycle the head slot from `freelist` back into `live` (`rc = 1, liveRefs = 1`). -/
def recycleSlot (st : SlabState) : SlabState :=
  match st.freelist with
  | [] => st
  | p :: rest =>
      { st with
        header := upd st.header p 1, liveRefs := upd st.liveRefs p 1
        live := p :: st.live, freelist := rest }

/-- Drain all freed slots from the freelist. -/
def drainFreelists (st : SlabState) : SlabState := { st with freelist := [] }

/-- Allocator operations for arbitrary execution traces. -/
inductive SlabOp where
  | allocFresh | retainBorrowedEscape (p : Nat) | releaseSlot (p : Nat)
  | recycleSlot | drainFreelists
  deriving DecidableEq, Repr

/-- Execute one `SlabOp`. -/
def stepOp (st : SlabState) (op : SlabOp) : SlabState :=
  match op with
  | SlabOp.allocFresh => allocFresh st
  | SlabOp.retainBorrowedEscape p => retainBorrowedEscape st p
  | SlabOp.releaseSlot p => releaseSlot st p
  | SlabOp.recycleSlot => recycleSlot st
  | SlabOp.drainFreelists => drainFreelists st

/-- Execute a finite trace of `SlabOp`s. -/
def execTrace (st : SlabState) (ops : List SlabOp) : SlabState := ops.foldl stepOp st

/-- UNSAFE (buggy) borrowed escape without `RcInc`: used strictly for negative control. -/
def unsafeEscapeNoRetain (st : SlabState) (p : Nat) : SlabState :=
  { st with liveRefs := upd st.liveRefs p (st.liveRefs p + 1) }

/-- Raw unguarded `±1` header word mutations (model dangling `RcInc`/`RcDec`). -/
def rawHeaderInc (st : SlabState) (p : Nat) : SlabState :=
  { st with header := upd st.header p (st.header p + 1) }

def rawHeaderDec (st : SlabState) (p : Nat) : SlabState :=
  { st with header := upd st.header p (st.header p - 1) }

/-- Helper: `upd` at same key returns new value. -/
theorem upd_self (f : Nat → Nat) (k v : Nat) : upd f k v k = v := by simp [upd]
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.upd_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.upd_self

/-- Helper: `upd` at a distinct key preserves the prior value. -/
theorem upd_ne (f : Nat → Nat) (k v x : Nat) (hne : x ≠ k) : upd f k v x = f x := by
  unfold upd
  have hb : (x == k) = false := beq_false_of_ne hne
  simp [hb]
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.upd_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.upd_ne

/-- Theorem 1: Initial empty `FlatSlab` satisfies `SlabInv`. -/
theorem initSlab_inv : SlabInv initSlab := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, List.nodup_nil, List.nodup_nil, by decide, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ _; exact ⟨by simp [initSlab], by simp [initSlab]⟩
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.initSlab_inv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.initSlab_inv

/-- Theorem 2: `allocFresh` preserves `SlabInv`. -/
theorem allocFresh_preserves_inv (st : SlabState) (h : SlabInv st) :
    SlabInv (allocFresh st) := by
  have hfresh := h.freshDisjoint st.nextFresh (Nat.le_refl _)
  refine ⟨?_, ?_, ?_, ?_, ?_, h.freeAligned,
          List.nodup_cons.mpr ⟨hfresh.1, h.liveNodup⟩, h.freeNodup, ?_, ?_⟩
  · intro p hp
    simp only [allocFresh, List.mem_cons] at hp ⊢
    rcases hp with rfl | hmem
    · simp [upd_self]
    · have hne : p ≠ st.nextFresh := fun heq => hfresh.1 (heq ▸ hmem)
      rw [upd_ne _ _ _ _ hne, upd_ne _ _ _ _ hne]; exact h.liveRcEqRefs p hmem
  · intro p hp hfl
    simp only [allocFresh, List.mem_cons] at hp hfl
    rcases hp with rfl | hmem
    · exact hfresh.2 hfl
    · exact h.disjoint p hmem hfl
  · intro p hp
    have hne : p ≠ st.nextFresh := fun heq => hfresh.2 (heq ▸ hp)
    simp only [allocFresh, upd_ne _ _ _ _ hne]; exact h.freeNextAligned p hp
  · intro p hp
    have hne : p ≠ st.nextFresh := fun heq => hfresh.2 (heq ▸ hp)
    simp only [allocFresh, upd_ne _ _ _ _ hne]; exact h.freeNoRefs p hp
  · intro p hp
    simp only [allocFresh, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact h.nextFreshAligned.1
    · exact h.liveAligned p hmem
  · have ha := h.nextFreshAligned; simp only [allocFresh]; omega
  · intro p hp
    simp only [allocFresh, List.mem_cons] at hp ⊢
    have hd := h.freshDisjoint p (by omega)
    refine ⟨fun hmem => ?_, hd.2⟩
    rcases hmem with rfl | hrest
    · omega
    · exact hd.1 hrest
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.allocFresh_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.allocFresh_preserves_inv

/-- Theorem 3: `retainBorrowedEscape` preserves `SlabInv`. -/
theorem retainBorrowedEscape_preserves_inv (st : SlabState) (p : Nat) (h : SlabInv st) :
    SlabInv (retainBorrowedEscape st p) := by
  unfold retainBorrowedEscape
  split
  · rename_i hlive
    refine ⟨?_, h.disjoint, ?_, ?_, h.liveAligned, h.freeAligned,
            h.liveNodup, h.freeNodup, h.nextFreshAligned, h.freshDisjoint⟩
    · intro q hq
      by_cases hqp : q = p
      · subst hqp; simp only [upd_self]; have hrc := h.liveRcEqRefs q hq; omega
      · simp only [upd_ne _ _ _ _ hqp]; exact h.liveRcEqRefs q hq
    · intro q hq
      have hne : q ≠ p := fun heq => h.disjoint p hlive (heq ▸ hq)
      simp only [upd_ne _ _ _ _ hne]; exact h.freeNextAligned q hq
    · intro q hq
      have hne : q ≠ p := fun heq => h.disjoint p hlive (heq ▸ hq)
      simp only [upd_ne _ _ _ _ hne]; exact h.freeNoRefs q hq
  · exact h
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.retainBorrowedEscape_preserves_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.retainBorrowedEscape_preserves_inv

/-- Theorem 4: `releaseSlot` preserves `SlabInv` (never frees while `liveRefs > 1`,
    writes 8-byte-aligned intrusive `next` when `rc` hits 0). -/
theorem releaseSlot_preserves_inv (st : SlabState) (p : Nat) (h : SlabInv st) :
    SlabInv (releaseSlot st p) := by
  unfold releaseSlot
  split
  · rename_i hlive
    dsimp only
    have hrc := h.liveRcEqRefs p hlive
    split
    · rename_i hzero
      simp only [beq_iff_eq] at hzero
      have hheadAligned : freelistHeadPtr st.freelist % 8 = 0 := by
        cases hfl : st.freelist with
        | nil => simp [freelistHeadPtr]
        | cons hd _ => simp only [freelistHeadPtr]; exact h.freeAligned hd (hfl ▸ List.mem_cons_self ..)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.liveNodup.erase p,
              List.nodup_cons.mpr ⟨h.disjoint p hlive, h.freeNodup⟩, h.nextFreshAligned, ?_⟩
      · intro q hq
        have hne : q ≠ p := (h.liveNodup.mem_erase_iff.mp hq).1
        simp only [upd_ne _ _ _ _ hne]; exact h.liveRcEqRefs q (List.mem_of_mem_erase hq)
      · intro q hq hfl
        have hne : q ≠ p := (h.liveNodup.mem_erase_iff.mp hq).1
        simp only [List.mem_cons] at hfl
        rcases hfl with rfl | hrest
        · exact hne rfl
        · exact h.disjoint q (List.mem_of_mem_erase hq) hrest
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrest
        · simp only [upd_self]; exact hheadAligned
        · have hne : q ≠ p := fun heq => h.disjoint p hlive (heq ▸ hrest)
          simp only [upd_ne _ _ _ _ hne]; exact h.freeNextAligned q hrest
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrest
        · simp only [upd_self]; omega
        · have hne : q ≠ p := fun heq => h.disjoint p hlive (heq ▸ hrest)
          simp only [upd_ne _ _ _ _ hne]; exact h.freeNoRefs q hrest
      · intro q hq; exact h.liveAligned q (List.mem_of_mem_erase hq)
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrest
        · exact h.liveAligned q hlive
        · exact h.freeAligned q hrest
      · intro q hge
        have hd := h.freshDisjoint q hge
        refine ⟨fun hm => hd.1 (List.mem_of_mem_erase hm), fun hm => ?_⟩
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hrest
        · exact hd.1 hlive
        · exact hd.2 hrest
    · rename_i hnz
      simp only [beq_iff_eq] at hnz
      refine ⟨?_, h.disjoint, ?_, ?_, h.liveAligned, h.freeAligned,
              h.liveNodup, h.freeNodup, h.nextFreshAligned, h.freshDisjoint⟩
      · intro q hq
        by_cases hqp : q = p
        · subst hqp; simp only [upd_self]; omega
        · simp only [upd_ne _ _ _ _ hqp]; exact h.liveRcEqRefs q hq
      · intro q hq
        have hne : q ≠ p := fun heq => h.disjoint p hlive (heq ▸ hq)
        simp only [upd_ne _ _ _ _ hne]; exact h.freeNextAligned q hq
      · intro q hq
        have hne : q ≠ p := fun heq => h.disjoint p hlive (heq ▸ hq)
        simp only [upd_ne _ _ _ _ hne]; exact h.freeNoRefs q hq
  · exact h
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.releaseSlot_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.releaseSlot_preserves_inv

/-- Theorem 5: `recycleSlot` preserves `SlabInv`. -/
theorem recycleSlot_preserves_inv (st : SlabState) (h : SlabInv st) :
    SlabInv (recycleSlot st) := by
  unfold recycleSlot
  cases hfl : st.freelist with
  | nil => exact h
  | cons p rest =>
      have hpInFl : p ∈ st.freelist := hfl ▸ List.mem_cons_self ..
      have hpNotLive : p ∉ st.live := fun hl => h.disjoint p hl hpInFl
      have hnd := h.freeNodup
      rw [hfl, List.nodup_cons] at hnd
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
              List.nodup_cons.mpr ⟨hpNotLive, h.liveNodup⟩, hnd.2, h.nextFreshAligned, ?_⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrest
        · simp [upd_self]
        · have hne : q ≠ p := fun heq => hpNotLive (heq ▸ hrest)
          simp only [upd_ne _ _ _ _ hne]; exact h.liveRcEqRefs q hrest
      · intro q hq hmem
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrest
        · exact hnd.1 hmem
        · exact h.disjoint q hrest (hfl ▸ List.mem_cons_of_mem p hmem)
      · intro q hq
        have hne : q ≠ p := fun heq => hnd.1 (heq ▸ hq)
        simp only [upd_ne _ _ _ _ hne]
        exact h.freeNextAligned q (hfl ▸ List.mem_cons_of_mem p hq)
      · intro q hq
        have hne : q ≠ p := fun heq => hnd.1 (heq ▸ hq)
        simp only [upd_ne _ _ _ _ hne]
        exact h.freeNoRefs q (hfl ▸ List.mem_cons_of_mem p hq)
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrest
        · exact h.freeAligned q hpInFl
        · exact h.liveAligned q hrest
      · intro q hq; exact h.freeAligned q (hfl ▸ List.mem_cons_of_mem p hq)
      · intro q hge
        have hd := h.freshDisjoint q hge
        refine ⟨fun hm => ?_, fun hm => hd.2 (hfl ▸ List.mem_cons_of_mem p hm)⟩
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hrest
        · exact hd.2 hpInFl
        · exact hd.1 hrest
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.recycleSlot_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.recycleSlot_preserves_inv

/-- Theorem 6: `drainFreelists` preserves `SlabInv`. -/
theorem drainFreelists_preserves_inv (st : SlabState) (h : SlabInv st) :
    SlabInv (drainFreelists st) := by
  refine ⟨h.liveRcEqRefs, ?_, ?_, ?_, h.liveAligned, ?_,
          h.liveNodup, List.nodup_nil, h.nextFreshAligned, ?_⟩
  · intro _ _ hm; cases hm
  · intro _ hm; cases hm
  · intro _ hm; cases hm
  · intro _ hm; cases hm
  · intro p hge; exact ⟨(h.freshDisjoint p hge).1, by simp [drainFreelists]⟩
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.drainFreelists_preserves_inv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.drainFreelists_preserves_inv

/-- Theorem 7 (Master Trace Theorem): Arbitrary sequences of `allocFresh`,
    `retainBorrowedEscape`, `releaseSlot`, `recycleSlot`, and `drainFreelists`
    preserve `SlabInv` inductively. -/
theorem execTrace_preserves_inv (st : SlabState) (ops : List SlabOp) (h : SlabInv st) :
    SlabInv (execTrace st ops) := by
  induction ops generalizing st with
  | nil => exact h
  | cons op rest ih =>
      simp only [execTrace, List.foldl_cons]
      apply ih
      cases op with
      | allocFresh => exact allocFresh_preserves_inv st h
      | retainBorrowedEscape p => exact retainBorrowedEscape_preserves_inv st p h
      | releaseSlot p => exact releaseSlot_preserves_inv st p h
      | recycleSlot => exact recycleSlot_preserves_inv st h
      | drainFreelists => exact drainFreelists_preserves_inv st h
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.execTrace_preserves_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.execTrace_preserves_inv

/-- Theorem 8: End-to-end safety corollary from `initSlab` across any trace:
    every live pointer has `rc ≥ liveRefs > 0`, `live ∩ freelist = ∅`, and every
    freelist `next` pointer is 8-byte aligned. -/
theorem trace_from_init_safe (ops : List SlabOp) :
    let st := execTrace initSlab ops
    (∀ p ∈ st.live, st.header p ≥ st.liveRefs p ∧ st.liveRefs p > 0) ∧
    (∀ p ∈ st.live, p ∉ st.freelist) ∧
    (∀ p ∈ st.freelist, st.header p % 8 = 0) := by
  have h := execTrace_preserves_inv initSlab ops initSlab_inv
  refine ⟨fun p hp => ?_, h.disjoint, h.freeNextAligned⟩
  have heq := h.liveRcEqRefs p hp
  omega
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.trace_from_init_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.trace_from_init_safe

/-- Theorem 9: Borrowed-escape retention keeps the escaped object live (`rc = 1,
    liveRefs = 1, p ∉ freelist`) after the caller releases its own handle. -/
theorem caller_release_after_retain_stays_live :
    let st := execTrace initSlab [SlabOp.allocFresh, SlabOp.retainBorrowedEscape 8,
                                  SlabOp.releaseSlot 8]
    8 ∈ st.live ∧ 8 ∉ st.freelist ∧ st.header 8 = 1 ∧ st.liveRefs 8 = 1 := by
  decide
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.caller_release_after_retain_stays_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.caller_release_after_retain_stays_live

/-- Theorem 10: Arithmetic misalignment lemma: `±1` on any nonzero 8-byte-aligned
    intrusive `next` pointer produces a misaligned address (`% 8 ∈ {1, 7}`). -/
theorem aligned_ptr_pm1_misaligned (ptr : Nat) (hpos : ptr ≥ 8) (halign : ptr % 8 = 0) :
    (ptr + 1) % 8 = 1 ∧ (ptr + 1) % 8 ≠ 0 ∧
    (ptr - 1) % 8 = 7 ∧ (ptr - 1) % 8 ≠ 0 := by
  omega
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.aligned_ptr_pm1_misaligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.aligned_ptr_pm1_misaligned

/-- Theorem 11 (Negative Control): Escaping a borrowed value WITHOUT `RcInc` allows
    caller `releaseSlot` to drop `rc` to 0 and enqueue slot `8` onto `freelist`
    (with intrusive `next = 16`) while `liveRefs 8 = 1 > 0` persists; subsequent
    dangling `±1` RC updates corrupt `next` into misaligned `17` or `15`. -/
theorem neg_ctrl_unretained_borrow_corrupts_freelist :
    let s0 := execTrace initSlab [SlabOp.allocFresh, SlabOp.allocFresh, SlabOp.releaseSlot 16]
    let sEsc := unsafeEscapeNoRetain s0 8
    let sFreed := releaseSlot sEsc 8
    let sInc := rawHeaderInc sFreed 8
    let sDec := rawHeaderDec sFreed 8
    8 ∈ sFreed.freelist ∧
    sFreed.liveRefs 8 = 1 ∧
    sFreed.header 8 = 16 ∧
    sInc.header 8 = 17 ∧ sInc.header 8 % 8 ≠ 0 ∧
    sDec.header 8 = 15 ∧ sDec.header 8 % 8 ≠ 0 := by
  decide
/--
info: 'ZedVerify.FlatSlabBorrowedRetain.neg_ctrl_unretained_borrow_corrupts_freelist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatSlabBorrowedRetain.neg_ctrl_unretained_borrow_corrupts_freelist

end ZedVerify.FlatSlabBorrowedRetain
