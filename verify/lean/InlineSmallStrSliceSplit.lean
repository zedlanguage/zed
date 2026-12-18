/-
  Wave 9 — Inline 112-Bit Register `SmallStr`/`SmallBytes` Slicing & Cold-Path Splitting (#112)
  Zero-trust Lean 4 formal soundness proofs (no sorry, no custom axioms).
-/

namespace ZedVerify.InlineSmallStrSliceSplit

/-- Inline register capacity: 14 bytes (112 bits) in a 16-byte register value. -/
def SMALL_CAP : Nat := 14

/-- Inline 112-bit register representation of `SmallStr` / `SmallBytes`. -/
structure SmallReg where
  len   : Nat
  bytes : Nat → Nat

/-- Outcome of an inline register slice (0 heap allocations). -/
structure SliceOut where
  reg    : SmallReg
  allocs : Nat

/-- Bit-exact inline register slice (right-shift by `start * 8` bits, mask to `newLen` bytes). -/
def sliceSmallReg (s : SmallReg) (start count : Nat) : SliceOut :=
  let newLen := count.min (s.len - start)
  { reg := { len := newLen, bytes := fun i => if i < newLen then s.bytes (start + i) else 0 }
    allocs := 0 }

/-- UTF-8 continuation byte predicate (`0x80..=0xBF`, i.e., `128 ≤ b ∧ b < 192`). -/
def isUtf8Continuation (b : Nat) : Bool :=
  decide (128 ≤ b ∧ b < 192)

/-- UTF-8 valid codepoint boundary at `pos` within length `n`. -/
def isUtf8Boundary (n : Nat) (bytes : Nat → Nat) (pos : Nat) : Prop :=
  pos ≤ n ∧ (pos = n ∨ isUtf8Continuation (bytes pos) = false)

/-- Tagged input for cold-path splitting (`len ≤ SMALL_CAP` inline hot path vs `len > SMALL_CAP` cold heap path). -/
structure StrInput where
  len   : Nat
  bytes : List Nat
  deriving DecidableEq, Repr

/-- Result of unified cold-split slice dispatch. -/
structure SplitResult where
  outBytes : List Nat
  heapCall : Nat
  deriving DecidableEq, Repr

/-- Cold heap slice helper. -/
def coldHeapSlice (xs : List Nat) (start count : Nat) : SplitResult :=
  { outBytes := (xs.drop start).take count, heapCall := 1 }

/-- Direct (unsplit) slice evaluation. -/
def evalDirect (inp : StrInput) (start count : Nat) : List Nat :=
  (inp.bytes.drop start).take count

/-- Cold-path split dispatch: hot inline register path when `inp.len ≤ SMALL_CAP`, cold heap path otherwise. -/
def evalColdSplit (inp : StrInput) (start count : Nat) : SplitResult :=
  if inp.len ≤ SMALL_CAP then
    { outBytes := (inp.bytes.drop start).take count, heapCall := 0 }
  else
    coldHeapSlice inp.bytes start count

/-- Theorem 1: Inline `sliceSmallReg` length is `min count (s.len - start)`. -/
theorem slice_small_reg_len (s : SmallReg) (start count : Nat) :
    (sliceSmallReg s start count).reg.len = count.min (s.len - start) := by
  simp [sliceSmallReg]

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_len' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_len

/-- Theorem 2: Inline `sliceSmallReg` performs strictly `0` heap allocations. -/
theorem slice_small_reg_zero_heap_alloc (s : SmallReg) (start count : Nat) :
    (sliceSmallReg s start count).allocs = 0 := by
  simp [sliceSmallReg]

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_zero_heap_alloc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_zero_heap_alloc

/-- Theorem 3: Every in-bounds byte `i` of `sliceSmallReg` equals `s.bytes (start + i)`. -/
theorem slice_small_reg_byte_exact (s : SmallReg) (start count i : Nat)
    (hi : i < (sliceSmallReg s start count).reg.len) :
    (sliceSmallReg s start count).reg.bytes i = s.bytes (start + i) := by
  simp only [sliceSmallReg] at hi ⊢
  simp [hi]

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_byte_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_byte_exact

/-- Theorem 4: Every out-of-bounds byte `i ≥ newLen` is zero-masked. -/
theorem slice_small_reg_oob_zero (s : SmallReg) (start count i : Nat)
    (hi : (sliceSmallReg s start count).reg.len ≤ i) :
    (sliceSmallReg s start count).reg.bytes i = 0 := by
  simp [sliceSmallReg] at hi ⊢
  intro hlt
  omega

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_oob_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_oob_zero

/-- Theorem 5: Full slice `(0, s.len)` preserves length and every in-bounds byte. -/
theorem slice_small_reg_full_id (s : SmallReg) (i : Nat) (hi : i < s.len) :
    (sliceSmallReg s 0 s.len).reg.len = s.len ∧
    (sliceSmallReg s 0 s.len).reg.bytes i = s.bytes i := by
  simp [sliceSmallReg, hi]

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_full_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_full_id

/-- Theorem 6: Zero-count slice always yields length `0`. -/
theorem slice_small_reg_empty (s : SmallReg) (start : Nat) :
    (sliceSmallReg s start 0).reg.len = 0 := by
  simp [sliceSmallReg]

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_empty

/-- Theorem 7: Chained inline register slicing composes offsets additively. -/
theorem slice_small_reg_compose (s : SmallReg) (st1 c1 st2 c2 i : Nat)
    (hi : i < (sliceSmallReg (sliceSmallReg s st1 c1).reg st2 c2).reg.len) :
    (sliceSmallReg (sliceSmallReg s st1 c1).reg st2 c2).reg.bytes i =
    s.bytes (st1 + st2 + i) := by
  have h1 := slice_small_reg_byte_exact (sliceSmallReg s st1 c1).reg st2 c2 i hi
  rw [h1]
  have hlt : st2 + i < (sliceSmallReg s st1 c1).reg.len := by
    simp only [sliceSmallReg] at hi ⊢
    have hle1 : i < c1.min (s.len - st1) - st2 := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
    omega
  have h2 := slice_small_reg_byte_exact s st1 c1 (st2 + i) hlt
  rw [h2, Nat.add_assoc]

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.slice_small_reg_compose

/-- Theorem 8: Every ASCII byte (`< 128`) is a valid UTF-8 boundary. -/
theorem utf8_ascii_all_boundaries (n pos : Nat) (bytes : Nat → Nat)
    (hpos : pos ≤ n) (hascii : bytes pos < 128) :
    isUtf8Boundary n bytes pos := by
  refine ⟨hpos, Or.inr ?_⟩
  simp only [isUtf8Continuation, decide_eq_false_iff_not]
  omega

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.utf8_ascii_all_boundaries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.utf8_ascii_all_boundaries

/-- Theorem 9: UTF-8 boundary validity at `start + pos` transfers to `pos` in the sliced register. -/
theorem utf8_boundary_preserved_by_slice (s : SmallReg) (start count pos : Nat)
    (hpos : pos < (sliceSmallReg s start count).reg.len)
    (hb : isUtf8Continuation (s.bytes (start + pos)) = false) :
    isUtf8Boundary (sliceSmallReg s start count).reg.len (sliceSmallReg s start count).reg.bytes pos := by
  refine ⟨Nat.le_of_lt hpos, Or.inr ?_⟩
  rw [slice_small_reg_byte_exact s start count pos hpos]
  exact hb

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.utf8_boundary_preserved_by_slice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.utf8_boundary_preserved_by_slice

/-- Theorem 10: Cold-path splitting preserves exact output byte semantics across hot and cold arms. -/
theorem cold_split_preserves_semantics (inp : StrInput) (start count : Nat) :
    (evalColdSplit inp start count).outBytes = evalDirect inp start count := by
  unfold evalColdSplit evalDirect coldHeapSlice
  split <;> rfl

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.cold_split_preserves_semantics' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.cold_split_preserves_semantics

/-- Theorem 11 (Negative Control 1): UTF-8 continuation bytes (`0x80` and `0xBF`) are flagged as continuation bytes. -/
theorem neg_ctrl_continuation_byte_not_boundary :
    isUtf8Continuation 128 = true ∧ isUtf8Continuation 191 = true := by
  decide

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.neg_ctrl_continuation_byte_not_boundary' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.neg_ctrl_continuation_byte_not_boundary

/-- Theorem 12 (Negative Control 2): Length `15 > SMALL_CAP` is routed to the cold heap path (`heapCall = 1`). -/
theorem neg_ctrl_len_15_takes_cold_path (xs : List Nat) (start count : Nat) :
    (evalColdSplit { len := 15, bytes := xs } start count).heapCall = 1 := by
  simp [evalColdSplit, coldHeapSlice, SMALL_CAP]

/-- info: 'ZedVerify.InlineSmallStrSliceSplit.neg_ctrl_len_15_takes_cold_path' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.InlineSmallStrSliceSplit.neg_ctrl_len_15_takes_cold_path

end ZedVerify.InlineSmallStrSliceSplit
