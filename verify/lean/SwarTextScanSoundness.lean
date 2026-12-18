/-
  Wave 11 — Safe 8-Byte SWAR Text Scan Soundness & Lane-Borrow Freedom (#129)
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.SwarTextScanSoundness

/-- Single-lane SWAR `has_zero` bit-trick on `UInt8`: `((b - 1) & ~b & 0x80) != 0`. -/
def swarHasZeroByte (b : UInt8) : Bool :=
  (((b - 1) &&& (~~~b)) &&& 0x80) != 0

/-- Single-lane SWAR `find_byte` via `XOR` with target followed by `swarHasZeroByte`. -/
def swarMatchByte (b target : UInt8) : Bool :=
  swarHasZeroByte (b ^^^ target)

/-- Lane-isolated `< 0x20` detector using guard bit `0x80`:
    `(((b | 0x80) - 0x20) & 0x80) == 0` detects `(b & 0x7F) < 0x20` with zero borrow. -/
def swarLowLt0x20 (b : UInt8) : Bool :=
  (((b ||| 0x80) - 0x20) &&& 0x80) == 0

/-- Safe lane-isolated printable ASCII without backslash (`0x20 <= b <= 0x7E`, `b != 0x5C`). -/
def swarPrintableNoBs (b : UInt8) : Bool :=
  ((b &&& 0x80) == 0) && (!swarLowLt0x20 b) && (!swarMatchByte b 0x7F) && (!swarMatchByte b 0x5C)

/-- Reference scalar printable ASCII without backslash predicate. -/
def scalarPrintableNoBs (b : UInt8) : Bool :=
  (0x20 ≤ b.toNat) && (b.toNat ≤ 0x7E) && (b != 0x5C)

/-- Reference scalar ASCII span scan excluding a predicate `stop`. -/
def scalarSpanUntil (stop : UInt8 → Bool) : List UInt8 → Nat
  | [] => 0
  | b :: rest => if stop b then 0 else 1 + scalarSpanUntil stop rest

/-- 8-byte SWAR block-accelerated span scan (checks 8-byte prefix via `any stop`). -/
def swarBlockSpanUntil (stop : UInt8 → Bool) (xs : List UInt8) : Nat :=
  if (xs.take 8).length = 8 && !(xs.take 8).any stop then
    8 + scalarSpanUntil stop (xs.drop 8)
  else
    scalarSpanUntil stop xs

/-- Theorem 1: SWAR `has_zero` bit-trick is exact for all 256 byte values (`0..=255`). -/
theorem swar_has_zero_exact_all_bytes :
    ∀ b : UInt8, swarHasZeroByte b = (b == 0) := by
  decide

/--
info: 'ZedVerify.SwarTextScanSoundness.swar_has_zero_exact_all_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.swar_has_zero_exact_all_bytes

/-- Theorem 2: SWAR `find_byte` (`XOR` + `has_zero`) is exact for any byte and target. -/
theorem swar_find_byte_exact (b target : UInt8) :
    swarMatchByte b target = (b == target) := by
  unfold swarMatchByte
  rw [swar_has_zero_exact_all_bytes]
  by_cases h : b = target
  · subst h
    have hxor : (b ^^^ b) = 0 := by
      apply UInt8.toBitVec_inj.mp
      exact BitVec.xor_self
    simp [hxor]
  · have hne : (b ^^^ target) ≠ 0 := by
      intro h0
      have hbv : b.toBitVec ^^^ target.toBitVec = 0#8 := congrArg UInt8.toBitVec h0
      have heq : b.toBitVec = target.toBitVec := BitVec.xor_eq_zero_iff.mp hbv
      exact h (UInt8.toBitVec_inj.mp heq)
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

/--
info: 'ZedVerify.SwarTextScanSoundness.swar_find_byte_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.swar_find_byte_exact

/-- Theorem 3: Setting guard bit `0x80` ensures `(b | 0x80) >= 0x20` (zero cross-lane borrow). -/
theorem swar_guard_bit_no_borrow :
    ∀ b : UInt8, (0x20 : Nat) ≤ (b ||| 0x80).toNat := by
  decide

/--
info: 'ZedVerify.SwarTextScanSoundness.swar_guard_bit_no_borrow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.swar_guard_bit_no_borrow

/-- Theorem 4: Lane-isolated `swarLowLt0x20` equals `(b & 0x7F) < 0x20` for all 256 bytes. -/
theorem swar_low_lt_0x20_exact :
    ∀ b : UInt8, swarLowLt0x20 b = ((b &&& 0x7F).toNat < 0x20) := by
  decide

/--
info: 'ZedVerify.SwarTextScanSoundness.swar_low_lt_0x20_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.swar_low_lt_0x20_exact

/-- Theorem 5: SWAR `printable_ascii_no_bs` equals scalar predicate for all 256 bytes. -/
theorem swar_printable_no_bs_exact :
    ∀ b : UInt8, swarPrintableNoBs b = scalarPrintableNoBs b := by
  decide

/--
info: 'ZedVerify.SwarTextScanSoundness.swar_printable_no_bs_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.swar_printable_no_bs_exact

/-- Theorem 6: Helper — if no stop byte occurs in prefix `p`, `scalarSpanUntil` skips `p.length`. -/
theorem scalar_span_append_clean (stop : UInt8 → Bool) (p q : List UInt8)
    (hclean : p.any stop = false) :
    scalarSpanUntil stop (p ++ q) = p.length + scalarSpanUntil stop q := by
  induction p with
  | nil => simp
  | cons b rest ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hclean
      simp only [List.cons_append, scalarSpanUntil, hclean.1, Bool.false_eq_true, ↓reduceIte,
                 List.length_cons, ih hclean.2]
      omega

/--
info: 'ZedVerify.SwarTextScanSoundness.scalar_span_append_clean' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.scalar_span_append_clean

/-- Theorem 7: 8-byte SWAR block span scan equals scalar byte-by-byte span scan on all inputs. -/
theorem swar_block_span_eq_scalar (stop : UInt8 → Bool) (xs : List UInt8) :
    swarBlockSpanUntil stop xs = scalarSpanUntil stop xs := by
  unfold swarBlockSpanUntil
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have hclean := scalar_span_append_clean stop (xs.take 8) (xs.drop 8) h.2
    rw [List.take_append_drop, h.1] at hclean
    exact hclean.symm
  · rfl

/--
info: 'ZedVerify.SwarTextScanSoundness.swar_block_span_eq_scalar' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.swar_block_span_eq_scalar

/-- Theorem 8: `scalarSpanUntil` never exceeds input byte length (`<= xs.length`). -/
theorem scalar_span_le_length (stop : UInt8 → Bool) (xs : List UInt8) :
    scalarSpanUntil stop xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons b rest ih =>
      simp only [scalarSpanUntil, List.length_cons]
      cases stop b <;> simp <;> omega

/--
info: 'ZedVerify.SwarTextScanSoundness.scalar_span_le_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.scalar_span_le_length

/-- Theorem 9: SWAR `printable_ascii_no_bs` rejects all non-ASCII high bytes (`b >= 0x80`). -/
theorem swar_printable_rejects_high_bytes :
    ∀ b : UInt8, (0x80 : Nat) ≤ b.toNat → swarPrintableNoBs b = false := by
  decide

/--
info: 'ZedVerify.SwarTextScanSoundness.swar_printable_rejects_high_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.swar_printable_rejects_high_bytes

/-- Theorem 10: SWAR `printable_ascii_no_bs` accepts every ASCII letter `'A'..'Z'` (`0x41..=0x5A`). -/
theorem swar_printable_accepts_upper_ascii :
    ∀ b : UInt8, (0x41 : Nat) ≤ b.toNat ∧ b.toNat ≤ 0x5A → swarPrintableNoBs b = true := by
  decide

/--
info: 'ZedVerify.SwarTextScanSoundness.swar_printable_accepts_upper_ascii' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.swar_printable_accepts_upper_ascii

/-- Theorem 11 (Negative Control 1): Unguarded `b - 0x20` underflows for `b = 0x00` (`0 < 0x20`). -/
theorem neg_unguarded_sub_borrows :
    ((0x00 : UInt8).toNat < 0x20) ∧ ((0x00 : UInt8) - 0x20 = 0xE0) := by
  decide

/--
info: 'ZedVerify.SwarTextScanSoundness.neg_unguarded_sub_borrows' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.neg_unguarded_sub_borrows

/-- Theorem 12 (Negative Control 2): Backslash `0x5C`, DEL `0x7F`, and control `0x1F` are rejected. -/
theorem neg_control_and_backslash_rejected :
    swarPrintableNoBs 0x5C = false ∧
    swarPrintableNoBs 0x7F = false ∧
    swarPrintableNoBs 0x1F = false := by
  decide

/--
info: 'ZedVerify.SwarTextScanSoundness.neg_control_and_backslash_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwarTextScanSoundness.neg_control_and_backslash_rejected

end ZedVerify.SwarTextScanSoundness
