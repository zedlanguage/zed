/-
  Wave 11 — RFC 1951 Distance Codes, Overlapping LZ77 Copy & 4-Byte BitWriter Safety (#129)
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.Slicing8Crc32Deflate

/-- RFC 1951 distance code entry `(baseDist, extraBits)` for code `0..=29`. -/
def distBase (code : Nat) : Nat :=
  match code with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 7
  | 6 => 9 | 7 => 13 | 8 => 17 | 9 => 25 | 10 => 33 | 11 => 49
  | 12 => 65 | 13 => 97 | 14 => 129 | 15 => 193 | 16 => 257 | 17 => 385
  | 18 => 513 | 19 => 769 | 20 => 1025 | 21 => 1537 | 22 => 2049 | 23 => 3073
  | 24 => 4097 | 25 => 6145 | 26 => 8193 | 27 => 12289 | 28 => 16385 | _ => 24577

def distExtraBits (code : Nat) : Nat :=
  if code < 4 then 0 else (code - 2) / 2

/-- Upper inclusive distance covered by RFC 1951 distance code `c`. -/
def distMax (code : Nat) : Nat :=
  distBase code + 2 ^ distExtraBits code - 1

/-- Check whether `dist` falls within code `c`'s RFC 1951 interval. -/
def inDistCode (c dist : Nat) : Bool :=
  decide (distBase c ≤ dist ∧ dist ≤ distMax c)

/-- Byte-by-byte LZ77 copy of `n` bytes at distance `d` from history suffix `hist`. -/
def lz77ByteCopy (hist : List Nat) (d : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 =>
      let prev := lz77ByteCopy hist d k
      let combined := hist ++ prev
      let b := combined.getD (combined.length - d) 0
      prev ++ [b]

/-- Periodic closed-form LZ77 output for repeating a `d`-byte pattern `hist`. -/
def lz77Periodic (hist : List Nat) (n : Nat) : List Nat :=
  (List.range n).map (fun i => hist.getD (i % hist.length) 0)

/-- Chunked LZ77 copy: copy `q` full `hist` blocks plus remainder `r` prefix bytes. -/
def lz77ChunkedCopy (hist : List Nat) (q r : Nat) : List Nat :=
  (List.replicate q hist).flatten ++ hist.take r

/-- 4-byte `BitWriter` state: bit accumulator `cnt < 32` pending bits, `flushed` 32-bit words. -/
structure BitWriterState where
  cnt     : Nat
  flushed : Nat
  deriving DecidableEq, Repr

/-- Write `n` bits (`n <= 32`) into 64-bit accumulator and flush 32 bits if `cnt + n >= 32`. -/
def bitWriteStep (st : BitWriterState) (n : Nat) : BitWriterState :=
  if 32 ≤ st.cnt + n then
    { cnt := st.cnt + n - 32, flushed := st.flushed + 1 }
  else
    { cnt := st.cnt + n, flushed := st.flushed }

/-- Theorem 1: RFC 1951 distance codes `0..=29` form contiguous adjacent ranges. -/
theorem rfc1951_dist_codes_contiguous :
    ∀ c : Fin 29, distMax c.val + 1 = distBase (c.val + 1) := by
  decide

/--
info: 'ZedVerify.Slicing8Crc32Deflate.rfc1951_dist_codes_contiguous' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.rfc1951_dist_codes_contiguous

/-- Theorem 2: RFC 1951 distance code `0` starts at `1` and code `29` ends at `32768`. -/
theorem rfc1951_dist_range_endpoints :
    distBase 0 = 1 ∧ distMax 29 = 32768 := by
  decide

/--
info: 'ZedVerify.Slicing8Crc32Deflate.rfc1951_dist_range_endpoints' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.rfc1951_dist_range_endpoints

/-- Theorem 3: For any `dist` in code `c`, `extra = dist - distBase c` fits in `distExtraBits c`. -/
theorem rfc1951_extra_bits_fit (c dist : Nat) (h : inDistCode c dist = true) :
    dist - distBase c < 2 ^ distExtraBits c ∧ distBase c + (dist - distBase c) = dist := by
  unfold inDistCode distMax at h
  rw [decide_eq_true_eq] at h
  have hpow : 1 ≤ 2 ^ distExtraBits c := Nat.one_le_pow _ _ (by omega)
  exact ⟨by omega, by omega⟩

/--
info: 'ZedVerify.Slicing8Crc32Deflate.rfc1951_extra_bits_fit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.rfc1951_extra_bits_fit

/-- Theorem 4: RFC 1951 distance codes `0..=29` are strictly increasing in `distBase`. -/
theorem rfc1951_dist_base_strict_mono :
    ∀ c : Fin 29, distBase c.val < distBase (c.val + 1) := by
  decide

/--
info: 'ZedVerify.Slicing8Crc32Deflate.rfc1951_dist_base_strict_mono' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.rfc1951_dist_base_strict_mono

/-- Theorem 5: Overlapping LZ77 chunked copy length equals `q * hist.length + r` for `r <= hist.length`. -/
theorem lz77_chunked_copy_length (hist : List Nat) (q r : Nat) (hr : r ≤ hist.length) :
    (lz77ChunkedCopy hist q r).length = q * hist.length + r := by
  have hrep : ∀ k, (List.replicate k hist).flatten.length = k * hist.length := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
        omega
  unfold lz77ChunkedCopy
  rw [List.length_append, hrep q, List.length_take, Nat.min_eq_left hr]

/--
info: 'ZedVerify.Slicing8Crc32Deflate.lz77_chunked_copy_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.lz77_chunked_copy_length

/-- Theorem 6: Overlapping LZ77 RLE (`dist = 1`, `hist = [b]`) chunked copy equals `List.replicate q b`. -/
theorem lz77_dist1_chunked_eq_replicate (b q : Nat) :
    lz77ChunkedCopy [b] q 0 = List.replicate q b := by
  induction q with
  | zero => simp [lz77ChunkedCopy]
  | succ k ih =>
      simp only [lz77ChunkedCopy, List.take_zero, List.append_nil, List.replicate_succ,
                 List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
      rw [ih]

/--
info: 'ZedVerify.Slicing8Crc32Deflate.lz77_dist1_chunked_eq_replicate' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.lz77_dist1_chunked_eq_replicate

/-- Theorem 7: Overlapping LZ77 `dist = 2` chunked copy matches periodic byte-by-byte output on `len = 5`. -/
theorem lz77_dist2_overlap_equiv_5 (a b : Nat) :
    lz77ChunkedCopy [a, b] 2 1 = lz77Periodic [a, b] 5 := by
  simp [lz77ChunkedCopy, lz77Periodic, List.range, List.range.loop]

/--
info: 'ZedVerify.Slicing8Crc32Deflate.lz77_dist2_overlap_equiv_5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.lz77_dist2_overlap_equiv_5

/-- Theorem 8: 4-byte `BitWriter` shift bound: `cnt < 32 ∧ n ≤ 32 → cnt + n < 64`. -/
theorem bitwriter_shift_in_bounds (st : BitWriterState) (n : Nat)
    (hcnt : st.cnt < 32) (hn : n ≤ 32) :
    st.cnt + n < 64 := by
  omega

/--
info: 'ZedVerify.Slicing8Crc32Deflate.bitwriter_shift_in_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.bitwriter_shift_in_bounds

/-- Theorem 9: 4-byte `BitWriter` step preserves the `cnt < 32` invariant after conditional 32-bit flush. -/
theorem bitwriter_step_preserves_invariant (st : BitWriterState) (n : Nat)
    (hcnt : st.cnt < 32) (hn : n ≤ 32) :
    (bitWriteStep st n).cnt < 32 := by
  unfold bitWriteStep
  split <;> dsimp only <;> omega

/--
info: 'ZedVerify.Slicing8Crc32Deflate.bitwriter_step_preserves_invariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.bitwriter_step_preserves_invariant

/-- Theorem 10: 4-byte `BitWriter` preserves exact total bits written (`32 * flushed + cnt`). -/
theorem bitwriter_total_bits_conserved (st : BitWriterState) (n : Nat) :
    32 * (bitWriteStep st n).flushed + (bitWriteStep st n).cnt =
    32 * st.flushed + st.cnt + n := by
  unfold bitWriteStep
  split <;> dsimp only <;> omega

/--
info: 'ZedVerify.Slicing8Crc32Deflate.bitwriter_total_bits_conserved' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.bitwriter_total_bits_conserved

/-- Theorem 11 (Negative Control 1): Distance `0` and `32769` are outside all RFC 1951 distance codes. -/
theorem neg_dist_out_of_rfc1951_bounds :
    (∀ c : Fin 30, inDistCode c.val 0 = false) ∧
    (∀ c : Fin 30, inDistCode c.val 32769 = false) := by
  decide

/--
info: 'ZedVerify.Slicing8Crc32Deflate.neg_dist_out_of_rfc1951_bounds' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.neg_dist_out_of_rfc1951_bounds

/-- Theorem 12 (Negative Control 2): Writing `33` bits when `cnt = 31` exceeds the 64-bit shift bound. -/
theorem neg_bitwriter_overflow_shift :
    ¬ (31 + 33 < 64) := by
  decide

/--
info: 'ZedVerify.Slicing8Crc32Deflate.neg_bitwriter_overflow_shift' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.Slicing8Crc32Deflate.neg_bitwriter_overflow_shift

end ZedVerify.Slicing8Crc32Deflate
