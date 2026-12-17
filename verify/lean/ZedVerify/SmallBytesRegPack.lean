/-
  ZedVerify.SmallBytesRegPack — Machine-checked Lean 4 soundness proofs for
  2-word `(ct : UInt64, cp : UInt64)` inline `SmallBytes` register bit-packing
  of fixed-width binary structs (`len ≤ 14`):
  * Byte-exact encode/decode round-trip for header `(tag, len)` and all 14
    payload byte lanes across `(ct, cp)` for any `len ≤ 14`,
  * Multi-byte field round-trips: `u8`, `u16` LE/BE, `u32` LE/BE, `u64` LE/BE,
    `bool`, and fixed tag bytes,
  * Exact-length framing rejection (`actualLen ≠ expectedLen` -> `#syntaxError`,
    guaranteed in-bounds payload access when `expectedLen ≤ 14`),
  * `U64` signed/unsigned boundary soundness (`vp ≥ 0` non-negative serialize
    guard + `val < 2^63` inline `Int64` vs `BigInt` fallback preserving exact
    integer value across `[0, 2^64 - 1]`).

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.SmallBytesRegPack

/-- Two-word inline `SmallBytes` register pair `(ct, cp)`.
    `ct` holds `[tag, len, b0, b1, b2, b3, b4, b5]` (bytes 0..7).
    `cp` holds `[b6, b7, b8, b9, b10, b11, b12, b13]` (bytes 0..7). -/
structure SmallBytesReg where
  ct : UInt64
  cp : UInt64
  deriving DecidableEq, Repr

/-- Extract byte `k` (0..7) from a 64-bit word. -/
def getByte (w : Nat) (k : Nat) : Nat :=
  (w / 2 ^ (8 * k)) % 256

/-- Pack 8 bytes `b0..b7` (each `< 256`) into a single 64-bit natural word. -/
def pack8Bytes (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 +
  b1 * 2 ^ 8 +
  b2 * 2 ^ 16 +
  b3 * 2 ^ 24 +
  b4 * 2 ^ 32 +
  b5 * 2 ^ 40 +
  b6 * 2 ^ 48 +
  b7 * 2 ^ 56

/-- Pack header `(tag, len)` and 14 payload bytes `bs : Fin 14 → Nat` into `(ct, cp)`. -/
def packSmallBytes (tag len : Nat) (bs : Fin 14 → Nat) : SmallBytesReg :=
  let w0 := pack8Bytes tag len (bs ⟨0, by omega⟩) (bs ⟨1, by omega⟩)
              (bs ⟨2, by omega⟩) (bs ⟨3, by omega⟩)
              (bs ⟨4, by omega⟩) (bs ⟨5, by omega⟩)
  let w1 := pack8Bytes (bs ⟨6, by omega⟩) (bs ⟨7, by omega⟩)
              (bs ⟨8, by omega⟩) (bs ⟨9, by omega⟩)
              (bs ⟨10, by omega⟩) (bs ⟨11, by omega⟩)
              (bs ⟨12, by omega⟩) (bs ⟨13, by omega⟩)
  { ct := UInt64.ofNat w0, cp := UInt64.ofNat w1 }

/-- Decode the tag byte (byte 0 of `ct`). -/
def decodeTag (r : SmallBytesReg) : Nat := getByte r.ct.toNat 0

/-- Decode the length byte (byte 1 of `ct`). -/
def decodeLen (r : SmallBytesReg) : Nat := getByte r.ct.toNat 1

/-- Decode payload byte `i` (`0 ≤ i < 14`) from `(ct, cp)`. -/
def decodePayloadByte (r : SmallBytesReg) (i : Fin 14) : Nat :=
  if i.val < 6 then getByte r.ct.toNat (i.val + 2)
  else getByte r.cp.toNat (i.val - 6)

/-- Parse result for exact-length framing check. -/
inductive FrameResult where
  | ok (reg : SmallBytesReg)
  | syntaxError
  deriving DecidableEq, Repr

/-- Exact-length framing validator for fixed-width inline structs (`expectedLen ≤ 14`). -/
def validateFrame (r : SmallBytesReg) (expectedTag expectedLen : Nat) : FrameResult :=
  if decodeTag r == expectedTag && decodeLen r == expectedLen && expectedLen ≤ 14 then
    FrameResult.ok r
  else
    FrameResult.syntaxError

/-- Multi-byte LE and BE field encoders/decoders (operating on bytes `< 256`). -/
def decodeU16LE (b0 b1 : Nat) : Nat := b0 + b1 * 2 ^ 8
def decodeU16BE (b0 b1 : Nat) : Nat := b0 * 2 ^ 8 + b1

def decodeU32LE (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24

def decodeU32BE (b0 b1 b2 b3 : Nat) : Nat :=
  b0 * 2 ^ 24 + b1 * 2 ^ 16 + b2 * 2 ^ 8 + b3

def decodeU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  pack8Bytes b0 b1 b2 b3 b4 b5 b6 b7

def decodeU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 * 2 ^ 56 + b1 * 2 ^ 48 + b2 * 2 ^ 40 + b3 * 2 ^ 32 +
  b4 * 2 ^ 24 + b5 * 2 ^ 16 + b6 * 2 ^ 8 + b7

/-- Zed runtime integer representation split at signed 64-bit boundary `2^63`. -/
inductive ZedIntVal where
  | inlineI64 (v : Int)
  | heapBigInt (v : Nat)
  deriving DecidableEq, Repr

/-- Non-negative `U64` serialize guard (`0 ≤ vp < 2^64`). -/
def serializeU64Guard (vp : Int) : Option Nat :=
  if 0 ≤ vp ∧ vp < (2 ^ 64 : Int) then some vp.toNat else none

/-- Deserialize unsigned 64-bit value into inline `Int64` (`< 2^63`) or `BigInt` (`≥ 2^63`). -/
def decodeU64ToZedInt (val : Nat) : ZedIntVal :=
  if val < 2 ^ 63 then ZedIntVal.inlineI64 ((val : Int))
  else ZedIntVal.heapBigInt val

/-- Exact mathematical integer value of a `ZedIntVal`. -/
def zedIntValue (z : ZedIntVal) : Int :=
  match z with
  | ZedIntVal.inlineI64 v => v
  | ZedIntVal.heapBigInt v => (v : Int)

/-- Signed two's-complement interpretation of a 64-bit unsigned word. -/
def asSignedI64 (val : Nat) : Int :=
  if val < 2 ^ 63 then (val : Int) else (val : Int) - (2 ^ 64 : Int)

/-- Theorem 1: `pack8Bytes` always fits strictly below `2^64` when all 8 bytes are `< 256`. -/
theorem pack8Bytes_lt_pow64 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    pack8Bytes b0 b1 b2 b3 b4 b5 b6 b7 < 2 ^ 64 := by
  unfold pack8Bytes
  omega
/--
info: 'ZedVerify.SmallBytesRegPack.pack8Bytes_lt_pow64' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.pack8Bytes_lt_pow64

/-- Theorem 2: Exact byte extraction for every lane `k < 8` of `pack8Bytes`. -/
theorem pack8Bytes_getByte_roundtrip (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    let w := pack8Bytes b0 b1 b2 b3 b4 b5 b6 b7
    getByte w 0 = b0 ∧ getByte w 1 = b1 ∧ getByte w 2 = b2 ∧ getByte w 3 = b3 ∧
    getByte w 4 = b4 ∧ getByte w 5 = b5 ∧ getByte w 6 = b6 ∧ getByte w 7 = b7 := by
  unfold pack8Bytes getByte
  omega
/--
info: 'ZedVerify.SmallBytesRegPack.pack8Bytes_getByte_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.pack8Bytes_getByte_roundtrip

/-- Theorem 3: `SmallBytesReg` header `(tag, len)` round-trips losslessly for all
    `tag < 256`, `len ≤ 14`, and byte-bounded payloads. -/
theorem smallBytes_header_roundtrip (tag len : Nat) (bs : Fin 14 → Nat)
    (htag : tag < 256) (hlen : len ≤ 14) (hbs : ∀ i : Fin 14, bs i < 256) :
    let r := packSmallBytes tag len bs
    decodeTag r = tag ∧ decodeLen r = len := by
  have h0 := hbs ⟨0, by omega⟩; have h1 := hbs ⟨1, by omega⟩
  have h2 := hbs ⟨2, by omega⟩; have h3 := hbs ⟨3, by omega⟩
  have h4 := hbs ⟨4, by omega⟩; have h5 := hbs ⟨5, by omega⟩
  have hw0 : pack8Bytes tag len (bs ⟨0, by omega⟩) (bs ⟨1, by omega⟩)
      (bs ⟨2, by omega⟩) (bs ⟨3, by omega⟩) (bs ⟨4, by omega⟩) (bs ⟨5, by omega⟩) < 2 ^ 64 :=
    pack8Bytes_lt_pow64 _ _ _ _ _ _ _ _ htag (by omega) h0 h1 h2 h3 h4 h5
  dsimp only [packSmallBytes, decodeTag, decodeLen]
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw0]
  unfold pack8Bytes getByte
  omega
/--
info: 'ZedVerify.SmallBytesRegPack.smallBytes_header_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.smallBytes_header_roundtrip

/-- Theorem 4: Every payload byte lane `i : Fin 14` round-trips losslessly through
    `(ct, cp)` for any `tag < 256`, `len ≤ 14`, and byte-bounded payload. -/
theorem smallBytes_payload_roundtrip (tag len : Nat) (bs : Fin 14 → Nat) (i : Fin 14)
    (htag : tag < 256) (hlen : len ≤ 14) (hbs : ∀ j : Fin 14, bs j < 256) :
    decodePayloadByte (packSmallBytes tag len bs) i = bs i := by
  have h0 := hbs ⟨0, by omega⟩; have h1 := hbs ⟨1, by omega⟩
  have h2 := hbs ⟨2, by omega⟩; have h3 := hbs ⟨3, by omega⟩
  have h4 := hbs ⟨4, by omega⟩; have h5 := hbs ⟨5, by omega⟩
  have h6 := hbs ⟨6, by omega⟩; have h7 := hbs ⟨7, by omega⟩
  have h8 := hbs ⟨8, by omega⟩; have h9 := hbs ⟨9, by omega⟩
  have h10 := hbs ⟨10, by omega⟩; have h11 := hbs ⟨11, by omega⟩
  have h12 := hbs ⟨12, by omega⟩; have h13 := hbs ⟨13, by omega⟩
  have hw0 : pack8Bytes tag len (bs ⟨0, by omega⟩) (bs ⟨1, by omega⟩)
      (bs ⟨2, by omega⟩) (bs ⟨3, by omega⟩) (bs ⟨4, by omega⟩) (bs ⟨5, by omega⟩) < 2 ^ 64 :=
    pack8Bytes_lt_pow64 _ _ _ _ _ _ _ _ htag (by omega) h0 h1 h2 h3 h4 h5
  have hw1 : pack8Bytes (bs ⟨6, by omega⟩) (bs ⟨7, by omega⟩) (bs ⟨8, by omega⟩)
      (bs ⟨9, by omega⟩) (bs ⟨10, by omega⟩) (bs ⟨11, by omega⟩)
      (bs ⟨12, by omega⟩) (bs ⟨13, by omega⟩) < 2 ^ 64 :=
    pack8Bytes_lt_pow64 _ _ _ _ _ _ _ _ h6 h7 h8 h9 h10 h11 h12 h13
  unfold decodePayloadByte packSmallBytes
  rcases i with ⟨idx, hidx⟩
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨
                idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · split <;> rename_i hlt
    · dsimp only at hlt
      first
      | (exfalso; omega)
      | (simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw0]; unfold pack8Bytes getByte; omega)
    · dsimp only at hlt
      first
      | (exfalso; omega)
      | (simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw1]; unfold pack8Bytes getByte; omega)
/--
info: 'ZedVerify.SmallBytesRegPack.smallBytes_payload_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.smallBytes_payload_roundtrip

/-- Theorem 5: `u16` LE and BE encode/decode round-trip for all `v < 2^16`. -/
theorem u16_le_be_roundtrip (v : Nat) (hv : v < 2 ^ 16) :
    decodeU16LE (getByte v 0) (getByte v 1) = v ∧
    decodeU16BE (getByte v 1) (getByte v 0) = v := by
  unfold decodeU16LE decodeU16BE getByte
  omega
/--
info: 'ZedVerify.SmallBytesRegPack.u16_le_be_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.u16_le_be_roundtrip

/-- Theorem 6: `u32` LE and BE encode/decode round-trip for all `v < 2^32`. -/
theorem u32_le_be_roundtrip (v : Nat) (hv : v < 2 ^ 32) :
    decodeU32LE (getByte v 0) (getByte v 1) (getByte v 2) (getByte v 3) = v ∧
    decodeU32BE (getByte v 3) (getByte v 2) (getByte v 1) (getByte v 0) = v := by
  unfold decodeU32LE decodeU32BE getByte
  omega
/--
info: 'ZedVerify.SmallBytesRegPack.u32_le_be_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.u32_le_be_roundtrip

/-- Theorem 7: `u64` LE and BE encode/decode round-trip for all `v < 2^64`. -/
theorem u64_le_be_roundtrip (v : Nat) (hv : v < 2 ^ 64) :
    decodeU64LE (getByte v 0) (getByte v 1) (getByte v 2) (getByte v 3)
                (getByte v 4) (getByte v 5) (getByte v 6) (getByte v 7) = v ∧
    decodeU64BE (getByte v 7) (getByte v 6) (getByte v 5) (getByte v 4)
                (getByte v 3) (getByte v 2) (getByte v 1) (getByte v 0) = v := by
  unfold decodeU64LE decodeU64BE pack8Bytes getByte
  omega
/--
info: 'ZedVerify.SmallBytesRegPack.u64_le_be_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.u64_le_be_roundtrip

/-- Theorem 8: Boolean field (`false ↦ 0`, `true ↦ 1`) round-trips through a byte lane. -/
theorem bool_byte_roundtrip (b : Bool) :
    ((if b then 1 else 0) % 256 != 0) = b := by
  cases b <;> decide
/--
info: 'ZedVerify.SmallBytesRegPack.bool_byte_roundtrip' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.bool_byte_roundtrip

/-- Theorem 9: Exact-length framing rejects any mismatched length (`actualLen ≠ expectedLen`)
    with `FrameResult.syntaxError`, preventing OOB or truncated extraction. -/
theorem framing_rejects_length_mismatch (r : SmallBytesReg) (expectedTag expectedLen : Nat)
    (hmis : decodeLen r ≠ expectedLen) :
    validateFrame r expectedTag expectedLen = FrameResult.syntaxError := by
  unfold validateFrame
  have hbeq : (decodeLen r == expectedLen) = false := beq_false_of_ne hmis
  simp [hbeq]
/--
info: 'ZedVerify.SmallBytesRegPack.framing_rejects_length_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.framing_rejects_length_mismatch

/-- Theorem 10: Passing `validateFrame` guarantees `decodeLen r = expectedLen ≤ 14`, so every
    field byte offset `off < expectedLen` is strictly in-bounds (`off < 14`). -/
theorem framing_ok_guarantees_in_bounds (r : SmallBytesReg) (expectedTag expectedLen off : Nat)
    (hok : validateFrame r expectedTag expectedLen = FrameResult.ok r)
    (hoff : off < expectedLen) :
    decodeTag r = expectedTag ∧ decodeLen r = expectedLen ∧ off < 14 := by
  unfold validateFrame at hok
  split at hok
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    omega
  · contradiction
/--
info: 'ZedVerify.SmallBytesRegPack.framing_ok_guarantees_in_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.framing_ok_guarantees_in_bounds

/-- Theorem 11: `U64` serialize guard rejects every negative integer (`vp < 0`) and
    every overflow (`vp ≥ 2^64`), while preserving exact value for `0 ≤ vp < 2^64`. -/
theorem u64_serialize_guard_sound (vp : Int) :
    (vp < 0 → serializeU64Guard vp = none) ∧
    ((2 ^ 64 : Int) ≤ vp → serializeU64Guard vp = none) ∧
    (0 ≤ vp → vp < (2 ^ 64 : Int) →
      ∃ n : Nat, serializeU64Guard vp = some n ∧ (n : Int) = vp ∧ n < 2 ^ 64) := by
  unfold serializeU64Guard
  refine ⟨?_, ?_, ?_⟩
  · intro hneg
    rw [ite_eq_right (by omega)]
  · intro hovf
    rw [ite_eq_right (by omega)]
  · intro hlo hhi
    rw [ite_eq_left ⟨hlo, hhi⟩]
    exact ⟨vp.toNat, rfl, Int.toNat_of_nonneg hlo, by omega⟩
/--
info: 'ZedVerify.SmallBytesRegPack.u64_serialize_guard_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.u64_serialize_guard_sound

/-- Theorem 12: `U64` deserialize inline-vs-`BigInt` split preserves exact integer value
    across the entire `[0, 2^64 - 1]` range, placing `val < 2^63` in non-negative `inlineI64`
    and `2^63 ≤ val < 2^64` in `heapBigInt`. -/
theorem u64_decode_inline_vs_bigint_exact (val : Nat) (hval : val < 2 ^ 64) :
    zedIntValue (decodeU64ToZedInt val) = (val : Int) ∧
    (val < 2 ^ 63 →
      decodeU64ToZedInt val = ZedIntVal.inlineI64 ((val : Int)) ∧
      0 ≤ asSignedI64 val) ∧
    (2 ^ 63 ≤ val →
      decodeU64ToZedInt val = ZedIntVal.heapBigInt val ∧
      asSignedI64 val < 0) := by
  unfold decodeU64ToZedInt zedIntValue asSignedI64
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : val < 2 ^ 63 <;> simp [h]
  · intro hlt
    simp [hlt]
  · intro hge
    have hnot : ¬ (val < 2 ^ 63) := by omega
    simp only [hnot, ↓reduceIte, true_and]
    omega
/--
info: 'ZedVerify.SmallBytesRegPack.u64_decode_inline_vs_bigint_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SmallBytesRegPack.u64_decode_inline_vs_bigint_exact

end ZedVerify.SmallBytesRegPack
