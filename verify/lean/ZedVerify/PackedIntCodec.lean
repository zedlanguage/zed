/-
  ZedVerify.PackedInt — Machine-checked Lean 4 soundness proofs for
  Sub-Byte Integer & Balanced-Ternary `t1_58` Packed Codecs
  (`crates/zed-num/src/packed_int/codecs.rs` &
  `zed/selfhost/num/packed_int_codecs.zed`):
  * Exact byte-ceiling formula (`packed_bytes_ceil_exact`),
  * Unsigned `u4` (2 nibbles/byte) and `u2` (4 lanes/byte) pack/unpack
    exactness (`pack_unpack_u4_exact`, `pack_unpack_u2_exact`),
  * Signed two's-complement `i4` (`-8..=7`) and `i2` (`-2..=1`) pack/unpack
    exactness (`pack_unpack_i4_exact`, `pack_unpack_i2_exact`),
  * Bipolar `i1` (`{-1, +1}`) round-trip (`bipolar_i1_roundtrip`) and exact
    XNOR-popcount dot-product identity (`bipolar_xnor_dot_equiv`),
  * Balanced-ternary `t1_58` 2-bit codec round-trip, reserved `0b11` rejection,
    and multiplier-free dot-product equivalence (`t158_2bit_roundtrip`,
    `t158_2bit_dot_equiv`),
  * Balanced-ternary `t1_58` base-3 (5 trits/byte) range bound `< 243`,
    exact 5-trit round-trip, and fail-closed `≥ 243` rejection
    (`t158_base3_range_bound`, `t158_base3_roundtrip`),
  * Concrete positive and negative codec witnesses.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.PackedInt

/-- Dense packed byte count `(count * width + 7) / 8` mirroring `div_ceil(8)`. -/
def packedBytesCeil (count width : Nat) : Nat :=
  (count * width + 7) / 8

/-- `packedBytesCeil` is the exact tight ceiling in bytes for `count * width`
    bits: `8 * bytes` covers all bits with `< 8` padding bits. -/
theorem packed_bytes_ceil_exact (count width : Nat) :
    count * width ≤ 8 * packedBytesCeil count width ∧
    8 * packedBytesCeil count width < count * width + 8 := by
  unfold packedBytesCeil
  omega
/--
info: 'ZedVerify.PackedInt.packed_bytes_ceil_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.packed_bytes_ceil_exact

/-! ### 1. Unsigned Sub-Byte Codecs (`u4` & `u2`) -/

/-- Packs two `u4` nibbles `(lo, hi)` into one byte (low nibble first). -/
def packU4Pair (lo hi : Nat) : Nat := lo + 16 * hi

/-- Unpacks low and high `u4` nibbles from one byte. -/
def unpackU4Lo (b : Nat) : Nat := b % 16
def unpackU4Hi (b : Nat) : Nat := (b / 16) % 16

theorem pack_unpack_u4_exact (lo hi : Nat) (hlo : lo < 16) (hhi : hi < 16) :
    packU4Pair lo hi < 256 ∧
    unpackU4Lo (packU4Pair lo hi) = lo ∧
    unpackU4Hi (packU4Pair lo hi) = hi := by
  unfold packU4Pair unpackU4Lo unpackU4Hi
  omega
/--
info: 'ZedVerify.PackedInt.pack_unpack_u4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.pack_unpack_u4_exact

/-- Packs four `u2` lanes `(x0, x1, x2, x3)` into one byte (LSB-first). -/
def packU2Quad (x0 x1 x2 x3 : Nat) : Nat :=
  x0 + 4 * x1 + 16 * x2 + 64 * x3

/-- Unpacks lane `k ∈ {0, 1, 2, 3}` of a `u2`-packed byte. -/
def unpackU2Lane (b k : Nat) : Nat :=
  (b / (4 ^ k)) % 4

theorem pack_unpack_u2_exact (x0 x1 x2 x3 : Nat)
    (h0 : x0 < 4) (h1 : x1 < 4) (h2 : x2 < 4) (h3 : x3 < 4) :
    packU2Quad x0 x1 x2 x3 < 256 ∧
    unpackU2Lane (packU2Quad x0 x1 x2 x3) 0 = x0 ∧
    unpackU2Lane (packU2Quad x0 x1 x2 x3) 1 = x1 ∧
    unpackU2Lane (packU2Quad x0 x1 x2 x3) 2 = x2 ∧
    unpackU2Lane (packU2Quad x0 x1 x2 x3) 3 = x3 := by
  unfold packU2Quad unpackU2Lane
  omega
/--
info: 'ZedVerify.PackedInt.pack_unpack_u2_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.pack_unpack_u2_exact

/-! ### 2. Signed Sub-Byte Two's-Complement Codecs (`i4` & `i2`) -/

/-- Encodes signed `i4` (`-8..=7`) to its 4-bit two's-complement nibble. -/
def encI4 (v : Int) : Nat :=
  if v < 0 then (v + 16).toNat else v.toNat

/-- Decodes a 4-bit nibble (`0..15`) to signed `i4` (`-8..=7`). -/
def decI4 (nib : Nat) : Int :=
  if nib ≥ 8 then (nib : Int) - 16 else (nib : Int)

/-- Packs and unpacks two `i4` values in one byte (low nibble first). -/
def packI4Pair (v0 v1 : Int) : Nat := packU4Pair (encI4 v0) (encI4 v1)
def unpackI4Lo (b : Nat) : Int := decI4 (unpackU4Lo b)
def unpackI4Hi (b : Nat) : Int := decI4 (unpackU4Hi b)

theorem pack_unpack_i4_exact (v0 v1 : Int)
    (h0 : -8 ≤ v0 ∧ v0 ≤ 7) (h1 : -8 ≤ v1 ∧ v1 ≤ 7) :
    packI4Pair v0 v1 < 256 ∧
    unpackI4Lo (packI4Pair v0 v1) = v0 ∧
    unpackI4Hi (packI4Pair v0 v1) = v1 := by
  have henc : ∀ v : Int, -8 ≤ v ∧ v ≤ 7 → encI4 v < 16 ∧ decI4 (encI4 v) = v := by
    intro v hv
    unfold encI4 decI4
    split <;> omega
  have ⟨b0, d0⟩ := henc v0 h0
  have ⟨b1, d1⟩ := henc v1 h1
  have ⟨hpack, hlo, hhi⟩ := pack_unpack_u4_exact (encI4 v0) (encI4 v1) b0 b1
  unfold packI4Pair unpackI4Lo unpackI4Hi
  rw [hlo, hhi, d0, d1]
  exact ⟨hpack, rfl, rfl⟩
/--
info: 'ZedVerify.PackedInt.pack_unpack_i4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.pack_unpack_i4_exact

/-- Encodes signed `i2` (`-2..=1`) to its 2-bit two's-complement code (`0..3`). -/
def encI2 (v : Int) : Nat :=
  if v < 0 then (v + 4).toNat else v.toNat

/-- Decodes a 2-bit code (`0..3`) to signed `i2` (`-2..=1`). -/
def decI2 (c : Nat) : Int :=
  if c ≥ 2 then (c : Int) - 4 else (c : Int)

theorem pack_unpack_i2_exact (v0 v1 v2 v3 : Int)
    (h0 : -2 ≤ v0 ∧ v0 ≤ 1) (h1 : -2 ≤ v1 ∧ v1 ≤ 1)
    (h2 : -2 ≤ v2 ∧ v2 ≤ 1) (h3 : -2 ≤ v3 ∧ v3 ≤ 1) :
    let b := packU2Quad (encI2 v0) (encI2 v1) (encI2 v2) (encI2 v3)
    b < 256 ∧
    decI2 (unpackU2Lane b 0) = v0 ∧
    decI2 (unpackU2Lane b 1) = v1 ∧
    decI2 (unpackU2Lane b 2) = v2 ∧
    decI2 (unpackU2Lane b 3) = v3 := by
  have henc : ∀ v : Int, -2 ≤ v ∧ v ≤ 1 → encI2 v < 4 ∧ decI2 (encI2 v) = v := by
    intro v hv
    unfold encI2 decI2
    split <;> omega
  have ⟨b0, d0⟩ := henc v0 h0; have ⟨b1, d1⟩ := henc v1 h1
  have ⟨b2, d2⟩ := henc v2 h2; have ⟨b3, d3⟩ := henc v3 h3
  have ⟨hpack, l0, l1, l2, l3⟩ :=
    pack_unpack_u2_exact (encI2 v0) (encI2 v1) (encI2 v2) (encI2 v3) b0 b1 b2 b3
  dsimp only
  rw [l0, l1, l2, l3, d0, d1, d2, d3]
  exact ⟨hpack, rfl, rfl, rfl, rfl⟩
/--
info: 'ZedVerify.PackedInt.pack_unpack_i2_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.pack_unpack_i2_exact

/-! ### 3. Bipolar `i1` Codec & Exact XNOR-Popcount Dot Product -/

/-- Encodes bipolar `i1` (`-1 => false`, `+1 => true`). -/
def encBipolar (v : Int) : Bool := decide (v == 1)

/-- Decodes bipolar bit (`false => -1`, `true => +1`). -/
def decBipolar (b : Bool) : Int := if b then 1 else -1

theorem bipolar_i1_roundtrip (v : Int) (b : Bool) (hv : v = -1 ∨ v = 1) :
    decBipolar (encBipolar v) = v ∧ encBipolar (decBipolar b) = b := by
  constructor
  · rcases hv with rfl | rfl <;> rfl
  · cases b <;> rfl
/--
info: 'ZedVerify.PackedInt.bipolar_i1_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.bipolar_i1_roundtrip

/-- Exact bipolar dot product `∑ decBipolar(a_i) * decBipolar(b_i)`. -/
def bipolarDot : List Bool → List Bool → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => decBipolar a * decBipolar b + bipolarDot as bs

/-- XNOR agreement count `popcnt(XNOR(a, b))`. -/
def xnorAgree : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (if a == b then 1 else 0) + xnorAgree as bs

/-- Exact XNOR-popcount identity mirroring `xnor_popcount_dot_i1`:
    `sum_{i=0..n} a_i * b_i = 2 * popcnt(XNOR(a, b)) - n`. -/
theorem bipolar_xnor_dot_equiv (a b : List Bool) (hlen : a.length = b.length) :
    bipolarDot a b = 2 * (xnorAgree a b : Int) - (a.length : Int) := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => cases hlen
  | cons x xs ih =>
      cases b with
      | nil => cases hlen
      | cons y ys =>
          have hsub := ih ys (by simpa using hlen)
          simp only [bipolarDot, xnorAgree, List.length_cons, hsub]
          cases x <;> cases y <;> simp [decBipolar] <;> omega
/--
info: 'ZedVerify.PackedInt.bipolar_xnor_dot_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.bipolar_xnor_dot_equiv

/-! ### 4. Balanced-Ternary `t1_58` 2-Bit & Base-3 Codecs -/

/-- Valid balanced-ternary trit predicate (`t ∈ {-1, 0, +1}`). -/
def IsTrit (t : Int) : Prop := t = -1 ∨ t = 0 ∨ t = 1

/-- 2-bit ternary encoding (`0 => 0, +1 => 1, -1 => 2`). -/
def encT158_2b (t : Int) : Nat :=
  if t == 0 then 0 else if t == 1 then 1 else 2

/-- 2-bit ternary decoding rejecting reserved `0b11` (`3`) fail-closed. -/
def decT158_2b : Nat → Option Int
  | 0 => some 0
  | 1 => some 1
  | 2 => some (-1)
  | _ => none

theorem t158_2bit_roundtrip (t : Int) (ht : IsTrit t) :
    encT158_2b t < 3 ∧
    decT158_2b (encT158_2b t) = some t ∧
    decT158_2b 3 = none := by
  rcases ht with rfl | rfl | rfl <;> exact ⟨by decide, rfl, rfl⟩
/--
info: 'ZedVerify.PackedInt.t158_2bit_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.t158_2bit_roundtrip

/-- Multiplier-free `t1_58` accumulation step mirroring `dot_t1_58_2bit`. -/
def mulFreeStep (code : Nat) (x : Int) : Int :=
  match code with
  | 1 => x
  | 2 => -x
  | _ => 0

def mulFreeDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | t :: ts, x :: xs => mulFreeStep (encT158_2b t) x + mulFreeDot ts xs

def exactDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | t :: ts, x :: xs => t * x + exactDot ts xs

theorem t158_2bit_dot_equiv (trits acts : List Int)
    (htrits : ∀ t ∈ trits, IsTrit t) :
    mulFreeDot trits acts = exactDot trits acts := by
  induction trits generalizing acts with
  | nil => rfl
  | cons t ts ih =>
      cases acts with
      | nil => rfl
      | cons x xs =>
          have ht : IsTrit t := htrits t (List.mem_cons_self ..)
          have hrest : mulFreeDot ts xs = exactDot ts xs :=
            ih xs (fun u hu => htrits u (List.mem_cons_of_mem t hu))
          have hstep : mulFreeStep (encT158_2b t) x = t * x := by
            rcases ht with rfl | rfl | rfl <;> simp [encT158_2b, mulFreeStep]
          simp only [mulFreeDot, exactDot, hstep, hrest]
/--
info: 'ZedVerify.PackedInt.t158_2bit_dot_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.t158_2bit_dot_equiv

/-- Base-3 digit encoding (`-1 => 0, 0 => 1, +1 => 2`). -/
def tritToBase3Digit (t : Int) : Nat := (t + 1).toNat

/-- Packs 5 balanced-ternary trits into one base-3 byte (`0..242`). -/
def packT158Base3 (t0 t1 t2 t3 t4 : Int) : Nat :=
  tritToBase3Digit t0 +
  3 * tritToBase3Digit t1 +
  9 * tritToBase3Digit t2 +
  27 * tritToBase3Digit t3 +
  81 * tritToBase3Digit t4

/-- Unpacks 5 balanced-ternary trits from a base-3 byte, rejecting `raw ≥ 243`. -/
def unpackT158Base3 (raw : Nat) : Option (Int × Int × Int × Int × Int) :=
  if raw ≥ 243 then none
  else
    let d0 := raw % 3
    let d1 := (raw / 3) % 3
    let d2 := (raw / 9) % 3
    let d3 := (raw / 27) % 3
    let d4 := (raw / 81) % 3
    some ((d0 : Int) - 1, (d1 : Int) - 1, (d2 : Int) - 1, (d3 : Int) - 1, (d4 : Int) - 1)

/-- Every 5-trit base-3 packed byte lies strictly below `243 = 3^5`. -/
theorem t158_base3_range_bound (t0 t1 t2 t3 t4 : Int)
    (h0 : IsTrit t0) (h1 : IsTrit t1) (h2 : IsTrit t2) (h3 : IsTrit t3) (h4 : IsTrit t4) :
    packT158Base3 t0 t1 t2 t3 t4 < 243 := by
  have hd : ∀ t, IsTrit t → tritToBase3Digit t < 3 := by
    intro t ht; rcases ht with rfl | rfl | rfl <;> decide
  have b0 := hd t0 h0; have b1 := hd t1 h1; have b2 := hd t2 h2
  have b3 := hd t3 h3; have b4 := hd t4 h4
  unfold packT158Base3
  omega
/--
info: 'ZedVerify.PackedInt.t158_base3_range_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.t158_base3_range_bound

/-- Exact 5-trit base-3 round-trip and fail-closed rejection of `raw ≥ 243`. -/
theorem t158_base3_roundtrip (t0 t1 t2 t3 t4 : Int)
    (h0 : IsTrit t0) (h1 : IsTrit t1) (h2 : IsTrit t2) (h3 : IsTrit t3) (h4 : IsTrit t4) :
    unpackT158Base3 (packT158Base3 t0 t1 t2 t3 t4) = some (t0, t1, t2, t3, t4) ∧
    (∀ raw, 243 ≤ raw → unpackT158Base3 raw = none) := by
  constructor
  · have hlt := t158_base3_range_bound t0 t1 t2 t3 t4 h0 h1 h2 h3 h4
    have hdig : ∀ t, IsTrit t → tritToBase3Digit t < 3 ∧ ((tritToBase3Digit t : Int) - 1 = t) := by
      intro t ht; rcases ht with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    have ⟨b0, e0⟩ := hdig t0 h0; have ⟨b1, e1⟩ := hdig t1 h1
    have ⟨b2, e2⟩ := hdig t2 h2; have ⟨b3, e3⟩ := hdig t3 h3
    have ⟨b4, e4⟩ := hdig t4 h4
    unfold unpackT158Base3
    have hnotge : ¬ (packT158Base3 t0 t1 t2 t3 t4 ≥ 243) := by omega
    simp only [hnotge, ↓reduceIte]
    unfold packT158Base3
    have m0 : (tritToBase3Digit t0 + 3 * tritToBase3Digit t1 + 9 * tritToBase3Digit t2 +
        27 * tritToBase3Digit t3 + 81 * tritToBase3Digit t4) % 3 = tritToBase3Digit t0 := by omega
    have m1 : ((tritToBase3Digit t0 + 3 * tritToBase3Digit t1 + 9 * tritToBase3Digit t2 +
        27 * tritToBase3Digit t3 + 81 * tritToBase3Digit t4) / 3) % 3 =
        tritToBase3Digit t1 := by omega
    have m2 : ((tritToBase3Digit t0 + 3 * tritToBase3Digit t1 + 9 * tritToBase3Digit t2 +
        27 * tritToBase3Digit t3 + 81 * tritToBase3Digit t4) / 9) % 3 =
        tritToBase3Digit t2 := by omega
    have m3 : ((tritToBase3Digit t0 + 3 * tritToBase3Digit t1 + 9 * tritToBase3Digit t2 +
        27 * tritToBase3Digit t3 + 81 * tritToBase3Digit t4) / 27) % 3 =
        tritToBase3Digit t3 := by omega
    have m4 : ((tritToBase3Digit t0 + 3 * tritToBase3Digit t1 + 9 * tritToBase3Digit t2 +
        27 * tritToBase3Digit t3 + 81 * tritToBase3Digit t4) / 81) % 3 =
        tritToBase3Digit t4 := by omega
    rw [m0, m1, m2, m3, m4, e0, e1, e2, e3, e4]
  · intro raw hge
    unfold unpackT158Base3
    simp [hge]
/--
info: 'ZedVerify.PackedInt.t158_base3_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.t158_base3_roundtrip

/-- Concrete positive and negative codec witnesses across all sub-byte formats. -/
theorem packed_int_codec_witness :
    packU4Pair 13 6 = 109 ∧
    unpackI4Lo (packI4Pair (-8) 7) = -8 ∧
    unpackI4Hi (packI4Pair (-8) 7) = 7 ∧
    bipolarDot [true, false, true, true] [true, true, false, true] = 0 ∧
    packT158Base3 (-1) 0 1 (-1) 1 = 183 ∧
    unpackT158Base3 183 = some (-1, 0, 1, -1, 1) ∧
    unpackT158Base3 243 = none ∧
    decT158_2b 3 = none ∧
    packedBytesCeil 5 6 = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide⟩
/--
info: 'ZedVerify.PackedInt.packed_int_codec_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PackedInt.packed_int_codec_witness

end ZedVerify.PackedInt
