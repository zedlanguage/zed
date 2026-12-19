/-
  ZedVerify.LowFloatOcpMxSound — Zero-trust Lean 4 (`--trust=0`) formal proofs
  for OCP Microscaling (OCP-MX v1.0) low-bit floats (`f8e4m3fn`, `f8e5m2`,
  `f6e2m3`, `f6e3m2`, `f4e2m1`, `e8m0`) and packed integers (`i<N>`, `u<N>`,
  balanced ternary `t1_58`) mirroring `crates/zed-num/src/low_float/` and
  `crates/zed-num/src/packed_int.rs`.
-/

namespace ZedVerify.LowFloatOcpMxSound

/-! ### 1. OCP-MX Format Specs, Bit Masks, Canonicalization & Tag Bijection -/

inductive OcpFmt where
  | f8e4m3fn | f8e5m2 | f6e2m3 | f6e3m2 | f4e2m1 | e8m0
  deriving DecidableEq, Repr

inductive OverflowMode where
  | nonSaturate | saturate
  deriving DecidableEq, Repr

def totalBits : OcpFmt → Nat
  | .f8e4m3fn | .f8e5m2 | .e8m0 => 8 | .f6e2m3 | .f6e3m2 => 6 | .f4e2m1 => 4
def signBits : OcpFmt → Nat
  | .e8m0 => 0 | _ => 1
def expBits : OcpFmt → Nat
  | .f8e4m3fn => 4 | .f8e5m2 => 5 | .f6e2m3 | .f4e2m1 => 2 | .f6e3m2 => 3 | .e8m0 => 8
def mantBits : OcpFmt → Nat
  | .f8e4m3fn | .f6e2m3 => 3 | .f8e5m2 | .f6e3m2 => 2 | .f4e2m1 => 1 | .e8m0 => 0
def expBias : OcpFmt → Int
  | .f8e4m3fn => 7 | .f8e5m2 => 15 | .f6e2m3 | .f4e2m1 => 1 | .f6e3m2 => 3 | .e8m0 => 127
def expMin : OcpFmt → Int
  | .f8e4m3fn => -6 | .f8e5m2 => -14 | .f6e2m3 | .f4e2m1 => 0 | .f6e3m2 => -2 | .e8m0 => -127
def expMax : OcpFmt → Int
  | .f8e4m3fn => 8 | .f8e5m2 => 15 | .f6e2m3 | .f4e2m1 => 2 | .f6e3m2 => 4 | .e8m0 => 127
def bitMask : OcpFmt → Nat
  | .f8e4m3fn | .f8e5m2 | .e8m0 => 0xff | .f6e2m3 | .f6e3m2 => 0x3f | .f4e2m1 => 0x0f
def signBit : OcpFmt → Nat
  | .f8e4m3fn | .f8e5m2 => 0x80 | .f6e2m3 | .f6e3m2 => 0x20 | .f4e2m1 => 0x08 | .e8m0 => 0
def fmtTag : OcpFmt → Nat
  | .f8e4m3fn => 7 | .f8e5m2 => 9 | .f6e2m3 => 11 | .f6e3m2 => 12 | .f4e2m1 => 13 | .e8m0 => 14
def fmtFromTag : Nat → Option OcpFmt
  | 7 => some .f8e4m3fn | 9 => some .f8e5m2 | 11 => some .f6e2m3
  | 12 => some .f6e3m2 | 13 => some .f4e2m1 | 14 => some .e8m0 | _ => none
def encodeFmtTag (f : OcpFmt) (m : OverflowMode) : Nat :=
  fmtTag f + match m with | .nonSaturate => 0 | .saturate => 128

def decodeFmtTag (t : Nat) : Option (OcpFmt × OverflowMode) :=
  match fmtFromTag (t % 128) with
  | some f => some (f, if t ≥ 128 then .saturate else .nonSaturate)
  | none => none

theorem ocp_bit_layout_sound (f : OcpFmt) :
    signBits f + expBits f + mantBits f = totalBits f ∧
    bitMask f + 1 = 2 ^ totalBits f := by
  cases f <;> decide
/-- info: 'ZedVerify.LowFloatOcpMxSound.ocp_bit_layout_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.ocp_bit_layout_sound

theorem format_tag_roundtrip (f : OcpFmt) (m : OverflowMode) :
    decodeFmtTag (encodeFmtTag f m) = some (f, m) := by
  cases f <;> cases m <;> decide
/-- info: 'ZedVerify.LowFloatOcpMxSound.format_tag_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.format_tag_roundtrip

def canonBits (f : OcpFmt) (raw : Nat) : Nat :=
  match f with
  | .f8e4m3fn => if (raw % 256) % 128 = 0x7f then 0x7f else raw % 256
  | .f8e5m2 => if (raw % 256) % 128 > 0x7c then 0x7e else raw % 256
  | .e8m0 => raw % 256
  | .f6e2m3 | .f6e3m2 => raw % 64
  | .f4e2m1 => raw % 16
def isNanBits (f : OcpFmt) (raw : Nat) : Bool :=
  match f with
  | .f8e4m3fn => (raw % 256) % 128 == 0x7f
  | .f8e5m2 => (raw % 256) % 128 > 0x7c
  | .e8m0 => raw % 256 == 0xff
  | .f6e2m3 | .f6e3m2 | .f4e2m1 => false

theorem canon_bits_in_range (f : OcpFmt) (raw : Nat) :
    canonBits f raw ≤ bitMask f := by
  cases f <;> dsimp [canonBits, bitMask] <;> (try split) <;> omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.canon_bits_in_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.canon_bits_in_range

theorem canon_bits_idempotent (f : OcpFmt) (raw : Nat) :
    canonBits f (canonBits f raw) = canonBits f raw := by
  cases f <;> dsimp [canonBits]
  · split <;> split <;> omega
  · split <;> split <;> omega
  · omega
  · omega
  · omega
  · omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.canon_bits_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.canon_bits_idempotent

/-! ### 2. `e8m0` Exponent Bijection & Packed Integers (`i<N>`, `u<N>`, `t1_58`) -/

def e8m0FromExp (e : Int) : Option Nat :=
  if -127 ≤ e ∧ e ≤ 127 then some (e + 127).toNat else none

def e8m0ToExp (b : Nat) : Option Int :=
  if b ≥ 255 then none else some ((b : Int) - 127)

theorem e8m0_exp_roundtrip_fwd (e : Int) (he : -127 ≤ e ∧ e ≤ 127) :
    e8m0FromExp e = some (e + 127).toNat ∧ e8m0ToExp (e + 127).toNat = some e := by
  unfold e8m0FromExp e8m0ToExp
  refine ⟨by simp [he], ?_⟩
  split
  · omega
  · congr 1; omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.e8m0_exp_roundtrip_fwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.e8m0_exp_roundtrip_fwd

theorem e8m0_exp_roundtrip_bwd (b : Nat) (hb : b < 255) :
    e8m0ToExp b = some ((b : Int) - 127) ∧ e8m0FromExp ((b : Int) - 127) = some b := by
  unfold e8m0ToExp e8m0FromExp
  have h1 : ¬ b ≥ 255 := by omega
  have h2 : -127 ≤ (b : Int) - 127 ∧ (b : Int) - 127 ≤ 127 := by omega
  simp [h1, h2]
/-- info: 'ZedVerify.LowFloatOcpMxSound.e8m0_exp_roundtrip_bwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.e8m0_exp_roundtrip_bwd

theorem e8m0_nan_rejected : e8m0ToExp 255 = none ∧ isNanBits .e8m0 255 = true := by decide
/-- info: 'ZedVerify.LowFloatOcpMxSound.e8m0_nan_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.e8m0_nan_rejected

def encSignedN (n : Nat) (v : Int) : Nat :=
  if v < 0 then (v + (2 ^ n : Nat)).toNat else v.toNat

def decSignedN (n : Nat) (c : Nat) : Int :=
  if c ≥ 2 ^ (n - 1) then (c : Int) - (2 ^ n : Nat) else (c : Int)

theorem pow2_pred_double (n : Nat) (hn : n ≥ 1) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ k => simp [Nat.pow_succ, Nat.mul_comm]
/-- info: 'ZedVerify.LowFloatOcpMxSound.pow2_pred_double' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.pow2_pred_double

theorem signed_n_roundtrip (n : Nat) (hn : n ≥ 1) (v : Int)
    (hlo : -(2 ^ (n - 1) : Nat) ≤ v) (hhi : v < (2 ^ (n - 1) : Nat)) :
    encSignedN n v < 2 ^ n ∧ decSignedN n (encSignedN n v) = v := by
  have hp := pow2_pred_double n hn
  unfold encSignedN decSignedN; split <;> split <;> omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.signed_n_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.signed_n_roundtrip

theorem signed_n_code_bijection (n : Nat) (hn : n ≥ 1) (c : Nat) (hc : c < 2 ^ n) :
    -(2 ^ (n - 1) : Nat) ≤ decSignedN n c ∧
    decSignedN n c < (2 ^ (n - 1) : Nat) ∧
    encSignedN n (decSignedN n c) = c := by
  have hp := pow2_pred_double n hn
  unfold decSignedN encSignedN; split <;> split <;> omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.signed_n_code_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.signed_n_code_bijection

def encUnsignedN (n v : Nat) : Nat := v % (2 ^ n)
def packedBytesCeil (count width : Nat) : Nat := (count * width + 7) / 8

theorem unsigned_n_roundtrip (n v : Nat) (hv : v < 2 ^ n) :
    encUnsignedN n v = v := Nat.mod_eq_of_lt hv
/-- info: 'ZedVerify.LowFloatOcpMxSound.unsigned_n_roundtrip' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.unsigned_n_roundtrip

theorem packed_bytes_ceil_bounds (count width : Nat) :
    count * width ≤ 8 * packedBytesCeil count width ∧
    8 * packedBytesCeil count width < count * width + 8 := by
  unfold packedBytesCeil; omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.packed_bytes_ceil_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.packed_bytes_ceil_bounds

def encTrit2 (t : Int) : Option Nat :=
  if t == 0 then some 0 else if t == 1 then some 1 else if t == -1 then some 2 else none

def decTrit2 : Nat → Option Int
  | 0 => some 0 | 1 => some 1 | 2 => some (-1) | _ => none

theorem t158_2bit_bijection (t : Int) (ht : t = -1 ∨ t = 0 ∨ t = 1) :
    ∃ c, c < 3 ∧ encTrit2 t = some c ∧ decTrit2 c = some t := by
  rcases ht with rfl | rfl | rfl
  · exact ⟨2, by omega, rfl, rfl⟩
  · exact ⟨0, by omega, rfl, rfl⟩
  · exact ⟨1, by omega, rfl, rfl⟩
/-- info: 'ZedVerify.LowFloatOcpMxSound.t158_2bit_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.t158_2bit_bijection

theorem t158_2bit_reserved_rejected : decTrit2 3 = none := rfl
/-- info: 'ZedVerify.LowFloatOcpMxSound.t158_2bit_reserved_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.t158_2bit_reserved_rejected

def packBase3 (d0 d1 d2 d3 d4 : Nat) : Nat :=
  d0 + 3 * (d1 + 3 * (d2 + 3 * (d3 + 3 * d4)))

def unpackBase3Digit (b k : Nat) : Nat := (b / (3 ^ k)) % 3

theorem t158_base3_bijection (d0 d1 d2 d3 d4 : Nat)
    (h0 : d0 < 3) (h1 : d1 < 3) (h2 : d2 < 3) (h3 : d3 < 3) (h4 : d4 < 3) :
    packBase3 d0 d1 d2 d3 d4 < 243 ∧
    unpackBase3Digit (packBase3 d0 d1 d2 d3 d4) 0 = d0 ∧
    unpackBase3Digit (packBase3 d0 d1 d2 d3 d4) 1 = d1 ∧
    unpackBase3Digit (packBase3 d0 d1 d2 d3 d4) 2 = d2 ∧
    unpackBase3Digit (packBase3 d0 d1 d2 d3 d4) 3 = d3 ∧
    unpackBase3Digit (packBase3 d0 d1 d2 d3 d4) 4 = d4 := by
  unfold packBase3 unpackBase3Digit; omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.t158_base3_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.t158_base3_bijection

/-! ### 3. `totalOrder` Bijection, Order Axioms, Widening to `f32`/`bf16` & Intervals -/

def signedKeyFwd (sb m b : Nat) : Nat :=
  if b ≥ sb then m - b else b + sb

def signedKeyInv (sb m k : Nat) : Nat :=
  if k % (m + 1) ≥ sb then k % (m + 1) - sb else m - k % (m + 1)

theorem signed_key_inv_fwd (sb m b : Nat) (hsm : m + 1 = 2 * sb) (hb : b ≤ m) :
    signedKeyInv sb m (signedKeyFwd sb m b) = b := by
  unfold signedKeyInv signedKeyFwd
  by_cases h : b ≥ sb
  · have hmod : (m - b) % (m + 1) = m - b := Nat.mod_eq_of_lt (by omega)
    simp only [h, ↓reduceIte, hmod]
    split <;> omega
  · have hmod : (b + sb) % (m + 1) = b + sb := Nat.mod_eq_of_lt (by omega)
    simp only [h, ↓reduceIte, hmod]
    split <;> omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.signed_key_inv_fwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.signed_key_inv_fwd

def lowTotalOrderKey (f : OcpFmt) (raw : Nat) : Nat :=
  match f with
  | .e8m0 => canonBits .e8m0 raw
  | _ => signedKeyFwd (signBit f) (bitMask f) (canonBits f raw)
def lowKeyToBits (f : OcpFmt) (key : Nat) : Nat :=
  match f with
  | .e8m0 => key % 256
  | _ => canonBits f (signedKeyInv (signBit f) (bitMask f) key)

theorem total_order_key_roundtrip (f : OcpFmt) (raw : Nat) :
    lowKeyToBits f (lowTotalOrderKey f raw) = canonBits f raw := by
  have hb := canon_bits_in_range f raw
  have hid := canon_bits_idempotent f raw
  cases f <;> dsimp [lowKeyToBits, lowTotalOrderKey, bitMask, signBit] at hb ⊢
  · rw [signed_key_inv_fwd 128 255 _ (by omega) hb, hid]
  · rw [signed_key_inv_fwd 128 255 _ (by omega) hb, hid]
  · rw [signed_key_inv_fwd 32 63 _ (by omega) hb, hid]
  · rw [signed_key_inv_fwd 32 63 _ (by omega) hb, hid]
  · rw [signed_key_inv_fwd 8 15 _ (by omega) hb, hid]
  · exact Nat.mod_eq_of_lt (by omega)
/-- info: 'ZedVerify.LowFloatOcpMxSound.total_order_key_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.total_order_key_roundtrip

def lowTotalOrderLe (f : OcpFmt) (a b : Nat) : Prop :=
  lowTotalOrderKey f a ≤ lowTotalOrderKey f b

theorem total_order_refl (f : OcpFmt) (a : Nat) : lowTotalOrderLe f a a := Nat.le_refl _
/-- info: 'ZedVerify.LowFloatOcpMxSound.total_order_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.total_order_refl

theorem total_order_antisymm (f : OcpFmt) (a b : Nat)
    (hab : lowTotalOrderLe f a b) (hba : lowTotalOrderLe f b a) :
    canonBits f a = canonBits f b := by
  have hkey : lowTotalOrderKey f a = lowTotalOrderKey f b := Nat.le_antisymm hab hba
  have ha := total_order_key_roundtrip f a
  have hb := total_order_key_roundtrip f b
  rw [← ha, ← hb, hkey]
/-- info: 'ZedVerify.LowFloatOcpMxSound.total_order_antisymm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.total_order_antisymm

theorem total_order_trans (f : OcpFmt) (a b c : Nat)
    (hab : lowTotalOrderLe f a b) (hbc : lowTotalOrderLe f b c) :
    lowTotalOrderLe f a c := Nat.le_trans hab hbc
/-- info: 'ZedVerify.LowFloatOcpMxSound.total_order_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.total_order_trans

theorem total_order_total (f : OcpFmt) (a b : Nat) :
    lowTotalOrderLe f a b ∨ lowTotalOrderLe f b a := Nat.le_total _ _
/-- info: 'ZedVerify.LowFloatOcpMxSound.total_order_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.total_order_total

def magScaledNat (mb mag : Nat) : Nat :=
  if mag / (2 ^ mb) = 0 then mag % (2 ^ mb)
  else (2 ^ mb + mag % (2 ^ mb)) * (2 ^ (mag / (2 ^ mb) - 1))

theorem mag_scaled_nat_mono (mb x y : Nat) (hxy : x ≤ y) :
    magScaledNat mb x ≤ magScaledNat mb y := by
  unfold magScaledNat
  have hpos : 0 < 2 ^ mb := Nat.pow_pos (by omega)
  have hxdiv : x / 2 ^ mb ≤ y / 2 ^ mb := Nat.div_le_div_right hxy
  have hmx : x % 2 ^ mb < 2 ^ mb := Nat.mod_lt x hpos
  by_cases hx0 : x / 2 ^ mb = 0 <;> by_cases hy0 : y / 2 ^ mb = 0
  · simp only [hx0, hy0, ↓reduceIte]
    have h1 := Nat.div_add_mod x (2 ^ mb); rw [hx0] at h1
    have h2 := Nat.div_add_mod y (2 ^ mb); rw [hy0] at h2
    omega
  · simp only [hx0, hy0, ↓reduceIte]
    have h1 : 1 ≤ 2 ^ (y / 2 ^ mb - 1) := Nat.pow_pos (by omega)
    calc x % 2 ^ mb ≤ 2 ^ mb := Nat.le_of_lt hmx
      _ ≤ 2 ^ mb + y % 2 ^ mb := Nat.le_add_right _ _
      _ = (2 ^ mb + y % 2 ^ mb) * 1 := (Nat.mul_one _).symm
      _ ≤ (2 ^ mb + y % 2 ^ mb) * 2 ^ (y / 2 ^ mb - 1) := Nat.mul_le_mul_left _ h1
  · exfalso; rw [hy0] at hxdiv; exact hx0 (Nat.eq_zero_of_le_zero hxdiv)
  · simp only [hx0, hy0, ↓reduceIte]
    by_cases heq : x / 2 ^ mb = y / 2 ^ mb
    · have hmy : x % 2 ^ mb ≤ y % 2 ^ mb := by
        have hdx := Nat.div_add_mod x (2 ^ mb)
        have hdy := Nat.div_add_mod y (2 ^ mb)
        rw [heq] at hdx; omega
      rw [heq]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hmy _)
    · have hxpos : 1 ≤ x / 2 ^ mb := Nat.pos_of_ne_zero hx0
      have hsub : x / 2 ^ mb ≤ y / 2 ^ mb - 1 := by omega
      have hpow : 2 * 2 ^ (x / 2 ^ mb - 1) ≤ 2 ^ (y / 2 ^ mb - 1) := by
        rw [(pow2_pred_double (x / 2 ^ mb) hxpos).symm]
        exact Nat.pow_le_pow_right (by omega) hsub
      calc (2 ^ mb + x % 2 ^ mb) * 2 ^ (x / 2 ^ mb - 1)
          ≤ (2 ^ mb + 2 ^ mb) * 2 ^ (x / 2 ^ mb - 1) :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_of_lt hmx) _)
        _ = 2 ^ mb * (2 * 2 ^ (x / 2 ^ mb - 1)) := by
            rw [← Nat.two_mul, Nat.mul_comm 2 (2 ^ mb), Nat.mul_assoc]
        _ ≤ 2 ^ mb * 2 ^ (y / 2 ^ mb - 1) := Nat.mul_le_mul_left _ hpow
        _ ≤ (2 ^ mb + y % 2 ^ mb) * 2 ^ (y / 2 ^ mb - 1) :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
/-- info: 'ZedVerify.LowFloatOcpMxSound.mag_scaled_nat_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.mag_scaled_nat_mono

def elemValInt (f : OcpFmt) (raw : Nat) : Int :=
  if canonBits f raw ≥ signBit f then
    -(magScaledNat (mantBits f) (canonBits f raw - signBit f) : Int)
  else
    (magScaledNat (mantBits f) (canonBits f raw) : Int)

def wideMantBits (isBf16 : Bool) : Nat := if isBf16 then 7 else 23

theorem ocp_elem_fits_f32_and_bf16 (f : OcpFmt) (hf : f ≠ .e8m0) (isBf16 : Bool) :
    mantBits f ≤ wideMantBits isBf16 ∧
    (-126 : Int) ≤ expMin f - (mantBits f : Int) ∧
    expMax f ≤ 127 := by
  cases f <;> cases isBf16 <;> simp_all [mantBits, wideMantBits, expMin, expMax]
/-- info: 'ZedVerify.LowFloatOcpMxSound.ocp_elem_fits_f32_and_bf16' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.ocp_elem_fits_f32_and_bf16

theorem total_order_implies_value_le (f : OcpFmt) (hf : f ≠ .e8m0) (a b : Nat)
    (hle : lowTotalOrderLe f a b) :
    elemValInt f a ≤ elemValInt f b := by
  have ha := canon_bits_in_range f a
  have hb := canon_bits_in_range f b
  have hsb : bitMask f + 1 = 2 * signBit f := by
    cases f <;> first | exact absurd rfl hf | decide
  have hkey : signedKeyFwd (signBit f) (bitMask f) (canonBits f a) ≤
              signedKeyFwd (signBit f) (bitMask f) (canonBits f b) := by
    cases f <;> first | exact absurd rfl hf | exact hle
  unfold signedKeyFwd at hkey; unfold elemValInt
  split <;> split
  · rename_i hsa hsb'; simp only [hsa, hsb', ↓reduceIte] at hkey
    have hm := mag_scaled_nat_mono (mantBits f)
      (canonBits f b - signBit f) (canonBits f a - signBit f) (by omega)
    omega
  · omega
  · rename_i hsa hsb'; simp only [hsa, hsb', ↓reduceIte] at hkey; omega
  · rename_i hsa hsb'; simp only [hsa, hsb', ↓reduceIte] at hkey
    have hm := mag_scaled_nat_mono (mantBits f) (canonBits f a) (canonBits f b) (by omega)
    omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.total_order_implies_value_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.total_order_implies_value_le

theorem widening_interval_containment (f : OcpFmt) (hf : f ≠ .e8m0) (lo x hi : Nat)
    (h1 : lowTotalOrderLe f lo x) (h2 : lowTotalOrderLe f x hi) :
    elemValInt f lo ≤ elemValInt f x ∧ elemValInt f x ≤ elemValInt f hi :=
  ⟨total_order_implies_value_le f hf lo x h1, total_order_implies_value_le f hf x hi h2⟩
/-- info: 'ZedVerify.LowFloatOcpMxSound.widening_interval_containment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.widening_interval_containment

/-! ### 4. Shared-Exponent `e8m0` Block Scaling & SW vs HW Equivalence -/

def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

def ocpMxSharedExp (maxAbsExp elemEmax : Int) : Int :=
  clampInt (maxAbsExp - elemEmax) (-127) 127

def ocpMxScaleBits (maxAbsExp elemEmax : Int) : Nat :=
  (ocpMxSharedExp maxAbsExp elemEmax + 127).toNat

theorem ocp_mx_scale_valid_non_nan (maxAbsExp elemEmax : Int) :
    -127 ≤ ocpMxSharedExp maxAbsExp elemEmax ∧
    ocpMxSharedExp maxAbsExp elemEmax ≤ 127 ∧
    ocpMxScaleBits maxAbsExp elemEmax ≤ 254 ∧
    e8m0ToExp (ocpMxScaleBits maxAbsExp elemEmax) =
      some (ocpMxSharedExp maxAbsExp elemEmax) := by
  have hbounds : -127 ≤ ocpMxSharedExp maxAbsExp elemEmax ∧
      ocpMxSharedExp maxAbsExp elemEmax ≤ 127 := by
    unfold ocpMxSharedExp clampInt; split
    · omega
    · split <;> omega
  have hrt := e8m0_exp_roundtrip_fwd (ocpMxSharedExp maxAbsExp elemEmax) hbounds
  refine ⟨hbounds.1, hbounds.2, ?_, hrt.2⟩
  unfold ocpMxScaleBits; omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.ocp_mx_scale_valid_non_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.ocp_mx_scale_valid_non_nan

theorem ocp_mx_block_scale_bound (elemExp maxAbsExp elemEmax : Int)
    (hle : elemExp ≤ maxAbsExp)
    (hin : -127 ≤ maxAbsExp - elemEmax ∧ maxAbsExp - elemEmax ≤ 127) :
    elemExp - ocpMxSharedExp maxAbsExp elemEmax ≤ elemEmax ∧
    maxAbsExp - ocpMxSharedExp maxAbsExp elemEmax = elemEmax := by
  unfold ocpMxSharedExp clampInt; split
  · omega
  · split <;> omega
/-- info: 'ZedVerify.LowFloatOcpMxSound.ocp_mx_block_scale_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.ocp_mx_block_scale_bound

def rneRoundUpSw (q rem shift : Nat) : Bool :=
  (rem > 2 ^ (shift - 1)) || (rem == 2 ^ (shift - 1) && q % 2 == 1)

def rneRoundUpHw (q rem shift : Nat) : Bool :=
  (2 * rem > 2 ^ shift) || (2 * rem == 2 ^ shift && q % 2 == 1)

theorem sw_hw_rne_equiv (q rem shift : Nat) (hs : shift ≥ 1) :
    rneRoundUpSw q rem shift = rneRoundUpHw q rem shift := by
  have hp := pow2_pred_double shift hs
  unfold rneRoundUpSw rneRoundUpHw
  have hgt : decide (rem > 2 ^ (shift - 1)) = decide (2 * rem > 2 ^ shift) := by
    by_cases h : rem > 2 ^ (shift - 1)
    · have h2 : 2 * rem > 2 ^ shift := by omega
      simp [h, h2]
    · have h2 : ¬ 2 * rem > 2 ^ shift := by omega
      simp [h, h2]
  have heq : (rem == 2 ^ (shift - 1)) = (2 * rem == 2 ^ shift) := by
    by_cases h : rem = 2 ^ (shift - 1)
    · simp [h, hp]
    · have h2 : 2 * rem ≠ 2 ^ shift := by omega
      simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
  rw [hgt, heq]
/-- info: 'ZedVerify.LowFloatOcpMxSound.sw_hw_rne_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.sw_hw_rne_equiv

def dequantSw (f : OcpFmt) (code : Nat) (scaleFactor : Int) : Int :=
  elemValInt f code * scaleFactor

def dequantHwWiden (f : OcpFmt) (code : Nat) (scaleFactor : Int) : Int :=
  elemValInt f (canonBits f code) * scaleFactor

theorem sw_hw_dequant_equiv (f : OcpFmt) (code : Nat) (scaleFactor : Int) :
    dequantSw f code scaleFactor = dequantHwWiden f code scaleFactor := by
  unfold dequantSw dequantHwWiden elemValInt; rw [canon_bits_idempotent]
/-- info: 'ZedVerify.LowFloatOcpMxSound.sw_hw_dequant_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.sw_hw_dequant_equiv

def t158StepSw (acc x : Int) : Nat → Int
  | 0 => acc | 1 => acc + x | 2 => acc - x | _ => acc
def t158StepHw (acc x trit : Int) : Int := acc + trit * x

theorem sw_hw_t158_dot_equiv (acc x t : Int) (ht : t = -1 ∨ t = 0 ∨ t = 1) :
    ∃ c, encTrit2 t = some c ∧ t158StepSw acc x c = t158StepHw acc x t := by
  rcases ht with rfl | rfl | rfl
  · exact ⟨2, rfl, by simp [t158StepSw, t158StepHw]; omega⟩
  · exact ⟨0, rfl, by simp [t158StepSw, t158StepHw]⟩
  · exact ⟨1, rfl, by simp [t158StepSw, t158StepHw]⟩
/-- info: 'ZedVerify.LowFloatOcpMxSound.sw_hw_t158_dot_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LowFloatOcpMxSound.sw_hw_t158_dot_equiv

end ZedVerify.LowFloatOcpMxSound
