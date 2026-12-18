/-
  Wave 19C (DOCS/TODO §14.1): Zero-Trust Embedded MCU Encoder Soundness (Part 1).
  ARM Cortex-M Thumb-1 (16-bit) / Thumb-2 (32-bit `B.W` T4) & AVR8 bit-exact
  encode/decode round-trips and fail-closed signed branch-displacement / alignment /
  reserved-encoding checks. (Part 2: `EncoderMcuRv32ImacSound.lean` covers RV32IMAC.)
-/

namespace McuThumbAvr

/-! ### 0. Shared Signed Two's-Complement Bitfield Helpers -/

def b2n (b : Bool) : Nat := if b then 1 else 0
def fitsSigned (w : Nat) (v : Int) : Bool :=
  let half : Int := (2 ^ (w - 1) : Nat); decide (-half ≤ v ∧ v < half)
def encodeSigned (w : Nat) (v : Int) : Option (BitVec w) :=
  if fitsSigned w v then some (BitVec.ofInt w v) else none
def decodeSigned {w : Nat} (bv : BitVec w) : Int := bv.toInt

theorem encodeSigned_none_iff (w : Nat) (v : Int) :
    encodeSigned w v = none ↔ fitsSigned w v = false := by
  unfold encodeSigned; cases h : fitsSigned w v <;> simp
/-- info: 'McuThumbAvr.encodeSigned_none_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms McuThumbAvr.encodeSigned_none_iff

theorem fitsSigned_false_of_oob (w : Nat) (v : Int)
    (h : v < -((2 ^ (w - 1) : Nat) : Int) ∨ ((2 ^ (w - 1) : Nat) : Int) ≤ v) :
    fitsSigned w v = false := by
  unfold fitsSigned; simp only [decide_eq_false_iff_not]; omega
/-- info: 'McuThumbAvr.fitsSigned_false_of_oob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.fitsSigned_false_of_oob

theorem encodeSigned_roundtrip (w : Nat) (hw : 0 < w) (v : Int) (bv : BitVec w)
    (h : encodeSigned w v = some bv) : decodeSigned bv = v := by
  unfold encodeSigned at h
  cases hf : fitsSigned w v with
  | false => simp [hf] at h
  | true =>
      simp only [hf, ↓reduceIte, Option.some.injEq] at h; subst h; unfold decodeSigned
      rw [BitVec.toInt_ofInt]; unfold fitsSigned at hf
      have hbounds : -((2 ^ (w - 1) : Nat) : Int) ≤ v ∧ v < ((2 ^ (w - 1) : Nat) : Int) :=
        of_decide_eq_true hf
      have hpow : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
        cases w with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      have hhalf : (2 ^ (w - 1) : Int) = ((2 ^ (w - 1) : Nat) : Int) := by norm_cast
      have hfull : (2 ^ w : Int) = ((2 ^ w : Nat) : Int) := by norm_cast
      rw [Int.bmod_eq_of_le_mul_two] <;> omega
/-- info: 'McuThumbAvr.encodeSigned_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.encodeSigned_roundtrip

theorem b2n_lt_two (b : Bool) : b2n b < 2 := by cases b <;> decide
/-- info: 'McuThumbAvr.b2n_lt_two' does not depend on any axioms -/
#guard_msgs in
#print axioms McuThumbAvr.b2n_lt_two

theorem b2n_decide_mod2 (n : Nat) : b2n (decide (n % 2 = 1)) = n % 2 := by
  unfold b2n; by_cases h : n % 2 = 1 <;> simp [h] <;> omega
/-- info: 'McuThumbAvr.b2n_decide_mod2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.b2n_decide_mod2

/-! ### 1. ARM Cortex-M Thumb-1 (16-bit) & Thumb-2 (32-bit `B.W` T4) -/

inductive Thumb1Inst where
  | adds (rd rn rm : BitVec 3) | subs (rd rn rm : BitVec 3)
  | bCond (cond : BitVec 4) (byteOff : Int) | b (byteOff : Int)
  deriving DecidableEq

def thumb1Encode : Thumb1Inst → Option (BitVec 16)
  | .adds rd rn rm => some (BitVec.ofNat 16 (0x1800 + rm.toNat * 64 + rn.toNat * 8 + rd.toNat))
  | .subs rd rn rm => some (BitVec.ofNat 16 (0x1A00 + rm.toNat * 64 + rn.toNat * 8 + rd.toNat))
  | .bCond cond off =>
      if cond.toNat ≥ 14 ∨ off % 2 ≠ 0 then none
      else (encodeSigned 8 (off / 2)).map fun imm8 =>
        BitVec.ofNat 16 (0xD000 + cond.toNat * 256 + imm8.toNat)
  | .b off =>
      if off % 2 ≠ 0 then none
      else (encodeSigned 11 (off / 2)).map fun imm11 => BitVec.ofNat 16 (0xE000 + imm11.toNat)

def thumb1Decode (hw : BitVec 16) : Option Thumb1Inst :=
  let v := hw.toNat
  if v / 512 = 12 then
    some (.adds (BitVec.ofNat 3 (v % 8)) (BitVec.ofNat 3 ((v / 8) % 8)) (BitVec.ofNat 3 ((v / 64) % 8)))
  else if v / 512 = 13 then
    some (.subs (BitVec.ofNat 3 (v % 8)) (BitVec.ofNat 3 ((v / 8) % 8)) (BitVec.ofNat 3 ((v / 64) % 8)))
  else if v / 4096 = 13 ∧ (v / 256) % 16 < 14 then
    some (.bCond (BitVec.ofNat 4 ((v / 256) % 16)) (decodeSigned (BitVec.ofNat 8 (v % 256)) * 2))
  else if v / 2048 = 28 then some (.b (decodeSigned (BitVec.ofNat 11 (v % 2048)) * 2))
  else none

theorem thumb1_adds_roundtrip (rd rn rm : BitVec 3) :
    thumb1Decode (BitVec.ofNat 16 (0x1800 + rm.toNat * 64 + rn.toNat * 8 + rd.toNat)) =
      some (.adds rd rn rm) := by
  unfold thumb1Decode; have hd := rd.isLt; have hn := rn.isLt; have hm := rm.isLt
  have hv : (BitVec.ofNat 16 (0x1800 + rm.toNat * 64 + rn.toNat * 8 + rd.toNat)).toNat =
      0x1800 + rm.toNat * 64 + rn.toNat * 8 + rd.toNat := by simp only [BitVec.toNat_ofNat]; omega
  rw [hv, ite_eq_left (by omega)]
  congr 1; congr 1 <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
/-- info: 'McuThumbAvr.thumb1_adds_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.thumb1_adds_roundtrip

theorem thumb1_subs_roundtrip (rd rn rm : BitVec 3) :
    thumb1Decode (BitVec.ofNat 16 (0x1A00 + rm.toNat * 64 + rn.toNat * 8 + rd.toNat)) =
      some (.subs rd rn rm) := by
  unfold thumb1Decode; have hd := rd.isLt; have hn := rn.isLt; have hm := rm.isLt
  have hv : (BitVec.ofNat 16 (0x1A00 + rm.toNat * 64 + rn.toNat * 8 + rd.toNat)).toNat =
      0x1A00 + rm.toNat * 64 + rn.toNat * 8 + rd.toNat := by simp only [BitVec.toNat_ofNat]; omega
  rw [hv, ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; congr 1 <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
/-- info: 'McuThumbAvr.thumb1_subs_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.thumb1_subs_roundtrip

theorem thumb1_bcond_roundtrip (cond : BitVec 4) (off : Int) (hw : BitVec 16)
    (h : thumb1Encode (.bCond cond off) = some hw) : thumb1Decode hw = some (.bCond cond off) := by
  unfold thumb1Encode at h
  by_cases hbad : cond.toNat ≥ 14 ∨ off % 2 ≠ 0
  · simp [hbad] at h
  · simp only [hbad, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm8, himm, rfl⟩
    have hc : cond.toNat < 14 := by omega
    have heven : off % 2 = 0 := by omega
    have hi := imm8.isLt; have hdec := encodeSigned_roundtrip 8 (by decide) (off / 2) imm8 himm
    unfold thumb1Decode
    have hv : (BitVec.ofNat 16 (0xD000 + cond.toNat * 256 + imm8.toNat)).toNat =
        0xD000 + cond.toNat * 256 + imm8.toNat := by simp only [BitVec.toNat_ofNat]; omega
    rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; congr 1
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    · have hb : BitVec.ofNat 8 ((0xD000 + cond.toNat * 256 + imm8.toNat) % 256) = imm8 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      rw [hb, hdec]; omega
/-- info: 'McuThumbAvr.thumb1_bcond_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.thumb1_bcond_roundtrip

theorem thumb1_b_roundtrip (off : Int) (hw : BitVec 16)
    (h : thumb1Encode (.b off) = some hw) : thumb1Decode hw = some (.b off) := by
  unfold thumb1Encode at h
  by_cases hodd : off % 2 ≠ 0
  · simp [hodd] at h
  · simp only [hodd, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm11, himm, rfl⟩
    have heven : off % 2 = 0 := by omega
    have hi := imm11.isLt; have hdec := encodeSigned_roundtrip 11 (by decide) (off / 2) imm11 himm
    unfold thumb1Decode
    have hv : (BitVec.ofNat 16 (0xE000 + imm11.toNat)).toNat = 0xE000 + imm11.toNat := by
      simp only [BitVec.toNat_ofNat]; omega
    rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    congr 1; congr 1
    have hb : BitVec.ofNat 11 ((0xE000 + imm11.toNat) % 2048) = imm11 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hb, hdec]; omega
/-- info: 'McuThumbAvr.thumb1_b_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.thumb1_b_roundtrip

/-- Thumb-2 32-bit `B.W` (T4): `J1 = !(I1 ^^ S)`, `J2 = !(I2 ^^ S)`. -/
def thumb2PackBW (imm24 : BitVec 24) : BitVec 16 × BitVec 16 :=
  let u := imm24.toNat
  let s := decide (u / 8388608 % 2 = 1)
  let j1 := !(xor (decide (u / 4194304 % 2 = 1)) s)
  let j2 := !(xor (decide (u / 2097152 % 2 = 1)) s)
  (BitVec.ofNat 16 (0xF000 + b2n s * 1024 + (u / 2048) % 1024),
   BitVec.ofNat 16 (0x9000 + b2n j1 * 8192 + b2n j2 * 2048 + u % 2048))

def thumb2EncodeBW (byteOff : Int) : Option (BitVec 16 × BitVec 16) :=
  if byteOff % 2 ≠ 0 then none else (encodeSigned 24 (byteOff / 2)).map thumb2PackBW

def thumb2UnpackBW (w : BitVec 16 × BitVec 16) : Option (BitVec 24) :=
  let h1 := w.1.toNat; let h2 := w.2.toNat
  if h1 / 2048 = 30 ∧ h2 / 16384 = 2 ∧ (h2 / 4096) % 2 = 1 then
    let s := decide ((h1 / 1024) % 2 = 1)
    let i1 := !(xor (decide ((h2 / 8192) % 2 = 1)) s)
    let i2 := !(xor (decide ((h2 / 2048) % 2 = 1)) s)
    some (BitVec.ofNat 24 (b2n s * 8388608 + b2n i1 * 4194304 + b2n i2 * 2097152 +
      (h1 % 1024) * 2048 + h2 % 2048))
  else none

def thumb2DecodeBW (w : BitVec 16 × BitVec 16) : Option Int :=
  (thumb2UnpackBW w).map fun imm24 => decodeSigned imm24 * 2

theorem thumb2_jbit_inv (i s : Bool) : (!(xor (!(xor i s)) s)) = i := by
  cases i <;> cases s <;> decide
/-- info: 'McuThumbAvr.thumb2_jbit_inv' does not depend on any axioms -/
#guard_msgs in
#print axioms McuThumbAvr.thumb2_jbit_inv

theorem thumb2_bw_pack_roundtrip (imm24 : BitVec 24) :
    thumb2UnpackBW (thumb2PackBW imm24) = some imm24 := by
  unfold thumb2UnpackBW thumb2PackBW; dsimp only
  have hu : imm24.toNat < 16777216 := imm24.isLt
  generalize hs_def : decide (imm24.toNat / 8388608 % 2 = 1) = s
  generalize hi1_def : decide (imm24.toNat / 4194304 % 2 = 1) = i1
  generalize hi2_def : decide (imm24.toNat / 2097152 % 2 = 1) = i2
  have hs := b2n_lt_two s; have hj1 := b2n_lt_two (!(xor i1 s)); have hj2 := b2n_lt_two (!(xor i2 s))
  have h1v : (BitVec.ofNat 16 (0xF000 + b2n s * 1024 + imm24.toNat / 2048 % 1024)).toNat =
      0xF000 + b2n s * 1024 + imm24.toNat / 2048 % 1024 := by simp only [BitVec.toNat_ofNat]; omega
  have h2v : (BitVec.ofNat 16 (0x9000 + b2n (!(xor i1 s)) * 8192 +
      b2n (!(xor i2 s)) * 2048 + imm24.toNat % 2048)).toNat =
      0x9000 + b2n (!(xor i1 s)) * 8192 + b2n (!(xor i2 s)) * 2048 + imm24.toNat % 2048 := by
    simp only [BitVec.toNat_ofNat]; omega
  rw [h1v, h2v, ite_eq_left (by omega)]
  have hs_eq : decide ((0xF000 + b2n s * 1024 + imm24.toNat / 2048 % 1024) / 1024 % 2 = 1) = s := by
    cases s <;> simp [b2n] <;> omega
  have hj1_eq : decide ((0x9000 + b2n (!(xor i1 s)) * 8192 + b2n (!(xor i2 s)) * 2048 +
      imm24.toNat % 2048) / 8192 % 2 = 1) = !(xor i1 s) := by
    cases i1 <;> cases i2 <;> cases s <;> simp [b2n] <;> omega
  have hj2_eq : decide ((0x9000 + b2n (!(xor i1 s)) * 8192 + b2n (!(xor i2 s)) * 2048 +
      imm24.toNat % 2048) / 2048 % 2 = 1) = !(xor i2 s) := by
    cases i1 <;> cases i2 <;> cases s <;> simp [b2n] <;> omega
  rw [hs_eq, hj1_eq, hj2_eq, thumb2_jbit_inv, thumb2_jbit_inv]
  simp only [Option.some.injEq]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  have hsb : b2n s = imm24.toNat / 8388608 % 2 := by rw [← hs_def]; exact b2n_decide_mod2 _
  have hi1b : b2n i1 = imm24.toNat / 4194304 % 2 := by rw [← hi1_def]; exact b2n_decide_mod2 _
  have hi2b : b2n i2 = imm24.toNat / 2097152 % 2 := by rw [← hi2_def]; exact b2n_decide_mod2 _
  have hm1 : (0xF000 + b2n s * 1024 + imm24.toNat / 2048 % 1024) % 1024 = imm24.toNat / 2048 % 1024 := by
    omega
  have hm2 : (0x9000 + b2n (!(xor i1 s)) * 8192 + b2n (!(xor i2 s)) * 2048 + imm24.toNat % 2048) % 2048 =
      imm24.toNat % 2048 := by omega
  rw [hm1, hm2, hsb, hi1b, hi2b]
  have hq : imm24.toNat / 2048 < 8192 := by omega
  have hsplit : imm24.toNat / 8388608 % 2 * 4096 + imm24.toNat / 4194304 % 2 * 2048 +
      imm24.toNat / 2097152 % 2 * 1024 + imm24.toNat / 2048 % 1024 = imm24.toNat / 2048 := by
    have h1 : imm24.toNat / 8388608 = imm24.toNat / 2097152 / 2 / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    have h2 : imm24.toNat / 4194304 = imm24.toNat / 2097152 / 2 := by rw [Nat.div_div_eq_div_mul]
    have h3 : imm24.toNat / 2097152 = imm24.toNat / 2048 / 1024 := by rw [Nat.div_div_eq_div_mul]
    have htop : imm24.toNat / 2097152 < 8 := by omega
    rw [h1, h2]; omega
  omega
/-- info: 'McuThumbAvr.thumb2_bw_pack_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.thumb2_bw_pack_roundtrip

theorem thumb2_bw_roundtrip (off : Int) (w : BitVec 16 × BitVec 16)
    (h : thumb2EncodeBW off = some w) : thumb2DecodeBW w = some off := by
  unfold thumb2EncodeBW at h; by_cases hodd : off % 2 ≠ 0
  · simp [hodd] at h
  · simp only [hodd, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm24, himm, rfl⟩
    have heven : off % 2 = 0 := by omega
    have hdec := encodeSigned_roundtrip 24 (by decide) (off / 2) imm24 himm
    unfold thumb2DecodeBW; rw [thumb2_bw_pack_roundtrip]; simp only [Option.map_some, hdec]
    congr 1; omega
/-- info: 'McuThumbAvr.thumb2_bw_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.thumb2_bw_roundtrip

theorem neg_thumb1_bcond_unaligned_reject (cond : BitVec 4) (off : Int) (h : off % 2 ≠ 0) :
    thumb1Encode (.bCond cond off) = none := by simp [thumb1Encode, h]
/-- info: 'McuThumbAvr.neg_thumb1_bcond_unaligned_reject' depends on axioms: [propext] -/
#guard_msgs in
#print axioms McuThumbAvr.neg_thumb1_bcond_unaligned_reject

theorem neg_thumb1_bcond_oob (cond : BitVec 4) (off : Int) (h : off < -256 ∨ 256 ≤ off) :
    thumb1Encode (.bCond cond off) = none := by
  unfold thumb1Encode; by_cases hb : cond.toNat ≥ 14 ∨ off % 2 ≠ 0
  · simp [hb]
  · simp [hb, encodeSigned, fitsSigned_false_of_oob 8 (off / 2) (by omega)]
/-- info: 'McuThumbAvr.neg_thumb1_bcond_oob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.neg_thumb1_bcond_oob

theorem neg_thumb1_bcond_reserved_cond_reject (cond : BitVec 4) (off : Int) (h : cond.toNat ≥ 14) :
    thumb1Encode (.bCond cond off) = none := by simp [thumb1Encode, h]
/-- info: 'McuThumbAvr.neg_thumb1_bcond_reserved_cond_reject' depends on axioms: [propext] -/
#guard_msgs in
#print axioms McuThumbAvr.neg_thumb1_bcond_reserved_cond_reject

theorem neg_thumb1_b_reject (off : Int)
    (h : off % 2 ≠ 0 ∨ off < -2048 ∨ 2048 ≤ off) : thumb1Encode (.b off) = none := by
  unfold thumb1Encode; by_cases hodd : off % 2 ≠ 0
  · simp [hodd]
  · simp [hodd, encodeSigned, fitsSigned_false_of_oob 11 (off / 2) (by omega)]
/-- info: 'McuThumbAvr.neg_thumb1_b_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.neg_thumb1_b_reject

theorem neg_thumb2_bw_reject (off : Int)
    (h : off % 2 ≠ 0 ∨ off < -16777216 ∨ 16777216 ≤ off) : thumb2EncodeBW off = none := by
  unfold thumb2EncodeBW; by_cases hodd : off % 2 ≠ 0
  · simp [hodd]
  · simp [hodd, encodeSigned, fitsSigned_false_of_oob 24 (off / 2) (by omega)]
/-- info: 'McuThumbAvr.neg_thumb2_bw_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.neg_thumb2_bw_reject

/-! ### 2. AVR8 (ATmega328P / ATmega2560 / ATtiny) 16-bit Encoders & Decoders -/

inductive AvrInst where
  | add (rd rr : BitVec 5) | sub (rd rr : BitVec 5) | ldi (rd : BitVec 5) (k : BitVec 8)
  | rjmp (byteOff : Int) | rcall (byteOff : Int)
  | brCond (isClear : Bool) (s : BitVec 3) (byteOff : Int)
  deriving DecidableEq

def avrEncode : AvrInst → Option (BitVec 16)
  | .add rd rr => some (BitVec.ofNat 16 (0x0C00 + (rr.toNat / 16) * 512 + rd.toNat * 16 + rr.toNat % 16))
  | .sub rd rr => some (BitVec.ofNat 16 (0x1800 + (rr.toNat / 16) * 512 + rd.toNat * 16 + rr.toNat % 16))
  | .ldi rd k =>
      if rd.toNat < 16 then none
      else some (BitVec.ofNat 16 (0xE000 + (k.toNat / 16) * 256 + (rd.toNat - 16) * 16 + k.toNat % 16))
  | .rjmp off =>
      if off % 2 ≠ 0 then none
      else (encodeSigned 12 (off / 2)).map fun imm12 => BitVec.ofNat 16 (0xC000 + imm12.toNat)
  | .rcall off =>
      if off % 2 ≠ 0 then none
      else (encodeSigned 12 (off / 2)).map fun imm12 => BitVec.ofNat 16 (0xD000 + imm12.toNat)
  | .brCond isClr s off =>
      if off % 2 ≠ 0 then none
      else (encodeSigned 7 (off / 2)).map fun imm7 =>
        BitVec.ofNat 16 ((if isClr then 0xF400 else 0xF000) + imm7.toNat * 8 + s.toNat)

def avrDecode (w : BitVec 16) : Option AvrInst :=
  let v := w.toNat
  if v / 1024 = 3 then
    some (.add (BitVec.ofNat 5 ((v / 16) % 32)) (BitVec.ofNat 5 (((v / 512) % 2) * 16 + v % 16)))
  else if v / 1024 = 6 then
    some (.sub (BitVec.ofNat 5 ((v / 16) % 32)) (BitVec.ofNat 5 (((v / 512) % 2) * 16 + v % 16)))
  else if v / 4096 = 14 then
    some (.ldi (BitVec.ofNat 5 (16 + (v / 16) % 16)) (BitVec.ofNat 8 (((v / 256) % 16) * 16 + v % 16)))
  else if v / 4096 = 12 then some (.rjmp (decodeSigned (BitVec.ofNat 12 (v % 4096)) * 2))
  else if v / 4096 = 13 then some (.rcall (decodeSigned (BitVec.ofNat 12 (v % 4096)) * 2))
  else if v / 1024 = 60 ∨ v / 1024 = 61 then
    some (.brCond (decide (v / 1024 = 61)) (BitVec.ofNat 3 (v % 8))
      (decodeSigned (BitVec.ofNat 7 ((v / 8) % 128)) * 2))
  else none

theorem avr_alu_roundtrip (isSub : Bool) (rd rr : BitVec 5) (w : BitVec 16)
    (h : avrEncode (if isSub then .sub rd rr else .add rd rr) = some w) :
    avrDecode w = some (if isSub then .sub rd rr else .add rd rr) := by
  have hd := rd.isLt; have hr := rr.isLt
  cases isSub with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, avrEncode, Option.some.injEq] at h; subst h
      unfold avrDecode
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
      congr 1; congr 1 <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
  | true =>
      simp only [↓reduceIte, avrEncode, Option.some.injEq] at h; subst h
      unfold avrDecode
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      congr 1; congr 1 <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
/-- info: 'McuThumbAvr.avr_alu_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.avr_alu_roundtrip

theorem avr_ldi_roundtrip (rd : BitVec 5) (k : BitVec 8) (w : BitVec 16)
    (h : avrEncode (.ldi rd k) = some w) : avrDecode w = some (.ldi rd k) := by
  unfold avrEncode at h; by_cases hlo : rd.toNat < 16
  · simp [hlo] at h
  · simp only [hlo, ↓reduceIte, Option.some.injEq] at h; subst h
    have hd := rd.isLt; have hk := k.isLt; unfold avrDecode
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; congr 1 <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
/-- info: 'McuThumbAvr.avr_ldi_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.avr_ldi_roundtrip

theorem avr_rjmp_roundtrip (off : Int) (w : BitVec 16)
    (h : avrEncode (.rjmp off) = some w) : avrDecode w = some (.rjmp off) := by
  unfold avrEncode at h; by_cases hodd : off % 2 ≠ 0
  · simp [hodd] at h
  · simp only [hodd, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm12, himm, rfl⟩
    have heven : off % 2 = 0 := by omega
    have hi := imm12.isLt; have hdec := encodeSigned_roundtrip 12 (by decide) (off / 2) imm12 himm
    unfold avrDecode
    have hv : (BitVec.ofNat 16 (0xC000 + imm12.toNat)).toNat = 0xC000 + imm12.toNat := by
      simp only [BitVec.toNat_ofNat]; omega
    rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    congr 1; congr 1
    have hb : BitVec.ofNat 12 ((0xC000 + imm12.toNat) % 4096) = imm12 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hb, hdec]; omega
/-- info: 'McuThumbAvr.avr_rjmp_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.avr_rjmp_roundtrip

theorem avr_rcall_roundtrip (off : Int) (w : BitVec 16)
    (h : avrEncode (.rcall off) = some w) : avrDecode w = some (.rcall off) := by
  unfold avrEncode at h; by_cases hodd : off % 2 ≠ 0
  · simp [hodd] at h
  · simp only [hodd, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm12, himm, rfl⟩
    have heven : off % 2 = 0 := by omega
    have hi := imm12.isLt; have hdec := encodeSigned_roundtrip 12 (by decide) (off / 2) imm12 himm
    unfold avrDecode
    have hv : (BitVec.ofNat 16 (0xD000 + imm12.toNat)).toNat = 0xD000 + imm12.toNat := by
      simp only [BitVec.toNat_ofNat]; omega
    rw [hv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; congr 1
    have hb : BitVec.ofNat 12 ((0xD000 + imm12.toNat) % 4096) = imm12 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hb, hdec]; omega
/-- info: 'McuThumbAvr.avr_rcall_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.avr_rcall_roundtrip

theorem avr_brbs_brbc_roundtrip (isClr : Bool) (s : BitVec 3) (off : Int) (w : BitVec 16)
    (h : avrEncode (.brCond isClr s off) = some w) : avrDecode w = some (.brCond isClr s off) := by
  unfold avrEncode at h; by_cases hodd : off % 2 ≠ 0
  · simp [hodd] at h
  · simp only [hodd, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm7, himm, rfl⟩
    have heven : off % 2 = 0 := by omega
    have hs := s.isLt; have hi := imm7.isLt
    have hdec := encodeSigned_roundtrip 7 (by decide) (off / 2) imm7 himm
    unfold avrDecode
    cases isClr with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [Option.some.injEq, AvrInst.brCond.injEq]
        refine ⟨by simp only [decide_eq_false_iff_not]; omega, ?_, ?_⟩
        · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        · have hb : BitVec.ofNat 7 ((0xF000 + imm7.toNat * 8 + s.toNat) / 8 % 128) = imm7 := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
          rw [hb, hdec]; omega
    | true =>
        simp only [↓reduceIte, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [Option.some.injEq, AvrInst.brCond.injEq]
        refine ⟨by simp only [decide_eq_true_eq]; omega, ?_, ?_⟩
        · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        · have hb : BitVec.ofNat 7 ((0xF400 + imm7.toNat * 8 + s.toNat) / 8 % 128) = imm7 := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
          rw [hb, hdec]; omega
/-- info: 'McuThumbAvr.avr_brbs_brbc_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.avr_brbs_brbc_roundtrip

theorem neg_avr_ldi_low_reg_reject (rd : BitVec 5) (k : BitVec 8) (h : rd.toNat < 16) :
    avrEncode (.ldi rd k) = none := by simp [avrEncode, h]
/-- info: 'McuThumbAvr.neg_avr_ldi_low_reg_reject' depends on axioms: [propext] -/
#guard_msgs in
#print axioms McuThumbAvr.neg_avr_ldi_low_reg_reject

theorem neg_avr_rjmp_reject (off : Int)
    (h : off % 2 ≠ 0 ∨ off < -4096 ∨ 4096 ≤ off) : avrEncode (.rjmp off) = none := by
  unfold avrEncode; by_cases hodd : off % 2 ≠ 0
  · simp [hodd]
  · simp [hodd, encodeSigned, fitsSigned_false_of_oob 12 (off / 2) (by omega)]
/-- info: 'McuThumbAvr.neg_avr_rjmp_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.neg_avr_rjmp_reject

theorem neg_avr_rcall_reject (off : Int)
    (h : off % 2 ≠ 0 ∨ off < -4096 ∨ 4096 ≤ off) : avrEncode (.rcall off) = none := by
  unfold avrEncode; by_cases hodd : off % 2 ≠ 0
  · simp [hodd]
  · simp [hodd, encodeSigned, fitsSigned_false_of_oob 12 (off / 2) (by omega)]
/-- info: 'McuThumbAvr.neg_avr_rcall_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.neg_avr_rcall_reject

theorem neg_avr_brcond_reject (isClr : Bool) (s : BitVec 3) (off : Int)
    (h : off % 2 ≠ 0 ∨ off < -128 ∨ 128 ≤ off) : avrEncode (.brCond isClr s off) = none := by
  unfold avrEncode; by_cases hodd : off % 2 ≠ 0
  · simp [hodd]
  · simp [hodd, encodeSigned, fitsSigned_false_of_oob 7 (off / 2) (by omega)]
/-- info: 'McuThumbAvr.neg_avr_brcond_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuThumbAvr.neg_avr_brcond_reject

theorem neg_thumb_avr_invalid_opcodes :
    avrDecode (BitVec.ofNat 16 0xFFFF) = none ∧
      thumb2DecodeBW (BitVec.ofNat 16 0x0000, BitVec.ofNat 16 0x9000) = none := by decide
/-- info: 'McuThumbAvr.neg_thumb_avr_invalid_opcodes' does not depend on any axioms -/
#guard_msgs in
#print axioms McuThumbAvr.neg_thumb_avr_invalid_opcodes

theorem thumb_avr_endpoints_valid :
    (thumb1Encode (.bCond (BitVec.ofNat 4 0) (-256))).isSome = true ∧
      (thumb1Encode (.bCond (BitVec.ofNat 4 13) 254)).isSome = true ∧
      (thumb2EncodeBW (-16777216)).isSome = true ∧ (thumb2EncodeBW 16777214).isSome = true ∧
      (avrEncode (.rjmp (-4096))).isSome = true ∧
      (avrEncode (.brCond false (BitVec.ofNat 3 7) 126)).isSome = true := by decide
/-- info: 'McuThumbAvr.thumb_avr_endpoints_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms McuThumbAvr.thumb_avr_endpoints_valid

end McuThumbAvr
