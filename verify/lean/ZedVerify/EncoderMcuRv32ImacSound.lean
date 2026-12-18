/-
  Wave 19C (DOCS/TODO §14.1): Zero-Trust Embedded MCU Encoder Soundness (Part 2).
  RISC-V RV32IMAC (32-bit R/B/J-type & 16-bit RV32C `C.BEQZ`/`C.BNEZ`) bit-exact
  scrambled-immediate encode/decode round-trips and fail-closed signed branch-displacement
  alignment/range checks. (Part 1: `EncoderMcuThumbRv32AvrSound.lean` covers Thumb/AVR8.)
-/

namespace McuRv32

/-! ### 0. Signed Two's-Complement & Bitfield Extraction Helpers -/

def fitsSigned (w : Nat) (v : Int) : Bool :=
  let half : Int := (2 ^ (w - 1) : Nat); decide (-half ≤ v ∧ v < half)
def encodeSigned (w : Nat) (v : Int) : Option (BitVec w) :=
  if fitsSigned w v then some (BitVec.ofInt w v) else none
def decodeSigned {w : Nat} (bv : BitVec w) : Int := bv.toInt

theorem field_extract (hi f lo k m : Nat) (hf : f < m) (hlo : lo < k) :
    (lo + (f + hi * m) * k) / k % m = f := by
  have hk : 0 < k := by omega
  rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf]
/-- info: 'McuRv32.field_extract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.field_extract

theorem field_low (hi lo k : Nat) (hlo : lo < k) : (lo + hi * k) % k = lo := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
/-- info: 'McuRv32.field_low' depends on axioms: [propext] -/
#guard_msgs in
#print axioms McuRv32.field_low

theorem fitsSigned_false_of_oob (w : Nat) (v : Int)
    (h : v < -((2 ^ (w - 1) : Nat) : Int) ∨ ((2 ^ (w - 1) : Nat) : Int) ≤ v) :
    fitsSigned w v = false := by
  unfold fitsSigned; simp only [decide_eq_false_iff_not]; omega
/-- info: 'McuRv32.fitsSigned_false_of_oob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.fitsSigned_false_of_oob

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
/-- info: 'McuRv32.encodeSigned_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.encodeSigned_roundtrip

/-! ### 1. RISC-V RV32IMAC 32-bit R-Type (`ADD`/`SUB`/`MUL`) -/

inductive Rv32AluOp where | add | sub | mul deriving DecidableEq
def Rv32AluOp.funct7 : Rv32AluOp → Nat | .add => 0x00 | .sub => 0x20 | .mul => 0x01

def rv32EncodeR (op : Rv32AluOp) (rd rs1 rs2 : BitVec 5) : BitVec 32 :=
  BitVec.ofNat 32 (op.funct7 * 33554432 + rs2.toNat * 1048576 + rs1.toNat * 32768 +
    rd.toNat * 128 + 0x33)

def rv32DecodeR (w : BitVec 32) : Option (Rv32AluOp × BitVec 5 × BitVec 5 × BitVec 5) :=
  let v := w.toNat
  if v % 128 = 0x33 ∧ (v / 4096) % 8 = 0 then
    let rd := BitVec.ofNat 5 ((v / 128) % 32)
    let rs1 := BitVec.ofNat 5 ((v / 32768) % 32); let rs2 := BitVec.ofNat 5 ((v / 1048576) % 32)
    let f7 := v / 33554432
    if f7 = 0x00 then some (.add, rd, rs1, rs2)
    else if f7 = 0x20 then some (.sub, rd, rs1, rs2)
    else if f7 = 0x01 then some (.mul, rd, rs1, rs2)
    else none
  else none

theorem rv32_rtype_roundtrip (op : Rv32AluOp) (rd rs1 rs2 : BitVec 5) :
    rv32DecodeR (rv32EncodeR op rd rs1 rs2) = some (op, rd, rs1, rs2) := by
  unfold rv32DecodeR rv32EncodeR; have hd := rd.isLt; have h1 := rs1.isLt; have h2 := rs2.isLt
  have hf7 : op.funct7 < 128 := by cases op <;> decide
  generalize hv_def :
    op.funct7 * 33554432 + rs2.toNat * 1048576 + rs1.toNat * 32768 + rd.toNat * 128 + 0x33 = v
  have hv : (BitVec.ofNat 32 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hop : v % 128 = 0x33 := by
    rw [show v = 0x33 + (op.funct7 * 262144 + rs2.toNat * 8192 + rs1.toNat * 256 + rd.toNat) * 128
      by omega]; exact field_low _ _ _ (by omega)
  have hf3 : (v / 4096) % 8 = 0 := by
    rw [show v = (rd.toNat * 128 + 0x33) +
      (0 + (op.funct7 * 1024 + rs2.toNat * 32 + rs1.toNat) * 8) * 4096 by omega]
    exact field_extract _ _ _ _ _ (by omega) (by omega)
  have hrd : (v / 128) % 32 = rd.toNat := by
    rw [show v = 0x33 + (rd.toNat +
      (op.funct7 * 8192 + rs2.toNat * 256 + rs1.toNat * 8) * 32) * 128 by omega]
    exact field_extract _ _ _ _ _ (by omega) (by omega)
  have hr1 : (v / 32768) % 32 = rs1.toNat := by
    rw [show v = (rd.toNat * 128 + 0x33) + (rs1.toNat +
      (op.funct7 * 32 + rs2.toNat) * 32) * 32768 by omega]
    exact field_extract _ _ _ _ _ (by omega) (by omega)
  have hr2 : (v / 1048576) % 32 = rs2.toNat := by
    rw [show v = (rs1.toNat * 32768 + rd.toNat * 128 + 0x33) +
      (rs2.toNat + op.funct7 * 32) * 1048576 by omega]
    exact field_extract _ _ _ _ _ (by omega) (by omega)
  have hf7e : v / 33554432 = op.funct7 := by
    have hlo : rs2.toNat * 1048576 + rs1.toNat * 32768 + rd.toNat * 128 + 0x33 < 33554432 := by omega
    rw [show v = (rs2.toNat * 1048576 + rs1.toNat * 32768 + rd.toNat * 128 + 0x33) +
      op.funct7 * 33554432 by omega, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hlo, Nat.zero_add]
  dsimp only; rw [hv, ite_eq_left ⟨hop, hf3⟩, hrd, hr1, hr2, hf7e]
  have hde : BitVec.ofNat 5 rd.toNat = rd := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  have h1e : BitVec.ofNat 5 rs1.toNat = rs1 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  have h2e : BitVec.ofNat 5 rs2.toNat = rs2 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  rw [hde, h1e, h2e]; cases op <;> simp [Rv32AluOp.funct7]
/-- info: 'McuRv32.rv32_rtype_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.rv32_rtype_roundtrip

/-! ### 2. RISC-V RV32I 32-bit B-Type (`BEQ`/`BNE`/`BLT`/`BGE`) -/

inductive Rv32BrOp where | beq | bne | blt | bge deriving DecidableEq
def Rv32BrOp.funct3 : Rv32BrOp → Nat | .beq => 0 | .bne => 1 | .blt => 4 | .bge => 5

def rv32PackB (f3 rs1 rs2 : Nat) (imm12 : BitVec 12) : BitVec 32 :=
  let u := imm12.toNat
  BitVec.ofNat 32 (((u / 2048) % 2) * 2147483648 + ((u / 16) % 64) * 33554432 +
    rs2 * 1048576 + rs1 * 32768 + f3 * 4096 + (u % 16) * 256 + ((u / 1024) % 2) * 128 + 0x63)

def rv32EncodeB (op : Rv32BrOp) (rs1 rs2 : BitVec 5) (byteOff : Int) : Option (BitVec 32) :=
  if byteOff % 2 ≠ 0 then none
  else (encodeSigned 12 (byteOff / 2)).map (rv32PackB op.funct3 rs1.toNat rs2.toNat)

def rv32DecodeB (w : BitVec 32) : Option (Rv32BrOp × BitVec 5 × BitVec 5 × Int) :=
  let v := w.toNat
  if v % 128 = 0x63 then
    let imm12 := BitVec.ofNat 12 (((v / 2147483648) % 2) * 2048 + ((v / 128) % 2) * 1024 +
      ((v / 33554432) % 64) * 16 + (v / 256) % 16)
    let rs1 := BitVec.ofNat 5 ((v / 32768) % 32); let rs2 := BitVec.ofNat 5 ((v / 1048576) % 32)
    let off := decodeSigned imm12 * 2
    let f3 := (v / 4096) % 8
    if f3 = 0 then some (.beq, rs1, rs2, off)
    else if f3 = 1 then some (.bne, rs1, rs2, off)
    else if f3 = 4 then some (.blt, rs1, rs2, off)
    else if f3 = 5 then some (.bge, rs1, rs2, off)
    else none
  else none

theorem rv32_btype_imm_scramble_roundtrip (imm12 : BitVec 12) :
    let u := imm12.toNat
    BitVec.ofNat 12 (((u / 2048) % 2) * 2048 + ((u / 1024) % 2) * 1024 +
      ((u / 16) % 64) * 16 + u % 16) = imm12 := by
  apply BitVec.eq_of_toNat_eq; have hu := imm12.isLt; simp only [BitVec.toNat_ofNat]; omega
/-- info: 'McuRv32.rv32_btype_imm_scramble_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.rv32_btype_imm_scramble_roundtrip

theorem rv32_btype_pack_fields (f3 rs1 rs2 : Nat) (imm12 : BitVec 12)
    (hf : f3 < 8) (h1 : rs1 < 32) (h2 : rs2 < 32) :
    let v := (rv32PackB f3 rs1 rs2 imm12).toNat
    v % 128 = 0x63 ∧ (v / 4096) % 8 = f3 ∧ (v / 32768) % 32 = rs1 ∧ (v / 1048576) % 32 = rs2 ∧
      (v / 2147483648) % 2 = (imm12.toNat / 2048) % 2 ∧ (v / 128) % 2 = (imm12.toNat / 1024) % 2 ∧
      (v / 33554432) % 64 = (imm12.toNat / 16) % 64 ∧ (v / 256) % 16 = imm12.toNat % 16 := by
  unfold rv32PackB; dsimp only
  generalize ha : (imm12.toNat / 2048) % 2 = a
  generalize hb : (imm12.toNat / 16) % 64 = b
  generalize hc : imm12.toNat % 16 = c
  generalize hd : (imm12.toNat / 1024) % 2 = d
  have ha' : a < 2 := by omega
  have hb' : b < 64 := by omega
  have hc' : c < 16 := by omega
  have hd' : d < 2 := by omega
  generalize hv_def : a * 2147483648 + b * 33554432 + rs2 * 1048576 + rs1 * 32768 + f3 * 4096 +
    c * 256 + d * 128 + 0x63 = v
  have hv : (BitVec.ofNat 32 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show v = 0x63 + (a * 16777216 + b * 262144 + rs2 * 8192 + rs1 * 256 + f3 * 32 + c * 2 + d) *
      128 by omega]; exact field_low _ _ _ (by omega)
  · rw [show v = (c * 256 + d * 128 + 0x63) + (f3 +
      (a * 65536 + b * 1024 + rs2 * 32 + rs1) * 8) * 4096 by omega]
    exact field_extract _ _ _ _ _ hf (by omega)
  · rw [show v = (f3 * 4096 + c * 256 + d * 128 + 0x63) + (rs1 +
      (a * 2048 + b * 32 + rs2) * 32) * 32768 by omega]
    exact field_extract _ _ _ _ _ h1 (by omega)
  · rw [show v = (rs1 * 32768 + f3 * 4096 + c * 256 + d * 128 + 0x63) + (rs2 +
      (a * 64 + b) * 32) * 1048576 by omega]
    exact field_extract _ _ _ _ _ h2 (by omega)
  · rw [show v = (b * 33554432 + rs2 * 1048576 + rs1 * 32768 + f3 * 4096 + c * 256 + d * 128 + 0x63) +
      (a + 0 * 2) * 2147483648 by omega]
    exact field_extract _ _ _ _ _ ha' (by omega)
  · rw [show v = 0x63 + (d + (a * 8388608 + b * 131072 + rs2 * 4096 + rs1 * 128 + f3 * 16 + c) * 2) *
      128 by omega]
    exact field_extract _ _ _ _ _ hd' (by omega)
  · rw [show v = (rs2 * 1048576 + rs1 * 32768 + f3 * 4096 + c * 256 + d * 128 + 0x63) +
      (b + a * 64) * 33554432 by omega]
    exact field_extract _ _ _ _ _ hb' (by omega)
  · rw [show v = (d * 128 + 0x63) + (c + (a * 524288 + b * 8192 + rs2 * 256 + rs1 * 8 + f3) * 16) *
      256 by omega]
    exact field_extract _ _ _ _ _ hc' (by omega)
/-- info: 'McuRv32.rv32_btype_pack_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.rv32_btype_pack_fields

theorem rv32_branch_roundtrip (op : Rv32BrOp) (rs1 rs2 : BitVec 5) (off : Int) (w : BitVec 32)
    (h : rv32EncodeB op rs1 rs2 off = some w) : rv32DecodeB w = some (op, rs1, rs2, off) := by
  unfold rv32EncodeB at h; by_cases hodd : off % 2 ≠ 0
  · simp [hodd] at h
  · simp only [hodd, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm12, himm, rfl⟩
    have heven : off % 2 = 0 := by omega
    have hdec := encodeSigned_roundtrip 12 (by decide) (off / 2) imm12 himm
    have hft : op.funct3 < 8 := by cases op <;> decide
    obtain ⟨hop, hf3, hr1, hr2, hb12, hb11, hb5, hb1⟩ :=
      rv32_btype_pack_fields op.funct3 rs1.toNat rs2.toNat imm12 hft rs1.isLt rs2.isLt
    unfold rv32DecodeB; dsimp only; rw [ite_eq_left hop, hf3, hr1, hr2, hb12, hb11, hb5, hb1]
    rw [rv32_btype_imm_scramble_roundtrip, hdec]
    have h1eq : BitVec.ofNat 5 rs1.toNat = rs1 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rs1.isLt]
    have h2eq : BitVec.ofNat 5 rs2.toNat = rs2 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rs2.isLt]
    have hoff : off / 2 * 2 = off := by omega
    rw [h1eq, h2eq, hoff]; cases op <;> simp [Rv32BrOp.funct3]
/-- info: 'McuRv32.rv32_branch_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.rv32_branch_roundtrip

/-! ### 3. RISC-V RV32I 32-bit J-Type (`JAL`) & 16-bit RV32C (`C.BEQZ`/`C.BNEZ`) -/

def rv32PackJal (rd : Nat) (imm20 : BitVec 20) : BitVec 32 :=
  let u := imm20.toNat
  BitVec.ofNat 32 (((u / 524288) % 2) * 2147483648 + (u % 1024) * 2097152 +
    ((u / 1024) % 2) * 1048576 + ((u / 2048) % 256) * 4096 + rd * 128 + 0x6F)

def rv32EncodeJal (rd : BitVec 5) (byteOff : Int) : Option (BitVec 32) :=
  if byteOff % 2 ≠ 0 then none
  else (encodeSigned 20 (byteOff / 2)).map (rv32PackJal rd.toNat)

def rv32DecodeJal (w : BitVec 32) : Option (BitVec 5 × Int) :=
  let v := w.toNat
  if v % 128 = 0x6F then
    let imm20 := BitVec.ofNat 20 (((v / 2147483648) % 2) * 524288 + ((v / 4096) % 256) * 2048 +
      ((v / 1048576) % 2) * 1024 + (v / 2097152) % 1024)
    some (BitVec.ofNat 5 ((v / 128) % 32), decodeSigned imm20 * 2)
  else none

theorem rv32_jtype_imm_scramble_roundtrip (imm20 : BitVec 20) :
    let u := imm20.toNat
    BitVec.ofNat 20 (((u / 524288) % 2) * 524288 + ((u / 2048) % 256) * 2048 +
      ((u / 1024) % 2) * 1024 + u % 1024) = imm20 := by
  apply BitVec.eq_of_toNat_eq; have hu := imm20.isLt; simp only [BitVec.toNat_ofNat]; omega
/-- info: 'McuRv32.rv32_jtype_imm_scramble_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.rv32_jtype_imm_scramble_roundtrip

theorem rv32_jtype_pack_fields (rd : Nat) (imm20 : BitVec 20) (hd : rd < 32) :
    let v := (rv32PackJal rd imm20).toNat
    v % 128 = 0x6F ∧ (v / 128) % 32 = rd ∧
      (v / 2147483648) % 2 = (imm20.toNat / 524288) % 2 ∧
      (v / 4096) % 256 = (imm20.toNat / 2048) % 256 ∧
      (v / 1048576) % 2 = (imm20.toNat / 1024) % 2 ∧
      (v / 2097152) % 1024 = imm20.toNat % 1024 := by
  unfold rv32PackJal; dsimp only
  generalize ha : (imm20.toNat / 524288) % 2 = a
  generalize hb : imm20.toNat % 1024 = b
  generalize hc : (imm20.toNat / 1024) % 2 = c
  generalize hd' : (imm20.toNat / 2048) % 256 = d
  have ha' : a < 2 := by omega
  have hb' : b < 1024 := by omega
  have hc' : c < 2 := by omega
  have hd'' : d < 256 := by omega
  generalize hv_def : a * 2147483648 + b * 2097152 + c * 1048576 + d * 4096 + rd * 128 + 0x6F = v
  have hv : (BitVec.ofNat 32 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show v = 0x6F + (a * 16777216 + b * 16384 + c * 8192 + d * 32 + rd) * 128 by omega]
    exact field_low _ _ _ (by omega)
  · rw [show v = 0x6F + (rd + (a * 524288 + b * 512 + c * 256 + d) * 32) * 128 by omega]
    exact field_extract _ _ _ _ _ hd (by omega)
  · rw [show v = (b * 2097152 + c * 1048576 + d * 4096 + rd * 128 + 0x6F) +
      (a + 0 * 2) * 2147483648 by omega]
    exact field_extract _ _ _ _ _ ha' (by omega)
  · rw [show v = (rd * 128 + 0x6F) + (d + (a * 2048 + b * 2 + c) * 256) * 4096 by omega]
    exact field_extract _ _ _ _ _ hd'' (by omega)
  · rw [show v = (d * 4096 + rd * 128 + 0x6F) + (c + (a * 1024 + b) * 2) * 1048576 by omega]
    exact field_extract _ _ _ _ _ hc' (by omega)
  · rw [show v = (c * 1048576 + d * 4096 + rd * 128 + 0x6F) + (b + a * 1024) * 2097152 by omega]
    exact field_extract _ _ _ _ _ hb' (by omega)
/-- info: 'McuRv32.rv32_jtype_pack_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.rv32_jtype_pack_fields

theorem rv32_jal_roundtrip (rd : BitVec 5) (off : Int) (w : BitVec 32)
    (h : rv32EncodeJal rd off = some w) : rv32DecodeJal w = some (rd, off) := by
  unfold rv32EncodeJal at h; by_cases hodd : off % 2 ≠ 0
  · simp [hodd] at h
  · simp only [hodd, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm20, himm, rfl⟩
    have heven : off % 2 = 0 := by omega
    have hdec := encodeSigned_roundtrip 20 (by decide) (off / 2) imm20 himm
    obtain ⟨hop, hrd, hj20, hj12, hj11, hj1⟩ := rv32_jtype_pack_fields rd.toNat imm20 rd.isLt
    unfold rv32DecodeJal; dsimp only; rw [ite_eq_left hop, hrd, hj20, hj12, hj11, hj1]
    rw [rv32_jtype_imm_scramble_roundtrip, hdec]
    have hdeq : BitVec.ofNat 5 rd.toNat = rd := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rd.isLt]
    have hoff : off / 2 * 2 = off := by omega
    rw [hdeq, hoff]
/-- info: 'McuRv32.rv32_jal_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.rv32_jal_roundtrip

def rv32cPackBranch (f3 rs1p : Nat) (imm8 : BitVec 8) : BitVec 16 :=
  let u := imm8.toNat
  BitVec.ofNat 16 (f3 * 8192 + ((u / 128) % 2) * 4096 + ((u / 4) % 4) * 1024 +
    rs1p * 128 + ((u / 32) % 4) * 32 + (u % 4) * 8 + ((u / 16) % 2) * 4 + 1)

def rv32cEncodeBranch (isBnez : Bool) (rs1p : BitVec 3) (byteOff : Int) : Option (BitVec 16) :=
  if byteOff % 2 ≠ 0 then none
  else (encodeSigned 8 (byteOff / 2)).map (rv32cPackBranch (if isBnez then 7 else 6) rs1p.toNat)

def rv32cDecodeBranch (hw : BitVec 16) : Option (Bool × BitVec 3 × Int) :=
  let v := hw.toNat; let f3 := v / 8192
  if v % 4 = 1 ∧ (f3 = 6 ∨ f3 = 7) then
    let imm8 := BitVec.ofNat 8 (((v / 4096) % 2) * 128 + ((v / 32) % 4) * 32 +
      ((v / 4) % 2) * 16 + ((v / 1024) % 4) * 4 + (v / 8) % 4)
    some (decide (f3 = 7), BitVec.ofNat 3 ((v / 128) % 8), decodeSigned imm8 * 2)
  else none

theorem rv32c_cb_imm_scramble_roundtrip (imm8 : BitVec 8) :
    let u := imm8.toNat
    BitVec.ofNat 8 (((u / 128) % 2) * 128 + ((u / 32) % 4) * 32 + ((u / 16) % 2) * 16 +
      ((u / 4) % 4) * 4 + u % 4) = imm8 := by
  apply BitVec.eq_of_toNat_eq; have hu := imm8.isLt; simp only [BitVec.toNat_ofNat]; omega
/-- info: 'McuRv32.rv32c_cb_imm_scramble_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.rv32c_cb_imm_scramble_roundtrip

theorem rv32c_cb_pack_fields (f3 rs1p : Nat) (imm8 : BitVec 8)
    (hf : f3 = 6 ∨ f3 = 7) (hr : rs1p < 8) :
    let v := (rv32cPackBranch f3 rs1p imm8).toNat
    v % 4 = 1 ∧ v / 8192 = f3 ∧ (v / 128) % 8 = rs1p ∧
      (v / 4096) % 2 = (imm8.toNat / 128) % 2 ∧ (v / 32) % 4 = (imm8.toNat / 32) % 4 ∧
      (v / 4) % 2 = (imm8.toNat / 16) % 2 ∧ (v / 1024) % 4 = (imm8.toNat / 4) % 4 ∧
      (v / 8) % 4 = imm8.toNat % 4 := by
  unfold rv32cPackBranch; dsimp only
  generalize ha : (imm8.toNat / 128) % 2 = a
  generalize hb : (imm8.toNat / 4) % 4 = b
  generalize hc : (imm8.toNat / 32) % 4 = c
  generalize hd : imm8.toNat % 4 = d
  generalize he : (imm8.toNat / 16) % 2 = e
  have ha' : a < 2 := by omega
  have hb' : b < 4 := by omega
  have hc' : c < 4 := by omega
  have hd' : d < 4 := by omega
  have he' : e < 2 := by omega
  generalize hv_def : f3 * 8192 + a * 4096 + b * 1024 + rs1p * 128 + c * 32 + d * 8 + e * 4 + 1 = v
  have hv : (BitVec.ofNat 16 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show v = 1 + (f3 * 2048 + a * 1024 + b * 256 + rs1p * 32 + c * 8 + d * 2 + e) * 4 by omega]
    exact field_low _ _ _ (by omega)
  · have hlo : a * 4096 + b * 1024 + rs1p * 128 + c * 32 + d * 8 + e * 4 + 1 < 8192 := by omega
    rw [show v = (a * 4096 + b * 1024 + rs1p * 128 + c * 32 + d * 8 + e * 4 + 1) + f3 * 8192
      by omega, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlo, Nat.zero_add]
  · rw [show v = (c * 32 + d * 8 + e * 4 + 1) + (rs1p + (f3 * 8 + a * 4 + b) * 8) * 128 by omega]
    exact field_extract _ _ _ _ _ hr (by omega)
  · rw [show v = (b * 1024 + rs1p * 128 + c * 32 + d * 8 + e * 4 + 1) + (a + f3 * 2) * 4096 by omega]
    exact field_extract _ _ _ _ _ ha' (by omega)
  · rw [show v = (d * 8 + e * 4 + 1) + (c + (f3 * 64 + a * 32 + b * 8 + rs1p) * 4) * 32 by omega]
    exact field_extract _ _ _ _ _ hc' (by omega)
  · rw [show v = 1 + (e + (f3 * 1024 + a * 512 + b * 128 + rs1p * 16 + c * 4 + d) * 2) * 4 by omega]
    exact field_extract _ _ _ _ _ he' (by omega)
  · rw [show v = (rs1p * 128 + c * 32 + d * 8 + e * 4 + 1) + (b + (f3 * 2 + a) * 4) * 1024 by omega]
    exact field_extract _ _ _ _ _ hb' (by omega)
  · rw [show v = (e * 4 + 1) + (d + (f3 * 256 + a * 128 + b * 32 + rs1p * 4 + c) * 4) * 8 by omega]
    exact field_extract _ _ _ _ _ hd' (by omega)
/-- info: 'McuRv32.rv32c_cb_pack_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.rv32c_cb_pack_fields

theorem rv32c_branch_roundtrip (isBnez : Bool) (rs1p : BitVec 3) (off : Int) (hw : BitVec 16)
    (h : rv32cEncodeBranch isBnez rs1p off = some hw) :
    rv32cDecodeBranch hw = some (isBnez, rs1p, off) := by
  unfold rv32cEncodeBranch at h; by_cases hodd : off % 2 ≠ 0
  · simp [hodd] at h
  · simp only [hodd, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm8, himm, rfl⟩
    have heven : off % 2 = 0 := by omega
    have hdec := encodeSigned_roundtrip 8 (by decide) (off / 2) imm8 himm
    have hft : (if isBnez then 7 else 6) = 6 ∨ (if isBnez then 7 else 6) = 7 := by
      cases isBnez <;> decide
    obtain ⟨hop, hf3, hrp, hb8, hb6, hb5, hb3, hb1⟩ :=
      rv32c_cb_pack_fields (if isBnez then 7 else 6) rs1p.toNat imm8 hft rs1p.isLt
    unfold rv32cDecodeBranch; dsimp only
    rw [ite_eq_left (by omega), hf3, hrp, hb8, hb6, hb5, hb3, hb1]
    rw [rv32c_cb_imm_scramble_roundtrip, hdec]
    have hreq : BitVec.ofNat 3 rs1p.toNat = rs1p := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rs1p.isLt]
    have hoff : off / 2 * 2 = off := by omega
    rw [hreq, hoff]; cases isBnez <;> rfl
/-- info: 'McuRv32.rv32c_branch_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.rv32c_branch_roundtrip

/-! ### 4. Fail-Closed Negative Controls & Boundary Endpoints -/

theorem neg_rv32_branch_reject (op : Rv32BrOp) (rs1 rs2 : BitVec 5) (off : Int)
    (h : off % 2 ≠ 0 ∨ off < -4096 ∨ 4096 ≤ off) : rv32EncodeB op rs1 rs2 off = none := by
  unfold rv32EncodeB; by_cases hodd : off % 2 ≠ 0
  · simp [hodd]
  · simp [hodd, encodeSigned, fitsSigned_false_of_oob 12 (off / 2) (by omega)]
/-- info: 'McuRv32.neg_rv32_branch_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.neg_rv32_branch_reject

theorem neg_rv32_jal_reject (rd : BitVec 5) (off : Int)
    (h : off % 2 ≠ 0 ∨ off < -1048576 ∨ 1048576 ≤ off) : rv32EncodeJal rd off = none := by
  unfold rv32EncodeJal; by_cases hodd : off % 2 ≠ 0
  · simp [hodd]
  · simp [hodd, encodeSigned, fitsSigned_false_of_oob 20 (off / 2) (by omega)]
/-- info: 'McuRv32.neg_rv32_jal_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.neg_rv32_jal_reject

theorem neg_rv32c_branch_reject (isBnez : Bool) (rs1p : BitVec 3) (off : Int)
    (h : off % 2 ≠ 0 ∨ off < -256 ∨ 256 ≤ off) : rv32cEncodeBranch isBnez rs1p off = none := by
  unfold rv32cEncodeBranch; by_cases hodd : off % 2 ≠ 0
  · simp [hodd]
  · simp [hodd, encodeSigned, fitsSigned_false_of_oob 8 (off / 2) (by omega)]
/-- info: 'McuRv32.neg_rv32c_branch_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McuRv32.neg_rv32c_branch_reject

theorem neg_rv32_invalid_opcodes :
    rv32DecodeR (BitVec.ofNat 32 0) = none ∧ rv32DecodeB (BitVec.ofNat 32 0) = none ∧
      rv32DecodeJal (BitVec.ofNat 32 0) = none ∧ rv32cDecodeBranch (BitVec.ofNat 16 0) = none := by
  decide
/-- info: 'McuRv32.neg_rv32_invalid_opcodes' does not depend on any axioms -/
#guard_msgs in
#print axioms McuRv32.neg_rv32_invalid_opcodes

theorem rv32_branch_endpoints_valid :
    (rv32EncodeB .beq (BitVec.ofNat 5 1) (BitVec.ofNat 5 2) (-4096)).isSome = true ∧
      (rv32EncodeB .bge (BitVec.ofNat 5 3) (BitVec.ofNat 5 4) 4094).isSome = true ∧
      (rv32EncodeJal (BitVec.ofNat 5 1) (-1048576)).isSome = true ∧
      (rv32EncodeJal (BitVec.ofNat 5 1) 1048574).isSome = true ∧
      (rv32cEncodeBranch false (BitVec.ofNat 3 0) (-256)).isSome = true ∧
      (rv32cEncodeBranch true (BitVec.ofNat 3 7) 254).isSome = true := by decide
/-- info: 'McuRv32.rv32_branch_endpoints_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms McuRv32.rv32_branch_endpoints_valid

end McuRv32
