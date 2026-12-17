namespace ZedVerify.EncoderEncodeDecode

/-!
## §6.2 Machine-Code Encoder Verification: x86-64 & AArch64 Encode/Decode & Displacement Fit Laws
1. x86-64 `REX + ModRM + SIB` computed bitfield round-trips and fail-closed `rel8`/`rel32` signed
   branch displacement encoders (proving silent truncation is impossible).
2. AArch64 32-bit `B`, `B.cond`, `CBZ`, and 64-bit `AND`/`ORR`/`EOR` bitfield encoders/decoders
   matching `zed/backend/arm64_full/{encode,encode_ext}.zed` with exact `decode (encode i) = some i`
   round-trips and fail-closed alignment/range rejection.
-/

/-! ### 1. Signed Range & Two's-Complement Bitfield Helpers -/

def fitsSigned (w : Nat) (v : Int) : Bool :=
  let half : Int := (2 ^ (w - 1) : Nat)
  decide (-half ≤ v ∧ v < half)
def encodeSigned (w : Nat) (v : Int) : Option (BitVec w) :=
  if fitsSigned w v then some (BitVec.ofInt w v) else none
def decodeSigned {w : Nat} (bv : BitVec w) : Int := bv.toInt

theorem encodeSigned_none_iff (w : Nat) (v : Int) :
    encodeSigned w v = none ↔ fitsSigned w v = false := by
  unfold encodeSigned
  cases h : fitsSigned w v <;> simp
/-- info: 'ZedVerify.EncoderEncodeDecode.encodeSigned_none_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.encodeSigned_none_iff

theorem encodeSigned_roundtrip (w : Nat) (hw : 0 < w) (v : Int) (bv : BitVec w)
    (h : encodeSigned w v = some bv) :
    decodeSigned bv = v := by
  unfold encodeSigned at h
  cases hf : fitsSigned w v with
  | false => simp [hf] at h
  | true =>
      simp only [hf, ↓reduceIte, Option.some.injEq] at h
      subst h
      unfold decodeSigned
      rw [BitVec.toInt_ofInt]
      unfold fitsSigned at hf
      have hbounds : -((2 ^ (w - 1) : Nat) : Int) ≤ v ∧ v < ((2 ^ (w - 1) : Nat) : Int) :=
        of_decide_eq_true hf
      have hpow : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
        cases w with
        | zero => omega
        | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      have hhalf : (2 ^ (w - 1) : Int) = ((2 ^ (w - 1) : Nat) : Int) := by norm_cast
      have hfull : (2 ^ w : Int) = ((2 ^ w : Nat) : Int) := by norm_cast
      rw [Int.bmod_eq_of_le_mul_two] <;> omega
/-- info: 'ZedVerify.EncoderEncodeDecode.encodeSigned_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.encodeSigned_roundtrip

/-! ### 2. x86-64 Computed `REX + ModRM + SIB` & `rel8`/`rel32` Encoders -/

def b2n (b : Bool) : Nat := if b then 1 else 0

def x64EncodeRex (w r x b : Bool) : BitVec 8 :=
  BitVec.ofNat 8 (0x40 + b2n w * 8 + b2n r * 4 + b2n x * 2 + b2n b)
structure X64RexFields where
  w : Bool
  r : Bool
  x : Bool
  b : Bool
  deriving DecidableEq
def x64DecodeRex (byte : BitVec 8) : Option X64RexFields :=
  let v := byte.toNat
  if 0x40 ≤ v ∧ v ≤ 0x4F then
    some
      { w := decide ((v / 8) % 2 = 1)
        r := decide ((v / 4) % 2 = 1)
        x := decide ((v / 2) % 2 = 1)
        b := decide (v % 2 = 1) }
  else none
theorem x64_rex_roundtrip (w r x b : Bool) :
    x64DecodeRex (x64EncodeRex w r x b) = some { w := w, r := r, x := x, b := b } := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide
/-- info: 'ZedVerify.EncoderEncodeDecode.x64_rex_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.x64_rex_roundtrip

theorem x64_rex_range (w r x b : Bool) :
    0x40 ≤ (x64EncodeRex w r x b).toNat ∧ (x64EncodeRex w r x b).toNat ≤ 0x4F := by
  cases w <;> cases r <;> cases x <;> cases b <;> decide
/-- info: 'ZedVerify.EncoderEncodeDecode.x64_rex_range' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.x64_rex_range

def x64EncodeModRM (mod2 : BitVec 2) (reg3 rm3 : BitVec 3) : BitVec 8 :=
  BitVec.ofNat 8 (mod2.toNat * 64 + reg3.toNat * 8 + rm3.toNat)
structure X64ModRMFields where
  mod2 : BitVec 2
  reg3 : BitVec 3
  rm3 : BitVec 3
  deriving DecidableEq
def x64DecodeModRM (byte : BitVec 8) : X64ModRMFields :=
  let v := byte.toNat
  { mod2 := BitVec.ofNat 2 (v / 64)
    reg3 := BitVec.ofNat 3 ((v / 8) % 8)
    rm3 := BitVec.ofNat 3 (v % 8) }
theorem x64_modrm_roundtrip (mod2 : BitVec 2) (reg3 rm3 : BitVec 3) :
    x64DecodeModRM (x64EncodeModRM mod2 reg3 rm3) = { mod2 := mod2, reg3 := reg3, rm3 := rm3 } := by
  unfold x64DecodeModRM x64EncodeModRM
  have hm := mod2.isLt; have hr := reg3.isLt; have hrm := rm3.isLt
  have hv : (BitVec.ofNat 8 (mod2.toNat * 64 + reg3.toNat * 8 + rm3.toNat)).toNat =
      mod2.toNat * 64 + reg3.toNat * 8 + rm3.toNat := by simp only [BitVec.toNat_ofNat]; omega
  simp only [hv]
  congr 1 <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
/-- info: 'ZedVerify.EncoderEncodeDecode.x64_modrm_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.x64_modrm_roundtrip

def x64EncodeSIB (scale2 : BitVec 2) (index3 base3 : BitVec 3) : BitVec 8 :=
  BitVec.ofNat 8 (scale2.toNat * 64 + index3.toNat * 8 + base3.toNat)
structure X64SIBFields where
  scale2 : BitVec 2
  index3 : BitVec 3
  base3 : BitVec 3
  deriving DecidableEq
def x64DecodeSIB (byte : BitVec 8) : X64SIBFields :=
  let v := byte.toNat
  { scale2 := BitVec.ofNat 2 (v / 64)
    index3 := BitVec.ofNat 3 ((v / 8) % 8)
    base3 := BitVec.ofNat 3 (v % 8) }
theorem x64_sib_roundtrip (scale2 : BitVec 2) (index3 base3 : BitVec 3) :
    x64DecodeSIB (x64EncodeSIB scale2 index3 base3) =
      { scale2 := scale2, index3 := index3, base3 := base3 } := by
  unfold x64DecodeSIB x64EncodeSIB
  have hs := scale2.isLt; have hi := index3.isLt; have hb := base3.isLt
  have hv : (BitVec.ofNat 8 (scale2.toNat * 64 + index3.toNat * 8 + base3.toNat)).toNat =
      scale2.toNat * 64 + index3.toNat * 8 + base3.toNat := by simp only [BitVec.toNat_ofNat]; omega
  simp only [hv]
  congr 1 <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
/-- info: 'ZedVerify.EncoderEncodeDecode.x64_sib_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.x64_sib_roundtrip

structure X64SibTuple where
  w : Bool
  mod2 : BitVec 2
  scale2 : BitVec 2
  reg : BitVec 4
  index : BitVec 4
  base : BitVec 4
  deriving DecidableEq
def x64EncodeSibTuple (t : X64SibTuple) : BitVec 8 × BitVec 8 × BitVec 8 :=
  let rex := x64EncodeRex t.w (t.reg.toNat ≥ 8) (t.index.toNat ≥ 8) (t.base.toNat ≥ 8)
  let modrm := x64EncodeModRM t.mod2 (BitVec.ofNat 3 (t.reg.toNat % 8)) (BitVec.ofNat 3 4)
  let sib := x64EncodeSIB t.scale2 (BitVec.ofNat 3 (t.index.toNat % 8)) (BitVec.ofNat 3 (t.base.toNat % 8))
  (rex, modrm, sib)
def x64DecodeSibTuple (bytes : BitVec 8 × BitVec 8 × BitVec 8) : Option X64SibTuple :=
  match x64DecodeRex bytes.1 with
  | none => none
  | some rf =>
      let mf := x64DecodeModRM bytes.2.1
      let sf := x64DecodeSIB bytes.2.2
      if mf.rm3 = BitVec.ofNat 3 4 then
        some
          { w := rf.w
            mod2 := mf.mod2
            scale2 := sf.scale2
            reg := BitVec.ofNat 4 (b2n rf.r * 8 + mf.reg3.toNat)
            index := BitVec.ofNat 4 (b2n rf.x * 8 + sf.index3.toNat)
            base := BitVec.ofNat 4 (b2n rf.b * 8 + sf.base3.toNat) }
      else none
theorem recombine_reg4 (r : BitVec 4) :
    BitVec.ofNat 4 (b2n (decide (r.toNat ≥ 8)) * 8 + (BitVec.ofNat 3 (r.toNat % 8)).toNat) = r := by
  apply BitVec.eq_of_toNat_eq
  have hr := r.isLt
  simp only [BitVec.toNat_ofNat, b2n]
  by_cases h8 : r.toNat ≥ 8 <;> simp [h8] <;> omega
/-- info: 'ZedVerify.EncoderEncodeDecode.recombine_reg4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.recombine_reg4
theorem x64_rex_modrm_sib_roundtrip (t : X64SibTuple) :
    x64DecodeSibTuple (x64EncodeSibTuple t) = some t := by
  unfold x64DecodeSibTuple x64EncodeSibTuple
  simp only [x64_rex_roundtrip, x64_modrm_roundtrip, x64_sib_roundtrip, ↓reduceIte, recombine_reg4]
/-- info: 'ZedVerify.EncoderEncodeDecode.x64_rex_modrm_sib_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.x64_rex_modrm_sib_roundtrip

inductive X64BranchInst where
  | jmpRel8 (disp : Int)
  | jccRel8 (cc : BitVec 4) (disp : Int)
  | jmpRel32 (disp : Int)
  | jccRel32 (cc : BitVec 4) (disp : Int)
  deriving DecidableEq
def x64EncodeBranch : X64BranchInst → Option (List (BitVec 8))
  | .jmpRel8 d => (encodeSigned 8 d).map fun b => [BitVec.ofNat 8 0xEB, b]
  | .jccRel8 cc d => (encodeSigned 8 d).map fun b => [BitVec.ofNat 8 (0x70 + cc.toNat), b]
  | .jmpRel32 d =>
      (encodeSigned 32 d).map fun w =>
        [BitVec.ofNat 8 0xE9,
         BitVec.ofNat 8 (w.toNat % 256), BitVec.ofNat 8 ((w.toNat / 256) % 256),
         BitVec.ofNat 8 ((w.toNat / 65536) % 256), BitVec.ofNat 8 ((w.toNat / 16777216) % 256)]
  | .jccRel32 cc d =>
      (encodeSigned 32 d).map fun w =>
        [BitVec.ofNat 8 0x0F, BitVec.ofNat 8 (0x80 + cc.toNat),
         BitVec.ofNat 8 (w.toNat % 256), BitVec.ofNat 8 ((w.toNat / 256) % 256),
         BitVec.ofNat 8 ((w.toNat / 65536) % 256), BitVec.ofNat 8 ((w.toNat / 16777216) % 256)]
def x64PackLE32 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  BitVec.ofNat 32 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)
theorem x64_le32_roundtrip (w : BitVec 32) :
    x64PackLE32
      (BitVec.ofNat 8 (w.toNat % 256)) (BitVec.ofNat 8 ((w.toNat / 256) % 256))
      (BitVec.ofNat 8 ((w.toNat / 65536) % 256)) (BitVec.ofNat 8 ((w.toNat / 16777216) % 256)) = w := by
  apply BitVec.eq_of_toNat_eq; unfold x64PackLE32
  have hw := w.isLt; simp only [BitVec.toNat_ofNat]; omega
/-- info: 'ZedVerify.EncoderEncodeDecode.x64_le32_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.x64_le32_roundtrip
def x64DecodeBranch : List (BitVec 8) → Option X64BranchInst
  | [opc, b0] =>
      if opc = BitVec.ofNat 8 0xEB then some (.jmpRel8 (decodeSigned b0))
      else if 0x70 ≤ opc.toNat ∧ opc.toNat ≤ 0x7F then
        some (.jccRel8 (BitVec.ofNat 4 (opc.toNat - 0x70)) (decodeSigned b0))
      else none
  | [opc, b0, b1, b2, b3] =>
      if opc = BitVec.ofNat 8 0xE9 then some (.jmpRel32 (decodeSigned (x64PackLE32 b0 b1 b2 b3)))
      else none
  | [pfx, opc, b0, b1, b2, b3] =>
      if pfx = BitVec.ofNat 8 0x0F ∧ 0x80 ≤ opc.toNat ∧ opc.toNat ≤ 0x8F then
        some (.jccRel32 (BitVec.ofNat 4 (opc.toNat - 0x80)) (decodeSigned (x64PackLE32 b0 b1 b2 b3)))
      else none
  | _ => none
theorem x64_branch_roundtrip (i : X64BranchInst) (bs : List (BitVec 8))
    (h : x64EncodeBranch i = some bs) :
    x64DecodeBranch bs = some i := by
  cases i with
  | jmpRel8 d =>
      simp only [x64EncodeBranch, Option.map_eq_some_iff] at h
      rcases h with ⟨b, hb, rfl⟩
      simp [x64DecodeBranch, encodeSigned_roundtrip 8 (by decide) d b hb]
  | jccRel8 cc d =>
      simp only [x64EncodeBranch, Option.map_eq_some_iff] at h
      rcases h with ⟨b, hb, rfl⟩
      have hd := encodeSigned_roundtrip 8 (by decide) d b hb
      have hcc := cc.isLt
      have hopc : (BitVec.ofNat 8 (0x70 + cc.toNat)).toNat = 0x70 + cc.toNat := by
        simp only [BitVec.toNat_ofNat]; omega
      have hne : BitVec.ofNat 8 (0x70 + cc.toNat) ≠ BitVec.ofNat 8 0xEB := by
        intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
      have hrange : 0x70 ≤ 0x70 + cc.toNat ∧ 0x70 + cc.toNat ≤ 0x7F := by omega
      simp only [x64DecodeBranch, hne, ↓reduceIte, hopc, hd]
      simp [hrange]
  | jmpRel32 d =>
      simp only [x64EncodeBranch, Option.map_eq_some_iff] at h
      rcases h with ⟨w, hw, rfl⟩
      simp [x64DecodeBranch, x64_le32_roundtrip, encodeSigned_roundtrip 32 (by decide) d w hw]
  | jccRel32 cc d =>
      simp only [x64EncodeBranch, Option.map_eq_some_iff] at h
      rcases h with ⟨w, hw, rfl⟩
      have hd := encodeSigned_roundtrip 32 (by decide) d w hw
      have hcc := cc.isLt
      have hopc : (BitVec.ofNat 8 (0x80 + cc.toNat)).toNat = 0x80 + cc.toNat := by
        simp only [BitVec.toNat_ofNat]; omega
      have hrange : 0x80 ≤ 0x80 + cc.toNat ∧ 0x80 + cc.toNat ≤ 0x8F := by omega
      simp [x64DecodeBranch, x64_le32_roundtrip, hopc, hrange, hd]
/-- info: 'ZedVerify.EncoderEncodeDecode.x64_branch_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.x64_branch_roundtrip

theorem x64_jmpRel8_fail_closed (d : Int) (h : d < -128 ∨ 128 ≤ d) :
    x64EncodeBranch (.jmpRel8 d) = none := by
  have hf : fitsSigned 8 d = false := by
    unfold fitsSigned; simp only [decide_eq_false_iff_not]; omega
  simp [x64EncodeBranch, encodeSigned, hf]
/-- info: 'ZedVerify.EncoderEncodeDecode.x64_jmpRel8_fail_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.x64_jmpRel8_fail_closed

theorem x64_jmpRel32_fail_closed (d : Int) (h : d < -2147483648 ∨ 2147483648 ≤ d) :
    x64EncodeBranch (.jmpRel32 d) = none := by
  have hf : fitsSigned 32 d = false := by
    unfold fitsSigned; simp only [decide_eq_false_iff_not]; omega
  simp [x64EncodeBranch, encodeSigned, hf]
/-- info: 'ZedVerify.EncoderEncodeDecode.x64_jmpRel32_fail_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.x64_jmpRel32_fail_closed

/-! ### 3. AArch64 `B`/`B.cond`/`CBZ`/`AND`/`ORR`/`EOR` Bitfield Encoders & Decoders -/

inductive Arm64LogicOp where | andOp | orrOp | eorOp deriving DecidableEq

def Arm64LogicOp.opc : Arm64LogicOp → Nat
  | .andOp => 0 | .orrOp => 1 | .eorOp => 2
inductive Arm64EncInst where
  | b (byteOff : Int)
  | bCond (cond : BitVec 4) (byteOff : Int)
  | cbz (rt : BitVec 5) (byteOff : Int)
  | logic (op : Arm64LogicOp) (rd rn rm : BitVec 5)
  deriving DecidableEq
def arm64EncodeInst : Arm64EncInst → Option (BitVec 32)
  | .b off =>
      if off % 4 ≠ 0 then none
      else (encodeSigned 26 (off / 4)).map fun imm26 =>
        BitVec.ofNat 32 (5 * 2 ^ 26 + imm26.toNat)
  | .bCond cond off =>
      if cond.toNat > 14 ∨ off % 4 ≠ 0 then none
      else (encodeSigned 19 (off / 4)).map fun imm19 =>
        BitVec.ofNat 32 (84 * 2 ^ 24 + imm19.toNat * 2 ^ 5 + cond.toNat)
  | .cbz rt off =>
      if off % 4 ≠ 0 then none
      else (encodeSigned 19 (off / 4)).map fun imm19 =>
        BitVec.ofNat 32 (1 * 2 ^ 31 + 26 * 2 ^ 25 + imm19.toNat * 2 ^ 5 + rt.toNat)
  | .logic op rd rn rm =>
      some (BitVec.ofNat 32
        (1 * 2 ^ 31 + op.opc * 2 ^ 29 + 10 * 2 ^ 24 + rm.toNat * 2 ^ 16 + rn.toNat * 2 ^ 5 + rd.toNat))
def arm64DecodeInst (w : BitVec 32) : Option Arm64EncInst :=
  let v := w.toNat
  if v / 2 ^ 26 = 5 then
    some (.b (decodeSigned (BitVec.ofNat 26 (v % 2 ^ 26)) * 4))
  else if v / 2 ^ 24 = 84 ∧ (v / 16) % 2 = 0 ∧ v % 16 ≤ 14 then
    some (.bCond (BitVec.ofNat 4 (v % 16)) (decodeSigned (BitVec.ofNat 19 ((v / 32) % 2 ^ 19)) * 4))
  else if v / 2 ^ 24 = 180 then
    some (.cbz (BitVec.ofNat 5 (v % 32)) (decodeSigned (BitVec.ofNat 19 ((v / 32) % 2 ^ 19)) * 4))
  else if v / 2 ^ 31 = 1 ∧ (v / 2 ^ 21) % 256 = 80 ∧ (v / 2 ^ 10) % 64 = 0 then
    let rm := BitVec.ofNat 5 ((v / 2 ^ 16) % 32)
    let rn := BitVec.ofNat 5 ((v / 32) % 32)
    let rd := BitVec.ofNat 5 (v % 32)
    match (v / 2 ^ 29) % 4 with
    | 0 => some (.logic .andOp rd rn rm)
    | 1 => some (.logic .orrOp rd rn rm)
    | 2 => some (.logic .eorOp rd rn rm)
    | _ => none
  else none
theorem arm64_b_roundtrip (off : Int) (w : BitVec 32)
    (h : arm64EncodeInst (.b off) = some w) :
    arm64DecodeInst w = some (.b off) := by
  unfold arm64EncodeInst at h
  by_cases hmod : off % 4 ≠ 0
  · simp [hmod] at h
  · simp only [hmod, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm26, himm, rfl⟩
    have hd := encodeSigned_roundtrip 26 (by decide) (off / 4) imm26 himm
    have hi := imm26.isLt
    have hv : (BitVec.ofNat 32 (5 * 2 ^ 26 + imm26.toNat)).toNat = 5 * 2 ^ 26 + imm26.toNat := by
      simp only [BitVec.toNat_ofNat]; omega
    have hbv : BitVec.ofNat 26 imm26.toNat = imm26 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have hdiv : (5 * 2 ^ 26 + imm26.toNat) / 2 ^ 26 = 5 := by omega
    have hrem : (5 * 2 ^ 26 + imm26.toNat) % 2 ^ 26 = imm26.toNat := by omega
    have hoff : off / 4 * 4 = off := by omega
    unfold arm64DecodeInst
    simp only [hv, hdiv, ↓reduceIte, hrem, hbv, hd, hoff]
/-- info: 'ZedVerify.EncoderEncodeDecode.arm64_b_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.arm64_b_roundtrip

theorem arm64_bcond_roundtrip (cond : BitVec 4) (off : Int) (w : BitVec 32)
    (h : arm64EncodeInst (.bCond cond off) = some w) :
    arm64DecodeInst w = some (.bCond cond off) := by
  unfold arm64EncodeInst at h
  by_cases hbad : cond.toNat > 14 ∨ off % 4 ≠ 0
  · simp [hbad] at h
  · simp only [hbad, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm19, himm, rfl⟩
    have hcond : cond.toNat ≤ 14 := by omega
    have hmod : off % 4 = 0 := by omega
    have hd := encodeSigned_roundtrip 19 (by decide) (off / 4) imm19 himm
    have hi := imm19.isLt
    have hv : (BitVec.ofNat 32 (84 * 2 ^ 24 + imm19.toNat * 2 ^ 5 + cond.toNat)).toNat =
        84 * 2 ^ 24 + imm19.toNat * 32 + cond.toNat := by simp only [BitVec.toNat_ofNat]; omega
    have hbv_c : BitVec.ofNat 4 cond.toNat = cond := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have hbv_i : BitVec.ofNat 19 imm19.toNat = imm19 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have hoff : off / 4 * 4 = off := by omega
    unfold arm64DecodeInst; simp only [hv]
    have hnot5 : (84 * 2 ^ 24 + imm19.toNat * 32 + cond.toNat) / 2 ^ 26 ≠ 5 := by omega
    have h84 : (84 * 2 ^ 24 + imm19.toNat * 32 + cond.toNat) / 2 ^ 24 = 84 := by omega
    have hb4 : (84 * 2 ^ 24 + imm19.toNat * 32 + cond.toNat) / 16 % 2 = 0 := by omega
    have hcm : (84 * 2 ^ 24 + imm19.toNat * 32 + cond.toNat) % 16 = cond.toNat := by omega
    have him : (84 * 2 ^ 24 + imm19.toNat * 32 + cond.toNat) / 32 % 2 ^ 19 = imm19.toNat := by omega
    simp only [hnot5, ↓reduceIte, h84, hb4, hcm, hcond, and_self, him, hbv_c, hbv_i, hd, hoff]
/-- info: 'ZedVerify.EncoderEncodeDecode.arm64_bcond_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.arm64_bcond_roundtrip

theorem arm64_cbz_roundtrip (rt : BitVec 5) (off : Int) (w : BitVec 32)
    (h : arm64EncodeInst (.cbz rt off) = some w) :
    arm64DecodeInst w = some (.cbz rt off) := by
  unfold arm64EncodeInst at h
  by_cases hmod : off % 4 ≠ 0
  · simp [hmod] at h
  · simp only [hmod, ↓reduceIte, Option.map_eq_some_iff] at h
    rcases h with ⟨imm19, himm, rfl⟩
    have hd := encodeSigned_roundtrip 19 (by decide) (off / 4) imm19 himm
    have hi := imm19.isLt; have hr := rt.isLt
    have hv : (BitVec.ofNat 32 (1 * 2 ^ 31 + 26 * 2 ^ 25 + imm19.toNat * 2 ^ 5 + rt.toNat)).toNat =
        180 * 2 ^ 24 + imm19.toNat * 32 + rt.toNat := by simp only [BitVec.toNat_ofNat]; omega
    have hbv_r : BitVec.ofNat 5 rt.toNat = rt := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have hbv_i : BitVec.ofNat 19 imm19.toNat = imm19 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have hoff : off / 4 * 4 = off := by omega
    unfold arm64DecodeInst; simp only [hv]
    have hnot5 : (180 * 2 ^ 24 + imm19.toNat * 32 + rt.toNat) / 2 ^ 26 ≠ 5 := by omega
    have h180 : (180 * 2 ^ 24 + imm19.toNat * 32 + rt.toNat) / 2 ^ 24 = 180 := by omega
    have hrm : (180 * 2 ^ 24 + imm19.toNat * 32 + rt.toNat) % 32 = rt.toNat := by omega
    have him : (180 * 2 ^ 24 + imm19.toNat * 32 + rt.toNat) / 32 % 2 ^ 19 = imm19.toNat := by omega
    have h180_ne_84 : ¬(180 = 84) := by decide
    simp only [hnot5, h180, h180_ne_84, false_and, ↓reduceIte, hrm, him, hbv_r, hbv_i, hd, hoff]
/-- info: 'ZedVerify.EncoderEncodeDecode.arm64_cbz_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.arm64_cbz_roundtrip

theorem arm64_logic_roundtrip (op : Arm64LogicOp) (rd rn rm : BitVec 5) (w : BitVec 32)
    (h : arm64EncodeInst (.logic op rd rn rm) = some w) :
    arm64DecodeInst w = some (.logic op rd rn rm) := by
  unfold arm64EncodeInst at h; simp only [Option.some.injEq] at h; subst h
  have hrd := rd.isLt; have hrn := rn.isLt; have hrm := rm.isLt
  have hopc : op.opc ≤ 2 := by cases op <;> decide
  have hv : (BitVec.ofNat 32
      (1 * 2 ^ 31 + op.opc * 2 ^ 29 + 10 * 2 ^ 24 + rm.toNat * 2 ^ 16 + rn.toNat * 2 ^ 5 + rd.toNat)).toNat =
      2 ^ 31 + op.opc * 2 ^ 29 + 10 * 2 ^ 24 + rm.toNat * 2 ^ 16 + rn.toNat * 32 + rd.toNat := by
    simp only [BitVec.toNat_ofNat]; omega
  have hbv_d : BitVec.ofNat 5 rd.toNat = rd := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hbv_n : BitVec.ofNat 5 rn.toNat = rn := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hbv_m : BitVec.ofNat 5 rm.toNat = rm := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  unfold arm64DecodeInst; simp only [hv]
  generalize hvdef : 2 ^ 31 + op.opc * 2 ^ 29 + 10 * 2 ^ 24 + rm.toNat * 2 ^ 16 + rn.toNat * 32 + rd.toNat = v
  have hnot5 : v / 2 ^ 26 ≠ 5 := by omega
  have hnot84 : v / 2 ^ 24 ≠ 84 := by omega
  have hnot180 : v / 2 ^ 24 ≠ 180 := by omega
  have hsf : v / 2 ^ 31 = 1 := by omega
  have htag : (v / 2 ^ 21) % 256 = 80 := by omega
  have himm6 : (v / 2 ^ 10) % 64 = 0 := by omega
  have hopc_ext : (v / 2 ^ 29) % 4 = op.opc := by omega
  have hrm_ext : (v / 2 ^ 16) % 32 = rm.toNat := by omega
  have hrn_ext : (v / 32) % 32 = rn.toNat := by omega
  have hrd_ext : v % 32 = rd.toNat := by omega
  simp only [hnot5, hnot84, hnot180, false_and, ↓reduceIte, hsf, htag, himm6, and_self,
    hopc_ext, hrm_ext, hrn_ext, hrd_ext, hbv_d, hbv_n, hbv_m]
  cases op <;> rfl
/-- info: 'ZedVerify.EncoderEncodeDecode.arm64_logic_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.arm64_logic_roundtrip

theorem arm64_inst_roundtrip (i : Arm64EncInst) (w : BitVec 32)
    (h : arm64EncodeInst i = some w) :
    arm64DecodeInst w = some i := by
  cases i with
  | b off => exact arm64_b_roundtrip off w h
  | bCond cond off => exact arm64_bcond_roundtrip cond off w h
  | cbz rt off => exact arm64_cbz_roundtrip rt off w h
  | logic op rd rn rm => exact arm64_logic_roundtrip op rd rn rm w h
/-- info: 'ZedVerify.EncoderEncodeDecode.arm64_inst_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.arm64_inst_roundtrip

theorem arm64_b_fail_closed (off : Int)
    (h : off % 4 ≠ 0 ∨ off / 4 < -33554432 ∨ 33554432 ≤ off / 4) :
    arm64EncodeInst (.b off) = none := by
  unfold arm64EncodeInst
  rcases h with hmod | hrange
  · simp [hmod]
  · by_cases hm : off % 4 ≠ 0
    · simp [hm]
    · have hf : fitsSigned 26 (off / 4) = false := by
        unfold fitsSigned; simp only [decide_eq_false_iff_not]; omega
      simp [hm, encodeSigned, hf]
/-- info: 'ZedVerify.EncoderEncodeDecode.arm64_b_fail_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.arm64_b_fail_closed

theorem arm64_cbz_fail_closed (rt : BitVec 5) (off : Int)
    (h : off % 4 ≠ 0 ∨ off / 4 < -262144 ∨ 262144 ≤ off / 4) :
    arm64EncodeInst (.cbz rt off) = none := by
  unfold arm64EncodeInst
  rcases h with hmod | hrange
  · simp [hmod]
  · by_cases hm : off % 4 ≠ 0
    · simp [hm]
    · have hf : fitsSigned 19 (off / 4) = false := by
        unfold fitsSigned; simp only [decide_eq_false_iff_not]; omega
      simp [hm, encodeSigned, hf]
/-- info: 'ZedVerify.EncoderEncodeDecode.arm64_cbz_fail_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.EncoderEncodeDecode.arm64_cbz_fail_closed

end ZedVerify.EncoderEncodeDecode
