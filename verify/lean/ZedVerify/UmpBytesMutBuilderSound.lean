/-
  ZedVerify.UmpBytesMutBuilderSound — Machine-checked zero-trust Lean 4 proofs (`--trust=0`):
  Exact semantics of all 9 UMP-8 `Bytes` PrimOps:
    1. `BytesWithCap`, `BytesPush`, `BytesPushU32Le`, `BytesPushU64Le`,
       `BytesAppendSlice`, `BytesSetAt`, `BytesShiftRange`,
       `BytesGetU32Le`, `BytesGetU64Le`.
    2. Little-endian `u32` and `u64` encode-decode exact round-trip:
       `getU32Le(pushU32Le(b, x), b.len) == ok x` and
       `getU64Le(pushU64Le(b, x), b.len) == ok x`, plus prefix invariance and
       exact `#outOfBounds` bounds checks.
    3. `BytesShiftRange` imperative overlapping forward (`dst < src`) and
       backward (`src < dst`) copy loops equivalence to pure slice specification
       with zero overlap corruption and exact `#outOfBounds` check (plus a
       negative-control witness showing naive forward copy corrupts `src < dst`
       overlap).
    4. Unique-owner (`rc == 1`) in-place mutation equivalence to pure CoW
       reference semantics, `BytesWithCap` capacity preservation (zero
       reallocation), zero alias corruption when `rc > 1` (fresh allocation id
       leaving shared snapshot untouched), and multi-op trace refinement.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`, 0 `sorry`,
  0 `admit`, 0 `unsafe`, 0 `native_decide`, 0 custom axioms).
-/

namespace ZedVerify.UmpBytesMutBuilderSound

/-! ## Part 1: Results and Little-Endian `u32` / `u64` Encoding & Decoding -/

inductive BytesRes (α : Type) where
  | ok (val : α)
  | outOfBounds
  deriving DecidableEq, Repr

def mapRes {α β : Type} (f : α → β) : BytesRes α → BytesRes β
  | .ok a => .ok (f a)
  | .outOfBounds => .outOfBounds

def u32ToLeBytes (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

def u64ToLeBytes (v : UInt64) : List UInt8 :=
  [ v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
    (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8 ]

def u32FromLeBytes (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

def u64FromLeBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

private theorem nat_byte_lane_testBit (n k w i : Nat) (hi : i < w) :
    (((n >>> k) % 2 ^ 8) <<< k % 2 ^ w).testBit i =
      (decide (k ≤ i) && decide (i < k + 8) && n.testBit i) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : k ≤ i
  · by_cases h2 : i < k + 8
    · have h3 : i - k < 8 := by omega
      have h4 : k + (i - k) = i := by omega
      simp [hi, h1, h2, h3, h4]
    · have h3 : ¬(i - k < 8) := by omega
      simp [hi, h1, h2, h3]
  · simp [hi, h1]

private theorem u32_byte0_testBit (x : UInt32) (i : Nat) :
    x.toUInt8.toUInt32.toNat.testBit i = (decide (i < 8) && x.toNat.testBit i) := by
  have h : x.toUInt8.toUInt32.toNat = x.toNat % 2 ^ 8 := by
    simp
  rw [h, Nat.testBit_mod_two_pow]

private theorem u32_byte_lane_testBit (x k : UInt32) (hk : k.toNat < 32) (i : Nat) (hi : i < 32) :
    ((x >>> k).toUInt8.toUInt32 <<< k).toNat.testBit i =
      (decide (k.toNat ≤ i) && decide (i < k.toNat + 8) && x.toNat.testBit i) := by
  have h : ((x >>> k).toUInt8.toUInt32 <<< k).toNat =
      (((x.toNat >>> k.toNat) % 2 ^ 8) <<< k.toNat) % 2 ^ 32 := by
    simp [UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk]
    -- simp already closed
  rw [h]
  exact nat_byte_lane_testBit x.toNat k.toNat 32 i hi

private theorem u64_byte0_testBit (x : UInt64) (i : Nat) :
    x.toUInt8.toUInt64.toNat.testBit i = (decide (i < 8) && x.toNat.testBit i) := by
  have h : x.toUInt8.toUInt64.toNat = x.toNat % 2 ^ 8 := by
    simp
  rw [h, Nat.testBit_mod_two_pow]

private theorem u64_byte_lane_testBit (x k : UInt64) (hk : k.toNat < 64) (i : Nat) (hi : i < 64) :
    ((x >>> k).toUInt8.toUInt64 <<< k).toNat.testBit i =
      (decide (k.toNat ≤ i) && decide (i < k.toNat + 8) && x.toNat.testBit i) := by
  have h : ((x >>> k).toUInt8.toUInt64 <<< k).toNat =
      (((x.toNat >>> k.toNat) % 2 ^ 8) <<< k.toNat) % 2 ^ 64 := by
    simp [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk]
    -- simp already closed
  rw [h]
  exact nat_byte_lane_testBit x.toNat k.toNat 64 i hi

/-- Theorem 1: Little-endian `u32` encode-decode exact round-trip for every `UInt32`. -/
theorem u32_le_roundtrip (x : UInt32) :
    u32FromLeBytes x.toUInt8 (x >>> 8).toUInt8 (x >>> 16).toUInt8 (x >>> 24).toUInt8 = x := by
  unfold u32FromLeBytes
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toNat_toBitVec]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · simp only [UInt32.toNat_or, Nat.testBit_or, u32_byte0_testBit,
      u32_byte_lane_testBit x 8 (by decide) i hi,
      u32_byte_lane_testBit x 16 (by decide) i hi,
      u32_byte_lane_testBit x 24 (by decide) i hi]
    have h8 : (8 : UInt32).toNat = 8 := rfl
    have h16 : (16 : UInt32).toNat = 16 := rfl
    have h24 : (24 : UInt32).toNat = 24 := rfl
    rw [h8, h16, h24]
    cases hb : x.toNat.testBit i
    · simp
    · simp only [Bool.and_true]
      by_cases c0 : i < 8
      · simp [c0]
      · by_cases c1 : i < 16
        · have d1 : 8 ≤ i := by omega
          simp [d1, c1]
        · by_cases c2 : i < 24
          · have d2 : 16 ≤ i := by omega
            simp [d2, c2]
          · have d3 : 24 ≤ i := by omega
            simp [d3, hi]
  · have hlt_r : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt_l : (x.toUInt8.toUInt32 ||| ((x >>> 8).toUInt8.toUInt32 <<< 8) |||
        ((x >>> 16).toUInt8.toUInt32 <<< 16) ||| ((x >>> 24).toUInt8.toUInt32 <<< 24)).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt_l, Nat.testBit_lt_two_pow hlt_r]

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.u32_le_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.u32_le_roundtrip

/-- Theorem 2: Little-endian `u64` encode-decode exact round-trip for every `UInt64`. -/
theorem u64_le_roundtrip (x : UInt64) :
    u64FromLeBytes x.toUInt8 (x >>> 8).toUInt8 (x >>> 16).toUInt8 (x >>> 24).toUInt8
      (x >>> 32).toUInt8 (x >>> 40).toUInt8 (x >>> 48).toUInt8 (x >>> 56).toUInt8 = x := by
  unfold u64FromLeBytes
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp only [UInt64.toNat_toBitVec]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · simp only [UInt64.toNat_or, Nat.testBit_or, u64_byte0_testBit,
      u64_byte_lane_testBit x 8 (by decide) i hi,
      u64_byte_lane_testBit x 16 (by decide) i hi,
      u64_byte_lane_testBit x 24 (by decide) i hi,
      u64_byte_lane_testBit x 32 (by decide) i hi,
      u64_byte_lane_testBit x 40 (by decide) i hi,
      u64_byte_lane_testBit x 48 (by decide) i hi,
      u64_byte_lane_testBit x 56 (by decide) i hi]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rw [h8, h16, h24, h32, h40, h48, h56]
    cases hb : x.toNat.testBit i
    · simp
    · simp only [Bool.and_true]
      by_cases c0 : i < 8
      · simp [c0]
      · by_cases c1 : i < 16
        · have d1 : 8 ≤ i := by omega
          simp [d1, c1]
        · by_cases c2 : i < 24
          · have d2 : 16 ≤ i := by omega
            simp [d2, c2]
          · by_cases c3 : i < 32
            · have d3 : 24 ≤ i := by omega
              simp [d3, c3]
            · by_cases c4 : i < 40
              · have d4 : 32 ≤ i := by omega
                simp [d4, c4]
              · by_cases c5 : i < 48
                · have d5 : 40 ≤ i := by omega
                  simp [d5, c5]
                · by_cases c6 : i < 56
                  · have d6 : 48 ≤ i := by omega
                    simp [d6, c6]
                  · have d7 : 56 ≤ i := by omega
                    simp [d7, hi]
  · have hlt_r : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt_l : (x.toUInt8.toUInt64 ||| ((x >>> 8).toUInt8.toUInt64 <<< 8) |||
        ((x >>> 16).toUInt8.toUInt64 <<< 16) ||| ((x >>> 24).toUInt8.toUInt64 <<< 24) |||
        ((x >>> 32).toUInt8.toUInt64 <<< 32) ||| ((x >>> 40).toUInt8.toUInt64 <<< 40) |||
        ((x >>> 48).toUInt8.toUInt64 <<< 48) ||| ((x >>> 56).toUInt8.toUInt64 <<< 56)).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt_l, Nat.testBit_lt_two_pow hlt_r]

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.u64_le_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.u64_le_roundtrip

/-! ## Part 2: Pure CoW Specification of All 9 UMP-8 `Bytes` PrimOps -/

def pureBytesWithCap (_cap : Nat) : List UInt8 := []
def pureBytesPush (xs : List UInt8) (b : UInt8) : List UInt8 := xs ++ [b]
def pureBytesPushU32Le (xs : List UInt8) (v : UInt32) : List UInt8 := xs ++ u32ToLeBytes v
def pureBytesPushU64Le (xs : List UInt8) (v : UInt64) : List UInt8 := xs ++ u64ToLeBytes v

def pureBytesAppendSlice (xs src : List UInt8) (start endIdx : Nat) : BytesRes (List UInt8) :=
  if start ≤ endIdx ∧ endIdx ≤ src.length then
    .ok (xs ++ (src.drop start).take (endIdx - start))
  else
    .outOfBounds

def pureBytesSetAt (xs : List UInt8) (idx : Nat) (b : UInt8) : BytesRes (List UInt8) :=
  if idx < xs.length then .ok (xs.set idx b) else .outOfBounds

def pureBytesShiftRange (xs : List UInt8) (srcStart dstStart count : Nat) : BytesRes (List UInt8) :=
  if srcStart + count ≤ xs.length ∧ dstStart + count ≤ xs.length then
    let moved := (xs.drop srcStart).take count
    .ok (xs.take dstStart ++ moved ++ xs.drop (dstStart + count))
  else
    .outOfBounds

def pureBytesGetU32Le (xs : List UInt8) (idx : Nat) : BytesRes UInt32 :=
  if h : idx + 4 ≤ xs.length then
    .ok (u32FromLeBytes
      xs[idx] xs[idx + 1] xs[idx + 2] xs[idx + 3])
  else
    .outOfBounds

def pureBytesGetU64Le (xs : List UInt8) (idx : Nat) : BytesRes UInt64 :=
  if h : idx + 8 ≤ xs.length then
    .ok (u64FromLeBytes
      xs[idx] xs[idx + 1] xs[idx + 2] xs[idx + 3]
      xs[idx + 4] xs[idx + 5] xs[idx + 6] xs[idx + 7])
  else
    .outOfBounds

/-- Theorem 3: Pure `getU32Le (pushU32Le xs x) xs.length = ok x`. -/
theorem pure_get_u32_le_push_u32_le (xs : List UInt8) (x : UInt32) :
    pureBytesGetU32Le (pureBytesPushU32Le xs x) xs.length = .ok x := by
  unfold pureBytesGetU32Le pureBytesPushU32Le u32ToLeBytes
  have hlen : xs.length + 4 ≤ (xs ++ [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]).length := by
    simp
  rw [dite_eq_left hlen]
  simp only [List.getElem_append_right (Nat.le_refl _),
    List.getElem_append_right (by omega : xs.length ≤ xs.length + 1),
    List.getElem_append_right (by omega : xs.length ≤ xs.length + 2),
    List.getElem_append_right (by omega : xs.length ≤ xs.length + 3),
    Nat.sub_self, Nat.add_sub_cancel_left]
  exact congrArg BytesRes.ok (u32_le_roundtrip x)

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.pure_get_u32_le_push_u32_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.pure_get_u32_le_push_u32_le

/-- Theorem 4: Pure `getU64Le (pushU64Le xs x) xs.length = ok x`. -/
theorem pure_get_u64_le_push_u64_le (xs : List UInt8) (x : UInt64) :
    pureBytesGetU64Le (pureBytesPushU64Le xs x) xs.length = .ok x := by
  unfold pureBytesGetU64Le pureBytesPushU64Le u64ToLeBytes
  have hlen : xs.length + 8 ≤ (xs ++ [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
      (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8]).length := by
    simp
  rw [dite_eq_left hlen]
  simp only [List.getElem_append_right (Nat.le_refl _),
    List.getElem_append_right (by omega : xs.length ≤ xs.length + 1),
    List.getElem_append_right (by omega : xs.length ≤ xs.length + 2),
    List.getElem_append_right (by omega : xs.length ≤ xs.length + 3),
    List.getElem_append_right (by omega : xs.length ≤ xs.length + 4),
    List.getElem_append_right (by omega : xs.length ≤ xs.length + 5),
    List.getElem_append_right (by omega : xs.length ≤ xs.length + 6),
    List.getElem_append_right (by omega : xs.length ≤ xs.length + 7),
    Nat.sub_self, Nat.add_sub_cancel_left]
  exact congrArg BytesRes.ok (u64_le_roundtrip x)

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.pure_get_u64_le_push_u64_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.pure_get_u64_le_push_u64_le

/-- Theorem 5: Appending bytes preserves every in-bounds `pureBytesGetU32Le` read. -/
theorem pure_get_u32_le_prefix_preserved (xs extra : List UInt8) (idx : Nat)
    (h : idx + 4 ≤ xs.length) :
    pureBytesGetU32Le (xs ++ extra) idx = pureBytesGetU32Le xs idx := by
  unfold pureBytesGetU32Le
  have h2 : idx + 4 ≤ (xs ++ extra).length := by simp; omega
  rw [dite_eq_left h2, dite_eq_left h]
  simp only [List.getElem_append_left (by omega : idx < xs.length),
    List.getElem_append_left (by omega : idx + 1 < xs.length),
    List.getElem_append_left (by omega : idx + 2 < xs.length),
    List.getElem_append_left (by omega : idx + 3 < xs.length)]

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.pure_get_u32_le_prefix_preserved' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.pure_get_u32_le_prefix_preserved

/-- Theorem 6: Appending bytes preserves every in-bounds `pureBytesGetU64Le` read. -/
theorem pure_get_u64_le_prefix_preserved (xs extra : List UInt8) (idx : Nat)
    (h : idx + 8 ≤ xs.length) :
    pureBytesGetU64Le (xs ++ extra) idx = pureBytesGetU64Le xs idx := by
  unfold pureBytesGetU64Le
  have h2 : idx + 8 ≤ (xs ++ extra).length := by simp; omega
  rw [dite_eq_left h2, dite_eq_left h]
  simp only [List.getElem_append_left (by omega : idx < xs.length),
    List.getElem_append_left (by omega : idx + 1 < xs.length),
    List.getElem_append_left (by omega : idx + 2 < xs.length),
    List.getElem_append_left (by omega : idx + 3 < xs.length),
    List.getElem_append_left (by omega : idx + 4 < xs.length),
    List.getElem_append_left (by omega : idx + 5 < xs.length),
    List.getElem_append_left (by omega : idx + 6 < xs.length),
    List.getElem_append_left (by omega : idx + 7 < xs.length)]

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.pure_get_u64_le_prefix_preserved' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.pure_get_u64_le_prefix_preserved

/-! ## Part 3: Overlapping `BytesShiftRange` Imperative Forward & Backward Loops -/

/-- Forward byte-by-byte copy loop (`i = idx, idx + 1, ..., idx + rem - 1`), used when `dst < src`. -/
def shiftForwardLoop (s : List UInt8) (src dst idx rem : Nat) : List UInt8 :=
  match rem with
  | 0 => s
  | rem' + 1 =>
    let b := s.getD (src + idx) 0
    shiftForwardLoop (s.set (dst + idx) b) src dst (idx + 1) rem'

/-- Backward byte-by-byte copy loop (`i = rem - 1, ..., 0`), used when `src < dst`. -/
def shiftBackwardLoop (s : List UInt8) (src dst rem : Nat) : List UInt8 :=
  match rem with
  | 0 => s
  | rem' + 1 =>
    let b := s.getD (src + rem') 0
    shiftBackwardLoop (s.set (dst + rem') b) src dst rem'

/-- Exact in-place directional `memmove` / `copy_within` storage update. -/
def inPlaceShiftStorage (s : List UInt8) (src dst count : Nat) : List UInt8 :=
  if dst < src then
    shiftForwardLoop s src dst 0 count
  else if src < dst then
    shiftBackwardLoop s src dst count
  else
    s

private theorem shiftForwardLoop_length (s : List UInt8) (src dst idx rem : Nat) :
    (shiftForwardLoop s src dst idx rem).length = s.length := by
  induction rem generalizing s idx with
  | zero => rfl
  | succ rem' ih =>
    simp only [shiftForwardLoop]
    rw [ih, List.length_set]

private theorem shiftBackwardLoop_length (s : List UInt8) (src dst rem : Nat) :
    (shiftBackwardLoop s src dst rem).length = s.length := by
  induction rem generalizing s with
  | zero => rfl
  | succ rem' ih =>
    simp only [shiftBackwardLoop]
    rw [ih, List.length_set]

private theorem shiftForwardLoop_getElem (s : List UInt8) (src dst idx rem j : Nat)
    (hlt : dst < src)
    (hsrc : src + idx + rem ≤ s.length)
    (hdst : dst + idx + rem ≤ s.length)
    (hj : j < s.length) :
    (shiftForwardLoop s src dst idx rem)[j]'(by rw [shiftForwardLoop_length]; exact hj) =
      if h : dst + idx ≤ j ∧ j < dst + idx + rem then
        s[src + (j - dst)]'(by omega)
      else
        s[j] := by
  induction rem generalizing s idx with
  | zero =>
    simp only [shiftForwardLoop, Nat.add_zero]
    have hnot : ¬(dst + idx ≤ j ∧ j < dst + idx) := by omega
    rw [dite_eq_right hnot]
  | succ rem' ih =>
    simp only [shiftForwardLoop]
    have hlen_set : (s.set (dst + idx) (s.getD (src + idx) 0)).length = s.length := List.length_set
    have hgetD : s.getD (src + idx) 0 = s[src + idx]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : src + idx < s.length)]
    rw [ih (s.set (dst + idx) (s.getD (src + idx) 0)) (idx + 1) (by omega) (by omega) (by omega)]
    by_cases hband : dst + (idx + 1) ≤ j ∧ j < dst + (idx + 1) + rem'
    · rw [dite_eq_left hband, dite_eq_left (by omega : dst + idx ≤ j ∧ j < dst + idx + (rem' + 1))]
      rw [List.getElem_set_ne (by omega)]
    · rw [dite_eq_right hband]
      by_cases heq : j = dst + idx
      · rw [dite_eq_left (by omega : dst + idx ≤ j ∧ j < dst + idx + (rem' + 1))]
        subst heq
        rw [List.getElem_set_self (by omega), hgetD]
        congr 1
        omega
      · rw [dite_eq_right (by omega : ¬(dst + idx ≤ j ∧ j < dst + idx + (rem' + 1)))]
        rw [List.getElem_set_ne (by omega)]

private theorem shiftBackwardLoop_getElem (s : List UInt8) (src dst rem j : Nat)
    (hlt : src < dst)
    (hsrc : src + rem ≤ s.length)
    (hdst : dst + rem ≤ s.length)
    (hj : j < s.length) :
    (shiftBackwardLoop s src dst rem)[j]'(by rw [shiftBackwardLoop_length]; exact hj) =
      if h : dst ≤ j ∧ j < dst + rem then
        s[src + (j - dst)]'(by omega)
      else
        s[j] := by
  induction rem generalizing s with
  | zero =>
    simp only [shiftBackwardLoop, Nat.add_zero]
    have hnot : ¬(dst ≤ j ∧ j < dst) := by omega
    rw [dite_eq_right hnot]
  | succ rem' ih =>
    simp only [shiftBackwardLoop]
    have hlen_set : (s.set (dst + rem') (s.getD (src + rem') 0)).length = s.length := List.length_set
    have hgetD : s.getD (src + rem') 0 = s[src + rem']'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : src + rem' < s.length)]
    rw [ih (s.set (dst + rem') (s.getD (src + rem') 0)) (by omega) (by omega) (by omega)]
    by_cases hband : dst ≤ j ∧ j < dst + rem'
    · rw [dite_eq_left hband, dite_eq_left (by omega : dst ≤ j ∧ j < dst + (rem' + 1))]
      rw [List.getElem_set_ne (by omega)]
    · rw [dite_eq_right hband]
      by_cases heq : j = dst + rem'
      · rw [dite_eq_left (by omega : dst ≤ j ∧ j < dst + (rem' + 1))]
        subst heq
        rw [List.getElem_set_self (by omega), hgetD]
        congr 1
        omega
      · rw [dite_eq_right (by omega : ¬(dst ≤ j ∧ j < dst + (rem' + 1)))]
        rw [List.getElem_set_ne (by omega)]

private theorem slice_spec_length (s : List UInt8) (src dst count : Nat)
    (hsrc : src + count ≤ s.length) (hdst : dst + count ≤ s.length) :
    (s.take dst ++ (s.drop src).take count ++ s.drop (dst + count)).length = s.length := by
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private theorem slice_spec_getElem (s : List UInt8) (src dst count j : Nat)
    (hsrc : src + count ≤ s.length) (hdst : dst + count ≤ s.length) (hj : j < s.length) :
    (s.take dst ++ (s.drop src).take count ++ s.drop (dst + count))[j]'(by
        rw [slice_spec_length s src dst count hsrc hdst]; exact hj) =
      if h : dst ≤ j ∧ j < dst + count then
        s[src + (j - dst)]'(by omega)
      else
        s[j] := by
  have hlen1 : (s.take dst).length = dst := by rw [List.length_take]; omega
  have hlen2 : ((s.drop src).take count).length = count := by
    rw [List.length_take, List.length_drop]; omega
  have hlen12 : (s.take dst ++ (s.drop src).take count).length = dst + count := by
    rw [List.length_append, hlen1, hlen2]
  by_cases h1 : j < dst
  · rw [dite_eq_right (by omega : ¬(dst ≤ j ∧ j < dst + count))]
    rw [List.getElem_append_left (by omega : j < (s.take dst ++ (s.drop src).take count).length)]
    rw [List.getElem_append_left (by omega : j < (s.take dst).length)]
    simp [List.getElem_take]
  · by_cases h2 : j < dst + count
    · rw [dite_eq_left (by omega : dst ≤ j ∧ j < dst + count)]
      rw [List.getElem_append_left (by omega : j < (s.take dst ++ (s.drop src).take count).length)]
      rw [List.getElem_append_right (by omega : (s.take dst).length ≤ j)]
      simp only [hlen1, List.getElem_take, List.getElem_drop]
    · rw [dite_eq_right (by omega : ¬(dst ≤ j ∧ j < dst + count))]
      rw [List.getElem_append_right (by omega : (s.take dst ++ (s.drop src).take count).length ≤ j)]
      simp only [hlen12, List.getElem_drop]
      congr 1
      omega

/-- Theorem 7: Overlapping forward copy (`dst < src`) equals pure slice specification. -/
theorem shift_forward_loop_equiv_slice (s : List UInt8) (src dst count : Nat)
    (hlt : dst < src)
    (hsrc : src + count ≤ s.length) (hdst : dst + count ≤ s.length) :
    shiftForwardLoop s src dst 0 count =
      s.take dst ++ (s.drop src).take count ++ s.drop (dst + count) := by
  apply List.ext_getElem
  · rw [shiftForwardLoop_length, slice_spec_length s src dst count hsrc hdst]
  · intro j h1 h2
    have hj : j < s.length := by rw [shiftForwardLoop_length] at h1; exact h1
    rw [shiftForwardLoop_getElem s src dst 0 count j hlt (by omega) (by omega) hj]
    rw [slice_spec_getElem s src dst count j hsrc hdst hj]
    simp

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.shift_forward_loop_equiv_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.shift_forward_loop_equiv_slice

/-- Theorem 8: Overlapping backward copy (`src < dst`) equals pure slice specification. -/
theorem shift_backward_loop_equiv_slice (s : List UInt8) (src dst count : Nat)
    (hlt : src < dst)
    (hsrc : src + count ≤ s.length) (hdst : dst + count ≤ s.length) :
    shiftBackwardLoop s src dst count =
      s.take dst ++ (s.drop src).take count ++ s.drop (dst + count) := by
  apply List.ext_getElem
  · rw [shiftBackwardLoop_length, slice_spec_length s src dst count hsrc hdst]
  · intro j h1 h2
    have hj : j < s.length := by rw [shiftBackwardLoop_length] at h1; exact h1
    rw [shiftBackwardLoop_getElem s src dst count j hlt hsrc hdst hj]
    rw [slice_spec_getElem s src dst count j hsrc hdst hj]

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.shift_backward_loop_equiv_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.shift_backward_loop_equiv_slice

/-- Theorem 9: Unified `inPlaceShiftStorage` (forward, backward, or `src = dst`) equals pure slice spec. -/
theorem in_place_shift_storage_equiv_slice (s : List UInt8) (src dst count : Nat)
    (hsrc : src + count ≤ s.length) (hdst : dst + count ≤ s.length) :
    inPlaceShiftStorage s src dst count =
      s.take dst ++ (s.drop src).take count ++ s.drop (dst + count) := by
  unfold inPlaceShiftStorage
  split
  · rename_i hlt
    exact shift_forward_loop_equiv_slice s src dst count hlt hsrc hdst
  · split
    · rename_i _ hgt
      exact shift_backward_loop_equiv_slice s src dst count hgt hsrc hdst
    · rename_i h1 h2
      have heq : src = dst := by omega
      subst heq
      apply List.ext_getElem
      · symm; exact slice_spec_length s src src count hsrc hdst
      · intro j hj _
        rw [slice_spec_getElem s src src count j hsrc hdst hj]
        split
        · congr 1; omega
        · rfl

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.in_place_shift_storage_equiv_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.in_place_shift_storage_equiv_slice

/-- Theorem 10: Negative control — naive forward copy on overlapping `src < dst` corrupts data. -/
theorem naive_forward_shift_corrupts_overlap :
    shiftForwardLoop [1, 2, 3, 4] 0 1 0 3 ≠
      ([1, 2, 3, 4] : List UInt8).take 1 ++
        (([1, 2, 3, 4] : List UInt8).drop 0).take 3 ++
        ([1, 2, 3, 4] : List UInt8).drop 4 := by
  decide

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.naive_forward_shift_corrupts_overlap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.naive_forward_shift_corrupts_overlap

/-! ## Part 4: Runtime `MutBytesBuf` Model (All 9 UMP-8 PrimOps, `rc == 1` vs `rc > 1`) -/

structure MutBytesBuf where
  bufId   : Nat
  rc      : Nat
  len     : Nat
  cap     : Nat
  storage : List UInt8
  deriving DecidableEq, Repr

def MutBytesBuf.wf (b : MutBytesBuf) : Prop :=
  b.len ≤ b.cap ∧ b.storage.length = b.cap

def MutBytesBuf.view (b : MutBytesBuf) : List UInt8 :=
  b.storage.take b.len

def nextCap (cap needed : Nat) : Nat :=
  if needed ≤ cap then cap else max needed (2 * cap)

def writeAt (storage : List UInt8) (pos : Nat) (extra : List UInt8) : List UInt8 :=
  storage.take pos ++ extra ++ storage.drop (pos + extra.length)

def rtBytesWithCap (cap : Nat) : MutBytesBuf :=
  { bufId := 0, rc := 1, len := 0, cap := cap, storage := List.replicate cap 0 }

def rtPushBytes (b : MutBytesBuf) (extra : List UInt8) : MutBytesBuf :=
  let needed := b.len + extra.length
  if b.rc == 1 ∧ needed ≤ b.cap then
    { b with len := needed, storage := writeAt b.storage b.len extra }
  else
    let newCap := if b.rc == 1 then nextCap b.cap needed else nextCap 0 needed
    { bufId := b.bufId + 1, rc := 1, len := needed, cap := newCap,
      storage := b.view ++ extra ++ List.replicate (newCap - needed) 0 }

def rtBytesPush (b : MutBytesBuf) (x : UInt8) : MutBytesBuf := rtPushBytes b [x]
def rtBytesPushU32Le (b : MutBytesBuf) (v : UInt32) : MutBytesBuf := rtPushBytes b (u32ToLeBytes v)
def rtBytesPushU64Le (b : MutBytesBuf) (v : UInt64) : MutBytesBuf := rtPushBytes b (u64ToLeBytes v)

def rtBytesAppendSlice (b src : MutBytesBuf) (start endIdx : Nat) : BytesRes MutBytesBuf :=
  if start ≤ endIdx ∧ endIdx ≤ src.len then
    .ok (rtPushBytes b ((src.view.drop start).take (endIdx - start)))
  else
    .outOfBounds

def rtBytesSetAt (b : MutBytesBuf) (idx : Nat) (x : UInt8) : BytesRes MutBytesBuf :=
  if idx < b.len then
    if b.rc == 1 then
      .ok { b with storage := b.storage.set idx x }
    else
      .ok { bufId := b.bufId + 1, rc := 1, len := b.len, cap := b.len, storage := b.view.set idx x }
  else
    .outOfBounds

def rtBytesShiftRange (b : MutBytesBuf) (srcStart dstStart count : Nat) : BytesRes MutBytesBuf :=
  if srcStart + count ≤ b.len ∧ dstStart + count ≤ b.len then
    if b.rc == 1 then
      .ok { b with storage := inPlaceShiftStorage b.storage srcStart dstStart count }
    else
      let cow := inPlaceShiftStorage b.view srcStart dstStart count
      .ok { bufId := b.bufId + 1, rc := 1, len := b.len, cap := b.len, storage := cow }
  else
    .outOfBounds

def rtBytesGetU32Le (b : MutBytesBuf) (idx : Nat) : BytesRes UInt32 :=
  if h : idx + 4 ≤ b.len ∧ idx + 4 ≤ b.storage.length then
    .ok (u32FromLeBytes
      b.storage[idx] b.storage[idx + 1] b.storage[idx + 2] b.storage[idx + 3])
  else
    .outOfBounds

def rtBytesGetU64Le (b : MutBytesBuf) (idx : Nat) : BytesRes UInt64 :=
  if h : idx + 8 ≤ b.len ∧ idx + 8 ≤ b.storage.length then
    .ok (u64FromLeBytes
      b.storage[idx] b.storage[idx + 1] b.storage[idx + 2] b.storage[idx + 3]
      b.storage[idx + 4] b.storage[idx + 5] b.storage[idx + 6] b.storage[idx + 7])
  else
    .outOfBounds

private theorem view_length_eq (b : MutBytesBuf) (hwf : b.wf) : b.view.length = b.len := by
  unfold MutBytesBuf.view
  rw [List.length_take]
  rcases hwf with ⟨hle, hlen⟩
  omega

private theorem nextCap_ge (cap needed : Nat) : needed ≤ nextCap cap needed := by
  unfold nextCap
  split <;> omega

private theorem writeAt_length (s extra : List UInt8) (pos : Nat)
    (h : pos + extra.length ≤ s.length) :
    (writeAt s pos extra).length = s.length := by
  unfold writeAt
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private theorem writeAt_take_end (s extra : List UInt8) (pos : Nat)
    (h : pos + extra.length ≤ s.length) :
    (writeAt s pos extra).take (pos + extra.length) = s.take pos ++ extra := by
  unfold writeAt
  rw [List.take_left']
  simp only [List.length_append, List.length_take]
  omega

private theorem take_set_lt (s : List UInt8) (n idx : Nat) (x : UInt8) (h : idx < n) :
    (s.set idx x).take n = (s.take n).set idx x := by
  induction s generalizing n idx with
  | nil => simp
  | cons a tl ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases idx with
      | zero => simp
      | succ idx' =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        congr 1
        exact ih n' idx' (by omega)

private theorem take_slice_spec (s : List UInt8) (src dst count len : Nat)
    (hsrc : src + count ≤ len) (hdst : dst + count ≤ len) (hlen : len ≤ s.length) :
    (s.take dst ++ (s.drop src).take count ++ s.drop (dst + count)).take len =
      (s.take len).take dst ++ ((s.take len).drop src).take count ++ (s.take len).drop (dst + count) := by
  have h1 : (s.take len).take dst = s.take dst := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have h2 : ((s.take len).drop src).take count = (s.drop src).take count := by
    rw [List.drop_take, List.take_take]
    congr 1
    omega
  have hpre : (s.take dst ++ (s.drop src).take count).length = dst + count := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  rw [h1, h2, List.take_append, hpre]
  rw [List.take_of_length_le (by omega)]
  congr 1
  rw [List.drop_take]

private theorem rt_push_bytes_wf_and_equiv (b : MutBytesBuf) (extra : List UInt8) (hwf : b.wf) :
    (rtPushBytes b extra).wf ∧ (rtPushBytes b extra).view = b.view ++ extra := by
  rcases hwf with ⟨hle, hlen⟩
  unfold rtPushBytes
  dsimp only
  split
  · rename_i hcond
    rcases hcond with ⟨_, hfit⟩
    constructor
    · refine ⟨hfit, (writeAt_length b.storage extra b.len (by omega)).trans hlen⟩
    · unfold MutBytesBuf.view
      exact writeAt_take_end b.storage extra b.len (by omega)
  · have hcap_ge : b.len + extra.length ≤
        (if b.rc == 1 then nextCap b.cap (b.len + extra.length)
         else nextCap 0 (b.len + extra.length)) := by
      split <;> exact nextCap_ge _ _
    have hview_len : b.view.length = b.len := view_length_eq b ⟨hle, hlen⟩
    constructor
    · refine ⟨hcap_ge, ?_⟩
      simp only [List.length_append, List.length_replicate]
      omega
    · unfold MutBytesBuf.view
      rw [List.take_left']
      simp only [List.length_append, MutBytesBuf.view] at hview_len ⊢
      omega

/-- Theorem 11: `BytesWithCap` creates a well-formed `rc = 1` empty buffer with exact capacity. -/
theorem rt_bytes_with_cap_sound (cap : Nat) :
    (rtBytesWithCap cap).wf ∧
    (rtBytesWithCap cap).view = pureBytesWithCap cap ∧
    (rtBytesWithCap cap).cap = cap ∧
    (rtBytesWithCap cap).rc = 1 :=
  ⟨⟨Nat.zero_le cap, List.length_replicate⟩, rfl, rfl, rfl⟩

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_bytes_with_cap_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_bytes_with_cap_sound

/-- Theorem 12: `BytesPush` preserves well-formedness and refines `pureBytesPush`. -/
theorem rt_bytes_push_sound (b : MutBytesBuf) (x : UInt8) (hwf : b.wf) :
    (rtBytesPush b x).wf ∧ (rtBytesPush b x).view = pureBytesPush b.view x :=
  rt_push_bytes_wf_and_equiv b [x] hwf

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_bytes_push_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_bytes_push_sound

/-- Theorem 13: `BytesPushU32Le` preserves well-formedness and refines `pureBytesPushU32Le`. -/
theorem rt_bytes_push_u32_le_sound (b : MutBytesBuf) (v : UInt32) (hwf : b.wf) :
    (rtBytesPushU32Le b v).wf ∧ (rtBytesPushU32Le b v).view = pureBytesPushU32Le b.view v :=
  rt_push_bytes_wf_and_equiv b (u32ToLeBytes v) hwf

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_bytes_push_u32_le_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_bytes_push_u32_le_sound

/-- Theorem 14: `BytesPushU64Le` preserves well-formedness and refines `pureBytesPushU64Le`. -/
theorem rt_bytes_push_u64_le_sound (b : MutBytesBuf) (v : UInt64) (hwf : b.wf) :
    (rtBytesPushU64Le b v).wf ∧ (rtBytesPushU64Le b v).view = pureBytesPushU64Le b.view v :=
  rt_push_bytes_wf_and_equiv b (u64ToLeBytes v) hwf

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_bytes_push_u64_le_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_bytes_push_u64_le_sound

/-- Theorem 15: `BytesAppendSlice` preserves well-formedness, `#outOfBounds`, and pure slice semantics. -/
theorem rt_bytes_append_slice_sound (b src : MutBytesBuf) (start endIdx : Nat)
    (hb : b.wf) (hs : src.wf) :
    (∀ b', rtBytesAppendSlice b src start endIdx = .ok b' → b'.wf) ∧
    mapRes MutBytesBuf.view (rtBytesAppendSlice b src start endIdx) =
      pureBytesAppendSlice b.view src.view start endIdx := by
  have hlen : src.view.length = src.len := view_length_eq src hs
  unfold rtBytesAppendSlice pureBytesAppendSlice mapRes
  rw [hlen]
  split
  · have hpush := rt_push_bytes_wf_and_equiv b ((src.view.drop start).take (endIdx - start)) hb
    refine ⟨?_, ?_⟩
    · intro b' heq
      cases heq
      exact hpush.1
    · exact congrArg BytesRes.ok hpush.2
  · exact ⟨fun _ h => (by cases h), rfl⟩

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_bytes_append_slice_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_bytes_append_slice_sound

/-- Theorem 16: `BytesSetAt` preserves well-formedness, `#outOfBounds`, and pure `List.set` semantics. -/
theorem rt_bytes_set_at_sound (b : MutBytesBuf) (idx : Nat) (x : UInt8) (hb : b.wf) :
    (∀ b', rtBytesSetAt b idx x = .ok b' → b'.wf) ∧
    mapRes MutBytesBuf.view (rtBytesSetAt b idx x) = pureBytesSetAt b.view idx x := by
  have hlen : b.view.length = b.len := view_length_eq b hb
  rcases hb with ⟨hle, hcap⟩
  unfold rtBytesSetAt pureBytesSetAt mapRes
  rw [hlen]
  split
  · rename_i hlt
    split
    · refine ⟨?_, ?_⟩
      · intro b' heq
        cases heq
        exact ⟨hle, by rw [List.length_set]; exact hcap⟩
      · simp only [MutBytesBuf.view]
        exact congrArg BytesRes.ok (take_set_lt b.storage b.len idx x hlt)
    · refine ⟨?_, ?_⟩
      · intro b' heq
        cases heq
        exact ⟨Nat.le_refl _, by rw [List.length_set]; exact hlen⟩
      · show BytesRes.ok ((b.view.set idx x).take b.len) = BytesRes.ok (b.view.set idx x)
        rw [List.take_of_length_le (by rw [List.length_set, hlen]; exact Nat.le_refl _)]
  · exact ⟨fun _ h => (by cases h), rfl⟩

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_bytes_set_at_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_bytes_set_at_sound

/-- Theorem 17: `BytesShiftRange` (imperative forward/backward loop) preserves `wf`, `#outOfBounds`, and pure slice semantics. -/
theorem rt_bytes_shift_range_sound (b : MutBytesBuf) (srcStart dstStart count : Nat) (hb : b.wf) :
    (∀ b', rtBytesShiftRange b srcStart dstStart count = .ok b' → b'.wf) ∧
    mapRes MutBytesBuf.view (rtBytesShiftRange b srcStart dstStart count) =
      pureBytesShiftRange b.view srcStart dstStart count := by
  have hlen : b.view.length = b.len := view_length_eq b hb
  rcases hb with ⟨hle, hcap⟩
  unfold rtBytesShiftRange pureBytesShiftRange mapRes
  rw [hlen]
  split
  · rename_i hbounds
    rcases hbounds with ⟨hsrc, hdst⟩
    have hshift_storage :
        inPlaceShiftStorage b.storage srcStart dstStart count =
          b.storage.take dstStart ++ (b.storage.drop srcStart).take count ++
            b.storage.drop (dstStart + count) :=
      in_place_shift_storage_equiv_slice b.storage srcStart dstStart count (by omega) (by omega)
    have hshift_view :
        inPlaceShiftStorage b.view srcStart dstStart count =
          b.view.take dstStart ++ (b.view.drop srcStart).take count ++
            b.view.drop (dstStart + count) :=
      in_place_shift_storage_equiv_slice b.view srcStart dstStart count (by omega) (by omega)
    split
    · refine ⟨?_, ?_⟩
      · intro b' heq
        cases heq
        refine ⟨hle, ?_⟩
        rw [hshift_storage, slice_spec_length b.storage srcStart dstStart count (by omega) (by omega)]
        exact hcap
      · simp only [MutBytesBuf.view]
        rw [hshift_storage]
        exact congrArg BytesRes.ok
          (take_slice_spec b.storage srcStart dstStart count b.len hsrc hdst (by omega))
    · refine ⟨?_, ?_⟩
      · intro b' heq
        cases heq
        refine ⟨Nat.le_refl _, ?_⟩
        rw [hshift_view, slice_spec_length b.view srcStart dstStart count (by omega) (by omega)]
        exact hlen
      · show BytesRes.ok ((inPlaceShiftStorage b.view srcStart dstStart count).take b.len) =
          BytesRes.ok (b.view.take dstStart ++ (b.view.drop srcStart).take count ++ b.view.drop (dstStart + count))
        rw [hshift_view, List.take_of_length_le]
        rw [slice_spec_length b.view srcStart dstStart count (by omega) (by omega), hlen]
        exact Nat.le_refl _
  · exact ⟨fun _ h => (by cases h), rfl⟩

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_bytes_shift_range_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_bytes_shift_range_sound

/-- Theorem 18: `BytesGetU32Le` matches `pureBytesGetU32Le` (exact value and `#outOfBounds`). -/
theorem rt_bytes_get_u32_le_sound (b : MutBytesBuf) (idx : Nat) (hb : b.wf) :
    rtBytesGetU32Le b idx = pureBytesGetU32Le b.view idx := by
  have hlen : b.view.length = b.len := view_length_eq b hb
  rcases hb with ⟨hle, hcap⟩
  unfold rtBytesGetU32Le pureBytesGetU32Le
  by_cases h : idx + 4 ≤ b.len
  · have h1 : idx + 4 ≤ b.len ∧ idx + 4 ≤ b.storage.length := ⟨h, by omega⟩
    have h2 : idx + 4 ≤ b.view.length := by omega
    rw [dite_eq_left h1, dite_eq_left h2]
    simp only [MutBytesBuf.view, List.getElem_take]
  · have h1 : ¬(idx + 4 ≤ b.len ∧ idx + 4 ≤ b.storage.length) := by omega
    have h2 : ¬(idx + 4 ≤ b.view.length) := by omega
    rw [dite_eq_right h1, dite_eq_right h2]

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_bytes_get_u32_le_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_bytes_get_u32_le_sound

/-- Theorem 19: `BytesGetU64Le` matches `pureBytesGetU64Le` (exact value and `#outOfBounds`). -/
theorem rt_bytes_get_u64_le_sound (b : MutBytesBuf) (idx : Nat) (hb : b.wf) :
    rtBytesGetU64Le b idx = pureBytesGetU64Le b.view idx := by
  have hlen : b.view.length = b.len := view_length_eq b hb
  rcases hb with ⟨hle, hcap⟩
  unfold rtBytesGetU64Le pureBytesGetU64Le
  by_cases h : idx + 8 ≤ b.len
  · have h1 : idx + 8 ≤ b.len ∧ idx + 8 ≤ b.storage.length := ⟨h, by omega⟩
    have h2 : idx + 8 ≤ b.view.length := by omega
    rw [dite_eq_left h1, dite_eq_left h2]
    simp only [MutBytesBuf.view, List.getElem_take]
  · have h1 : ¬(idx + 8 ≤ b.len ∧ idx + 8 ≤ b.storage.length) := by omega
    have h2 : ¬(idx + 8 ≤ b.view.length) := by omega
    rw [dite_eq_right h1, dite_eq_right h2]

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_bytes_get_u64_le_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_bytes_get_u64_le_sound

/-- Theorem 20: Runtime `getU32Le (pushU32Le b x) b.len = ok x` for any well-formed `MutBytesBuf`. -/
theorem rt_get_u32_le_push_u32_le_roundtrip (b : MutBytesBuf) (x : UInt32) (hb : b.wf) :
    rtBytesGetU32Le (rtBytesPushU32Le b x) b.len = .ok x := by
  have hp := rt_bytes_push_u32_le_sound b x hb
  rw [rt_bytes_get_u32_le_sound (rtBytesPushU32Le b x) b.len hp.1, hp.2]
  rw [← view_length_eq b hb]
  exact pure_get_u32_le_push_u32_le b.view x

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_get_u32_le_push_u32_le_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_get_u32_le_push_u32_le_roundtrip

/-- Theorem 21: Runtime `getU64Le (pushU64Le b x) b.len = ok x` for any well-formed `MutBytesBuf`. -/
theorem rt_get_u64_le_push_u64_le_roundtrip (b : MutBytesBuf) (x : UInt64) (hb : b.wf) :
    rtBytesGetU64Le (rtBytesPushU64Le b x) b.len = .ok x := by
  have hp := rt_bytes_push_u64_le_sound b x hb
  rw [rt_bytes_get_u64_le_sound (rtBytesPushU64Le b x) b.len hp.1, hp.2]
  rw [← view_length_eq b hb]
  exact pure_get_u64_le_push_u64_le b.view x

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_get_u64_le_push_u64_le_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_get_u64_le_push_u64_le_roundtrip

/-! ## Part 5: Capacity Preservation (`rc == 1`), Alias Isolation (`rc > 1`), and Trace Refinement -/

/-- Theorem 22: Unique-owner (`rc == 1`) mutations within capacity preserve `bufId`, `cap`, and `rc = 1` (zero reallocation). -/
theorem rt_unique_in_place_cap_preserved (b : MutBytesBuf) (extra : List UInt8)
    (idx : Nat) (x : UInt8) (srcStart dstStart count : Nat)
    (hrc : b.rc = 1) (hfit : b.len + extra.length ≤ b.cap)
    (hidx : idx < b.len) (hsrc : srcStart + count ≤ b.len) (hdst : dstStart + count ≤ b.len) :
    ((rtPushBytes b extra).bufId = b.bufId ∧ (rtPushBytes b extra).cap = b.cap ∧ (rtPushBytes b extra).rc = 1) ∧
    (∃ b1, rtBytesSetAt b idx x = .ok b1 ∧ b1.bufId = b.bufId ∧ b1.cap = b.cap ∧ b1.rc = 1) ∧
    (∃ b2, rtBytesShiftRange b srcStart dstStart count = .ok b2 ∧ b2.bufId = b.bufId ∧ b2.cap = b.cap ∧ b2.rc = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rtPushBytes
    simp [hrc, hfit]
  · unfold rtBytesSetAt
    simp [hidx, hrc]
  · unfold rtBytesShiftRange
    simp [hsrc, hdst, hrc]

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_unique_in_place_cap_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_unique_in_place_cap_preserved

/-- Theorem 23: Shared (`rc > 1`) mutations always allocate a fresh `bufId ≠ b.bufId` with `rc = 1`, leaving any alias completely uncorrupted. -/
theorem rt_shared_cow_zero_alias_corruption (b : MutBytesBuf) (extra : List UInt8)
    (idx : Nat) (x : UInt8) (srcStart dstStart count : Nat)
    (hshared : b.rc > 1)
    (hidx : idx < b.len) (hsrc : srcStart + count ≤ b.len) (hdst : dstStart + count ≤ b.len) :
    ((rtPushBytes b extra).bufId ≠ b.bufId ∧ (rtPushBytes b extra).rc = 1) ∧
    (∃ b1, rtBytesSetAt b idx x = .ok b1 ∧ b1.bufId ≠ b.bufId ∧ b1.rc = 1) ∧
    (∃ b2, rtBytesShiftRange b srcStart dstStart count = .ok b2 ∧ b2.bufId ≠ b.bufId ∧ b2.rc = 1) := by
  have hne : (b.rc == 1) = false := by
    cases h : b.rc with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ m => rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold rtPushBytes
    simp [hne]
  · unfold rtBytesSetAt
    simp [hidx, hne]
  · unfold rtBytesShiftRange
    simp [hsrc, hdst, hne]

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_shared_cow_zero_alias_corruption' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_shared_cow_zero_alias_corruption

inductive BuilderOp where
  | push (b : UInt8)
  | pushU32Le (v : UInt32)
  | pushU64Le (v : UInt64)
  | appendSlice (src : List UInt8) (start endIdx : Nat)
  | setAt (idx : Nat) (b : UInt8)
  | shiftRange (srcStart dstStart count : Nat)
  deriving DecidableEq, Repr

def evalPureOp (xs : List UInt8) : BuilderOp → BytesRes (List UInt8)
  | .push b => .ok (pureBytesPush xs b)
  | .pushU32Le v => .ok (pureBytesPushU32Le xs v)
  | .pushU64Le v => .ok (pureBytesPushU64Le xs v)
  | .appendSlice src s e => pureBytesAppendSlice xs src s e
  | .setAt idx b => pureBytesSetAt xs idx b
  | .shiftRange s d c => pureBytesShiftRange xs s d c

def evalRtOp (b : MutBytesBuf) : BuilderOp → BytesRes MutBytesBuf
  | .push x => .ok (rtBytesPush b x)
  | .pushU32Le v => .ok (rtBytesPushU32Le b v)
  | .pushU64Le v => .ok (rtBytesPushU64Le b v)
  | .appendSlice src s e =>
    let srcBuf : MutBytesBuf := { bufId := 0, rc := 1, len := src.length, cap := src.length, storage := src }
    rtBytesAppendSlice b srcBuf s e
  | .setAt idx x => rtBytesSetAt b idx x
  | .shiftRange s d c => rtBytesShiftRange b s d c

def evalPureTrace (xs : List UInt8) : List BuilderOp → BytesRes (List UInt8)
  | [] => .ok xs
  | op :: rest =>
    match evalPureOp xs op with
    | .ok xs' => evalPureTrace xs' rest
    | .outOfBounds => .outOfBounds

def evalRtTrace (b : MutBytesBuf) : List BuilderOp → BytesRes MutBytesBuf
  | [] => .ok b
  | op :: rest =>
    match evalRtOp b op with
    | .ok b' => evalRtTrace b' rest
    | .outOfBounds => .outOfBounds

private theorem eval_op_sound (b : MutBytesBuf) (op : BuilderOp) (hb : b.wf) :
    (∀ b', evalRtOp b op = .ok b' → b'.wf) ∧
    mapRes MutBytesBuf.view (evalRtOp b op) = evalPureOp b.view op := by
  cases op with
  | push x =>
    have h := rt_bytes_push_sound b x hb
    exact ⟨fun b' heq => by cases heq; exact h.1, congrArg BytesRes.ok h.2⟩
  | pushU32Le v =>
    have h := rt_bytes_push_u32_le_sound b v hb
    exact ⟨fun b' heq => by cases heq; exact h.1, congrArg BytesRes.ok h.2⟩
  | pushU64Le v =>
    have h := rt_bytes_push_u64_le_sound b v hb
    exact ⟨fun b' heq => by cases heq; exact h.1, congrArg BytesRes.ok h.2⟩
  | appendSlice src s e =>
    let srcBuf : MutBytesBuf := { bufId := 0, rc := 1, len := src.length, cap := src.length, storage := src }
    have hswf : srcBuf.wf := ⟨Nat.le_refl _, rfl⟩
    have hsview : srcBuf.view = src := by
      show src.take src.length = src
      exact List.take_length
    have h := rt_bytes_append_slice_sound b srcBuf s e hb hswf
    simpa [evalRtOp, evalPureOp, srcBuf, hsview] using h
  | setAt idx x => exact rt_bytes_set_at_sound b idx x hb
  | shiftRange s d c => exact rt_bytes_shift_range_sound b s d c hb

/-- Theorem 24: Arbitrary finite sequences of UMP-8 builder ops refine pure CoW semantics. -/
theorem rt_builder_trace_refinement (b : MutBytesBuf) (ops : List BuilderOp) (hb : b.wf) :
    (∀ b', evalRtTrace b ops = .ok b' → b'.wf) ∧
    mapRes MutBytesBuf.view (evalRtTrace b ops) = evalPureTrace b.view ops := by
  induction ops generalizing b with
  | nil => exact ⟨fun _ heq => by cases heq; exact hb, rfl⟩
  | cons op rest ih =>
    have hop := eval_op_sound b op hb
    unfold evalRtTrace evalPureTrace
    cases hrt : evalRtOp b op with
    | outOfBounds =>
      have hpure : evalPureOp b.view op = .outOfBounds := by
        have := hop.2
        rw [hrt] at this
        exact this.symm
      rw [hpure]
      exact ⟨fun _ h => (by cases h), rfl⟩
    | ok b' =>
      have hb' : b'.wf := hop.1 b' hrt
      have hpure : evalPureOp b.view op = .ok b'.view := by
        have := hop.2
        rw [hrt] at this
        exact this.symm
      rw [hpure]
      exact ih b' hb'

/--
info: 'ZedVerify.UmpBytesMutBuilderSound.rt_builder_trace_refinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UmpBytesMutBuilderSound.rt_builder_trace_refinement

end ZedVerify.UmpBytesMutBuilderSound
