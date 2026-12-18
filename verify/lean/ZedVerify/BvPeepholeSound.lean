/-
  Wave 16 (#180): Interval-Driven Bitvector Peephole Strength Reductions,
  Dead-Mask Elision, Shift Combining, Static Zero-Mask, and `@cryptosafe` Guard.
  Matches `crates/zed-opt/src/int_interval_prop.rs` and `crates/zed-opt/src/bv_peephole.rs`.
-/

namespace ZedVerify.BvPeepholeSound

/-- `x % 2^k = x &&& (2^k - 1)` for all natural numbers `x` and shifts `k`. -/
theorem nat_mod_pow2_eq_land (x k : Nat) :
    x % (2 ^ k) = x &&& (2 ^ k - 1) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]

/-- `x / 2^k = x >>> k` for all natural numbers `x` and shifts `k`. -/
theorem nat_div_pow2_eq_shr (x k : Nat) :
    x / (2 ^ k) = x >>> k := by
  rw [Nat.shiftRight_eq_div_pow]

/-- Exact 64-bit unsigned remainder by `2^k` (`k < 64`) equals bitwise mask `2^k - 1`. -/
theorem bv64_umod_pow2_eq_and (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x.toNat % (2 ^ k) = (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat := by
  have hlt : 2 ^ k - 1 < 2 ^ 64 := by
    have hpow : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
    omega
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact nat_mod_pow2_eq_land x.toNat k

/-- Exact 64-bit unsigned division by `2^k` equals logical right shift by `k`. -/
theorem bv64_udiv_pow2_eq_ushr (x : BitVec 64) (k : Nat) :
    x.toNat / (2 ^ k) = (x >>> k).toNat := by
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Non-negative `Int` Euclidean remainder by `2^k` equals `toNat &&& (2^k - 1)`. -/
theorem int_nonneg_mod_pow2_eq_land (x : Int) (k : Nat) (hx : 0 ≤ x) :
    (x % (2 ^ k : Int)).toNat = x.toNat &&& (2 ^ k - 1) := by
  have hcast : x = (x.toNat : Int) := by omega
  rw [hcast]
  have hmod : ((x.toNat : Int) % (2 ^ k : Int)).toNat = x.toNat % (2 ^ k) := by
    have hpow : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by simp
    rw [← hpow, ← Int.natCast_emod, Int.toNat_natCast]
  rw [hmod]
  exact nat_mod_pow2_eq_land x.toNat k

/-- Non-negative `Int` division by `2^k` equals logical right shift `x.toNat >>> k`. -/
theorem int_nonneg_div_pow2_eq_shr (x : Int) (k : Nat) (hx : 0 ≤ x) :
    (x / (2 ^ k : Int)).toNat = x.toNat >>> k := by
  have hcast : x = (x.toNat : Int) := by omega
  rw [hcast]
  have hdiv : ((x.toNat : Int) / (2 ^ k : Int)).toNat = x.toNat / (2 ^ k) := by
    have hpow : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by simp
    rw [← hpow, ← Int.natCast_ediv, Int.toNat_natCast]
  rw [hdiv]
  exact nat_div_pow2_eq_shr x.toNat k

/-- Dead-mask elision: if `x < 2^k`, then `x &&& (2^k - 1) = x`. -/
theorem dead_mask_elision_nat (x k : Nat) (hhi : x < 2 ^ k) :
    x &&& (2 ^ k - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hhi]

/-- 64-bit dead-mask elision: if `x.toNat < 2^k` (`k < 64`), `x &&& (2^k - 1) = x`. -/
theorem dead_mask_elision_bv64 (x : BitVec 64) (k : Nat) (hk : k < 64) (hhi : x.toNat < 2 ^ k) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [← bv64_umod_pow2_eq_and x k hk, Nat.mod_eq_of_lt hhi]

/-- Shift-left combining: `(x <<< a) <<< b = x <<< (a + b)` for `BitVec 64`. -/
theorem shl_combine_sound (x : BitVec 64) (a b : Nat) :
    (x <<< a) <<< b = x <<< (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]

/-- Logical shift-right combining: `(x >>> a) >>> b = x >>> (a + b)` for `BitVec 64`. -/
theorem shr_combine_sound (x : BitVec 64) (a b : Nat) :
    (x >>> a) >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Static zero-mask: if `x < 2^k` and `mask` has zero low `k` bits, `x &&& mask = 0`. -/
theorem bitand_zero_static_sound (x mask k : Nat)
    (hx : x < 2 ^ k) (hmask : mask % (2 ^ k) = 0) :
    x &&& mask = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < k
  · have hm : mask.testBit i = false := by
      have h1 := Nat.testBit_mod_two_pow mask k i
      rw [hmask, Nat.zero_testBit] at h1
      simp only [hi, decide_true, Bool.true_and] at h1
      exact h1.symm
    rw [hm, Bool.and_false]
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    have hxlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx hpow
    have hxb : x.testBit i = false := Nat.testBit_lt_two_pow hxlt
    rw [hxb, Bool.false_and]

/-- Mirrors `@cryptosafe` peephole guard in `crates/zed-opt/src/int_interval_prop.rs`. -/
def peepholeAllowed (isCryptosafe : Bool) : Bool := !isCryptosafe

/-- `@cryptosafe` functions never allow interval-driven bitvector peepholes. -/
theorem cryptosafe_blocks_peephole :
    peepholeAllowed true = false := by
  rfl

/-- Negative control 1: signed truncating `-1 / 2 = 0 ≠ -1 = (-1) >>> 1` (SAR). -/
theorem neg_trunc_div_fails_negative :
    Int.tdiv (-1) 2 ≠ Int.ediv (-1) 2 := by
  decide

/-- Negative control 2: mask `2^4 - 1 = 15` is NOT dead when `x = 16` (`hi >= 2^4`). -/
theorem neg_narrow_mask_not_dead :
    (16 &&& (2 ^ 4 - 1)) ≠ 16 := by
  decide

/-- info: 'ZedVerify.BvPeepholeSound.nat_mod_pow2_eq_land' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.nat_mod_pow2_eq_land

/-- info: 'ZedVerify.BvPeepholeSound.nat_div_pow2_eq_shr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.nat_div_pow2_eq_shr

/-- info: 'ZedVerify.BvPeepholeSound.bv64_umod_pow2_eq_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.bv64_umod_pow2_eq_and

/-- info: 'ZedVerify.BvPeepholeSound.bv64_udiv_pow2_eq_ushr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.bv64_udiv_pow2_eq_ushr

/-- info: 'ZedVerify.BvPeepholeSound.int_nonneg_mod_pow2_eq_land' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.int_nonneg_mod_pow2_eq_land

/-- info: 'ZedVerify.BvPeepholeSound.int_nonneg_div_pow2_eq_shr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.int_nonneg_div_pow2_eq_shr

/-- info: 'ZedVerify.BvPeepholeSound.dead_mask_elision_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.dead_mask_elision_nat

/-- info: 'ZedVerify.BvPeepholeSound.dead_mask_elision_bv64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.dead_mask_elision_bv64

/-- info: 'ZedVerify.BvPeepholeSound.shl_combine_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.shl_combine_sound

/-- info: 'ZedVerify.BvPeepholeSound.shr_combine_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.shr_combine_sound

/-- info: 'ZedVerify.BvPeepholeSound.bitand_zero_static_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.bitand_zero_static_sound

/-- info: 'ZedVerify.BvPeepholeSound.cryptosafe_blocks_peephole' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.cryptosafe_blocks_peephole

/-- info: 'ZedVerify.BvPeepholeSound.neg_trunc_div_fails_negative' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.neg_trunc_div_fails_negative

/-- info: 'ZedVerify.BvPeepholeSound.neg_narrow_mask_not_dead' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.BvPeepholeSound.neg_narrow_mask_not_dead

end ZedVerify.BvPeepholeSound
