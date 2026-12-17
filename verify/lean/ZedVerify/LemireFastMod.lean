/-
  ZedVerify.LemireFastMod — Machine-checked Lean 4 soundness proofs for:
  * Lemire's 2-instruction direct remainder `fastmod` (`compute_lemire_fastmod` in
    `crates/zed-codegen/src/ssa_fast_div.rs`),
  * Non-negative power-of-two Euclidean division/modulo shift-and-mask lowering,
  * `BitVec 64` peephole identities (`ClearLowestSetBit`, `add_neg`, `sub_neg` in
    `crates/zed-opt/src/bv_peephole.rs`),
  * Concrete divisor witnesses (`d = 3, 7, 10, 100`) and negative-control boundary failure.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.LemireFastMod

/-- 64-bit unsigned modulus `2^64`. -/
def W64 : Nat := 2 ^ 64

/-- Ceiling division `ceil(2^64 / d)` matching `two64.div_ceil(d)` in `ssa_fast_div.rs`. -/
def ceilDivW64 (d : Nat) : Nat := (W64 + d - 1) / d

/-- Lemire over-approximation error `e = ceil(2^64 / d) * d - 2^64`. -/
def lemireErr (d : Nat) : Nat := ceilDivW64 d * d - W64

/-- Exactness preconditions checked by `compute_lemire_fastmod` for `0 <= a <= a_hi`. -/
def lemirePrecond (d a_hi : Nat) : Prop :=
  0 < d ∧ d < W64 ∧ a_hi * lemireErr d < W64 ∧ (a_hi / d + 1) * lemireErr d < ceilDivW64 d

/-- Two-instruction Lemire fastmod: `umulhi((a * c) mod 2^64, d)`. -/
def lemireFastMod (a d : Nat) : Nat :=
  ((a * ceilDivW64 d) % W64) * d / W64

/-- Executable model of `compute_lemire_fastmod(d, a_hi)` returning `some c` when valid. -/
def computeLemireFastMod (d a_hi : Nat) : Option Nat :=
  if 3 ≤ d ∧ d < W64 ∧ a_hi * lemireErr d < W64 ∧ (a_hi / d + 1) * lemireErr d < ceilDivW64 d then
    some (ceilDivW64 d)
  else
    none

theorem ceilDivW64_mul_ge (d : Nat) (hd : 0 < d) : W64 ≤ ceilDivW64 d * d := by
  unfold ceilDivW64
  have hmod := Nat.div_add_mod (W64 + d - 1) d
  have hlt : (W64 + d - 1) % d < d := Nat.mod_lt _ hd
  have hcomm : d * ((W64 + d - 1) / d) = ((W64 + d - 1) / d) * d := Nat.mul_comm _ _
  omega
/-- info: 'ZedVerify.LemireFastMod.ceilDivW64_mul_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastMod.ceilDivW64_mul_ge

theorem lemireErr_lt_d (d : Nat) (hd : 0 < d) : lemireErr d < d := by
  unfold lemireErr ceilDivW64
  have hmod := Nat.div_add_mod (W64 + d - 1) d
  have hcomm : d * ((W64 + d - 1) / d) = ((W64 + d - 1) / d) * d := Nat.mul_comm _ _
  omega
/-- info: 'ZedVerify.LemireFastMod.lemireErr_lt_d' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastMod.lemireErr_lt_d

theorem ceilDivW64_mul_eq (d : Nat) (hd : 0 < d) : ceilDivW64 d * d = W64 + lemireErr d := by
  have hge := ceilDivW64_mul_ge d hd
  unfold lemireErr
  omega
/-- info: 'ZedVerify.LemireFastMod.ceilDivW64_mul_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastMod.ceilDivW64_mul_eq

/-- Main Lemire fastmod exactness theorem: under `lemirePrecond d a_hi`, every
    `a <= a_hi` satisfies `((a * c) % 2^64) * d / 2^64 = a % d`. -/
theorem lemire_fastmod_exact (d a_hi a : Nat) (hpre : lemirePrecond d a_hi) (ha : a ≤ a_hi) :
    lemireFastMod a d = a % d := by
  rcases hpre with ⟨hd, _, hae_hi, hqe_hi⟩
  unfold lemireFastMod
  let c := ceilDivW64 d
  let e := lemireErr d
  let q := a / d
  let r := a % d
  have hcd : c * d = W64 + e := ceilDivW64_mul_eq d hd
  have ha_eq : a = q * d + r := by
    have h := Nat.div_add_mod a d
    rw [Nat.mul_comm] at h
    exact h.symm
  have hr_lt : r < d := Nat.mod_lt a hd
  have hq_le : q ≤ a_hi / d := Nat.div_le_div_right ha
  have hqe : (q + 1) * e < c :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e (Nat.add_le_add_right hq_le 1)) hqe_hi
  have hae : a * e < W64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e ha) hae_hi
  have hrc_le : (r + 1) * c ≤ d * c := Nat.mul_le_mul_right c hr_lt
  have hdc : d * c = W64 + e := by rw [Nat.mul_comm, hcd]
  have hlow_lt : q * e + r * c < W64 := by
    have h1 : r * c + c ≤ W64 + e := by
      have h2 : (r + 1) * c = r * c + c := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have h3 : (q + 1) * e = q * e + e := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hac_eq : a * c = q * W64 + (q * e + r * c) := by
    calc
      a * c = (q * d + r) * c := by rw [ha_eq]
      _ = q * (d * c) + r * c := by rw [Nat.add_mul, Nat.mul_assoc]
      _ = q * (W64 + e) + r * c := by rw [hdc]
      _ = q * W64 + q * e + r * c := by rw [Nat.mul_add]
      _ = q * W64 + (q * e + r * c) := by rw [Nat.add_assoc]
  have hmod : (a * c) % W64 = q * e + r * c := by
    rw [hac_eq, Nat.mul_comm q W64, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_lt]
  have hprod_eq : (q * e + r * c) * d = r * W64 + a * e := by
    calc
      (q * e + r * c) * d = q * e * d + r * (c * d) := by rw [Nat.add_mul, Nat.mul_assoc r c d]
      _ = q * e * d + r * (W64 + e) := by rw [hcd]
      _ = q * e * d + (r * W64 + r * e) := by rw [Nat.mul_add]
      _ = r * W64 + (q * d * e + r * e) := by
        have hswap : q * e * d = q * d * e := by
          rw [Nat.mul_assoc, Nat.mul_comm e d, ← Nat.mul_assoc]
        omega
      _ = r * W64 + (q * d + r) * e := by rw [← Nat.add_mul]
      _ = r * W64 + a * e := by rw [← ha_eq]
  have hWpos : 0 < W64 := by decide
  change ((a * c) % W64) * d / W64 = r
  rw [hmod, hprod_eq, Nat.mul_comm r W64, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hae, Nat.add_zero]
/-- info: 'ZedVerify.LemireFastMod.lemire_fastmod_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastMod.lemire_fastmod_exact

/-- Soundness of the executable `computeLemireFastMod` gate. -/
theorem compute_lemire_fastmod_sound (d a_hi c a : Nat)
    (hres : computeLemireFastMod d a_hi = some c) (ha : a ≤ a_hi) :
    ((a * c) % W64) * d / W64 = a % d := by
  unfold computeLemireFastMod at hres
  split at hres
  · rename_i hcond
    injection hres with hc
    subst hc
    exact lemire_fastmod_exact d a_hi a ⟨by omega, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩ ha
  · contradiction
/-- info: 'ZedVerify.LemireFastMod.compute_lemire_fastmod_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastMod.compute_lemire_fastmod_sound

/-- Non-negative power-of-two division equals unsigned logical right shift (`ushr`). -/
theorem nonneg_pow2_div_shift (a : BitVec 64) (k : Nat) :
    (a >>> k).toNat = a.toNat / 2 ^ k := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
/-- info: 'ZedVerify.LemireFastMod.nonneg_pow2_div_shift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastMod.nonneg_pow2_div_shift

/-- Non-negative power-of-two remainder equals bitwise AND with `(2^k - 1)`. -/
theorem nonneg_pow2_mod_mask (a : BitVec 64) (k : Nat) (hk : k < 64) :
    (a &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = a.toNat % 2 ^ k := by
  have hpow : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hk)
  have hsub : 2 ^ k - 1 < 2 ^ 64 := by
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat k
/-- info: 'ZedVerify.LemireFastMod.nonneg_pow2_mod_mask'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.LemireFastMod.nonneg_pow2_mod_mask

/-- `bv_peephole::ClearLowestSetBit`: `x ^ (x & (0 - x)) == x & (x - 1)` for all `BitVec 64`. -/
theorem bv64_clear_lowest_set_bit (x : BitVec 64) :
    (x ^^^ (x &&& (0#64 - x))) = (x &&& (x - 1#64)) := by
  have hneg : 0#64 - x = ~~~(x - 1#64) := by
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 2 ^ 64 := x.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  rw [hneg]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases (x - 1#64).getLsbD i <;> rfl
/-- info: 'ZedVerify.LemireFastMod.bv64_clear_lowest_set_bit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms ZedVerify.LemireFastMod.bv64_clear_lowest_set_bit

/-- `bv_peephole`: `a + (-b) == a - b` for all `BitVec 64`. -/
theorem bv64_add_neg_eq_sub (a b : BitVec 64) : a + (-b) = a - b := by
  exact (BitVec.sub_eq_add_neg a b).symm
/-- info: 'ZedVerify.LemireFastMod.bv64_add_neg_eq_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastMod.bv64_add_neg_eq_sub

/-- `bv_peephole`: `a - (-b) == a + b` for all `BitVec 64`. -/
theorem bv64_sub_neg_eq_add (a b : BitVec 64) : a - (-b) = a + b := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]
/-- info: 'ZedVerify.LemireFastMod.bv64_sub_neg_eq_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LemireFastMod.bv64_sub_neg_eq_add

/-- Concrete witness: Lemire `fastmod` preconditions hold for realistic divisors
    `d ∈ {3, 7, 10, 100}` across large practical ranges. -/
theorem lemire_witness_divisors :
    lemirePrecond 3 (2 ^ 62 - 1) ∧
    lemirePrecond 7 (2 ^ 61 - 1) ∧
    lemirePrecond 10 (2 ^ 60 - 1) ∧
    lemirePrecond 100 (2 ^ 56 - 1) := by
  unfold lemirePrecond lemireErr ceilDivW64 W64
  decide
/-- info: 'ZedVerify.LemireFastMod.lemire_witness_divisors' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LemireFastMod.lemire_witness_divisors

/-- Negative-control boundary soundness: when `a_hi` exceeds the safe Lemire bound
    (`d = 3`, `a_hi = 2^63`, where `a_hi * e = 2^63 * 2 = 2^64`), `lemirePrecond`
    fails and `computeLemireFastMod` rejects with `none`. -/
theorem lemire_negative_control_boundary :
    ¬ lemirePrecond 3 (2 ^ 63) ∧ computeLemireFastMod 3 (2 ^ 63) = none := by
  unfold lemirePrecond computeLemireFastMod lemireErr ceilDivW64 W64
  decide
/-- info: 'ZedVerify.LemireFastMod.lemire_negative_control_boundary' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LemireFastMod.lemire_negative_control_boundary

end ZedVerify.LemireFastMod
