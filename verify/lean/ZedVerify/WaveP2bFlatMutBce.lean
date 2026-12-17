/-
  ZedVerify.WaveP2bFlatMutBce — Machine-checked Lean 4 soundness proofs for
  Wave P2b general strided/decrementing loop BCE and `Shr` shift-range analysis:
  * Loop condition lower-bound extraction (`condProvesMinVal`) across `Lt`, `Le`,
    `Gt`, `Ge`, `Ne`, `Not`, and `And`,
  * Strided ascending induction variables (`1 <= step <= 1024`) with
    `emitAffineRangeOk` proving zero OOB array accesses and zero signed i64 overflow,
  * Decrementing reverse-buffer loops (`1 <= decr <= 16`) with `entry_in_bound`
    and `condProvesMinVal` proving every index `i - k` (`0 <= k < decr`) and next
    index `i - decr` stay strictly in `[0, len)` without negative wrap,
  * Right-shift (`Shr`) halving induction (`1 <= c <= 63`, `i > 0`) proving
    strict termination (`i' < i`) and bounds preservation (`0 <= i' < len`),
  * Fail-closed negative controls showing dropping `entry_in_bound` or allowing
    `c = 0` breaks bounds safety / termination.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.WaveP2bFlatMutBce

/-- Signed 64-bit maximum (`2^63 - 1`). -/
def i64Max : Int := 9223372036854775807

/-- Comparison operators modeled by loop condition analysis. -/
inductive CmpOp where
  | lt
  | le
  | gt
  | ge
  | ne
  deriving DecidableEq, Repr

/-- Boolean loop condition expressions over induction variable `i`. -/
inductive LoopCond where
  | cmp (op : CmpOp) (rhs : Int)
  | not (c : LoopCond)
  | and (a b : LoopCond)
  deriving DecidableEq, Repr

/-- Concrete evaluation of a loop condition on induction value `i`. -/
def evalCond (i : Int) : LoopCond → Bool
  | .cmp .lt rhs => decide (i < rhs)
  | .cmp .le rhs => decide (i ≤ rhs)
  | .cmp .gt rhs => decide (i > rhs)
  | .cmp .ge rhs => decide (i ≥ rhs)
  | .cmp .ne rhs => decide (i ≠ rhs)
  | .not c => !(evalCond i c)
  | .and a b => evalCond i a && evalCond i b

/-- Static lower-bound extractor (`cond_proves_min_val`) assuming `i ≥ 0`. -/
def condProvesMinVal : LoopCond → Option Int
  | .cmp .gt rhs => some (rhs + 1)
  | .cmp .ge rhs => some rhs
  | .cmp .ne rhs => if rhs == 0 then some 1 else none
  | .cmp .lt _ => none
  | .cmp .le _ => none
  | .not (.cmp .lt rhs) => some rhs
  | .not (.cmp .le rhs) => some (rhs + 1)
  | .not (.not c) => condProvesMinVal c
  | .not _ => none
  | .and a b =>
      match condProvesMinVal a, condProvesMinVal b with
      | some ma, some mb => some (max ma mb)
      | some ma, none => some ma
      | none, some mb => some mb
      | none, none => none

/-- Affine range overflow precondition (`emit_affine_range_ok`) for strided loops. -/
def emitAffineRangeOk (i0 len step offset : Int) : Prop :=
  0 ≤ i0 ∧ 1 ≤ step ∧ step ≤ 1024 ∧ 0 ≤ offset ∧ len + step + offset ≤ i64Max

/-- Strided ascending induction value after `t` iterations. -/
def stridedIter (i0 step : Int) (t : Nat) : Int :=
  i0 + (t : Int) * step

/-- Decrementing induction value after `t` iterations. -/
def decrIter (i0 decr : Int) (t : Nat) : Int :=
  i0 - (t : Int) * decr

/-- Non-negative logical right-shift step `i >> c` modeled as `i / 2^c`. -/
def shrStep (i : Int) (c : Nat) : Int :=
  i / ((2 ^ c : Nat) : Int)

/-- Theorem 1: `condProvesMinVal` is sound for all `LoopCond` shapes when `i ≥ 0`. -/
theorem minVal_sound : (c : LoopCond) → (i m : Int) →
    0 ≤ i → evalCond i c = true → condProvesMinVal c = some m → m ≤ i
  | .cmp op rhs, i, m, hi, heval, hmin => by
    cases op <;> simp [condProvesMinVal, evalCond] at hmin heval <;> omega
  | .not (.cmp op rhs), i, m, _, heval, hmin => by
    cases op <;> simp [condProvesMinVal, evalCond] at hmin heval <;> omega
  | .not (.not inner), i, m, hi, heval, hmin => by
    simp [condProvesMinVal, evalCond] at hmin heval
    exact minVal_sound inner i m hi heval hmin
  | .not (.and _ _), _, _, _, _, hmin => by
    simp [condProvesMinVal] at hmin
  | .and a b, i, m, hi, heval, hmin => by
    simp [evalCond] at heval
    rcases heval with ⟨ha, hb⟩
    simp [condProvesMinVal] at hmin
    cases hca : condProvesMinVal a with
    | none =>
      cases hcb : condProvesMinVal b with
      | none => simp [hca, hcb] at hmin
      | some mb =>
        simp [hca, hcb] at hmin
        subst hmin
        exact minVal_sound b i mb hi hb hcb
    | some ma =>
      cases hcb : condProvesMinVal b with
      | none =>
        simp [hca, hcb] at hmin
        subst hmin
        exact minVal_sound a i ma hi ha hca
      | some mb =>
        simp [hca, hcb] at hmin
        subst hmin
        have h1 := minVal_sound a i ma hi ha hca
        have h2 := minVal_sound b i mb hi hb hcb
        omega
/--
info: 'ZedVerify.WaveP2bFlatMutBce.minVal_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.minVal_sound

/-- Theorem 2: Conjunction (`And`) propagates the tighter `max` lower bound. -/
theorem minVal_and_max (a b : LoopCond) (ma mb : Int)
    (ha : condProvesMinVal a = some ma) (hb : condProvesMinVal b = some mb) :
    condProvesMinVal (.and a b) = some (max ma mb) := by
  simp [condProvesMinVal, ha, hb]
/--
info: 'ZedVerify.WaveP2bFlatMutBce.minVal_and_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.minVal_and_max

/-- Theorem 3: Negated strict less-than (`!(i < rhs)`) proves `i ≥ rhs`. -/
theorem minVal_not_lt (rhs : Int) :
    condProvesMinVal (.not (.cmp .lt rhs)) = some rhs := by
  rfl
/--
info: 'ZedVerify.WaveP2bFlatMutBce.minVal_not_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.minVal_not_lt

/-- Theorem 4: Strided ascending induction stays non-negative for all iterations `t`. -/
theorem strided_iter_nonneg (i0 step : Int) (t : Nat) (hi0 : 0 ≤ i0) (hstep : 1 ≤ step) :
    0 ≤ stridedIter i0 step t := by
  unfold stridedIter
  have hmul : 0 ≤ (t : Int) * step := Int.mul_nonneg (Int.natCast_nonneg t) (by omega)
  omega
/--
info: 'ZedVerify.WaveP2bFlatMutBce.strided_iter_nonneg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.strided_iter_nonneg

/-- Theorem 5: Strided ascending loop accesses `i + k` (`0 ≤ k ≤ offset`) are strictly
    in-bounds (`0 ≤ i + k < len`) and free of signed 64-bit overflow. -/
theorem strided_bounds (i0 len step offset k : Int) (t : Nat)
    (hok : emitAffineRangeOk i0 len step offset)
    (hguard : stridedIter i0 step t + offset < len)
    (hk0 : 0 ≤ k) (hko : k ≤ offset) :
    0 ≤ stridedIter i0 step t + k ∧
    stridedIter i0 step t + k < len ∧
    stridedIter i0 step t + k ≤ i64Max := by
  rcases hok with ⟨hi0, hstep, _, _, hmax⟩
  have hnonneg := strided_iter_nonneg i0 step t hi0 hstep
  omega
/--
info: 'ZedVerify.WaveP2bFlatMutBce.strided_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.strided_bounds

/-- Theorem 6: Strided ascending next-iteration induction value `i + step` never
    overflows signed 64-bit integers when `emitAffineRangeOk` and guard hold. -/
theorem strided_next_no_i64_overflow (i0 len step offset : Int) (t : Nat)
    (hok : emitAffineRangeOk i0 len step offset)
    (hguard : stridedIter i0 step t + offset < len) :
    stridedIter i0 step (t + 1) ≤ i64Max := by
  rcases hok with ⟨_, _, _, hoff, hmax⟩
  unfold stridedIter at hguard ⊢
  have hstep_eq : ((t + 1 : Nat) : Int) * step = (t : Int) * step + step := by
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
  omega
/--
info: 'ZedVerify.WaveP2bFlatMutBce.strided_next_no_i64_overflow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.strided_next_no_i64_overflow

/-- Theorem 7: Decrementing loop induction stays strictly below `len` across all
    iterations `t` whenever `entry_in_bound` (`0 ≤ i0 < len`) and `decr ≥ 1` hold. -/
theorem decr_iter_upper_bound (i0 len decr : Int) (t : Nat)
    (hEntry : 0 ≤ i0 ∧ i0 < len) (hdecr : 1 ≤ decr) :
    decrIter i0 decr t < len := by
  unfold decrIter
  have hmul : 0 ≤ (t : Int) * decr := Int.mul_nonneg (Int.natCast_nonneg t) (by omega)
  omega
/--
info: 'ZedVerify.WaveP2bFlatMutBce.decr_iter_upper_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.decr_iter_upper_bound

/-- Theorem 8: Reverse-buffer decrementing loop accesses `i - k` (`0 ≤ k < decr`) and
    next index `i - decr` stay strictly within `[0, len)` with zero negative wrap. -/
theorem decr_in_bounds (c : LoopCond) (i len decr m k : Int)
    (hi0 : 0 ≤ i) (hiLen : i < len) (hdecr : 1 ≤ decr ∧ decr ≤ 16)
    (heval : evalCond i c = true) (hmin : condProvesMinVal c = some m) (hm : decr ≤ m)
    (hk0 : 0 ≤ k) (hkd : k < decr) :
    0 ≤ i - k ∧ i - k < len ∧ 0 ≤ i - decr ∧ i - decr < len := by
  have hmi := minVal_sound c i m hi0 heval hmin
  omega
/--
info: 'ZedVerify.WaveP2bFlatMutBce.decr_in_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.decr_in_bounds

/-- Theorem 9: Decrementing induction strictly decreases on every iteration (`i' < i`). -/
theorem decr_terminates_strictly (i decr : Int) (hdecr : 1 ≤ decr) :
    i - decr < i := by
  omega
/--
info: 'ZedVerify.WaveP2bFlatMutBce.decr_terminates_strictly' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.decr_terminates_strictly

/-- Helper: `2^c ≥ 2` for every shift amount `c ≥ 1`. -/
theorem two_pow_ge_two (c : Nat) (hc : 1 ≤ c) : 2 ≤ 2 ^ c := by
  induction c with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have h1 := ih (by omega)
      have h2 : 2 ^ (k' + 2) = 2 ^ (k' + 1) * 2 := Nat.pow_succ 2 (k' + 1)
      omega
/--
info: 'ZedVerify.WaveP2bFlatMutBce.two_pow_ge_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.two_pow_ge_two

/-- Theorem 10: `Shr` halving induction (`i' = i >> c`, `1 ≤ c ≤ 63`, `i > 0`) strictly
    decreases toward zero (`0 ≤ i' < i`), guaranteeing loop termination. -/
theorem shr_strict_termination (i : Int) (c : Nat) (hi : 0 < i) (hc : 1 ≤ c ∧ c ≤ 63) :
    0 ≤ shrStep i c ∧ shrStep i c < i := by
  unfold shrStep
  have hpow : 2 ≤ 2 ^ c := two_pow_ge_two c hc.1
  cases i with
  | negSucc _ => omega
  | ofNat n =>
    have hn : 0 < n := by change (0 : Int) < (n : Int) at hi; omega
    have hlt : n / 2 ^ c < n := Nat.div_lt_self hn (by omega)
    have hdiv : ((n : Int) / ((2 ^ c : Nat) : Int)) = ((n / 2 ^ c : Nat) : Int) := by rfl
    change 0 ≤ (n : Int) / ((2 ^ c : Nat) : Int) ∧ (n : Int) / ((2 ^ c : Nat) : Int) < (n : Int)
    rw [hdiv]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt⟩
/--
info: 'ZedVerify.WaveP2bFlatMutBce.shr_strict_termination' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.shr_strict_termination

/-- Theorem 11: `Shr` halving induction preserves array bounds (`0 ≤ i' < len`). -/
theorem shr_in_bounds (i len : Int) (c : Nat)
    (hi : 0 < i) (hbound : i < len) (hc : 1 ≤ c ∧ c ≤ 63) :
    0 ≤ shrStep i c ∧ shrStep i c < len := by
  have hterm := shr_strict_termination i c hi hc
  omega
/--
info: 'ZedVerify.WaveP2bFlatMutBce.shr_in_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.shr_in_bounds

/-- Theorem 12 (Negative Control): Dropping `entry_in_bound` (`i0 = len`) satisfies
    `condProvesMinVal` (`i ≥ decr`) yet permits an out-of-bounds access `i ≥ len`. -/
theorem neg_ctrl_drop_entry_in_bound_oob :
    let len : Int := 8
    let decr : Int := 2
    let i0 : Int := 8
    let cond : LoopCond := .cmp .ge decr
    evalCond i0 cond = true ∧
    condProvesMinVal cond = some decr ∧
    ¬ (i0 < len) := by
  decide
/--
info: 'ZedVerify.WaveP2bFlatMutBce.neg_ctrl_drop_entry_in_bound_oob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.neg_ctrl_drop_entry_in_bound_oob

/-- Theorem 13 (Negative Control): Allowing shift amount `c = 0` in `Shr` yields
    `shrStep i 0 = i`, breaking strict termination (`¬ (shrStep i 0 < i)`). -/
theorem neg_ctrl_shr_zero_nonterminating :
    let i : Int := 16
    shrStep i 0 = i ∧ ¬ (shrStep i 0 < i) := by
  decide
/--
info: 'ZedVerify.WaveP2bFlatMutBce.neg_ctrl_shr_zero_nonterminating' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveP2bFlatMutBce.neg_ctrl_shr_zero_nonterminating

end ZedVerify.WaveP2bFlatMutBce
