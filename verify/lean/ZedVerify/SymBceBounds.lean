/-
  ZedVerify.SymBceBounds — Machine-checked Lean 4 soundness proofs for
  symbolic bounds-check elimination (`crates/zed-codegen/src/proof_opts_bce.rs`):
  * Monotone induction variable `i` starting at `0` with guard `i + stride ≤ len`
    guaranteeing `0 ≤ i + k < len` for all lanes `0 ≤ k < stride`,
  * Reverse cursor loop (`cur` decrementing from `len` while `cur ≥ width`)
    guaranteeing `[cur - width, cur) ⊆ [0, len)` and strict termination,
  * Soundness of executable forward and reverse symbolic BCE guards,
  * Fail-closed negative controls rejecting signed 64-bit wrap-around
    (`lo + stride` overflow), negative index lower bounds, unguarded tail
    accesses beyond `len - stride`, and reverse cursor underflow.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.SymBceBounds

/-- Signed 64-bit integer bounds. -/
def I64_MIN : Int := -(2 ^ 63)
def I64_MAX : Int := 2 ^ 63 - 1
def I64_MOD : Int := 2 ^ 64

/-- Two's-complement 64-bit wrapping signed addition. -/
def i64AddWrap (a b : Int) : Int :=
  let s := (a + b) % I64_MOD
  if s ≥ 2 ^ 63 then s - I64_MOD else s

/-- Non-overflow predicate for signed 64-bit addition `a + b`. -/
def noSignedOverflow (a b : Int) : Prop :=
  I64_MIN ≤ a + b ∧ a + b ≤ I64_MAX

/-- Forward stride lane bounds: `0 ≤ i ∧ i + stride ≤ len ∧ 0 ≤ k < stride → 0 ≤ i + k < len`. -/
theorem fwd_stride_bounds (i stride len k : Int)
    (hi : 0 ≤ i) (hguard : i + stride ≤ len) (hk0 : 0 ≤ k) (hk : k < stride) :
    0 ≤ i + k ∧ i + k < len := by
  omega
/--
info: 'ZedVerify.SymBceBounds.fwd_stride_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.fwd_stride_bounds

/-- Monotone induction step starting from `0` by non-negative `stride` preserves `0 ≤ i`. -/
theorem fwd_iv_step_preserves_nonneg (i stride : Int)
    (hi : 0 ≤ i) (hstride : 0 ≤ stride) :
    0 ≤ i + stride := by
  omega
/--
info: 'ZedVerify.SymBceBounds.fwd_iv_step_preserves_nonneg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.fwd_iv_step_preserves_nonneg

/-- After `iter` forward steps of `stride`, every lane `k < stride` stays in `[0, len)`. -/
theorem fwd_iv_kth_iter_in_bounds (iter stride len k : Nat)
    (hguard : iter * stride + stride ≤ len) (hk : k < stride) :
    iter * stride + k < len := by
  omega
/--
info: 'ZedVerify.SymBceBounds.fwd_iv_kth_iter_in_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.fwd_iv_kth_iter_in_bounds

/-- Forward subinterval containment: `[i, i + stride) ⊆ [0, len)`. -/
theorem fwd_slice_bounds (i stride len idx : Int)
    (hi : 0 ≤ i) (hguard : i + stride ≤ len)
    (hlo : i ≤ idx) (hhi : idx < i + stride) :
    0 ≤ idx ∧ idx < len := by
  omega
/--
info: 'ZedVerify.SymBceBounds.fwd_slice_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.fwd_slice_bounds

/-- 2D / nested stride flattening: `i < rows ∧ k < stride → i * stride + k < rows * stride`. -/
theorem nested_stride_index_in_bounds (i rows k stride : Nat)
    (hi : i < rows) (hk : k < stride) :
    i * stride + k < rows * stride := by
  have hmul : (i + 1) * stride ≤ rows * stride := Nat.mul_le_mul_right stride hi
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega
/--
info: 'ZedVerify.SymBceBounds.nested_stride_index_in_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.nested_stride_index_in_bounds

/-- Reverse cursor loop: `cur ≤ len ∧ width ≤ cur → [cur - width, cur) ⊆ [0, len)`. -/
theorem rev_cursor_bounds (cur width len idx : Int)
    (hcur : cur ≤ len) (hguard : width ≤ cur)
    (hlo : cur - width ≤ idx) (hhi : idx < cur) :
    0 ≤ idx ∧ idx < len := by
  omega
/--
info: 'ZedVerify.SymBceBounds.rev_cursor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.rev_cursor_bounds

/-- Reverse cursor decrement preserves `0 ≤ cur' ≤ len` and strictly decreases `cur' < cur`. -/
theorem rev_cursor_step_inv (cur width len : Int)
    (hcur : cur ≤ len) (hguard : width ≤ cur) (hw : 0 < width) :
    0 ≤ cur - width ∧ cur - width ≤ len ∧ cur - width < cur := by
  omega
/--
info: 'ZedVerify.SymBceBounds.rev_cursor_step_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.rev_cursor_step_inv

/-- Reverse cursor descending lane `cur - 1 - k` for `0 ≤ k < width` is in `[0, len)`. -/
theorem rev_cursor_desc_lane (cur width len k : Int)
    (hcur : cur ≤ len) (hguard : width ≤ cur) (hk0 : 0 ≤ k) (hk : k < width) :
    0 ≤ cur - 1 - k ∧ cur - 1 - k < len := by
  omega
/--
info: 'ZedVerify.SymBceBounds.rev_cursor_desc_lane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.rev_cursor_desc_lane

/-- Executable forward symbolic BCE guard matching `proof_opts_bce.rs`. -/
def symBceForwardCheck (i stride len k : Int) : Bool :=
  decide (0 ≤ i ∧ 0 < stride ∧ i ≤ I64_MAX - stride ∧ i + stride ≤ len ∧ 0 ≤ k ∧ k < stride)

/-- Executable reverse cursor symbolic BCE guard. -/
def symBceReverseCheck (cur width len k : Int) : Bool :=
  decide (0 < width ∧ width ≤ cur ∧ cur ≤ len ∧ 0 ≤ k ∧ k < width)

/-- Soundness of `symBceForwardCheck`: no signed wrap-around and exact `[0, len)` bounds. -/
theorem bce_safe_guard_sound (i stride len k : Int)
    (hcheck : symBceForwardCheck i stride len k = true) :
    noSignedOverflow i stride ∧
    i64AddWrap i stride = i + stride ∧
    0 ≤ i + k ∧ i + k < len := by
  unfold symBceForwardCheck at hcheck
  simp only [decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨hi, hst, hnowrap, hle, hk0, hk⟩
  refine ⟨?_, ?_, by omega, by omega⟩
  · unfold noSignedOverflow I64_MIN I64_MAX at *
    omega
  · unfold i64AddWrap I64_MOD I64_MAX at *
    dsimp only
    have hlo : 0 ≤ i + stride := by omega
    have hmod : (i + stride) % (2 ^ 64 : Int) = i + stride :=
      Int.emod_eq_of_lt hlo (by omega)
    rw [hmod]
    split <;> omega
/--
info: 'ZedVerify.SymBceBounds.bce_safe_guard_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.bce_safe_guard_sound

/-- Soundness of `symBceReverseCheck`: `cur - width + k ∈ [0, len)` without underflow. -/
theorem bce_rev_guard_sound (cur width len k : Int)
    (hcheck : symBceReverseCheck cur width len k = true) :
    0 ≤ cur - width + k ∧ cur - width + k < len := by
  unfold symBceReverseCheck at hcheck
  simp only [decide_eq_true_eq] at hcheck
  omega
/--
info: 'ZedVerify.SymBceBounds.bce_rev_guard_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.bce_rev_guard_sound

/-- Negative control: signed 64-bit `lo + stride` wrap-around passes naive `wrap ≤ len`
    while `lo` is out of bounds; `symBceForwardCheck` rejects it fail-closed. -/
theorem neg_ctrl_signed_wrap_overflow :
    let lo : Int := I64_MAX - 1
    let stride : Int := 4
    let len : Int := 16
    i64AddWrap lo stride ≤ len ∧
    ¬ (lo < len) ∧
    symBceForwardCheck lo stride len 0 = false := by
  decide
/--
info: 'ZedVerify.SymBceBounds.neg_ctrl_signed_wrap_overflow' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.neg_ctrl_signed_wrap_overflow

/-- Negative control: negative lower bound `i = -1` satisfies `i + stride ≤ len`
    yet `i + 0 < 0`; `symBceForwardCheck` rejects it fail-closed. -/
theorem neg_ctrl_negative_lower_bound :
    let i : Int := -1
    let stride : Int := 4
    let len : Int := 10
    i + stride ≤ len ∧
    ¬ (0 ≤ i + 0) ∧
    symBceForwardCheck i stride len 0 = false := by
  decide
/--
info: 'ZedVerify.SymBceBounds.neg_ctrl_negative_lower_bound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.neg_ctrl_negative_lower_bound

/-- Negative control: unguarded tail access at `i = len - stride + 1` reaches `len` OOB;
    `symBceForwardCheck` rejects it fail-closed. -/
theorem neg_ctrl_unguarded_tail_oob :
    let stride : Int := 4
    let len : Int := 10
    let i : Int := len - stride + 1
    let k : Int := stride - 1
    i < len ∧
    ¬ (i + k < len) ∧
    symBceForwardCheck i stride len k = false := by
  decide
/--
info: 'ZedVerify.SymBceBounds.neg_ctrl_unguarded_tail_oob' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.neg_ctrl_unguarded_tail_oob

/-- Negative control: reverse cursor with `cur < width` underflows below `0`;
    `symBceReverseCheck` rejects it fail-closed. -/
theorem neg_ctrl_rev_cursor_underflow :
    let cur : Int := 3
    let width : Int := 4
    let len : Int := 16
    cur ≤ len ∧
    ¬ (0 ≤ cur - width) ∧
    symBceReverseCheck cur width len 0 = false := by
  decide
/--
info: 'ZedVerify.SymBceBounds.neg_ctrl_rev_cursor_underflow' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SymBceBounds.neg_ctrl_rev_cursor_underflow

end ZedVerify.SymBceBounds
