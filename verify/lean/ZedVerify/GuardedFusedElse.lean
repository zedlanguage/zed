/-
  ZedVerify.FusedElse — Machine-checked Lean 4 soundness proofs for
  Wave P2 guarded `FusedElse` lowering (`crates/zed-codegen/src/ssa_flat_else.rs`,
  `ssa_flat_else_prefix.rs`) and unique `BytesBuf` push/append capacity-growth
  invariants:
  * Exact equivalence between `ElseHandle(ArrayGet/BytesGet/StrByteAt, #outOfBounds -> fallback)`
    and branchless/direct guarded scalar loads (`guarded_fused_else_equiv_orig`,
    `guarded_fused_else_inbounds_exact`, `guarded_fused_else_oob_returns_fallback`),
  * Fail-closed negative-index and empty-buffer handling (`negative_index_fail_closed`,
    `guarded_fused_else_empty_buf_fallback`),
  * Guarded prefix eligibility isolation against pre-RC ops, share promotions,
    and heap post-RC drops (`prefix_rejects_pre_rc_or_promotion`),
  * Unique `BytesBuf` capacity growth (`nextCap`) and prefix/length preservation
    across `push` and `append` (`bytes_buf_push_preserves_prefix`,
    `bytes_buf_append_preserves_prefix`, `bytes_buf_append_inbounds_cap`).

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.FusedElse

/-- Fused `ElseHandle` tail primitive mirroring `ssa_flat_else::FusedKind`. -/
inductive FusedKind where
  | arrayGet
  | arraySet
  | bytesGet
  | strByteAt
  deriving Repr, DecidableEq

/-- Result of an indexed buffer/array load before `ElseHandle` dispatch. -/
inductive AccessRes (α : Type) where
  | ok (val : α)
  | outOfBounds
  deriving Repr, DecidableEq

/-- Original ZIR semantics of `ArrayGet` / `BytesGet` / `StrByteAt` on signed `Int` index. -/
def evalOrigGet (buf : List Int) (idx : Int) : AccessRes Int :=
  if h : 0 ≤ idx ∧ idx.toNat < buf.length then
    .ok buf[idx.toNat]
  else
    .outOfBounds

/-- Original ZIR semantics of `else #outOfBounds -> fallback`. -/
def evalElseHandle (res : AccessRes Int) (fallback : Int) : Int :=
  match res with
  | .ok v => v
  | .outOfBounds => fallback

/-- Wave P2 guarded `FusedElse` direct load / branchless select lowering. -/
def guardedFusedElseLoad (buf : List Int) (idx : Int) (fallback : Int) : Int :=
  if h : 0 ≤ idx ∧ idx.toNat < buf.length then
    buf[idx.toNat]
  else
    fallback

/-- **Main Guarded `FusedElse` Equivalence.** The direct guarded load produces the
    exact same integer result as `evalElseHandle (evalOrigGet buf idx) fallback`
    for all buffers `buf`, signed indices `idx`, and fallbacks `fallback`. -/
theorem guarded_fused_else_equiv_orig (buf : List Int) (idx fallback : Int) :
    guardedFusedElseLoad buf idx fallback = evalElseHandle (evalOrigGet buf idx) fallback := by
  unfold guardedFusedElseLoad evalOrigGet evalElseHandle
  split <;> rfl
/--
info: 'ZedVerify.FusedElse.guarded_fused_else_equiv_orig' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.guarded_fused_else_equiv_orig

/-- In-bounds exactness: when `0 <= idx` and `idx.toNat < buf.length`, the guarded
    fused load returns `buf[idx.toNat]`. -/
theorem guarded_fused_else_inbounds_exact (buf : List Int) (idx fallback : Int)
    (h0 : 0 ≤ idx) (hlt : idx.toNat < buf.length) :
    guardedFusedElseLoad buf idx fallback = buf[idx.toNat] := by
  unfold guardedFusedElseLoad
  simp [h0, hlt]
/--
info: 'ZedVerify.FusedElse.guarded_fused_else_inbounds_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.guarded_fused_else_inbounds_exact

/-- Out-of-bounds exactness: when `buf.length <= idx.toNat`, the guarded fused
    load returns `fallback`. -/
theorem guarded_fused_else_oob_returns_fallback (buf : List Int) (idx fallback : Int)
    (hoob : buf.length ≤ idx.toNat) :
    guardedFusedElseLoad buf idx fallback = fallback := by
  unfold guardedFusedElseLoad
  have hnot : ¬ (0 ≤ idx ∧ idx.toNat < buf.length) := fun h => Nat.not_lt.mpr hoob h.2
  simp [hnot]
/--
info: 'ZedVerify.FusedElse.guarded_fused_else_oob_returns_fallback' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.guarded_fused_else_oob_returns_fallback

/-- Negative-index fail-closed soundness: any signed `idx < 0` produces
    `.outOfBounds` in the original semantics and `fallback` in the fused lowering. -/
theorem negative_index_fail_closed (buf : List Int) (idx fallback : Int)
    (hneg : idx < 0) :
    evalOrigGet buf idx = .outOfBounds ∧ guardedFusedElseLoad buf idx fallback = fallback := by
  have hnot : ¬ (0 ≤ idx ∧ idx.toNat < buf.length) := by omega
  unfold evalOrigGet guardedFusedElseLoad
  simp [hnot]
/--
info: 'ZedVerify.FusedElse.negative_index_fail_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.negative_index_fail_closed

/-- Empty-buffer soundness: indexing an empty buffer always yields `fallback`. -/
theorem guarded_fused_else_empty_buf_fallback (idx fallback : Int) :
    guardedFusedElseLoad [] idx fallback = fallback := by
  unfold guardedFusedElseLoad
  simp
/--
info: 'ZedVerify.FusedElse.guarded_fused_else_empty_buf_fallback' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.guarded_fused_else_empty_buf_fallback

/-- Guarded prefix-node eligibility flags mirroring `is_prefix_node` in `ssa_flat_else.rs`. -/
structure PrefixNodeFlags where
  hasPreRc : Bool
  hasSharePromotion : Bool
  hasHeapPostDrop : Bool
  allReprsSupported : Bool
  deriving Repr, DecidableEq

/-- Eligibility predicate for a guarded `FusedElse` prefix node. -/
def prefixEligible (f : PrefixNodeFlags) : Bool :=
  !f.hasPreRc && !f.hasSharePromotion && !f.hasHeapPostDrop && f.allReprsSupported

/-- Guarded prefix isolation: any node with pre-RC ops, share promotions, or
    heap-owning post-RC drops is rejected fail-closed. -/
theorem prefix_rejects_pre_rc_or_promotion (f : PrefixNodeFlags)
    (hbad : f.hasPreRc = true ∨ f.hasSharePromotion = true ∨ f.hasHeapPostDrop = true) :
    prefixEligible f = false := by
  unfold prefixEligible
  rcases hbad with h | h | h <;> simp [h]
/--
info: 'ZedVerify.FusedElse.prefix_rejects_pre_rc_or_promotion' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.prefix_rejects_pre_rc_or_promotion

/-- Geometric capacity-growth policy for unique `BytesBuf` push/append. -/
def nextCap (cap needed : Nat) : Nat :=
  if needed ≤ cap then cap else Nat.max (2 * cap) needed

/-- Capacity growth always satisfies `needed <= nextCap cap needed`. -/
theorem nextCap_ge_needed (cap needed : Nat) : needed ≤ nextCap cap needed := by
  unfold nextCap
  split
  · assumption
  · exact Nat.le_max_right (2 * cap) needed
/--
info: 'ZedVerify.FusedElse.nextCap_ge_needed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.nextCap_ge_needed

/-- Capacity growth is monotonic: `cap <= nextCap cap needed`. -/
theorem nextCap_ge_cap (cap needed : Nat) : cap ≤ nextCap cap needed := by
  unfold nextCap
  split
  · exact Nat.le_refl cap
  · exact Nat.le_trans (by omega : cap ≤ 2 * cap) (Nat.le_max_left (2 * cap) needed)
/--
info: 'ZedVerify.FusedElse.nextCap_ge_cap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.nextCap_ge_cap

/-- Unique (`RC = 1`) byte buffer maintaining `data.length <= cap`. -/
structure BytesBuf where
  data : List UInt8
  cap : Nat
  len_le_cap : data.length ≤ cap
  deriving Repr

/-- Unique `BytesBuf` single-byte push preserving `len_le_cap`. -/
def BytesBuf.push (b : BytesBuf) (byte : UInt8) : BytesBuf :=
  { data := b.data ++ [byte]
    cap := nextCap b.cap (b.data.length + 1)
    len_le_cap := by
      rw [List.length_append, List.length_singleton]
      exact nextCap_ge_needed b.cap (b.data.length + 1) }

/-- Unique `BytesBuf` slice append preserving `len_le_cap`. -/
def BytesBuf.append (b : BytesBuf) (extra : List UInt8) : BytesBuf :=
  { data := b.data ++ extra
    cap := nextCap b.cap (b.data.length + extra.length)
    len_le_cap := by
      rw [List.length_append]
      exact nextCap_ge_needed b.cap (b.data.length + extra.length) }

/-- `BytesBuf.push` preserves every existing prefix byte and increments length by 1. -/
theorem bytes_buf_push_preserves_prefix (b : BytesBuf) (byte : UInt8) (i : Nat)
    (hi : i < b.data.length) :
    (b.push byte).data[i]? = b.data[i]? ∧ (b.push byte).data.length = b.data.length + 1 := by
  constructor
  · simp only [BytesBuf.push]
    exact List.getElem?_append_left hi
  · simp [BytesBuf.push]
/--
info: 'ZedVerify.FusedElse.bytes_buf_push_preserves_prefix' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.bytes_buf_push_preserves_prefix

/-- `BytesBuf.append` preserves every existing prefix byte at `i < b.data.length`
    and sets length to `b.data.length + extra.length`. -/
theorem bytes_buf_append_preserves_prefix (b : BytesBuf) (extra : List UInt8) (i : Nat)
    (hi : i < b.data.length) :
    (b.append extra).data[i]? = b.data[i]? ∧
      (b.append extra).data.length = b.data.length + extra.length := by
  constructor
  · simp only [BytesBuf.append]
    exact List.getElem?_append_left hi
  · simp [BytesBuf.append]
/--
info: 'ZedVerify.FusedElse.bytes_buf_append_preserves_prefix' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.bytes_buf_append_preserves_prefix

/-- `BytesBuf.append` maintains the capacity invariant and never shrinks capacity. -/
theorem bytes_buf_append_inbounds_cap (b : BytesBuf) (extra : List UInt8) :
    (b.append extra).data.length ≤ (b.append extra).cap ∧ b.cap ≤ (b.append extra).cap := by
  exact ⟨(b.append extra).len_le_cap, nextCap_ge_cap b.cap (b.data.length + extra.length)⟩
/--
info: 'ZedVerify.FusedElse.bytes_buf_append_inbounds_cap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.bytes_buf_append_inbounds_cap

/-- Concrete witness covering in-bounds load, OOB load, negative index `-1`,
    empty buffer, prefix rejection, and `BytesBuf` push/append growth. -/
def sampleBuf : BytesBuf := ⟨[10, 20], 2, by decide⟩

theorem guarded_fused_else_and_buf_witness :
    (guardedFusedElseLoad [11, 22, 33] 1 (-1) = 22) ∧
    (guardedFusedElseLoad [11, 22, 33] 3 (-1) = -1) ∧
    (guardedFusedElseLoad [11, 22, 33] (-1) 99 = 99) ∧
    (guardedFusedElseLoad [] 0 42 = 42) ∧
    (prefixEligible ⟨true, false, false, true⟩ = false) ∧
    ((sampleBuf.push 30).cap = 4) ∧
    ((sampleBuf.append [30, 40, 50]).cap = 5) ∧
    ((sampleBuf.append [30, 40, 50]).data.length = 5) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
/--
info: 'ZedVerify.FusedElse.guarded_fused_else_and_buf_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FusedElse.guarded_fused_else_and_buf_witness

end ZedVerify.FusedElse
