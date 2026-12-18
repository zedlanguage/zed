/-
  Wave 16 (#181): Cross-Representation `RcOp::TryReuse` Soundness Guard.
  Matches `crates/zed-codegen/src/proof_opts.rs` (`ValRepr` + `reuse_from` invalidation).
  Proves `TryReuse` is sound iff source and destination share identical heap `ValRepr`
  AND identical niche sentinel, preventing P0 cross-repr UAF / mis-tag.
-/

namespace ZedVerify.CrossReprTryReuseSound

/-- Mirrors `ValRepr` in `crates/zed-codegen/src/proof_opts.rs`. -/
inductive ValRepr where
  | boxedWord
  | nichedPtr (sentinel : Nat)
  | unboxedI64
  | unboxedF64
  | unboxedBool
  | unboxedPair
  deriving Repr, DecidableEq

/-- Heap-backed pointer representations eligible for in-place `TryReuse`. -/
def isHeapPtrRepr : ValRepr → Bool
  | .boxedWord => true
  | .nichedPtr _ => true
  | _ => false

/-- Mirrors the `#181` guard in `analyze_module_opts` (`crates/zed-codegen/src/proof_opts.rs`). -/
def tryReuseAllowed (src dst : ValRepr) : Bool :=
  isHeapPtrRepr src && decide (src = dst)

/-- Encoded runtime word under `ValRepr`: `isNone` produces the niche sentinel for `nichedPtr`. -/
def encodeWord (r : ValRepr) (ptrAddr : Nat) (isNone : Bool) : Option Nat :=
  match r with
  | .boxedWord => some (ptrAddr * 2 + 1)
  | .nichedPtr s => if isNone then some s else some (ptrAddr * 2 + 2)
  | _ => none

/-- Decodes whether a word represents the niche `None` sentinel for `r`. -/
def isNicheNone (r : ValRepr) (w : Nat) : Bool :=
  match r with
  | .nichedPtr s => decide (w = s)
  | _ => false

/-- Post-invalidation RC action for `from` when a candidate `TryReuse` is checked. -/
inductive ReusePlan where
  | reuseInPlace (repr : ValRepr)
  | decRcAndAlloc
  deriving Repr, DecidableEq

/-- Mirrors `proof_opts.rs`: invalid cross-repr reuse clears `reuse_from` so `dec_rc(from)` runs. -/
def planTryReuse (src dst : ValRepr) : ReusePlan :=
  if tryReuseAllowed src dst then .reuseInPlace src else .decRcAndAlloc

/-- Core iff: `TryReuse` is allowed iff `src` is a heap pointer repr AND `src = dst`. -/
theorem try_reuse_iff_same_heap_repr (src dst : ValRepr) :
    tryReuseAllowed src dst = true ↔ (isHeapPtrRepr src = true ∧ src = dst) := by
  unfold tryReuseAllowed
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Destination of an allowed `TryReuse` is necessarily also a heap pointer repr. -/
theorem try_reuse_dst_is_heap_ptr (src dst : ValRepr)
    (h : tryReuseAllowed src dst = true) :
    isHeapPtrRepr dst = true := by
  rw [try_reuse_iff_same_heap_repr] at h
  rcases h with ⟨hsrc, heq⟩
  rw [← heq]
  exact hsrc

/-- Identical niche sentinel requirement: `NichedPtr s1 -> NichedPtr s2` allowed iff `s1 = s2`. -/
theorem try_reuse_niched_iff_same_sentinel (s1 s2 : Nat) :
    tryReuseAllowed (.nichedPtr s1) (.nichedPtr s2) = true ↔ s1 = s2 := by
  rw [try_reuse_iff_same_heap_repr]
  simp [isHeapPtrRepr]

/-- `TryReuse` preserves word encoding identically across source and destination reprs. -/
theorem try_reuse_preserves_encoding (src dst : ValRepr) (addr : Nat) (isNone : Bool)
    (h : tryReuseAllowed src dst = true) :
    encodeWord src addr isNone = encodeWord dst addr isNone := by
  rw [try_reuse_iff_same_heap_repr] at h
  rw [h.2]

/-- `TryReuse` preserves niche `None` discrimination across source and destination reprs. -/
theorem try_reuse_preserves_niche_none (src dst : ValRepr) (w : Nat)
    (h : tryReuseAllowed src dst = true) :
    isNicheNone src w = isNicheNone dst w := by
  rw [try_reuse_iff_same_heap_repr] at h
  rw [h.2]

/-- Validated `BoxedWord -> BoxedWord` always encodes a valid non-none tagged pointer word. -/
theorem boxed_reuse_always_encoded (addr : Nat) (isNone : Bool) :
    tryReuseAllowed .boxedWord .boxedWord = true ∧
    encodeWord .boxedWord addr isNone = some (addr * 2 + 1) := by
  simp [tryReuseAllowed, isHeapPtrRepr, encodeWord]

/-- Validated `NichedPtr s -> NichedPtr s` preserves sentinel `s` as `None`. -/
theorem niched_reuse_preserves_sentinel (s addr : Nat) :
    tryReuseAllowed (.nichedPtr s) (.nichedPtr s) = true ∧
    encodeWord (.nichedPtr s) addr true = some s ∧
    isNicheNone (.nichedPtr s) s = true := by
  simp [tryReuseAllowed, isHeapPtrRepr, encodeWord, isNicheNone]

/-- When `TryReuse` is rejected, `planTryReuse` always emits `decRcAndAlloc` (no leak / UAF). -/
theorem rejected_reuse_emits_dec_rc (src dst : ValRepr)
    (h : tryReuseAllowed src dst = false) :
    planTryReuse src dst = .decRcAndAlloc := by
  unfold planTryReuse
  rw [h]
  rfl

/-- Negative control 1: `BoxedWord -> NichedPtr 0` is rejected (`#181` P0). -/
theorem neg_boxed_to_niched_rejected :
    tryReuseAllowed .boxedWord (.nichedPtr 0) = false := by
  rfl

/-- Negative control 2: `NichedPtr 0 -> NichedPtr 1` (sentinel mismatch) is rejected (`#181`). -/
theorem neg_niched_sentinel_mismatch_rejected :
    tryReuseAllowed (.nichedPtr 0) (.nichedPtr 1) = false := by
  rfl

/-- Negative control 3: unboxed scalar `UnboxedI64 -> UnboxedI64` cannot be heap-reused. -/
theorem neg_unboxed_i64_rejected :
    tryReuseAllowed .unboxedI64 .unboxedI64 = false := by
  rfl

/-- Negative control 4: concrete mis-tag witness if `NichedPtr 0` sentinel `0` is read as `1`. -/
theorem neg_cross_sentinel_mistag_witness :
    isNicheNone (.nichedPtr 0) 0 = true ∧ isNicheNone (.nichedPtr 1) 0 = false := by
  decide

/-- info: 'ZedVerify.CrossReprTryReuseSound.try_reuse_iff_same_heap_repr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.try_reuse_iff_same_heap_repr

/-- info: 'ZedVerify.CrossReprTryReuseSound.try_reuse_dst_is_heap_ptr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.try_reuse_dst_is_heap_ptr

/-- info: 'ZedVerify.CrossReprTryReuseSound.try_reuse_niched_iff_same_sentinel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.try_reuse_niched_iff_same_sentinel

/-- info: 'ZedVerify.CrossReprTryReuseSound.try_reuse_preserves_encoding' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.try_reuse_preserves_encoding

/-- info: 'ZedVerify.CrossReprTryReuseSound.try_reuse_preserves_niche_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.try_reuse_preserves_niche_none

/-- info: 'ZedVerify.CrossReprTryReuseSound.boxed_reuse_always_encoded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.boxed_reuse_always_encoded

/-- info: 'ZedVerify.CrossReprTryReuseSound.niched_reuse_preserves_sentinel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.niched_reuse_preserves_sentinel

/-- info: 'ZedVerify.CrossReprTryReuseSound.rejected_reuse_emits_dec_rc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.rejected_reuse_emits_dec_rc

/-- info: 'ZedVerify.CrossReprTryReuseSound.neg_boxed_to_niched_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.neg_boxed_to_niched_rejected

/-- info: 'ZedVerify.CrossReprTryReuseSound.neg_niched_sentinel_mismatch_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.neg_niched_sentinel_mismatch_rejected

/-- info: 'ZedVerify.CrossReprTryReuseSound.neg_unboxed_i64_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.neg_unboxed_i64_rejected

/-- info: 'ZedVerify.CrossReprTryReuseSound.neg_cross_sentinel_mistag_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CrossReprTryReuseSound.neg_cross_sentinel_mistag_witness

end ZedVerify.CrossReprTryReuseSound
