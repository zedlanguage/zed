/-
  Wave 19A (#183): Zero-Trust Soundness Proofs for Wave 2A-2 RT / Codegen / Opt Passes.
  Covers four `#183` subsystems with 32 theorems, 1:1 axiom guards, and 8 negative controls:
  1. `FlatSlab`/`FlatVec` unique-owner in-place reuse & 8-byte freelist alignment preservation
     (`crates/zed-rt/src/flat_slab.rs`, `crates/zed-rt/src/flat_vec.rs`).
  2. `StaticStrEq` word-level compare, length-guard equivalence & elision guards
     (`crates/zed-codegen/src/ssa_str_eq_static.rs`, `crates/zed-codegen/src/rt_str_eq.rs`).
  3. `FoldPlanF32` exact superaccumulator algebra & Neumaier compensated reduction soundness
     (`crates/zed-opt/src/fold_plan_exact.rs`, `crates/zed-opt/src/fold_plan_f32.rs`).
  4. `SsaFlatMutHeaderLicm` preheader header-load invariant & undo-table preservation
     (`crates/zed-codegen/src/ssa_flat_header_licm.rs`, `ssa_flat_header_licm_ext.rs`).
-/

namespace ZedVerify.Wave2A2RtCodegenSound

/-! ## Section 1: FlatSlab / FlatVec Unique-Owner Reuse & Freelist Alignment -/

/-- `HEADER_SIZE` (24 bytes) and `BUCKET_COUNT` (64) from `crates/zed-rt/src/flat_slab.rs`. -/
def headerSize : Nat := 24
def bucketCount : Nat := 64

/-- Exact byte size for freelist bucket `b` (`cap = b + 1` trailing `u64` slots). -/
def sizeForBucket (b : Nat) : Nat := headerSize + (b + 1) * 8

/-- Mirrors `bucket_for_size` in `crates/zed-rt/src/flat_slab.rs`. -/
def bucketForSize (bytes : Nat) : Option Nat :=
  if bytes ≥ headerSize + 8 then
    if (bytes - (headerSize + 8)) % 8 = 0 ∧ (bytes - (headerSize + 8)) / 8 < bucketCount then
      some ((bytes - (headerSize + 8)) / 8)
    else none
  else none

/-- Mirrors `bucket_for_cap` / `try_recycle_flat_cap` in `crates/zed-rt/src/flat_slab.rs`. -/
def bucketForCap (cap : Nat) : Option Nat :=
  if 1 ≤ cap ∧ cap ≤ bucketCount then some (cap - 1) else none

/-- Mirrors `grown_cap` in `crates/zed-rt/src/flat_vec.rs`. -/
def grownCap (len : Nat) : Nat := max 4 (max (len * 2) (len + 1))

/-- Mutation dispatch decision for `FlatVec` set/push under Perceus refcount `rc`. -/
inductive FlatAction where
  | inPlace
  | cowClone
  deriving Repr, DecidableEq

/-- `FlatVec::set` mutates in place iff uniquely owned (`rc = 1`) and in-bounds (`idx < cap`). -/
def flatSetAction (rc idx cap : Nat) : FlatAction :=
  if rc = 1 ∧ idx < cap then .inPlace else .cowClone

/-- `FlatVec::push` mutates in place iff uniquely owned (`rc = 1`) and `len < cap`. -/
def flatPushAction (rc len cap : Nat) : FlatAction :=
  if rc = 1 ∧ len < cap then .inPlace else .cowClone

theorem bucket_for_size_roundtrip (b : Nat) (hb : b < bucketCount) :
    bucketForSize (sizeForBucket b) = some b := by
  unfold bucketForSize sizeForBucket headerSize bucketCount at *
  have hge : 24 + (b + 1) * 8 ≥ 24 + 8 := by omega
  simp only [hge, ↓reduceIte]
  have hd : 24 + (b + 1) * 8 - (24 + 8) = b * 8 := by omega
  simp only [hd, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega : 0 < 8), hb, and_self,
    ↓reduceIte]

theorem bucket_for_size_aligned_8 (bytes b : Nat) (h : bucketForSize bytes = some b) :
    bytes % 8 = 0 ∧ bytes = sizeForBucket b := by
  unfold bucketForSize sizeForBucket headerSize bucketCount at *
  refine Decidable.byCases (p := bytes ≥ 24 + 8) (fun h1 => ?_) (fun h1 => ?_)
  · rw [ite_eq_left h1] at h
    refine Decidable.byCases
      (p := (bytes - (24 + 8)) % 8 = 0 ∧ (bytes - (24 + 8)) / 8 < 64)
      (fun h2 => ?_) (fun h2 => ?_)
    · rw [ite_eq_left h2] at h
      injection h with hb
      rcases h2 with ⟨hmod, _⟩
      have hdm := Nat.div_add_mod (bytes - (24 + 8)) 8
      rw [hb, hmod] at hdm
      have hbytes : bytes = 24 + (b + 1) * 8 := by omega
      refine ⟨?_, hbytes⟩
      rw [hbytes]
      have h8 : 24 + (b + 1) * 8 = (3 + (b + 1)) * 8 := by omega
      rw [h8, Nat.mul_mod_left]
    · rw [ite_eq_right h2] at h
      contradiction
  · rw [ite_eq_right h1] at h
    contradiction

theorem bucket_for_cap_matches_size (cap b : Nat) (h : bucketForCap cap = some b) :
    bucketForSize (headerSize + cap * 8) = some b := by
  unfold bucketForCap bucketCount at h
  split at h
  · injection h with hb
    have hlt : b < bucketCount := by unfold bucketCount; omega
    have heq : headerSize + cap * 8 = sizeForBucket b := by
      unfold sizeForBucket headerSize; omega
    rw [heq]
    exact bucket_for_size_roundtrip b hlt
  · contradiction

theorem grown_cap_ge_four_and_succ (len : Nat) :
    grownCap len ≥ 4 ∧ grownCap len ≥ len + 1 := by
  unfold grownCap
  exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩

theorem flat_set_unique_in_place_iff (rc idx cap : Nat) :
    flatSetAction rc idx cap = .inPlace ↔ (rc = 1 ∧ idx < cap) := by
  unfold flatSetAction
  split <;> simp_all

theorem flat_push_unique_in_place_iff (rc len cap : Nat) :
    flatPushAction rc len cap = .inPlace ↔ (rc = 1 ∧ len < cap) := by
  unfold flatPushAction
  split <;> simp_all

/-- Negative control: unaligned byte size `35` is rejected from `FlatSlab` freelist. -/
theorem neg_unaligned_size_rejected : bucketForSize 35 = none := by decide

/-- Negative control: shared ownership (`rc = 2`) forces CoW clone on both set and push. -/
theorem neg_shared_rc2_forces_cow :
    flatSetAction 2 0 8 = .cowClone ∧ flatPushAction 2 3 8 = .cowClone := by decide

/-! ## Section 2: StaticStrEq Word-Level Compare & Length-Guard Equivalence -/

/-- Runtime `Word` string representations mirrored from `crates/zed-codegen/src/rt_str_eq.rs`. -/
inductive StrWord where
  | smallStr (bytes : List Nat)
  | ropeLeaf (bytes : List Nat)
  | ropeConcat (chunks : List (List Nat))
  | nonStr (tag : Nat)
  deriving Repr, DecidableEq

/-- Semantic UTF-8 byte sequence of a `StrWord` (`none` for non-string values). -/
def wordBytes : StrWord → Option (List Nat)
  | .smallStr bs => some bs
  | .ropeLeaf bs => some bs
  | .ropeConcat cs => some cs.flatten
  | .nonStr _ => none

/-- Reference `zed_kernel::eval_prim_eq_ne` semantics against a static literal `lit`. -/
def refStrEq (w : StrWord) (lit : List Nat) : Bool :=
  match wordBytes w with
  | some bs => decide (bs = lit)
  | none => false

/-- Length-guarded fast comparison mirroring `zed_jit_str_eq_static`. -/
def staticStrEqFast (w : StrWord) (lit : List Nat) : Bool :=
  match w with
  | .smallStr bs => decide (bs.length = lit.length) && decide (bs = lit)
  | .ropeLeaf bs => decide (bs.length = lit.length) && decide (bs = lit)
  | .ropeConcat cs => decide (cs.flatten.length = lit.length) && decide (cs.flatten = lit)
  | .nonStr _ => false

/-- Mirrors `StaticStrEqPlan::build` elision eligibility in `ssa_str_eq_static.rs`. -/
def strElideAllowed (optOn cryptosafe atomic escapes nonEqUse : Bool) : Bool :=
  optOn && !cryptosafe && !atomic && !escapes && !nonEqUse

theorem static_str_eq_equiv_ref (w : StrWord) (lit : List Nat) :
    staticStrEqFast w lit = refStrEq w lit := by
  cases w with
  | smallStr bs =>
    unfold staticStrEqFast refStrEq wordBytes
    by_cases h : bs = lit <;> simp [h]
  | ropeLeaf bs =>
    unfold staticStrEqFast refStrEq wordBytes
    by_cases h : bs = lit <;> simp [h]
  | ropeConcat cs =>
    unfold staticStrEqFast refStrEq wordBytes
    by_cases h : cs.flatten = lit <;> simp [h]
  | nonStr t =>
    rfl

theorem static_str_eq_len_mismatch_false (bs lit : List Nat) (hne : bs.length ≠ lit.length) :
    staticStrEqFast (.ropeLeaf bs) lit = false := by
  unfold staticStrEqFast
  simp [hne]

theorem static_str_eq_non_str_false (t : Nat) (lit : List Nat) :
    staticStrEqFast (.nonStr t) lit = false := rfl

theorem static_str_eq_ne_complement (w : StrWord) (lit : List Nat) :
    (!staticStrEqFast w lit) = (!refStrEq w lit) := by
  rw [static_str_eq_equiv_ref]

theorem static_str_eq_small_reflexive (bs : List Nat) :
    staticStrEqFast (.smallStr bs) bs = true := by
  unfold staticStrEqFast
  simp

theorem str_elide_iff_safe (optOn cs at_ esc nonEq : Bool) :
    strElideAllowed optOn cs at_ esc nonEq = true ↔
      (optOn = true ∧ cs = false ∧ at_ = false ∧ esc = false ∧ nonEq = false) := by
  unfold strElideAllowed
  cases optOn <;> cases cs <;> cases at_ <;> cases esc <;> cases nonEq <;> simp

/-- Negative control: `@cryptosafe` disables static string elision. -/
theorem neg_cryptosafe_elide_rejected :
    strElideAllowed true true false false false = false := rfl

/-- Negative control: atomic-shared or escaping literals cannot be elided. -/
theorem neg_atomic_or_escape_rejected :
    strElideAllowed true false true false false = false ∧
    strElideAllowed true false false true false = false := by decide

/-! ## Section 3: FoldPlanF32 Exact Superaccumulator & Neumaier Compensated Soundness -/

/-- Exact associative `f32`/`f64` superaccumulator state (`crates/zed-opt/src/fold_plan_exact.rs`). -/
inductive ExactAcc where
  | empty
  | finite (sum : Int) (sawPosOrNz : Bool)
  | posInf
  | negInf
  | nan
  deriving Repr, DecidableEq

/-- Exact associative and commutative merge mirroring `ExactF64Accumulator::merge`. -/
def exactMerge : ExactAcc → ExactAcc → ExactAcc
  | .empty, b => b
  | a, .empty => a
  | .nan, _ => .nan
  | _, .nan => .nan
  | .posInf, .negInf => .nan
  | .negInf, .posInf => .nan
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .finite s1 p1, .finite s2 p2 => .finite (s1 + s2) (p1 || p2)

/-- Neumaier compensated pair `(sum, comp)` with exact real/integer invariant `sum + comp`. -/
def nVal (s : Int × Int) : Int := s.1 + s.2

/-- Neumaier update capturing rounding residual `err` into the compensation channel. -/
def neumaierStep (s : Int × Int) (x err : Int) : Int × Int :=
  (s.1 + x - err, s.2 + err)

theorem exact_merge_empty_left (a : ExactAcc) : exactMerge .empty a = a := by
  cases a <;> rfl

theorem exact_merge_empty_right (a : ExactAcc) : exactMerge a .empty = a := by
  cases a <;> rfl

theorem exact_merge_comm (a b : ExactAcc) : exactMerge a b = exactMerge b a := by
  cases a <;> cases b <;> simp [exactMerge, Int.add_comm, Bool.or_comm]

theorem exact_merge_assoc (a b c : ExactAcc) :
    exactMerge (exactMerge a b) c = exactMerge a (exactMerge b c) := by
  cases a <;> cases b <;> cases c <;> simp [exactMerge, Int.add_assoc, Bool.or_assoc]

theorem exact_merge_nan_absorbing (a : ExactAcc) :
    exactMerge .nan a = .nan ∧ exactMerge a .nan = .nan := by
  cases a <;> simp [exactMerge]

theorem neumaier_step_exact_sum (s : Int × Int) (x err : Int) :
    nVal (neumaierStep s x err) = nVal s + x := by
  unfold nVal neumaierStep
  omega

/-- Negative control: `+∞ + (-∞)` produces canonical `NaN`, never finite `0`. -/
theorem neg_inf_cancellation_is_nan :
    exactMerge .posInf .negInf = .nan ∧ exactMerge .negInf .posInf = .nan := by decide

/-- Negative control: uncompensated sum drops any nonzero rounding residual `err`. -/
theorem neg_uncomp_loses_residual (s x err : Int) (herr : err ≠ 0) :
    s + x - err ≠ s + x := by omega

/-! ## Section 4: SsaFlatMutHeaderLicm Preheader Invariant Preservation -/

/-- Object tag classification for preheader header hoisting (`ssa_flat_header_licm_ext.rs`). -/
inductive ObjTagKind where
  | flatI64
  | flatF64
  | other (code : Nat)
  deriving Repr, DecidableEq

/-- `is_flat` guard: `obj_tag ∈ {FlatI64, FlatF64}`. -/
def isFlatTag : ObjTagKind → Bool
  | .flatI64 => true
  | .flatF64 => true
  | .other _ => false

/-- Encoded runtime tag code (`1 = FlatI64`, `2 = FlatF64`, `0` otherwise). -/
def tagCode : ObjTagKind → Nat
  | .flatI64 => 1
  | .flatF64 => 2
  | .other _ => 0

/-- Heap header snapshot `(isHeapPtr, tag, len)` observed at preheader or loop body. -/
structure HeapHeader where
  isHeapPtr : Bool
  tag : ObjTagKind
  len : Nat
  deriving Repr, DecidableEq

/-- Mirrors `emit_preheader_flat_header` in `crates/zed-codegen/src/ssa_flat_header_licm_ext.rs`. -/
def preheaderHoist (h : HeapHeader) : Nat × Nat :=
  if h.isHeapPtr && isFlatTag h.tag then (tagCode h.tag, h.len) else (0, 0)

/-- Mirrors loop-invariance eligibility: invariant carried or captured, and never mutated in loop. -/
def licmEligible (carriedInv outerCap mutatedInLoop : Bool) : Bool :=
  (carriedInv || outerCap) && !mutatedInLoop

/-- Single-key functional map update + restore mirroring `HoistedFlatTable::insert`/`restore`. -/
def tblUpdate (t : Nat → Option (Nat × Nat)) (k : Nat) (v : Option (Nat × Nat)) :
    Nat → Option (Nat × Nat) :=
  fun x => if x = k then v else t x

theorem preheader_hoist_flat_exact (h : HeapHeader)
    (hp : h.isHeapPtr = true) (hf : isFlatTag h.tag = true) :
    preheaderHoist h = (tagCode h.tag, h.len) := by
  unfold preheaderHoist
  simp [hp, hf]

theorem preheader_hoist_non_heap_zero (h : HeapHeader) (hp : h.isHeapPtr = false) :
    preheaderHoist h = (0, 0) := by
  unfold preheaderHoist
  simp [hp]

theorem preheader_hoist_non_flat_zero (h : HeapHeader) (hf : isFlatTag h.tag = false) :
    preheaderHoist h = (0, 0) := by
  unfold preheaderHoist
  simp [hf]

theorem licm_preserves_header_iters (step : HeapHeader → HeapHeader)
    (h0 : HeapHeader) (hInv : ∀ h, step h = h) (k : Nat) :
    preheaderHoist (Nat.repeat step k h0) = preheaderHoist h0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.repeat, hInv]
    exact ih

theorem licm_eligible_iff_readonly (ci oc mutated : Bool) :
    licmEligible ci oc mutated = true ↔ ((ci = true ∨ oc = true) ∧ mutated = false) := by
  unfold licmEligible
  cases ci <;> cases oc <;> cases mutated <;> simp

theorem table_undo_single_restores (t : Nat → Option (Nat × Nat))
    (cp : Nat) (hdr : Nat × Nat) (x : Nat) :
    tblUpdate (tblUpdate t cp (some hdr)) cp (t cp) x = t x := by
  unfold tblUpdate
  by_cases h : x = cp <;> simp [h]

/-- Negative control: mutated array is never eligible for preheader header hoisting. -/
theorem neg_mutated_array_rejected :
    licmEligible true false true = false ∧ licmEligible false true true = false := by decide

/-- Negative control: a push step increments `len`, invalidating a stale preheader length. -/
theorem neg_push_breaks_hoisted_len :
    let h0 : HeapHeader := { isHeapPtr := true, tag := .flatI64, len := 4 }
    let h1 : HeapHeader := { h0 with len := h0.len + 1 }
    preheaderHoist h1 ≠ preheaderHoist h0 := by decide

/-! ## 1:1 Zero-Trust Axiom Guards (32 Theorems) -/

/--
info: 'ZedVerify.Wave2A2RtCodegenSound.bucket_for_size_roundtrip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.bucket_for_size_roundtrip

/--
info: 'ZedVerify.Wave2A2RtCodegenSound.bucket_for_size_aligned_8' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.bucket_for_size_aligned_8

/--
info: 'ZedVerify.Wave2A2RtCodegenSound.bucket_for_cap_matches_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.bucket_for_cap_matches_size

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.grown_cap_ge_four_and_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.grown_cap_ge_four_and_succ

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.flat_set_unique_in_place_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.flat_set_unique_in_place_iff

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.flat_push_unique_in_place_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.flat_push_unique_in_place_iff

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.neg_unaligned_size_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.neg_unaligned_size_rejected

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.neg_shared_rc2_forces_cow' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.neg_shared_rc2_forces_cow

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.static_str_eq_equiv_ref' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.static_str_eq_equiv_ref

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.static_str_eq_len_mismatch_false' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.static_str_eq_len_mismatch_false

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.static_str_eq_non_str_false' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.static_str_eq_non_str_false

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.static_str_eq_ne_complement' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.static_str_eq_ne_complement

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.static_str_eq_small_reflexive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.static_str_eq_small_reflexive

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.str_elide_iff_safe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.str_elide_iff_safe

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.neg_cryptosafe_elide_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.neg_cryptosafe_elide_rejected

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.neg_atomic_or_escape_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.neg_atomic_or_escape_rejected

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.exact_merge_empty_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.exact_merge_empty_left

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.exact_merge_empty_right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.exact_merge_empty_right

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.exact_merge_comm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.exact_merge_comm

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.exact_merge_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.exact_merge_assoc

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.exact_merge_nan_absorbing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.exact_merge_nan_absorbing

/--
info: 'ZedVerify.Wave2A2RtCodegenSound.neumaier_step_exact_sum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.neumaier_step_exact_sum

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.neg_inf_cancellation_is_nan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.neg_inf_cancellation_is_nan

/--
info: 'ZedVerify.Wave2A2RtCodegenSound.neg_uncomp_loses_residual' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.neg_uncomp_loses_residual

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.preheader_hoist_flat_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.preheader_hoist_flat_exact

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.preheader_hoist_non_heap_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.preheader_hoist_non_heap_zero

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.preheader_hoist_non_flat_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.preheader_hoist_non_flat_zero

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.licm_preserves_header_iters' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.licm_preserves_header_iters

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.licm_eligible_iff_readonly' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.licm_eligible_iff_readonly

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.table_undo_single_restores' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.table_undo_single_restores

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.neg_mutated_array_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.neg_mutated_array_rejected

/-- info: 'ZedVerify.Wave2A2RtCodegenSound.neg_push_breaks_hoisted_len' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Wave2A2RtCodegenSound.neg_push_breaks_hoisted_len

end ZedVerify.Wave2A2RtCodegenSound
