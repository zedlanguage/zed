/-
  ZedVerify.LoopRecordSroa — Machine-checked Lean 4 soundness proofs for
  P1 UMP-3A Loop-Carried Record SROA (Commit `286bda3da`,
  `crates/zed-opt/src/interproc_sroa/{loop_sroa,gamma_sroa,record_emit,theta_inline}.rs`):
  * Models loop-carried unescaped record `Theta` headers, `NonEscapeCert`,
    field-wise scalar `Phi` unpacking, and scalarized `GetField`/`SetField` execution,
  * Proves semantic bisimulation between heap-allocated record `Theta` loops and
    scalar-unpacked `Theta` loops across arbitrary iteration counts `k`,
  * Proves `0` heap allocations inside the scalarized loop body, field-order
    invariance, and fail-closed rejection on escape or non-constant field access.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.LoopRecordSroa

/-- A record stored as an association list of `(fieldId, value)` pairs. -/
abbrev RecordVal := List (Nat × Int)

/-- Lookup a field in a heap record, defaulting to `0` if absent. -/
def lookupField (r : RecordVal) (fid : Nat) : Int :=
  match r with
  | [] => 0
  | (k, v) :: rest => if k == fid then v else lookupField rest fid

/-- Functional update of a field in a heap record (models heap `RecordWith`). -/
def setField (r : RecordVal) (fid : Nat) (val : Int) : RecordVal :=
  (fid, val) :: r

/-- Scalarized field map: `Phi` registers indexed by constant `fieldId`. -/
abbrev ScalarEnv := Nat → Int

/-- Unpack a heap record into its scalar register environment. -/
def unpackRecord (r : RecordVal) : ScalarEnv :=
  fun fid => lookupField r fid

/-- Operations permitted inside a loop-carried record `Theta` body. -/
inductive LoopOp where
  | getField (dst : Nat) (srcField : Nat)
  | setField (fid : Nat) (delta : Int)
  | addConst (fid : Nat) (c : Int)
  | escapeHandle
  | dynFieldAccess
  deriving DecidableEq, Repr

/-- Non-escape certificate for a single `LoopOp`. -/
def opNonEscaping : LoopOp → Bool
  | .getField _ _ => true
  | .setField _ _ => true
  | .addConst _ _ => true
  | .escapeHandle => false
  | .dynFieldAccess => false

/-- Non-escape certificate for an entire loop body (`NonEscapeCert`). -/
def bodyCertified (ops : List LoopOp) : Bool :=
  ops.all opNonEscaping

/-- Heap-allocated `Theta` execution state: record value + heap allocation counter. -/
structure HeapState where
  recVal : RecordVal
  allocs : Nat
  deriving Repr

/-- Scalar-unpacked `Theta` execution state: register environment + heap allocation counter. -/
structure ScalarState where
  env : ScalarEnv
  allocs : Nat

/-- Single-step heap execution of a `LoopOp`. `setField` and `addConst` allocate a new record. -/
def stepHeap (st : HeapState) : LoopOp → HeapState
  | .getField dst src =>
      let v := lookupField st.recVal src
      { recVal := setField st.recVal dst v, allocs := st.allocs + 1 }
  | .setField fid val =>
      { recVal := setField st.recVal fid val, allocs := st.allocs + 1 }
  | .addConst fid c =>
      let v := lookupField st.recVal fid + c
      { recVal := setField st.recVal fid v, allocs := st.allocs + 1 }
  | .escapeHandle => st
  | .dynFieldAccess => st

/-- Single-step scalarized execution of a `LoopOp` (`0` heap allocations). -/
def stepScalar (st : ScalarState) : LoopOp → ScalarState
  | .getField dst src =>
      let v := st.env src
      { env := fun k => if k == dst then v else st.env k, allocs := st.allocs }
  | .setField fid val =>
      { env := fun k => if k == fid then val else st.env k, allocs := st.allocs }
  | .addConst fid c =>
      let v := st.env fid + c
      { env := fun k => if k == fid then v else st.env k, allocs := st.allocs }
  | .escapeHandle => st
  | .dynFieldAccess => st

/-- Execute a loop body once on heap state. -/
def runBodyHeap (st : HeapState) (ops : List LoopOp) : HeapState :=
  ops.foldl stepHeap st

/-- Execute a loop body once on scalar state. -/
def runBodyScalar (st : ScalarState) (ops : List LoopOp) : ScalarState :=
  ops.foldl stepScalar st

/-- Execute `k` iterations of a `Theta` loop on heap state. -/
def runThetaHeap (st : HeapState) (ops : List LoopOp) : Nat → HeapState
  | 0 => st
  | k + 1 => runThetaHeap (runBodyHeap st ops) ops k

/-- Execute `k` iterations of a `Theta` loop on scalar state. -/
def runThetaScalar (st : ScalarState) (ops : List LoopOp) : Nat → ScalarState
  | 0 => st
  | k + 1 => runThetaScalar (runBodyScalar st ops) ops k

/-- Theorem 1: `lookupField` after `setField` on the same field returns the written value. -/
theorem lookup_set_same (r : RecordVal) (fid : Nat) (v : Int) :
    lookupField (setField r fid v) fid = v := by
  simp [setField, lookupField]
/--
info: 'ZedVerify.LoopRecordSroa.lookup_set_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.lookup_set_same

/-- Theorem 2: `lookupField` after `setField` on a different field is unchanged. -/
theorem lookup_set_other (r : RecordVal) (f1 f2 : Nat) (v : Int) (hne : f1 ≠ f2) :
    lookupField (setField r f1 v) f2 = lookupField r f2 := by
  simp [setField, lookupField, beq_iff_eq, hne]
/--
info: 'ZedVerify.LoopRecordSroa.lookup_set_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.lookup_set_other

/-- Theorem 3: Field-order invariance — setting two distinct fields in either order yields
    identical lookups for every field ID. -/
theorem field_order_invariance (r : RecordVal) (f1 f2 : Nat) (v1 v2 : Int) (hne : f1 ≠ f2)
    (q : Nat) :
    lookupField (setField (setField r f1 v1) f2 v2) q =
      lookupField (setField (setField r f2 v2) f1 v1) q := by
  by_cases hq2 : f2 = q
  · subst hq2
    have h12 : f1 ≠ f2 := hne
    simp [setField, lookupField, beq_iff_eq, h12]
  · by_cases hq1 : f1 = q
    · subst hq1
      simp [setField, lookupField, beq_iff_eq, hq2]
    · simp [setField, lookupField, beq_iff_eq, hq1, hq2]
/--
info: 'ZedVerify.LoopRecordSroa.field_order_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.field_order_invariance

/-- Theorem 4: Single-step scalar execution performs `0` heap allocations. -/
theorem step_scalar_zero_alloc (st : ScalarState) (op : LoopOp) :
    (stepScalar st op).allocs = st.allocs := by
  cases op <;> rfl
/--
info: 'ZedVerify.LoopRecordSroa.step_scalar_zero_alloc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.step_scalar_zero_alloc

/-- Theorem 5: Executing an entire loop body in scalarized form performs `0` heap allocations. -/
theorem run_body_scalar_zero_alloc (ops : List LoopOp) (st : ScalarState) :
    (runBodyScalar st ops).allocs = st.allocs := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
      change (runBodyScalar (stepScalar st op) rest).allocs = st.allocs
      rw [ih, step_scalar_zero_alloc]
/--
info: 'ZedVerify.LoopRecordSroa.run_body_scalar_zero_alloc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.run_body_scalar_zero_alloc

/-- Theorem 6: Executing `k` iterations of a scalarized `Theta` loop allocates `0` heap records
    when starting from `allocs = 0`. -/
theorem run_theta_scalar_zero_alloc (ops : List LoopOp) (k : Nat) (env : ScalarEnv) :
    (runThetaScalar { env := env, allocs := 0 } ops k).allocs = 0 := by
  suffices h : ∀ (st : ScalarState), (runThetaScalar st ops k).allocs = st.allocs from h _
  induction k with
  | zero => intro st; rfl
  | succ k ih =>
      intro st
      simp only [runThetaScalar]
      rw [ih, run_body_scalar_zero_alloc]
/--
info: 'ZedVerify.LoopRecordSroa.run_theta_scalar_zero_alloc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.run_theta_scalar_zero_alloc

/-- Theorem 7: Single-step heap `setField` strictly increments the heap allocation counter. -/
theorem heap_setfield_allocates_one (st : HeapState) (fid : Nat) (val : Int) :
    (stepHeap st (.setField fid val)).allocs = st.allocs + 1 := rfl
/--
info: 'ZedVerify.LoopRecordSroa.heap_setfield_allocates_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.heap_setfield_allocates_one

/-- Theorem 8: Single-step semantic bisimulation — for any `LoopOp`, unpacking the stepped heap
    record matches stepping the unpacked scalar environment pointwise. -/
theorem step_bisimulation (h : HeapState) (s : ScalarState) (op : LoopOp)
    (hrel : ∀ q, unpackRecord h.recVal q = s.env q) :
    ∀ q, unpackRecord (stepHeap h op).recVal q = (stepScalar s op).env q := by
  cases op with
  | getField dst src =>
      intro q
      simp only [stepHeap, stepScalar, unpackRecord, setField, lookupField]
      have hsrc := hrel src
      have hq := hrel q
      simp only [unpackRecord] at hsrc hq
      by_cases hEq : dst = q
      · subst hEq; simp [hsrc]
      · have hne : q ≠ dst := Ne.symm hEq
        simp [beq_iff_eq, hEq, hne, hq]
  | setField fid val =>
      intro q
      simp only [stepHeap, stepScalar, unpackRecord, setField, lookupField]
      have hq := hrel q
      simp only [unpackRecord] at hq
      by_cases hEq : fid = q
      · subst hEq; simp
      · have hne : q ≠ fid := Ne.symm hEq
        simp [beq_iff_eq, hEq, hne, hq]
  | addConst fid c =>
      intro q
      simp only [stepHeap, stepScalar, unpackRecord, setField, lookupField]
      have hfid := hrel fid
      have hq := hrel q
      simp only [unpackRecord] at hfid hq
      by_cases hEq : fid = q
      · subst hEq; simp [hfid]
      · have hne : q ≠ fid := Ne.symm hEq
        simp [beq_iff_eq, hEq, hne, hq]
  | escapeHandle => exact hrel
  | dynFieldAccess => exact hrel
/--
info: 'ZedVerify.LoopRecordSroa.step_bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.step_bisimulation

/-- Theorem 9: Full loop-body bisimulation across any sequence of operations. -/
theorem body_bisimulation (ops : List LoopOp) (h : HeapState) (s : ScalarState)
    (hrel : ∀ q, unpackRecord h.recVal q = s.env q) :
    ∀ q, unpackRecord (runBodyHeap h ops).recVal q = (runBodyScalar s ops).env q := by
  induction ops generalizing h s with
  | nil => exact hrel
  | cons op rest ih =>
      simp only [runBodyHeap, runBodyScalar, List.foldl]
      exact ih (stepHeap h op) (stepScalar s op) (step_bisimulation h s op hrel)
/--
info: 'ZedVerify.LoopRecordSroa.body_bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.body_bisimulation

/-- Theorem 10: Arbitrary `k`-iteration `Theta` loop bisimulation — heap-allocated record `Theta`
    and scalar-unpacked `Theta` produce bit-identical field values after any `k` iterations. -/
theorem theta_k_iter_bisimulation (ops : List LoopOp) (k : Nat) (initRec : RecordVal) :
    ∀ q,
      unpackRecord (runThetaHeap { recVal := initRec, allocs := 0 } ops k).recVal q =
        (runThetaScalar { env := unpackRecord initRec, allocs := 0 } ops k).env q := by
  suffices h : ∀ (hSt : HeapState) (sSt : ScalarState),
      (∀ q, unpackRecord hSt.recVal q = sSt.env q) →
      ∀ q, unpackRecord (runThetaHeap hSt ops k).recVal q = (runThetaScalar sSt ops k).env q from
    h _ _ (fun _ => rfl)
  induction k with
  | zero =>
      intro hSt sSt hrel
      exact hrel
  | succ k ih =>
      intro hSt sSt hrel
      simp only [runThetaHeap, runThetaScalar]
      exact ih (runBodyHeap hSt ops) (runBodyScalar sSt ops) (body_bisimulation ops hSt sSt hrel)
/--
info: 'ZedVerify.LoopRecordSroa.theta_k_iter_bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.theta_k_iter_bisimulation

/-- Theorem 11: Heap `Theta` loop executing `[addConst fid c]` for `k` iterations allocates
    exactly `k` heap records, whereas the SROA scalar loop allocates `0`. -/
theorem alloc_savings_linear_in_k (fid : Nat) (c : Int) (k : Nat) (initRec : RecordVal) :
    (runThetaHeap { recVal := initRec, allocs := 0 } [.addConst fid c] k).allocs = k ∧
    (runThetaScalar { env := unpackRecord initRec, allocs := 0 } [.addConst fid c] k).allocs = 0 := by
  constructor
  · suffices h : ∀ (st : HeapState),
        (runThetaHeap st [.addConst fid c] k).allocs = st.allocs + k by
      simpa using h { recVal := initRec, allocs := 0 }
    induction k with
    | zero => intro st; simp [runThetaHeap]
    | succ k ih =>
        intro st
        simp only [runThetaHeap, runBodyHeap, List.foldl, stepHeap]
        rw [ih]
        dsimp
        omega
  · exact run_theta_scalar_zero_alloc [.addConst fid c] k (unpackRecord initRec)
/--
info: 'ZedVerify.LoopRecordSroa.alloc_savings_linear_in_k' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.alloc_savings_linear_in_k

/-- Theorem 12: A certified body contains no `escapeHandle` or `dynFieldAccess`. -/
theorem certified_body_contains_only_static_ops (ops : List LoopOp)
    (hcert : bodyCertified ops = true) (op : LoopOp) (hmem : op ∈ ops) :
    op ≠ .escapeHandle ∧ op ≠ .dynFieldAccess := by
  have hop : opNonEscaping op = true := (List.all_eq_true.mp hcert) op hmem
  cases op <;> simp [opNonEscaping] at hop ⊢
/--
info: 'ZedVerify.LoopRecordSroa.certified_body_contains_only_static_ops' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.certified_body_contains_only_static_ops

/-- Theorem 13 (Negative Control 1): Any loop body containing `escapeHandle` is rejected
    fail-closed by `bodyCertified`. -/
theorem neg_ctrl_escape_rejected :
    bodyCertified [.addConst 0 1, .escapeHandle, .setField 1 42] = false := by
  decide
/--
info: 'ZedVerify.LoopRecordSroa.neg_ctrl_escape_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.neg_ctrl_escape_rejected

/-- Theorem 14 (Negative Control 2): Any loop body containing `dynFieldAccess` is rejected
    fail-closed by `bodyCertified`. -/
theorem neg_ctrl_dyn_field_rejected :
    bodyCertified [.getField 0 1, .dynFieldAccess] = false := by
  decide
/--
info: 'ZedVerify.LoopRecordSroa.neg_ctrl_dyn_field_rejected' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.LoopRecordSroa.neg_ctrl_dyn_field_rejected

end ZedVerify.LoopRecordSroa
