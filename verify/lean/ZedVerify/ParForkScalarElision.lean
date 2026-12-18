/-
  ZedVerify.ParForkScalarElision — Machine-checked Lean 4 soundness proofs for
  Wave #78 scalar non-failure check elision in inline `ParFork::All` and `DagSchedule`
  (`crates/zed-codegen/src/par_fork/{inline,dag_inline}.rs`):
  * `isProvablyNonFailure` holds iff an `SsaVal` is `UnboxedI64`, `UnboxedF64`,
    `UnboxedBool`, or `UnboxedUnit`,
  * Boxing any `isProvablyNonFailure` value produces a runtime tag (`tagInt`, `tagFloat`,
    `tagBool`, `tagUnit`) strictly disjoint from failure atom tags (`tagAtom`,
    `tagAtomPayload`), so `isFailureWord (boxToWord v) = false`,
  * Inline `ParFork::All` evaluation with scalar check elision produces bit-for-bit
    identical output vectors and preserves deterministic lowest-index error precedence,
  * Inline `DagSchedule` evaluation across topologically ordered multi-result chunks
    with scalar check elision preserves exact chunk outputs and earliest-failure
    short-circuiting,
  * Two fail-closed negative controls proving that eliding the failure check on a
    `BoxedWord` hides failure atoms or breaks lowest-index error precedence!

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.ParForkScalarElision

/-- Runtime value tags (`zed-rt::tag`). -/
def tagInt : Nat := 0
def tagFloat : Nat := 1
def tagBool : Nat := 2
def tagUnit : Nat := 3
def tagAtom : Nat := 4
def tagAtomPayload : Nat := 5

/-- Boxed runtime `(tag, payload)` word. -/
structure BoxedWord where
  tag : Nat
  payload : Int
  deriving DecidableEq, Repr

/-- SSA value representation modeled after `zed-codegen::abi_map::SsaVal`. -/
inductive SsaVal where
  | unboxedI64 (v : Int)
  | unboxedF64 (bits : Int)
  | unboxedBool (b : Bool)
  | unboxedUnit
  | boxedWord (w : BoxedWord)
  deriving DecidableEq, Repr

/-- Predicate matching `par_fork::inline::is_provably_non_failure`. -/
def isProvablyNonFailure : SsaVal → Bool
  | .unboxedI64 _ => true
  | .unboxedF64 _ => true
  | .unboxedBool _ => true
  | .unboxedUnit => true
  | .boxedWord _ => false

/-- Runtime boxing (`abi_map::box_to_word`). -/
def boxToWord : SsaVal → BoxedWord
  | .unboxedI64 v => { tag := tagInt, payload := v }
  | .unboxedF64 bits => { tag := tagFloat, payload := bits }
  | .unboxedBool b => { tag := tagBool, payload := if b then 1 else 0 }
  | .unboxedUnit => { tag := tagUnit, payload := 0 }
  | .boxedWord w => w

/-- Runtime failure-atom test (`emit_is_failure_word`): true iff tag is `tagAtom` or
    `tagAtomPayload` (and payload carries a failure atom). -/
def isFailureWord (w : BoxedWord) : Bool :=
  (w.tag == tagAtom || w.tag == tagAtomPayload) && decide (w.payload ≠ 0)

/-- Full (un-elided) failure check on any `SsaVal`. -/
def checkFailureFull (v : SsaVal) : Bool :=
  isFailureWord (boxToWord v)

/-- Optimized (elided) failure check skipping `boxToWord` + `isFailureWord` when
    `isProvablyNonFailure v = true`. -/
def checkFailureElided (v : SsaVal) : Bool :=
  if isProvablyNonFailure v then false else isFailureWord (boxToWord v)

/-- Theorem 1: Boxing `unboxedI64` can never produce a failure word. -/
theorem unboxedI64_never_fails (v : Int) :
    checkFailureFull (.unboxedI64 v) = false := by
  rfl
/--
info: 'ZedVerify.ParForkScalarElision.unboxedI64_never_fails' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.unboxedI64_never_fails

/-- Theorem 2: Boxing `unboxedF64` can never produce a failure word. -/
theorem unboxedF64_never_fails (bits : Int) :
    checkFailureFull (.unboxedF64 bits) = false := by
  rfl
/--
info: 'ZedVerify.ParForkScalarElision.unboxedF64_never_fails' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.unboxedF64_never_fails

/-- Theorem 3: Boxing `unboxedBool` can never produce a failure word. -/
theorem unboxedBool_never_fails (b : Bool) :
    checkFailureFull (.unboxedBool b) = false := by
  cases b <;> rfl
/--
info: 'ZedVerify.ParForkScalarElision.unboxedBool_never_fails' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.unboxedBool_never_fails

/-- Theorem 4: Boxing `unboxedUnit` can never produce a failure word. -/
theorem unboxedUnit_never_fails :
    checkFailureFull .unboxedUnit = false := by
  rfl
/--
info: 'ZedVerify.ParForkScalarElision.unboxedUnit_never_fails' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.unboxedUnit_never_fails

/-- Theorem 5: Master non-failure theorem — whenever `isProvablyNonFailure v = true`,
    `isFailureWord (boxToWord v) = false`. -/
theorem provably_non_failure_sound (v : SsaVal) (h : isProvablyNonFailure v = true) :
    checkFailureFull v = false := by
  cases v with
  | unboxedI64 x => exact unboxedI64_never_fails x
  | unboxedF64 x => exact unboxedF64_never_fails x
  | unboxedBool b => exact unboxedBool_never_fails b
  | unboxedUnit => exact unboxedUnit_never_fails
  | boxedWord w => simp [isProvablyNonFailure] at h
/--
info: 'ZedVerify.ParForkScalarElision.provably_non_failure_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.provably_non_failure_sound

/-- Theorem 6: Pointwise equivalence — `checkFailureElided v = checkFailureFull v`
    for EVERY `SsaVal` (unboxed or boxed). -/
theorem checkFailure_elision_equiv (v : SsaVal) :
    checkFailureElided v = checkFailureFull v := by
  unfold checkFailureElided
  cases h : isProvablyNonFailure v with
  | false => rfl
  | true =>
    simp only [ite_true]
    exact (provably_non_failure_sound v h).symm
/--
info: 'ZedVerify.ParForkScalarElision.checkFailure_elision_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.checkFailure_elision_equiv

/-- Result of evaluating inline `ParFork::All`: either all branch values succeeded
    (`ok vals`) or the lowest-index failing branch broadcast its failure word (`err w`). -/
inductive ForkOutcome where
  | ok (vals : List SsaVal)
  | err (w : BoxedWord)
  deriving DecidableEq, Repr

/-- Evaluates a sequence of `ParFork::All` branch results left-to-right using a given
    failure-check predicate `chk`. -/
def evalParForkAll (chk : SsaVal → Bool) : List SsaVal → ForkOutcome
  | [] => .ok []
  | v :: vs =>
      if chk v then
        .err (boxToWord v)
      else
        match evalParForkAll chk vs with
        | .err w => .err w
        | .ok rest => .ok (v :: rest)

/-- Broadcasts a `ForkOutcome` across `n` output slots (matching
    `emit_broadcast_err_outputs`). -/
def broadcastOutcome (n : Nat) : ForkOutcome → List BoxedWord
  | .ok vals => vals.map boxToWord
  | .err w => List.replicate n w

/-- Theorem 7: Inline `ParFork::All` exact semantic equivalence — eliding checks on
    `isProvablyNonFailure` values produces the exact same `ForkOutcome`. -/
theorem parForkAll_elision_equiv (branches : List SsaVal) :
    evalParForkAll checkFailureElided branches = evalParForkAll checkFailureFull branches := by
  induction branches with
  | nil => rfl
  | cons v vs ih =>
    simp only [evalParForkAll, checkFailure_elision_equiv, ih]
/--
info: 'ZedVerify.ParForkScalarElision.parForkAll_elision_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.parForkAll_elision_equiv

/-- Theorem 8: Broadcast output vectors after `emit_broadcast_err_outputs` are bit-for-bit
    identical under scalar check elision. -/
theorem parForkAll_broadcast_equiv (n : Nat) (branches : List SsaVal) :
    broadcastOutcome n (evalParForkAll checkFailureElided branches) =
      broadcastOutcome n (evalParForkAll checkFailureFull branches) := by
  rw [parForkAll_elision_equiv]
/--
info: 'ZedVerify.ParForkScalarElision.parForkAll_broadcast_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.parForkAll_broadcast_equiv

/-- Theorem 9: All-scalar `ParFork::All` always succeeds with `ok branches` and zero
    runtime failure checks. -/
theorem all_scalar_parForkAll_succeeds (branches : List SsaVal)
    (hall : ∀ v ∈ branches, isProvablyNonFailure v = true) :
    evalParForkAll checkFailureElided branches = .ok branches := by
  induction branches with
  | nil => rfl
  | cons v vs ih =>
    have hv : isProvablyNonFailure v = true := hall v (List.Mem.head vs)
    have hrest : ∀ x ∈ vs, isProvablyNonFailure x = true :=
      fun x hx => hall x (List.Mem.tail v hx)
    simp only [evalParForkAll, checkFailureElided, hv, ite_true, Bool.false_eq_true, ite_false]
    rw [ih hrest]
/--
info: 'ZedVerify.ParForkScalarElision.all_scalar_parForkAll_succeeds' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.all_scalar_parForkAll_succeeds

/-- Theorem 10: Deterministic lowest-index error precedence: if a prefix `pre` has no
    failures and `f` fails, `evalParForkAll` returns `.err (boxToWord f)` regardless of
    any later failures in `suf`. -/
theorem parForkAll_lowest_index_error (pre suf : List SsaVal) (f : SsaVal)
    (hpre : ∀ v ∈ pre, checkFailureFull v = false)
    (hf : checkFailureFull f = true) :
    evalParForkAll checkFailureElided (pre ++ f :: suf) = .err (boxToWord f) := by
  rw [parForkAll_elision_equiv]
  induction pre with
  | nil =>
    simp [evalParForkAll, hf]
  | cons v vs ih =>
    have hv : checkFailureFull v = false := hpre v (List.Mem.head vs)
    have hvs : ∀ x ∈ vs, checkFailureFull x = false :=
      fun x hx => hpre x (List.Mem.tail v hx)
    simp only [List.cons_append, evalParForkAll, hv, Bool.false_eq_true, ite_false]
    rw [ih hvs]
/--
info: 'ZedVerify.ParForkScalarElision.parForkAll_lowest_index_error' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.parForkAll_lowest_index_error

/-- Outcome of evaluating a topologically ordered `DagSchedule` of multi-result chunks. -/
inductive DagOutcome where
  | ok (chunks : List (List SsaVal))
  | err (w : BoxedWord)
  deriving DecidableEq, Repr

/-- Evaluates a single DAG chunk's result vector left-to-right
    (`emit_dag_chunk_fail_guards`). -/
def checkChunkResults (chk : SsaVal → Bool) : List SsaVal → Option BoxedWord
  | [] => none
  | v :: vs =>
      if chk v then some (boxToWord v) else checkChunkResults chk vs

/-- Evaluates a topological sequence of DAG chunks with inter-chunk short-circuiting. -/
def evalDagSchedule (chk : SsaVal → Bool) : List (List SsaVal) → DagOutcome
  | [] => .ok []
  | c :: cs =>
      match checkChunkResults chk c with
      | some w => .err w
      | none =>
          match evalDagSchedule chk cs with
          | .err w => .err w
          | .ok rest => .ok (c :: rest)

/-- Theorem 11: Per-chunk failure guard equivalence under scalar check elision. -/
theorem dag_chunk_elision_equiv (chunk : List SsaVal) :
    checkChunkResults checkFailureElided chunk = checkChunkResults checkFailureFull chunk := by
  induction chunk with
  | nil => rfl
  | cons v vs ih =>
    simp only [checkChunkResults, checkFailure_elision_equiv, ih]
/--
info: 'ZedVerify.ParForkScalarElision.dag_chunk_elision_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.dag_chunk_elision_equiv

/-- Theorem 12: Full `DagSchedule` exact semantic equivalence across arbitrary topological
    chunk lists under scalar check elision. -/
theorem dagSchedule_elision_equiv (chunks : List (List SsaVal)) :
    evalDagSchedule checkFailureElided chunks = evalDagSchedule checkFailureFull chunks := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalDagSchedule, dag_chunk_elision_equiv, ih]
/--
info: 'ZedVerify.ParForkScalarElision.dagSchedule_elision_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.dagSchedule_elision_equiv

/-- Theorem 13: All-scalar `DagSchedule` chunks never fail and return `.ok chunks`. -/
theorem all_scalar_dag_succeeds (chunks : List (List SsaVal))
    (hall : ∀ c ∈ chunks, ∀ v ∈ c, isProvablyNonFailure v = true) :
    evalDagSchedule checkFailureElided chunks = .ok chunks := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    have hc : ∀ v ∈ c, isProvablyNonFailure v = true := hall c (List.Mem.head cs)
    have hcs : ∀ c' ∈ cs, ∀ v ∈ c', isProvablyNonFailure v = true :=
      fun c' hc' => hall c' (List.Mem.tail c hc')
    have hchk : checkChunkResults checkFailureElided c = none := by
      clear ih hcs hall
      induction c with
      | nil => rfl
      | cons v vs ihv =>
        have hv := hc v (List.Mem.head vs)
        simp only [checkChunkResults, checkFailureElided, hv, ite_true, Bool.false_eq_true,
          ite_false]
        exact ihv (fun x hx => hc x (List.Mem.tail v hx))
    simp only [evalDagSchedule, hchk, ih hcs]
/--
info: 'ZedVerify.ParForkScalarElision.all_scalar_dag_succeeds' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.all_scalar_dag_succeeds

/-- Theorem 14: Deterministic earliest-chunk error precedence in `DagSchedule`: if all
    preceding chunks `pre` succeed and chunk `cFail` fails with `w`, `evalDagSchedule`
    returns `.err w` regardless of later chunks `suf`. -/
theorem dagSchedule_earliest_err (pre suf : List (List SsaVal)) (cFail : List SsaVal)
    (w : BoxedWord)
    (hpre : ∀ c ∈ pre, checkChunkResults checkFailureFull c = none)
    (hf : checkChunkResults checkFailureFull cFail = some w) :
    evalDagSchedule checkFailureElided (pre ++ cFail :: suf) = .err w := by
  rw [dagSchedule_elision_equiv]
  induction pre with
  | nil =>
    simp [evalDagSchedule, hf]
  | cons c cs ih =>
    have hc := hpre c (List.Mem.head cs)
    have hcs : ∀ c' ∈ cs, checkChunkResults checkFailureFull c' = none :=
      fun c' hc' => hpre c' (List.Mem.tail c hc')
    simp only [List.cons_append, evalDagSchedule, hc, ih hcs]
/--
info: 'ZedVerify.ParForkScalarElision.dagSchedule_earliest_err' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.dagSchedule_earliest_err

/-- Theorem 15 (Negative Control 1): Unconditionally eliding failure checks on `BoxedWord`
    is UNSOUND — a `BoxedWord` with `tagAtom` and non-zero payload is a failure atom that
    would silently be returned as `.ok` if checks were skipped! -/
theorem neg_ctrl_boxed_word_elision_hides_failure :
    ∃ (v : SsaVal),
      isProvablyNonFailure v = false ∧
      checkFailureFull v = true ∧
      evalParForkAll checkFailureFull [v] ≠ evalParForkAll (fun _ => false) [v] := by
  refine ⟨.boxedWord { tag := tagAtom, payload := 42 }, ?_⟩
  decide
/--
info: 'ZedVerify.ParForkScalarElision.neg_ctrl_boxed_word_elision_hides_failure' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.neg_ctrl_boxed_word_elision_hides_failure

/-- Theorem 16 (Negative Control 2): Skipping the failure check on branch 0 (`BoxedWord`
    failure atom 11) while checking branch 1 (`BoxedWord` failure atom 22) violates
    deterministic lowest-index error precedence (`err 11` vs `err 22`). -/
theorem neg_ctrl_boxed_skip_err_order :
    ∃ (b0 b1 : SsaVal) (w0 w1 : BoxedWord),
      w0 ≠ w1 ∧
      evalParForkAll checkFailureFull [b0, b1] = .err w0 ∧
      evalParForkAll checkFailureFull [b1] = .err w1 := by
  refine ⟨.boxedWord { tag := tagAtom, payload := 11 },
          .boxedWord { tag := tagAtom, payload := 22 },
          { tag := tagAtom, payload := 11 },
          { tag := tagAtom, payload := 22 }, ?_⟩
  decide
/--
info: 'ZedVerify.ParForkScalarElision.neg_ctrl_boxed_skip_err_order' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ParForkScalarElision.neg_ctrl_boxed_skip_err_order

end ZedVerify.ParForkScalarElision
