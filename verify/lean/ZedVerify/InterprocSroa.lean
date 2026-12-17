/-
  ZedVerify.InterprocSroa — Machine-checked Lean 4 soundness proofs for UMP-3A
  Inter-Procedural SROA (`crates/zed-opt/src/interproc_sroa/` and
  `crates/zed-verify/src/interproc_sroa_check.rs`):
  * Aggregate shape validity (`1..=16` fields/elements, `1..=8` sorted map keys,
    parameter-only map SROA),
  * Callee eligibility & isolation (`@cryptosafe`, `@fuel`, `@export("c")`,
    `@memoized`, entry-point, and closed-world entry-presence guards),
  * Parameter SROA call-boundary denotational preservation
    (`scalarizedCall_equiv_boxedCall`),
  * Multi-branch `Gamma` / `ElseHandle` return SROA denotational preservation
    (`multiret_gamma_sroa_preserves_denotation`),
  * Signature arity delta exactness, concrete witnesses, and fail-closed
    negative controls.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.InterprocSroa

/-- Maximum record fields or tuple elements eligible for inter-procedural SROA. -/
def MAX_INTERPROC_SROA_FIELDS : Nat := 16

/-- Maximum constant scalar keys in a small `MapMake` eligible for param SROA. -/
def MAX_INTERPROC_SROA_MAP_KEYS : Nat := 8

/-- Strictly ascending check for sorted distinct `Nat` field IDs. -/
def strictlySortedNat : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlySortedNat (b :: rest)

/-- Strictly ascending check for sorted distinct `Int` map keys. -/
def strictlySortedInt : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlySortedInt (b :: rest)

/-- Static aggregate shape mirroring `zed_verify::SroaAggShape`. -/
inductive SroaAggShape where
  | record (fields : List Nat)
  | tuple (arity : Nat)
  | map (keys : List Int)
  deriving Repr, DecidableEq

/-- Number of scalarized slots for an aggregate shape. -/
def SroaAggShape.fieldCount : SroaAggShape → Nat
  | .record fs => fs.length
  | .tuple n => n
  | .map ks => ks.length

/-- Validity predicate mirroring `SroaAggShape::is_valid`. -/
def SroaAggShape.isValid (s : SroaAggShape) (isReturn : Bool) : Bool :=
  match s with
  | .record fs =>
      !fs.isEmpty && decide (fs.length ≤ MAX_INTERPROC_SROA_FIELDS) && strictlySortedNat fs
  | .tuple n =>
      decide (1 ≤ n) && decide (n ≤ MAX_INTERPROC_SROA_FIELDS)
  | .map ks =>
      !isReturn && !ks.isEmpty && decide (ks.length ≤ MAX_INTERPROC_SROA_MAP_KEYS)
        && strictlySortedInt ks

/-- Callee isolation & visibility attributes checked by `interproc_sroa_check.rs`. -/
structure CalleeAttrs where
  isExported : Bool
  isEntry : Bool
  isCryptosafe : Bool
  isMemoized : Bool
  hasFuel : Bool
  isPrivate : Bool
  allCallsDirect : Bool
  deriving Repr, DecidableEq

/-- Closed-world callee eligibility mirroring `interproc_sroa_check.rs`. -/
def calleeEligible (closedWorld hasEntry : Bool) (a : CalleeAttrs) : Bool :=
  !a.isExported && !a.isEntry && !a.isCryptosafe && !a.isMemoized && !a.hasFuel
    && a.allCallsDirect && (a.isPrivate || (closedWorld && hasEntry))

/-- Boxed `k`-slot aggregate value passed across a direct call boundary. -/
structure AggVal (k : Nat) where
  get : Fin k → Int

/-- Direct call passing a freshly boxed `AggVal k`. -/
def boxedCall {k : Nat} (callee : AggVal k → Int) (fields : Fin k → Int) : Int :=
  callee ⟨fields⟩

/-- Scalarized direct call passing the `k` scalar fields directly in SSA slots. -/
def scalarizedCall {k : Nat} (body : (Fin k → Int) → Int) (fields : Fin k → Int) : Int :=
  body fields

/-- Parameter SROA denotational soundness: whenever `callee` only projects fields
    from its boxed parameter, `scalarizedCall` produces the exact same value as
    `boxedCall` for every field tuple `fields`. -/
theorem scalarizedCall_equiv_boxedCall {k : Nat}
    (callee : AggVal k → Int) (body : (Fin k → Int) → Int)
    (hproj : ∀ a : AggVal k, callee a = body a.get) (fields : Fin k → Int) :
    scalarizedCall body fields = boxedCall callee fields := by
  unfold scalarizedCall boxedCall
  exact (hproj ⟨fields⟩).symm
/--
info: 'ZedVerify.InterprocSroa.scalarizedCall_equiv_boxedCall' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.scalarizedCall_equiv_boxedCall

/-- Multi-branch return expression tree supporting `Make`, `Gamma`, and `ElseHandle`. -/
inductive RetBranch (k : Nat) where
  | make (fields : Fin k → Int)
  | gamma (cond : Bool) (tBranch fBranch : RetBranch k)
  | elseHandle (tryBranch : RetBranch k) (errCode : Option Nat) (handler : Nat → RetBranch k)

/-- Original boxed evaluation of a multi-branch aggregate return tree. -/
def evalBoxedRet {k : Nat} : RetBranch k → (Fin k → Int)
  | .make fields => fields
  | .gamma cond t f => if cond then evalBoxedRet t else evalBoxedRet f
  | .elseHandle t err h =>
      match err with
      | none => evalBoxedRet t
      | some e => evalBoxedRet (h e)

/-- Scalarized per-slot evaluation after multi-return `Gamma`/`ElseHandle` SROA. -/
def evalScalarSlot {k : Nat} (s : Fin k) : RetBranch k → Int
  | .make fields => fields s
  | .gamma cond t f => if cond then evalScalarSlot s t else evalScalarSlot s f
  | .elseHandle t err h =>
      match err with
      | none => evalScalarSlot s t
      | some e => evalScalarSlot s (h e)

/-- Multi-branch `Gamma` / `ElseHandle` return SROA preserves exact per-slot
    denotation across arbitrary nesting depth. -/
theorem multiret_gamma_sroa_preserves_denotation {k : Nat}
    (b : RetBranch k) (s : Fin k) :
    evalScalarSlot s b = evalBoxedRet b s := by
  induction b with
  | make fields => rfl
  | gamma cond t f iht ihf =>
      cases cond
      · exact ihf
      · exact iht
  | elseHandle t err h iht ihh =>
      cases err with
      | none => exact iht
      | some e => exact ihh e
/--
info: 'ZedVerify.InterprocSroa.multiret_gamma_sroa_preserves_denotation' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.multiret_gamma_sroa_preserves_denotation

/-- `ElseHandle` error-branch preservation: when an error atom `some e` triggers,
    scalarized return slot `s` evaluates exclusively through `handler e`. -/
theorem multiret_elsehandle_error_branch_exact {k : Nat}
    (t : RetBranch k) (e : Nat) (h : Nat → RetBranch k) (s : Fin k) :
    evalScalarSlot s (.elseHandle t (some e) h) = evalBoxedRet (h e) s := by
  exact multiret_gamma_sroa_preserves_denotation (h e) s
/--
info: 'ZedVerify.InterprocSroa.multiret_elsehandle_error_branch_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.multiret_elsehandle_error_branch_exact

/-- `ElseHandle` success-branch preservation: when `errCode = none`, scalarized
    return slot `s` evaluates directly through `tryBranch`. -/
theorem multiret_elsehandle_ok_branch_exact {k : Nat}
    (t : RetBranch k) (h : Nat → RetBranch k) (s : Fin k) :
    evalScalarSlot s (.elseHandle t none h) = evalBoxedRet t s := by
  exact multiret_gamma_sroa_preserves_denotation t s
/--
info: 'ZedVerify.InterprocSroa.multiret_elsehandle_ok_branch_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.multiret_elsehandle_ok_branch_exact

/-- `@cryptosafe`, `@fuel`, `@export("c")`, `@memoized`, and entry-point isolation:
    any function carrying any forbidden attribute is rejected by `calleeEligible`. -/
theorem sroa_arity_and_cryptosafe_isolation (cw hasEntry : Bool) (a : CalleeAttrs)
    (hforbid : a.isCryptosafe = true ∨ a.hasFuel = true ∨ a.isExported = true
      ∨ a.isEntry = true ∨ a.isMemoized = true) :
    calleeEligible cw hasEntry a = false := by
  unfold calleeEligible
  rcases hforbid with h | h | h | h | h <;> simp [h]
/--
info: 'ZedVerify.InterprocSroa.sroa_arity_and_cryptosafe_isolation' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.sroa_arity_and_cryptosafe_isolation

/-- Small `MapMake` shapes are strictly forbidden for return SROA (`isReturn = true`). -/
theorem sroa_map_shape_never_return (ks : List Int) :
    (SroaAggShape.map ks).isValid true = false := by
  simp [SroaAggShape.isValid]
/--
info: 'ZedVerify.InterprocSroa.sroa_map_shape_never_return' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.sroa_map_shape_never_return

/-- Closed-world sibling-module SROA requires `module.entry.is_some()` (`hasEntry = true`);
    non-private callees are rejected whenever `hasEntry = false`. -/
theorem sroa_closed_world_requires_entry (cw : Bool) (a : CalleeAttrs)
    (hpub : a.isPrivate = false) :
    calleeEligible cw false a = false := by
  unfold calleeEligible
  simp [hpub]
/--
info: 'ZedVerify.InterprocSroa.sroa_closed_world_requires_entry' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.sroa_closed_world_requires_entry

/-- Every valid `SroaAggShape.record` satisfies `1 <= fieldCount <= 16`. -/
theorem sroa_record_arity_bounds (fs : List Nat) (isRet : Bool)
    (hv : (SroaAggShape.record fs).isValid isRet = true) :
    1 ≤ (SroaAggShape.record fs).fieldCount ∧
      (SroaAggShape.record fs).fieldCount ≤ MAX_INTERPROC_SROA_FIELDS := by
  simp only [SroaAggShape.isValid, SroaAggShape.fieldCount, Bool.and_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at hv ⊢
  rcases hv with ⟨⟨hne, hle⟩, _⟩
  exact ⟨List.length_pos_iff.mpr hne, hle⟩
/--
info: 'ZedVerify.InterprocSroa.sroa_record_arity_bounds' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.sroa_record_arity_bounds

/-- Every valid `SroaAggShape.tuple` satisfies `1 <= fieldCount <= 16`. -/
theorem sroa_tuple_arity_bounds (n : Nat) (isRet : Bool)
    (hv : (SroaAggShape.tuple n).isValid isRet = true) :
    1 ≤ (SroaAggShape.tuple n).fieldCount ∧
      (SroaAggShape.tuple n).fieldCount ≤ MAX_INTERPROC_SROA_FIELDS := by
  simp only [SroaAggShape.isValid, SroaAggShape.fieldCount, Bool.and_eq_true,
    decide_eq_true_eq] at hv ⊢
  exact hv
/--
info: 'ZedVerify.InterprocSroa.sroa_tuple_arity_bounds' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.sroa_tuple_arity_bounds

/-- Rewritten function arity when exploding one boxed slot into `k` scalar slots. -/
def rewrittenArity (origArity k : Nat) : Nat :=
  origArity - 1 + k

/-- Exact signature arity delta: exploding one slot of size `k >= 1` on a signature
    with `origArity >= 1` yields `origArity + (k - 1)`. -/
theorem sroa_arity_delta_exact (origArity k : Nat) (ho : 1 ≤ origArity) (hk : 1 ≤ k) :
    rewrittenArity origArity k = origArity + (k - 1) := by
  unfold rewrittenArity
  omega
/--
info: 'ZedVerify.InterprocSroa.sroa_arity_delta_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.sroa_arity_delta_exact

/-- Concrete positive witness: 3-field record, closed-world private helper, and
    nested `Gamma`/`ElseHandle` multi-return scalarization. -/
def sampleMultiRet (cond : Bool) (err : Option Nat) : RetBranch 2 :=
  .elseHandle
    (.gamma cond
      (.make (fun i => if i.val == 0 then 10 else 20))
      (.make (fun i => if i.val == 0 then 30 else 40)))
    err
    (fun code => .make (fun i => if i.val == 0 then Int.ofNat code else -1))

theorem sroa_concrete_positive_witness :
    ((SroaAggShape.record [1, 4, 9]).isValid false = true) ∧
    ((SroaAggShape.map [-2, 0, 5]).isValid false = true) ∧
    (evalScalarSlot ⟨0, by decide⟩ (sampleMultiRet true none) = 10) ∧
    (evalScalarSlot ⟨1, by decide⟩ (sampleMultiRet false none) = 40) ∧
    (evalScalarSlot ⟨0, by decide⟩ (sampleMultiRet true (some 7)) = 7) ∧
    (calleeEligible true true ⟨false, false, false, false, false, false, true⟩ = true) := by
  refine ⟨by decide, by decide, by rfl, by rfl, by rfl, by decide⟩
/--
info: 'ZedVerify.InterprocSroa.sroa_concrete_positive_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.sroa_concrete_positive_witness

/-- Concrete fail-closed negative controls: arity 0, arity 17, 9-key map, unsorted
    fields, `@cryptosafe`, `@fuel`, and `closedWorld` without entry all reject. -/
theorem sroa_negative_controls_fail_closed :
    ((SroaAggShape.tuple 0).isValid false = false) ∧
    ((SroaAggShape.tuple 17).isValid false = false) ∧
    ((SroaAggShape.record [5, 2]).isValid false = false) ∧
    ((SroaAggShape.map [1, 2, 3, 4, 5, 6, 7, 8, 9]).isValid false = false) ∧
    ((SroaAggShape.map [1, 2]).isValid true = false) ∧
    (calleeEligible false true ⟨false, false, true, false, false, true, true⟩ = false) ∧
    (calleeEligible false true ⟨false, false, false, false, true, true, true⟩ = false) ∧
    (calleeEligible true false ⟨false, false, false, false, false, false, true⟩ = false) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
/--
info: 'ZedVerify.InterprocSroa.sroa_negative_controls_fail_closed' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.InterprocSroa.sroa_negative_controls_fail_closed

end ZedVerify.InterprocSroa
