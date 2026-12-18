/-
  Wave 10 — Mutating Method Desugaring (`inst*.method`), Nested Place-Path Lenses (`a.b*.m()`),
  Form 2 Dot-Exposed vs Form 3 Trailing Expression Equivalence, and `W_UNUSED_VALUE` Liveness (#124)
  Zero-trust Lean 4 formal soundness proofs.
-/

namespace ZedVerify.MutMethodForm23Bisim

/-- Nested outer record `Outer { inner: Inner, cold: Int }` for place-path lens laws. -/
structure Inner where
  count : Int
  acc   : Int
  deriving DecidableEq, Repr

structure Outer where
  inner : Inner
  cold  : Int
  deriving DecidableEq, Repr

/-- Pure state-only mutating method `inst*.m(arg)` desugared to `inst' = m(inst, arg)`. -/
def desugarMutState {S A : Type} (m : S → A → S) (s : S) (a : A) : S :=
  m s a

/-- Pure value-returning mutating method `let r = inst*.m(arg)` desugared to `(inst', r) = m(inst, arg)`. -/
def desugarMutVal {S A R : Type} (m : S → A → S × R) (s : S) (a : A) : S × R :=
  m s a

/-- Nested place-path lens getter/setter for `a.inner`. -/
def getInner (o : Outer) : Inner := o.inner
def setInner (o : Outer) (i : Inner) : Outer := { o with inner := i }

/-- Desugaring of nested `o.inner*.m(arg)` (state-only). -/
def desugarNestedMut (m : Inner → Int → Inner) (o : Outer) (arg : Int) : Outer :=
  setInner o (m (getInner o) arg)

/-- Loop frame state with two loop-carried bindings `(x, y)`. -/
structure LoopFrame where
  x : Int
  y : Int
  deriving DecidableEq, Repr

/-- Execute `k` loop steps updating `(x, y)`. -/
def runLoop (step : LoopFrame → LoopFrame) : Nat → LoopFrame → LoopFrame
  | 0, f     => f
  | k + 1, f => runLoop step k (step f)

/-- Form 2 readout: bind loop frame and project `.x` (`let f = loop ...; f.x`). -/
def evalForm2 (step : LoopFrame → LoopFrame) (k : Nat) (init : LoopFrame) : Int :=
  (runLoop step k init).x

/-- Form 3 readout: bare trailing expression `x` inside loop body evaluated on final frame. -/
def evalForm3 (step : LoopFrame → LoopFrame) (k : Nat) (init : LoopFrame) : Int :=
  let finalFrame := runLoop step k init
  finalFrame.x

/-- Liveness diagnostic model for `W_UNUSED_VALUE` on a primed binding `x'`. -/
structure BindingUse where
  readInBody : Bool
  readInTail : Bool
  deriving DecidableEq, Repr

/-- `W_UNUSED_VALUE` fires iff a binding is read in neither the body nor the trailing readout. -/
def triggersUnusedWarning (u : BindingUse) : Bool :=
  !u.readInBody && !u.readInTail

/-- Theorem 1: State-only `inst*.m(arg)` desugaring is exact functional state threading. -/
theorem mut_state_desugar_exact {S A : Type} (m : S → A → S) (s : S) (a : A) :
    desugarMutState m s a = m s a := by
  rfl

/--
info: 'ZedVerify.MutMethodForm23Bisim.mut_state_desugar_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.mut_state_desugar_exact

/-- Theorem 2: Value-returning `let r = inst*.m(arg)` desugaring preserves both state and result. -/
theorem mut_val_desugar_exact {S A R : Type} (m : S → A → S × R) (s : S) (a : A) :
    (desugarMutVal m s a).1 = (m s a).1 ∧ (desugarMutVal m s a).2 = (m s a).2 := by
  exact ⟨rfl, rfl⟩

/--
info: 'ZedVerify.MutMethodForm23Bisim.mut_val_desugar_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.mut_val_desugar_exact

/-- Theorem 3: Lens Get-Put law (`setInner o (getInner o) = o`). -/
theorem lens_get_put (o : Outer) :
    setInner o (getInner o) = o := by
  cases o
  rfl

/--
info: 'ZedVerify.MutMethodForm23Bisim.lens_get_put' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.lens_get_put

/-- Theorem 4: Lens Put-Get law (`getInner (setInner o i) = i`). -/
theorem lens_put_get (o : Outer) (i : Inner) :
    getInner (setInner o i) = i := by
  rfl

/--
info: 'ZedVerify.MutMethodForm23Bisim.lens_put_get' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.lens_put_get

/-- Theorem 5: Lens Put-Put law (`setInner (setInner o i1) i2 = setInner o i2`). -/
theorem lens_put_put (o : Outer) (i1 i2 : Inner) :
    setInner (setInner o i1) i2 = setInner o i2 := by
  rfl

/--
info: 'ZedVerify.MutMethodForm23Bisim.lens_put_put' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.lens_put_put

/-- Theorem 6: Nested `o.inner*.m(arg)` preserves cold sibling field `o.cold` unchanged. -/
theorem nested_mut_preserves_cold_sibling (m : Inner → Int → Inner) (o : Outer) (arg : Int) :
    (desugarNestedMut m o arg).cold = o.cold := by
  rfl

/--
info: 'ZedVerify.MutMethodForm23Bisim.nested_mut_preserves_cold_sibling' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.nested_mut_preserves_cold_sibling

/-- Theorem 7: Sequential nested calls `o.inner*.m1(a1); o.inner*.m2(a2)` fuse over `o.inner`. -/
theorem nested_mut_seq_fusion (m1 m2 : Inner → Int → Inner) (o : Outer) (a1 a2 : Int) :
    desugarNestedMut m2 (desugarNestedMut m1 o a1) a2 =
    setInner o (m2 (m1 o.inner a1) a2) := by
  rfl

/--
info: 'ZedVerify.MutMethodForm23Bisim.nested_mut_seq_fusion' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.nested_mut_seq_fusion

/-- Theorem 8: Form 2 dot-exposed final frame equals Form 3 bare trailing expression for all `k`. -/
theorem form2_eq_form3 (step : LoopFrame → LoopFrame) (k : Nat) (init : LoopFrame) :
    evalForm2 step k init = evalForm3 step k init := by
  rfl

/--
info: 'ZedVerify.MutMethodForm23Bisim.form2_eq_form3' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.form2_eq_form3

/-- Theorem 9: Primed binding read in trailing Form 3 expression suppresses `W_UNUSED_VALUE`. -/
theorem primed_tail_read_suppresses_unused (readInBody : Bool) :
    triggersUnusedWarning { readInBody := readInBody, readInTail := true } = false := by
  cases readInBody <;> rfl

/--
info: 'ZedVerify.MutMethodForm23Bisim.primed_tail_read_suppresses_unused' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.primed_tail_read_suppresses_unused

/-- Theorem 10: Primed binding read in loop body suppresses `W_UNUSED_VALUE`. -/
theorem primed_body_read_suppresses_unused (readInTail : Bool) :
    triggersUnusedWarning { readInBody := true, readInTail := readInTail } = false := by
  cases readInTail <;> rfl

/--
info: 'ZedVerify.MutMethodForm23Bisim.primed_body_read_suppresses_unused' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.primed_body_read_suppresses_unused

/-- Theorem 11 (Negative Control 1): Binding read in neither body nor tail triggers `W_UNUSED_VALUE`. -/
theorem neg_unread_binding_triggers_warning :
    triggersUnusedWarning { readInBody := false, readInTail := false } = true := by
  rfl

/--
info: 'ZedVerify.MutMethodForm23Bisim.neg_unread_binding_triggers_warning' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.neg_unread_binding_triggers_warning

/-- Theorem 12 (Negative Control 2): Mutating `o.inner.count` by `+1` produces a strictly distinct `Outer`. -/
theorem neg_mut_inner_changes_outer :
    let inc : Inner → Int → Inner := fun i d => { i with count := i.count + d }
    let o : Outer := { inner := { count := 0, acc := 0 }, cold := 42 }
    desugarNestedMut inc o 1 ≠ o := by
  decide

/--
info: 'ZedVerify.MutMethodForm23Bisim.neg_mut_inner_changes_outer' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MutMethodForm23Bisim.neg_mut_inner_changes_outer

end ZedVerify.MutMethodForm23Bisim
