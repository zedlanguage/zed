/-
  O(1) Undo-Trail ScopeStack, Frame Duplicate vs. Shadowing Soundness,
  O(log F) Sorted Foreign-Symbol Binary Lookup, and Order-Independent
  Canonical Export Hash Determinism.
  Zero-trust Lean 4 proofs for ZedPL/zedc (`crates/zed-resolve/src/scope_stack.rs`,
  `scope_graph.rs`, `export_hash.rs`, and `zed/selfhost/resolve/` mirrors).
-/
namespace ZedVerify.ScopeStackUndoTrailSound

/-! ## Section 1: O(1) Undo-Trail ScopeStack Model -/

/-- Pure functional model of `zed_resolve::ScopeStack` (`scope_stack.rs`).
    `bindings sym` stores `(depth, bindingId)` pairs with head = innermost binding.
    `trail` stores bound `SymId`s in LIFO order (head = most recent binding).
    `scopeMarks` stores `trail.length` at each scope entry (head = current frame mark). -/
structure ScopeStack where
  bindings : Nat → List (Nat × Nat)
  trail : List Nat
  scopeMarks : List Nat
  nextId : Nat

/-- Initial `ScopeStack` with a single root scope frame (`scopeMarks = [0]`). -/
def emptyStack : ScopeStack :=
  ⟨fun _ => [], [], [0], 0⟩

/-- Current lexical nesting depth (`scopeMarks.length`). -/
def ScopeStack.depth (s : ScopeStack) : Nat :=
  s.scopeMarks.length

/-- `O(1)` innermost lexical binding lookup for `sym`. -/
def ScopeStack.lookup (s : ScopeStack) (sym : Nat) : Option Nat :=
  match s.bindings sym with
  | (_, id) :: _ => some id
  | [] => none

/-- `O(1)` same-frame duplicate check: head binding has depth equal to current depth. -/
def ScopeStack.isDupInFrame (s : ScopeStack) (sym : Nat) : Bool :=
  match s.bindings sym with
  | (d, _) :: _ => d == s.depth
  | [] => false

/-- Enters a nested lexical scope in `O(1)` by recording `trail.length`. -/
def ScopeStack.pushScope (s : ScopeStack) : ScopeStack :=
  { s with scopeMarks := s.trail.length :: s.scopeMarks }

/-- Updates a single symbol's binding stack. -/
def updateBinding (bs : Nat → List (Nat × Nat)) (sym : Nat)
    (stk : List (Nat × Nat)) : Nat → List (Nat × Nat) :=
  fun k => if k = sym then stk else bs k

/-- Pops one symbol's binding stack head. -/
def popSym (bs : Nat → List (Nat × Nat)) (sym : Nat) : Nat → List (Nat × Nat) :=
  updateBinding bs sym (bs sym).tail

/-- Unwinds `n` LIFO entries from `trail`, popping each symbol's binding stack. -/
def unwind : Nat → (Nat → List (Nat × Nat)) → List Nat → (Nat → List (Nat × Nat)) × List Nat
  | 0, bs, tr => (bs, tr)
  | n + 1, bs, [] => unwind n bs []
  | n + 1, bs, sym :: rest => unwind n (popSym bs sym) rest

/-- Exits the innermost lexical scope, preserving the root scope frame. -/
def ScopeStack.popScope (s : ScopeStack) : ScopeStack :=
  match s.scopeMarks with
  | mark :: rest =>
    match rest with
    | [] => s
    | _ :: _ =>
      let (bs', tr') := unwind (s.trail.length - mark) s.bindings s.trail
      { s with bindings := bs', trail := tr', scopeMarks := rest }
  | [] => s

/-- Attempts to bind `sym` in the current innermost frame; rejects same-frame duplicates. -/
def ScopeStack.define (s : ScopeStack) (sym : Nat) : Except Nat (Nat × ScopeStack) :=
  if s.isDupInFrame sym then
    Except.error sym
  else
    let id := s.nextId
    let bs' := updateBinding s.bindings sym ((s.depth, id) :: s.bindings sym)
    Except.ok (id, {
      bindings := bs'
      trail := sym :: s.trail
      scopeMarks := s.scopeMarks
      nextId := id + 1
    })

/-- Structured lexical operations inside a scope: definitions and arbitrarily nested blocks. -/
inductive ScopeOp where
  | define (sym : Nat)
  | block (ops : List ScopeOp)

/-- Executes a single `ScopeOp`, leaving state unchanged on duplicate-binding error. -/
def execOp (s : ScopeStack) : ScopeOp → ScopeStack
  | ScopeOp.define sym =>
    match s.define sym with
    | Except.ok (_, s') => s'
    | Except.error _ => s
  | ScopeOp.block ops =>
    let s1 := s.pushScope
    let s2 := execOps s1 ops
    s2.popScope
where
  execOps (st : ScopeStack) : List ScopeOp → ScopeStack
    | [] => st
    | op :: rest => execOps (execOp st op) rest

/-- Convenience alias for executing a list of lexical operations. -/
def runOps (s : ScopeStack) (ops : List ScopeOp) : ScopeStack :=
  execOp.execOps s ops

/-! ### Pillar 1: Undo-Trail Algebra & Arbitrary Nested Block Restoration -/

private theorem popSym_push_eq (bs : Nat → List (Nat × Nat)) (sym d id : Nat) :
    popSym (updateBinding bs sym ((d, id) :: bs sym)) sym = bs := by
  funext k
  unfold popSym updateBinding
  by_cases h : k = sym
  · subst h; simp
  · simp [h]

/-- Theorem 1: Unwinding 1 entry after pushing `(d, id)` for `sym` restores `bs` and `tr`. -/
theorem unwind_push_single (bs : Nat → List (Nat × Nat)) (tr : List Nat) (sym d id : Nat) :
    unwind 1 (updateBinding bs sym ((d, id) :: bs sym)) (sym :: tr) = (bs, tr) := by
  simp [unwind, popSym_push_eq]
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.unwind_push_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.unwind_push_single

/-- Theorem 2: `unwind` composes additively (`unwind (a + b) = unwind b ∘ unwind a`). -/
theorem unwind_add (a b : Nat) (bs : Nat → List (Nat × Nat)) (tr : List Nat) :
    unwind (a + b) bs tr =
      let p := unwind a bs tr
      unwind b p.1 p.2 := by
  induction a generalizing bs tr with
  | zero => simp [unwind]
  | succ a ih =>
    rw [Nat.succ_add]
    cases tr with
    | nil => simp [unwind, ih]
    | cons sym rest => simp [unwind, ih]
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.unwind_add' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.unwind_add

/-- Theorem 3: Popping the root scope is a safe no-op (`scopeMarks = [m]`). -/
theorem popScope_root_noop (s : ScopeStack) (m : Nat) (hRoot : s.scopeMarks = [m]) :
    s.popScope = s := by
  unfold ScopeStack.popScope
  rw [hRoot]
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.popScope_root_noop' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.popScope_root_noop

/-- Theorem 4: Successful `define` binds `sym` to `s.nextId` at `O(1)` lookup head. -/
theorem define_ok_lookup_self (s s' : ScopeStack) (sym id : Nat)
    (hDef : s.define sym = Except.ok (id, s')) :
    id = s.nextId ∧ s'.lookup sym = some id := by
  unfold ScopeStack.define at hDef
  cases hDup : s.isDupInFrame sym
  · simp [hDup] at hDef
    rcases hDef with ⟨rfl, rfl⟩
    simp [ScopeStack.lookup, updateBinding]
  · simp [hDup] at hDef
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.define_ok_lookup_self' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.define_ok_lookup_self

/-- Theorem 5: Successful `define` leaves all unrelated symbols `k ≠ sym` untouched. -/
theorem define_ok_lookup_other (s s' : ScopeStack) (sym k id : Nat)
    (hDef : s.define sym = Except.ok (id, s')) (hNe : k ≠ sym) :
    s'.lookup k = s.lookup k := by
  unfold ScopeStack.define at hDef
  cases hDup : s.isDupInFrame sym
  · simp [hDup] at hDef
    rcases hDef with ⟨rfl, rfl⟩
    simp [ScopeStack.lookup, updateBinding, hNe]
  · simp [hDup] at hDef
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.define_ok_lookup_other' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.define_ok_lookup_other

/-- Frame-relative trail invariant: `s` evolved from base `(bs0, tr0, marks0)` in the same frame,
    so unwinding `s.trail.length - tr0.length` entries restores `(bs0, tr0)` exactly. -/
structure SameFrameFrom (bs0 : Nat → List (Nat × Nat)) (tr0 : List Nat)
    (marks0 : List Nat) (s : ScopeStack) : Prop where
  marks_eq : s.scopeMarks = marks0
  trail_ge : tr0.length ≤ s.trail.length
  unwind_eq : unwind (s.trail.length - tr0.length) s.bindings s.trail = (bs0, tr0)

private theorem sameFrameFrom_refl (s : ScopeStack) :
    SameFrameFrom s.bindings s.trail s.scopeMarks s :=
  ⟨rfl, Nat.le_refl _, by simp [unwind]⟩

private theorem sameFrameFrom_define {bs0 : Nat → List (Nat × Nat)} {tr0 marks0 : List Nat}
    {s : ScopeStack} (hInv : SameFrameFrom bs0 tr0 marks0 s) (sym : Nat) :
    SameFrameFrom bs0 tr0 marks0 (execOp s (ScopeOp.define sym)) := by
  unfold execOp ScopeStack.define
  cases hDup : s.isDupInFrame sym
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hGe : tr0.length ≤ s.trail.length := hInv.trail_ge
    refine ⟨hInv.marks_eq, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]
      have hSub : s.trail.length + 1 - tr0.length = 1 + (s.trail.length - tr0.length) := by omega
      rw [hSub, unwind_add, unwind_push_single]
      exact hInv.unwind_eq
  · simp only [↓reduceIte]
    exact hInv

private theorem popScope_of_sameFrame (s s2 : ScopeStack) (hNe : s.scopeMarks ≠ [])
    (hInner : SameFrameFrom s.bindings s.trail (s.trail.length :: s.scopeMarks) s2) :
    s2.popScope = {
      bindings := s.bindings
      trail := s.trail
      scopeMarks := s.scopeMarks
      nextId := s2.nextId
    } := by
  cases hSM : s.scopeMarks with
  | nil => exact False.elim (hNe hSM)
  | cons m ms =>
    unfold ScopeStack.popScope
    rw [hInner.marks_eq, hSM]
    dsimp only
    rw [hInner.unwind_eq]

mutual
private theorem execOp_sameFrame (op : ScopeOp) (s : ScopeStack)
    (bs0 : Nat → List (Nat × Nat)) (tr0 marks0 : List Nat)
    (hNe : marks0 ≠ []) (hInv : SameFrameFrom bs0 tr0 marks0 s) :
    SameFrameFrom bs0 tr0 marks0 (execOp s op) := by
  cases op with
  | define sym => exact sameFrameFrom_define hInv sym
  | block ops =>
    unfold execOp
    have hInner := execOps_sameFrame ops s.pushScope s.bindings s.trail
      (s.trail.length :: s.scopeMarks) (List.cons_ne_nil _ _) (sameFrameFrom_refl s.pushScope)
    have hSNe : s.scopeMarks ≠ [] := by rw [hInv.marks_eq]; exact hNe
    have hPop := popScope_of_sameFrame s (execOp.execOps s.pushScope ops) hSNe hInner
    dsimp only
    rw [hPop]
    exact ⟨hInv.marks_eq, hInv.trail_ge, hInv.unwind_eq⟩

private theorem execOps_sameFrame (ops : List ScopeOp) (s : ScopeStack)
    (bs0 : Nat → List (Nat × Nat)) (tr0 marks0 : List Nat)
    (hNe : marks0 ≠ []) (hInv : SameFrameFrom bs0 tr0 marks0 s) :
    SameFrameFrom bs0 tr0 marks0 (execOp.execOps s ops) := by
  cases ops with
  | nil => exact hInv
  | cons op rest =>
    exact execOps_sameFrame rest (execOp s op) bs0 tr0 marks0 hNe
      (execOp_sameFrame op s bs0 tr0 marks0 hNe hInv)
end

/-- Theorem 6: Arbitrary nested `pushScope` + `ops` + `popScope` restores exact pre-scope
    `bindings`, `trail`, and `scopeMarks` across arbitrary nesting and repeated shadowing. -/
theorem pop_push_ops_restores_state (s : ScopeStack) (ops : List ScopeOp)
    (hNe : s.scopeMarks ≠ []) :
    let s' := (runOps s.pushScope ops).popScope
    s'.bindings = s.bindings ∧ s'.trail = s.trail ∧ s'.scopeMarks = s.scopeMarks := by
  have hInner := execOps_sameFrame ops s.pushScope s.bindings s.trail
    (s.trail.length :: s.scopeMarks) (List.cons_ne_nil _ _) (sameFrameFrom_refl s.pushScope)
  have hPop := popScope_of_sameFrame s (execOp.execOps s.pushScope ops) hNe hInner
  dsimp only [runOps]
  rw [hPop]
  exact ⟨rfl, rfl, rfl⟩
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.pop_push_ops_restores_state' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.pop_push_ops_restores_state

/-- Theorem 7: Arbitrary nested `pushScope` + `ops` + `popScope` restores exact lexical
    `lookup` for every symbol `k`. -/
theorem pop_push_ops_restores_lookup (s : ScopeStack) (ops : List ScopeOp)
    (hNe : s.scopeMarks ≠ []) (k : Nat) :
    ((runOps s.pushScope ops).popScope).lookup k = s.lookup k := by
  have ⟨hBs, _, _⟩ := pop_push_ops_restores_state s ops hNe
  unfold ScopeStack.lookup
  rw [hBs]
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.pop_push_ops_restores_lookup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.pop_push_ops_restores_lookup

private theorem popScope_nextId (s : ScopeStack) : s.popScope.nextId = s.nextId := by
  unfold ScopeStack.popScope
  cases s.scopeMarks with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ _ => rfl

mutual
private theorem execOp_nextId_mono (op : ScopeOp) (s : ScopeStack) :
    s.nextId ≤ (execOp s op).nextId := by
  cases op with
  | define sym =>
    unfold execOp ScopeStack.define
    cases hDup : s.isDupInFrame sym
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; exact Nat.le_refl _
  | block ops =>
    unfold execOp
    dsimp only
    rw [popScope_nextId]
    exact execOps_nextId_mono ops s.pushScope

private theorem execOps_nextId_mono (ops : List ScopeOp) (s : ScopeStack) :
    s.nextId ≤ (execOp.execOps s ops).nextId := by
  cases ops with
  | nil => exact Nat.le_refl _
  | cons op rest =>
    exact Nat.le_trans (execOp_nextId_mono op s) (execOps_nextId_mono rest (execOp s op))
end

/-- Theorem 8: `nextId` is monotonically non-decreasing across arbitrary operations and pops,
    so fresh `BindingId`s never collide with previously allocated bindings. -/
theorem runOps_nextId_monotonic (s : ScopeStack) (ops : List ScopeOp) :
    s.nextId ≤ (runOps s ops).nextId :=
  execOps_nextId_mono ops s
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.runOps_nextId_monotonic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.runOps_nextId_monotonic

/-! ## Section 2: Duplicate-Binding Detection vs. Legal Inner Shadowing -/

/-- Strictly decreasing depths bounded strictly below `bound` on a single symbol's stack. -/
def StackDepthLT : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | bound, (d, _) :: rest => d < bound ∧ StackDepthLT d rest

/-- Every symbol's binding stack has strictly decreasing depths `≤ s.depth` (i.e. `< s.depth + 1`). -/
def DepthSorted (s : ScopeStack) : Prop :=
  ∀ sym, StackDepthLT (s.depth + 1) (s.bindings sym)

private theorem stackDepthLT_mono {b1 b2 : Nat} {stk : List (Nat × Nat)}
    (hLe : b1 ≤ b2) (h : StackDepthLT b1 stk) : StackDepthLT b2 stk := by
  cases stk with
  | nil => trivial
  | cons hd tl => exact ⟨Nat.lt_of_lt_of_le h.1 hLe, h.2⟩

private theorem mem_stackDepthLT_lt {b d id : Nat} {stk : List (Nat × Nat)}
    (h : StackDepthLT b stk) (hMem : (d, id) ∈ stk) : d < b := by
  induction stk generalizing b with
  | nil => cases hMem
  | cons hd tl ih =>
    rcases hd with ⟨d0, id0⟩
    cases hMem with
    | head => exact h.1
    | tail _ hTail =>
      have h1 : d0 < b := h.1
      have hSub : d < d0 := ih h.2 hTail
      omega

/-- Theorem 9: `emptyStack` satisfies `DepthSorted`. -/
theorem emptyStack_depthSorted : DepthSorted emptyStack := by
  intro sym; trivial
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.emptyStack_depthSorted' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.emptyStack_depthSorted

/-- Theorem 10: `pushScope` preserves `DepthSorted`. -/
theorem pushScope_preserves_depthSorted (s : ScopeStack) (h : DepthSorted s) :
    DepthSorted s.pushScope := by
  intro sym
  exact stackDepthLT_mono (by simp [ScopeStack.pushScope, ScopeStack.depth]) (h sym)
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.pushScope_preserves_depthSorted' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.pushScope_preserves_depthSorted

/-- Theorem 11: Under `DepthSorted`, `O(1)` head check `isDupInFrame` is sound and complete
    for membership of a binding at current frame depth `s.depth`. -/
theorem isDupInFrame_exact (s : ScopeStack) (h : DepthSorted s) (sym : Nat) :
    s.isDupInFrame sym = true ↔ ∃ id, (s.depth, id) ∈ s.bindings sym := by
  have hSym := h sym
  unfold ScopeStack.isDupInFrame
  cases hStk : s.bindings sym with
  | nil =>
    simp
  | cons hd tl =>
    rcases hd with ⟨d0, id0⟩
    rw [hStk] at hSym
    constructor
    · intro hEq
      have hdEq : d0 = s.depth := beq_iff_eq.mp hEq
      subst hdEq
      exact ⟨id0, List.Mem.head tl⟩
    · rintro ⟨id, hMem⟩
      cases hMem with
      | head => simp
      | tail _ hTail =>
        have hLt : s.depth < d0 := mem_stackDepthLT_lt hSym.2 hTail
        have hD0 : d0 < s.depth + 1 := hSym.1
        omega
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.isDupInFrame_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.isDupInFrame_exact

/-- Theorem 12: Legal shadowing — immediately after `pushScope`, defining ANY symbol `sym`
    (even one already bound in the outer scope) ALWAYS succeeds. -/
theorem shadowing_legal_after_push (s : ScopeStack) (h : DepthSorted s) (sym : Nat) :
    ∃ s', s.pushScope.define sym = Except.ok (s.nextId, s') ∧
          s'.lookup sym = some s.nextId := by
  have hNotDup : s.pushScope.isDupInFrame sym = false := by
    unfold ScopeStack.isDupInFrame ScopeStack.pushScope ScopeStack.depth
    have hSym := h sym
    cases hStk : s.bindings sym with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨d0, id0⟩
      rw [hStk] at hSym
      have hLt : d0 < s.scopeMarks.length + 1 := hSym.1
      simp [Nat.ne_of_lt hLt]
  unfold ScopeStack.define
  rw [hNotDup]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl, by simp [ScopeStack.lookup, updateBinding, ScopeStack.pushScope]⟩
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.shadowing_legal_after_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.shadowing_legal_after_push

/-- Theorem 13: Same-frame duplicate binding is strictly rejected (`Except.error sym`). -/
theorem duplicate_in_same_frame_rejected (s s' : ScopeStack) (sym id : Nat)
    (hDef : s.define sym = Except.ok (id, s')) :
    s'.define sym = Except.error sym := by
  unfold ScopeStack.define at hDef
  cases hDup : s.isDupInFrame sym
  · simp [hDup] at hDef
    rcases hDef with ⟨rfl, rfl⟩
    unfold ScopeStack.define ScopeStack.isDupInFrame ScopeStack.depth
    simp [updateBinding]
  · simp [hDup] at hDef
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.duplicate_in_same_frame_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.duplicate_in_same_frame_rejected

/-- Theorem 14: Successful `define` preserves `DepthSorted` (inductive invariant). -/
theorem define_preserves_depthSorted (s s' : ScopeStack) (sym id : Nat)
    (h : DepthSorted s) (hDef : s.define sym = Except.ok (id, s')) :
    DepthSorted s' := by
  unfold ScopeStack.define at hDef
  cases hDup : s.isDupInFrame sym
  · simp [hDup] at hDef
    rcases hDef with ⟨rfl, rfl⟩
    intro k
    unfold updateBinding
    by_cases hk : k = sym
    · subst hk
      simp only [↓reduceIte, StackDepthLT, ScopeStack.depth]
      refine ⟨Nat.lt_succ_self _, ?_⟩
      have hSym := h k
      unfold ScopeStack.isDupInFrame at hDup
      cases hStk : s.bindings k with
      | nil => trivial
      | cons hd tl =>
        rcases hd with ⟨d0, id0⟩
        rw [hStk] at hSym hDup
        have hNe : d0 ≠ s.scopeMarks.length := by
          intro hEq; rw [hEq] at hDup; simp [ScopeStack.depth] at hDup
        have hLt : d0 < s.scopeMarks.length + 1 := hSym.1
        exact ⟨by omega, hSym.2⟩
    · simp only [hk, ↓reduceIte]
      exact h k
  · simp [hDup] at hDef
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.define_preserves_depthSorted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.define_preserves_depthSorted

/-! ## Section 3: O(log F) Sorted Foreign-Symbol Binary Lookup == Linear Reference -/

/-- Weakly key-sorted invariant matching `ScopeGraph::attach_foreign_nodes` sorting order. -/
def SortedKeys (xs : List (Nat × Nat)) : Prop :=
  ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → (xs[i]'hi).1 ≤ (xs[j]'hj).1

/-- Linear `O(F)` reference lookup returning the first matching entry's payload. -/
def linearForeignLookup : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rest, key => if k = key then some v else linearForeignLookup rest key

/-- Lower-bound binary search (`partition_point` for `entry.key < key`) in `[lo, hi)`. -/
def lowerBoundGo (arr : List (Nat × Nat)) (key : Nat) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := lo + (hi - lo) / 2
    match arr[mid]? with
    | some (k, _) =>
      if k < key then lowerBoundGo arr key (mid + 1) hi
      else lowerBoundGo arr key lo mid
    | none => lo
  else lo
termination_by hi - lo

/-- `O(log F)` zero-alloc foreign-symbol lookup mirroring `ScopeGraphView::foreign_node_by_symbol`. -/
def binaryForeignLookup (arr : List (Nat × Nat)) (key : Nat) : Option Nat :=
  let idx := lowerBoundGo arr key 0 arr.length
  match arr[idx]? with
  | some (k, v) => if k = key then some v else none
  | none => none

private theorem lowerBoundGo_spec (arr : List (Nat × Nat)) (key lo hi : Nat)
    (hSort : SortedKeys arr) (hLoHi : lo ≤ hi) (hHiLen : hi ≤ arr.length)
    (hLeft : ∀ i (hi' : i < arr.length), i < lo → (arr[i]'hi').1 < key)
    (hRight : ∀ j (hj' : j < arr.length), hi ≤ j → key ≤ (arr[j]'hj').1) :
    let idx := lowerBoundGo arr key lo hi
    lo ≤ idx ∧ idx ≤ hi ∧
      (∀ i (hi' : i < arr.length), i < idx → (arr[i]'hi').1 < key) ∧
      (∀ j (hj' : j < arr.length), idx ≤ j → key ≤ (arr[j]'hj').1) := by
  unfold lowerBoundGo
  split
  · rename_i hLt
    have hMidLt : lo + (hi - lo) / 2 < arr.length := by omega
    dsimp only
    rw [List.getElem?_eq_getElem hMidLt]
    dsimp only
    split
    · rename_i hKlt
      have hRec := lowerBoundGo_spec arr key (lo + (hi - lo) / 2 + 1) hi hSort
        (by omega) hHiLen
        (fun i hi' hILt => by
          have hLeMid : i ≤ lo + (hi - lo) / 2 := by omega
          have hMon := hSort i (lo + (hi - lo) / 2) hi' hMidLt hLeMid
          omega)
        hRight
      exact ⟨by omega, hRec.2.1, hRec.2.2.1, hRec.2.2.2⟩
    · rename_i hKge
      have hRec := lowerBoundGo_spec arr key lo (lo + (hi - lo) / 2) hSort
        (by omega) (by omega)
        hLeft
        (fun j hj' hJGe => by
          have hMon := hSort (lo + (hi - lo) / 2) j hMidLt hj' hJGe
          omega)
      exact ⟨hRec.1, by omega, hRec.2.2.1, hRec.2.2.2⟩
  · rename_i hNotLt
    have hEq : lo = hi := by omega
    subst hEq
    exact ⟨Nat.le_refl _, Nat.le_refl _, hLeft, hRight⟩
termination_by hi - lo

private theorem linearLookup_eq_none_of_all_ne (xs : List (Nat × Nat)) (key : Nat)
    (hAll : ∀ i (hi : i < xs.length), (xs[i]'hi).1 ≠ key) :
    linearForeignLookup xs key = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold linearForeignLookup
    have h0 : k ≠ key := hAll 0 (by simp)
    simp only [h0, ↓reduceIte]
    exact ih (fun i hi => hAll (i + 1) (by simp; omega))

private theorem linearLookup_eq_some_at (xs : List (Nat × Nat)) (key idx : Nat)
    (hIdx : idx < xs.length)
    (hBefore : ∀ i (hi : i < xs.length), i < idx → (xs[i]'hi).1 ≠ key)
    (hAt : (xs[idx]'hIdx).1 = key) :
    linearForeignLookup xs key = some (xs[idx]'hIdx).2 := by
  induction xs generalizing idx with
  | nil => cases hIdx
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at hAt ⊢
      unfold linearForeignLookup
      simp [hAt]
    | succ idx' =>
      have h0 : k ≠ key := hBefore 0 (by simp) (Nat.zero_lt_succ _)
      unfold linearForeignLookup
      simp only [h0, ↓reduceIte]
      exact ih idx' (by simp at hIdx; omega)
        (fun i hi hLt => hBefore (i + 1) (by simp; omega) (Nat.succ_lt_succ hLt))
        hAt

/-- Theorem 15: Lower-bound binary search index is bounded within `[0, arr.length]` and
    partitions `arr` strictly at `< key` vs. `≥ key`. -/
theorem lowerBound_partition_spec (arr : List (Nat × Nat)) (key : Nat) (hSort : SortedKeys arr) :
    let idx := lowerBoundGo arr key 0 arr.length
    idx ≤ arr.length ∧
      (∀ i (hi : i < arr.length), i < idx → (arr[i]'hi).1 < key) ∧
      (∀ j (hj : j < arr.length), idx ≤ j → key ≤ (arr[j]'hj).1) := by
  have h := lowerBoundGo_spec arr key 0 arr.length hSort (Nat.zero_le _) (Nat.le_refl _)
    (fun i _ hi => by omega) (fun j hj hGe => by omega)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.lowerBound_partition_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.lowerBound_partition_spec

/-- Theorem 16: Sorted `O(log F)` binary foreign-symbol lookup equals `O(F)` linear lookup. -/
theorem binaryForeignLookup_eq_linear (arr : List (Nat × Nat)) (key : Nat)
    (hSort : SortedKeys arr) :
    binaryForeignLookup arr key = linearForeignLookup arr key := by
  have ⟨hLeLen, hLeft, hRight⟩ := lowerBound_partition_spec arr key hSort
  unfold binaryForeignLookup
  dsimp only
  generalize hIdxDef : lowerBoundGo arr key 0 arr.length = idx at hLeLen hLeft hRight ⊢
  by_cases hLt : idx < arr.length
  · rw [List.getElem?_eq_getElem hLt]
    dsimp only
    by_cases hEq : (arr[idx]'hLt).1 = key
    · simp only [hEq, ↓reduceIte]
      symm
      exact linearLookup_eq_some_at arr key idx hLt
        (fun i hi hI => Nat.ne_of_lt (hLeft i hi hI)) hEq
    · simp only [hEq, ↓reduceIte]
      symm
      apply linearLookup_eq_none_of_all_ne
      intro i hi
      by_cases hILt : i < idx
      · exact Nat.ne_of_lt (hLeft i hi hILt)
      · have hGe : idx ≤ i := by omega
        have hKeyLeIdx : key ≤ (arr[idx]'hLt).1 := hRight idx hLt (Nat.le_refl _)
        have hIdxLeI : (arr[idx]'hLt).1 ≤ (arr[i]'hi).1 := hSort idx i hLt hi hGe
        omega
  · have hEqLen : idx = arr.length := by omega
    rw [List.getElem?_eq_none (by omega)]
    dsimp only
    symm
    apply linearLookup_eq_none_of_all_ne
    intro i hi
    exact Nat.ne_of_lt (hLeft i hi (by omega))
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.binaryForeignLookup_eq_linear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.binaryForeignLookup_eq_linear

/-- Theorem 17: On sorted foreign tables, `binaryForeignLookup` returns `none` iff no entry
    has key `key`. -/
theorem binaryForeignLookup_none_iff (arr : List (Nat × Nat)) (key : Nat)
    (hSort : SortedKeys arr) :
    binaryForeignLookup arr key = none ↔ ∀ p ∈ arr, p.1 ≠ key := by
  rw [binaryForeignLookup_eq_linear arr key hSort]
  clear hSort
  induction arr with
  | nil => simp [linearForeignLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold linearForeignLookup
    by_cases hEq : k = key
    · subst hEq; simp
    · simp [hEq, ih]
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.binaryForeignLookup_none_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.binaryForeignLookup_none_iff

/-- Theorem 18: Whenever `binaryForeignLookup` returns `some v`, `(key, v)` is in `arr`. -/
theorem binaryForeignLookup_some_mem (arr : List (Nat × Nat)) (key v : Nat)
    (hSort : SortedKeys arr) (hSome : binaryForeignLookup arr key = some v) :
    (key, v) ∈ arr := by
  rw [binaryForeignLookup_eq_linear arr key hSort] at hSome
  clear hSort
  induction arr with
  | nil => simp [linearForeignLookup] at hSome
  | cons hd tl ih =>
    rcases hd with ⟨k, v0⟩
    unfold linearForeignLookup at hSome
    by_cases hEq : k = key
    · subst hEq
      simp only [↓reduceIte, Option.some.injEq] at hSome
      subst hSome
      exact List.Mem.head tl
    · simp only [hEq, ↓reduceIte] at hSome
      exact List.Mem.tail _ (ih hSome)
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.binaryForeignLookup_some_mem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.binaryForeignLookup_some_mem

/-! ## Section 4: Order-Independent Canonical Export Hash Determinism -/

/-- Total lexicographic order on canonical export entries `(nameKey, digest)`. -/
def leEntry (a b : Nat × Nat) : Bool :=
  (a.1 < b.1) || ((a.1 == b.1) && (a.2 ≤ b.2))

/-- Propositional version of `leEntry`. -/
def LeEntry (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private theorem leEntry_iff (a b : Nat × Nat) : leEntry a b = true ↔ LeEntry a b := by
  unfold leEntry LeEntry
  simp [Bool.or_eq_true, Bool.and_eq_true]

private theorem leEntry_total (a b : Nat × Nat) : LeEntry a b ∨ LeEntry b a := by
  unfold LeEntry; omega

private theorem leEntry_antisymm {a b : Nat × Nat} (h1 : LeEntry a b) (h2 : LeEntry b a) :
    a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  unfold LeEntry at h1 h2
  have hFst : a1 = b1 := by omega
  have hSnd : a2 = b2 := by omega
  rw [hFst, hSnd]

private theorem leEntry_trans {a b c : Nat × Nat} (h1 : LeEntry a b) (h2 : LeEntry b c) :
    LeEntry a c := by
  unfold LeEntry at *; omega

/-- Pairwise sorted predicate on canonical export entries. -/
def SortedEntries : List (Nat × Nat) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, LeEntry x y) ∧ SortedEntries xs

/-- Insertion into a canonically sorted export list. -/
def insertEntry (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if leEntry x y then x :: y :: ys else y :: insertEntry x ys

/-- Canonical sort of export summaries mirroring `compute_export_summaries`'s sort step. -/
def canonSort : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertEntry x (canonSort xs)

/-- Order-independent canonical export hash: sort entries canonically, then apply hash `h`. -/
def canonicalExportHash (h : List (Nat × Nat) → Nat) (xs : List (Nat × Nat)) : Nat :=
  h (canonSort xs)

private theorem insertEntry_perm (x : Nat × Nat) (xs : List (Nat × Nat)) :
    List.Perm (x :: xs) (insertEntry x xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertEntry
    cases leEntry x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.Perm.trans (List.Perm.swap y x ys) (List.Perm.cons y ih)
    · simp only [↓reduceIte]
      exact List.Perm.refl _

private theorem insertEntry_sorted (x : Nat × Nat) (xs : List (Nat × Nat))
    (hS : SortedEntries xs) : SortedEntries (insertEntry x xs) := by
  induction xs with
  | nil =>
    simp [insertEntry, SortedEntries]
  | cons y ys ih =>
    unfold insertEntry
    cases hLe : leEntry x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hYx : LeEntry y x := by
        rcases leEntry_total x y with hXy | hYx
        · have := (leEntry_iff x y).mpr hXy; rw [hLe] at this; cases this
        · exact hYx
      refine ⟨?_, ih hS.2⟩
      intro z hz
      have hzMem : z ∈ x :: ys := (insertEntry_perm x ys).symm.subset hz
      cases hzMem with
      | head => exact hYx
      | tail _ hInYs => exact hS.1 z hInYs
    · simp only [↓reduceIte]
      have hXy : LeEntry x y := (leEntry_iff x y).mp hLe
      refine ⟨?_, hS⟩
      intro z hz
      cases hz with
      | head => exact hXy
      | tail _ hInYs => exact leEntry_trans hXy (hS.1 z hInYs)

/-- Theorem 19: `canonSort` produces a permutation of the input export list. -/
theorem canonSort_perm (xs : List (Nat × Nat)) : List.Perm xs (canonSort xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact List.Perm.trans (List.Perm.cons x ih) (insertEntry_perm x (canonSort xs))
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.canonSort_perm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.canonSort_perm

/-- Theorem 20: `canonSort` always produces a canonically sorted export list. -/
theorem canonSort_sorted (xs : List (Nat × Nat)) : SortedEntries (canonSort xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insertEntry_sorted x (canonSort xs) ih
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.canonSort_sorted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.canonSort_sorted

/-- Theorem 21: Any two canonically sorted lists that are permutations of each other are equal. -/
theorem sortedEntries_perm_eq {xs ys : List (Nat × Nat)}
    (hSx : SortedEntries xs) (hSy : SortedEntries ys) (hPerm : List.Perm xs ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact hPerm.nil_eq
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (List.cons_ne_nil x xs hPerm.symm.nil_eq.symm)
    | cons y ys =>
      have hXin : x ∈ y :: ys := hPerm.subset (List.Mem.head xs)
      have hYin : y ∈ x :: xs := hPerm.symm.subset (List.Mem.head ys)
      have hXy : LeEntry x y := by
        cases hYin with
        | head => exact Or.inr ⟨rfl, Nat.le_refl _⟩
        | tail _ hT => exact hSx.1 y hT
      have hYx : LeEntry y x := by
        cases hXin with
        | head => exact Or.inr ⟨rfl, Nat.le_refl _⟩
        | tail _ hT => exact hSy.1 x hT
      have hEq : x = y := leEntry_antisymm hXy hYx
      subst hEq
      have hTailPerm : List.Perm xs ys := (List.perm_cons x).mp hPerm
      rw [ih hSx.2 hSy.2 hTailPerm]
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.sortedEntries_perm_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.sortedEntries_perm_eq

/-- Theorem 22: `canonSort` is invariant under arbitrary declaration-order permutations. -/
theorem canonSort_perm_invariant {xs ys : List (Nat × Nat)} (hPerm : List.Perm xs ys) :
    canonSort xs = canonSort ys := by
  apply sortedEntries_perm_eq (canonSort_sorted xs) (canonSort_sorted ys)
  exact List.Perm.trans (canonSort_perm xs).symm (List.Perm.trans hPerm (canonSort_perm ys))
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.canonSort_perm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.canonSort_perm_invariant

/-- Theorem 23: Order-independent canonical export hash determinism — any permutation of
    exported declarations produces the identical canonical hash digest. -/
theorem canonicalExportHash_order_independent (h : List (Nat × Nat) → Nat)
    {xs ys : List (Nat × Nat)} (hPerm : List.Perm xs ys) :
    canonicalExportHash h xs = canonicalExportHash h ys := by
  unfold canonicalExportHash
  rw [canonSort_perm_invariant hPerm]
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.canonicalExportHash_order_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.canonicalExportHash_order_independent

/-- Theorem 24: Canonical export hashing is idempotent under pre-sorting. -/
theorem canonicalExportHash_idempotent (h : List (Nat × Nat) → Nat) (xs : List (Nat × Nat)) :
    canonicalExportHash h (canonSort xs) = canonicalExportHash h xs :=
  canonicalExportHash_order_independent h (canonSort_perm xs).symm
/--
info: 'ZedVerify.ScopeStackUndoTrailSound.canonicalExportHash_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ScopeStackUndoTrailSound.canonicalExportHash_idempotent

end ZedVerify.ScopeStackUndoTrailSound
