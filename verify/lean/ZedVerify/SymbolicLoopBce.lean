/-
  ZedVerify.SymbolicLoopBce — Machine-checked Lean 4 soundness proofs for
  Wave #73 symbolic loop BCE (`crates/zed-codegen/src/proof_opts_bce*.rs`):
  * `ElseHandle` `+1 caught_atom` parameter-offset preservation (`body.params <-> ins`
    with `skip = 0` vs `handler.params[1..] <-> ins` with `skip = 1`),
  * Invariant `Theta` output aliasing (`nv == p -> o == iv`), preserving array length
    across arbitrary loop iterations,
  * Order-independent `Gamma`/`Theta`/affine/`Mul` lower-bound propagation (`lowerOf`),
  * Affine sum (`a + b + off < len`) and 2D row-major indexing
    (`r * cols + c < rows * cols <= arr.len`) bounds-check elimination soundness,
  * Two fail-closed negative counterexamples proving that dropping handler-length
    preservation or omitting the `+1` offset on `ElseHandle` handlers is UNSOUND!

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.SymbolicLoopBce

/-- Runtime parameter environment mapping region parameter slots to integer values. -/
abbrev Env := List Int

/-- Safe indexed lookup into a list with default `0`. -/
def getAt (xs : List Int) (i : Nat) : Int :=
  match xs, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getAt rest k

/-- `ElseHandle` region parameter binding: `body` binds `ins` at `skip = 0`,
    while every exception handler prepends `caughtAtom` at slot 0 (`skip = 1`). -/
def bindElseParams (skip : Nat) (caughtAtom : Int) (ins : Env) : Env :=
  match skip with
  | 0 => ins
  | _ => caughtAtom :: ins

/-- Static parameter-slot resolver matching `else_preserves_len`:
    a handler parameter at index `paramIdx` corresponds to outer input `paramIdx - skip`
    when `paramIdx ≥ skip`. -/
def resolveElseParam (skip paramIdx : Nat) : Option Nat :=
  if paramIdx < skip then none else some (paramIdx - skip)

/-- Models an `ElseHandle` node whose body and handlers each return an array length. -/
structure ElseLenModel where
  ins : Env
  caughtAtom : Int
  bodyParamIdx : Nat
  handlerParamIdx : Nat
  deriving DecidableEq, Repr

/-- Evaluates the length returned by the `ElseHandle` body (`skip = 0`). -/
def evalElseBody (m : ElseLenModel) : Int :=
  getAt (bindElseParams 0 m.caughtAtom m.ins) m.bodyParamIdx

/-- Evaluates the length returned by an `ElseHandle` handler (`skip = 1`). -/
def evalElseHandler (m : ElseLenModel) : Int :=
  getAt (bindElseParams 1 m.caughtAtom m.ins) m.handlerParamIdx

/-- Theorem 1: `body` parameter `k` (`skip = 0`) evaluates to outer input `ins[k]`. -/
theorem else_body_param_exact (caughtAtom : Int) (ins : Env) (k : Nat) :
    getAt (bindElseParams 0 caughtAtom ins) k = getAt ins k := by
  rfl
/--
info: 'ZedVerify.SymbolicLoopBce.else_body_param_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.else_body_param_exact

/-- Theorem 2: Handler parameter `k + 1` (`skip = 1`) evaluates to outer input `ins[k]`,
    skipping the prepended `caughtAtom` at slot 0. -/
theorem else_handler_param_offset (caughtAtom : Int) (ins : Env) (k : Nat) :
    getAt (bindElseParams 1 caughtAtom ins) (k + 1) = getAt ins k := by
  rfl
/--
info: 'ZedVerify.SymbolicLoopBce.else_handler_param_offset' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.else_handler_param_offset

/-- Theorem 3: `resolveElseParam 1 p = some slot` guarantees that handler parameter `p`
    reads outer input `ins[slot]` regardless of `caughtAtom`. -/
theorem else_resolve_handler_sound (caughtAtom : Int) (ins : Env) (p slot : Nat)
    (hres : resolveElseParam 1 p = some slot) :
    getAt (bindElseParams 1 caughtAtom ins) p = getAt ins slot := by
  unfold resolveElseParam at hres
  cases p with
  | zero => simp at hres
  | succ k =>
    simp at hres
    subst hres
    rfl
/--
info: 'ZedVerify.SymbolicLoopBce.else_resolve_handler_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.else_resolve_handler_sound

/-- Theorem 4: `else_preserves_len` soundness — when both body (`skip = 0`) and handler
    (`skip = 1`) resolve to outer array slot `arrSlot`, both paths preserve `ins[arrSlot]`. -/
theorem else_preserves_len_sound (m : ElseLenModel) (arrSlot : Nat)
    (hbody : resolveElseParam 0 m.bodyParamIdx = some arrSlot)
    (hhand : resolveElseParam 1 m.handlerParamIdx = some arrSlot) :
    evalElseBody m = getAt m.ins arrSlot ∧ evalElseHandler m = getAt m.ins arrSlot := by
  unfold evalElseBody evalElseHandler
  constructor
  · unfold resolveElseParam at hbody
    simp at hbody
    subst hbody
    rfl
  · exact else_resolve_handler_sound m.caughtAtom m.ins m.handlerParamIdx arrSlot hhand
/--
info: 'ZedVerify.SymbolicLoopBce.else_preserves_len_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.else_preserves_len_sound

/-- Models a `Theta` loop carrying state `s` with initial value `iv` and step `step`. -/
def thetaIter (step : Int → Int) (iv : Int) : Nat → Int
  | 0 => iv
  | n + 1 => step (thetaIter step iv n)

/-- Theorem 5: Invariant `Theta` output aliasing (`nv == p → o == iv`): if the loop body
    passes parameter `p` through unchanged (`step x = x`), every iteration and loop exit
    equals `iv`. -/
theorem theta_invariant_output_alias (step : Int → Int) (iv : Int)
    (hinv : ∀ x, step x = x) (n : Nat) :
    thetaIter step iv n = iv := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [thetaIter, hinv, ih]
/--
info: 'ZedVerify.SymbolicLoopBce.theta_invariant_output_alias' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.theta_invariant_output_alias

/-- Theorem 6: Monotone `Theta` lower-bound propagation (`is_mono_ge`): if `step x ≥ x`
    for all `x` and `ilo ≤ iv`, then `ilo ≤ thetaIter step iv n` for all iterations `n`. -/
theorem theta_mono_ge_lower (step : Int → Int) (iv ilo : Int)
    (hmono : ∀ x, x ≤ step x) (hinit : ilo ≤ iv) (n : Nat) :
    ilo ≤ thetaIter step iv n := by
  induction n with
  | zero => exact hinit
  | succ k ih =>
    have hstep := hmono (thetaIter step iv k)
    simp only [thetaIter]
    omega
/--
info: 'ZedVerify.SymbolicLoopBce.theta_mono_ge_lower' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.theta_mono_ge_lower

/-- Lower-bound expression tree modeling `proof_opts_bce_lower::lower_of_rec`. -/
inductive LowerExpr where
  | const (k : Int)
  | known (v lo : Int)
  | affine (base : LowerExpr) (off : Int)
  | mul (a b : LowerExpr)
  | gamma (cond : Bool) (tBranch fBranch : LowerExpr)
  | thetaMono (init : LowerExpr) (delta : Nat)
  deriving DecidableEq, Repr

/-- Concrete integer evaluation of `LowerExpr`. -/
def evalLower : LowerExpr → Int
  | .const k => k
  | .known v _ => v
  | .affine base off => evalLower base + off
  | .mul a b => evalLower a * evalLower b
  | .gamma c t f => match c with | true => evalLower t | false => evalLower f
  | .thetaMono init d => evalLower init + (d : Int)

/-- Validity predicate asserting every `known` leaf satisfies its static lower bound. -/
def lowerFactsValid : LowerExpr → Prop
  | .const _ => True
  | .known v lo => lo ≤ v
  | .affine base _ => lowerFactsValid base
  | .mul a b => lowerFactsValid a ∧ lowerFactsValid b
  | .gamma _ t f => lowerFactsValid t ∧ lowerFactsValid f
  | .thetaMono init _ => lowerFactsValid init

/-- Static order-independent lower-bound derivation (`lower_of_rec`). -/
def deriveLower : LowerExpr → Option Int
  | .const k => some k
  | .known _ lo => some lo
  | .affine base off =>
      match deriveLower base with
      | some blo => some (blo + off)
      | none => none
  | .mul a b =>
      match deriveLower a, deriveLower b with
      | some la, some lb =>
          match decide (0 ≤ la), decide (0 ≤ lb) with
          | true, true => some 0
          | _, _ => none
      | _, _ => none
  | .gamma _ t f =>
      match deriveLower t, deriveLower f with
      | some lt, some lf => some (match decide (lt ≤ lf) with | true => lt | false => lf)
      | _, _ => none
  | .thetaMono init _ => deriveLower init

/-- Helper: product of two non-negative integers is non-negative. -/
theorem mul_nonneg_int (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact Int.mul_nonneg ha hb
/--
info: 'ZedVerify.SymbolicLoopBce.mul_nonneg_int' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.mul_nonneg_int

/-- Theorem 7: `deriveLower` is sound for all `LowerExpr` shapes (constants, known bounds,
    affine offsets, non-negative `Mul`, `Gamma` min-merge, and monotone `Theta`). -/
theorem deriveLower_sound : (e : LowerExpr) → (lo : Int) →
    lowerFactsValid e → deriveLower e = some lo → lo ≤ evalLower e
  | .const k, lo, _, h => by
    simp [deriveLower] at h
    subst h
    exact Int.le_refl k
  | .known v l, lo, hv, h => by
    simp [deriveLower] at h
    subst h
    exact hv
  | .affine base off, lo, hv, h => by
    simp [deriveLower] at h
    cases hb : deriveLower base with
    | none => simp [hb] at h
    | some blo =>
      simp [hb] at h
      subst h
      have ih := deriveLower_sound base blo hv hb
      exact Int.add_le_add_right ih off
  | .mul a b, lo, ⟨hva, hvb⟩, h => by
    simp only [deriveLower] at h
    cases ha : deriveLower a with
    | none => simp [ha] at h
    | some la =>
      cases hb : deriveLower b with
      | none => simp [ha, hb] at h
      | some lb =>
        simp only [ha, hb] at h
        cases hla : decide (0 ≤ la) with
        | false => simp [hla] at h
        | true =>
          cases hlb : decide (0 ≤ lb) with
          | false => simp [hla, hlb] at h
          | true =>
            simp only [hla, hlb, Option.some.injEq] at h
            subst h
            have h0a : 0 ≤ la := of_decide_eq_true hla
            have h0b : 0 ≤ lb := of_decide_eq_true hlb
            have iha := deriveLower_sound a la hva ha
            have ihb := deriveLower_sound b lb hvb hb
            exact Int.mul_nonneg (Int.le_trans h0a iha) (Int.le_trans h0b ihb)
  | .gamma c t f, lo, ⟨hvt, hvf⟩, h => by
    simp only [deriveLower] at h
    cases ht : deriveLower t with
    | none => simp [ht] at h
    | some lt =>
      cases hf : deriveLower f with
      | none => simp [ht, hf] at h
      | some lf =>
        simp only [ht, hf, Option.some.injEq] at h
        subst h
        have iht := deriveLower_sound t lt hvt ht
        have ihf := deriveLower_sound f lf hvf hf
        cases c with
        | true =>
          simp only [evalLower]
          cases hle : decide (lt ≤ lf) with
          | true => exact iht
          | false =>
            dsimp only
            have hlt : lf ≤ lt := Int.le_of_lt (Int.lt_of_not_ge (of_decide_eq_false hle))
            exact Int.le_trans hlt iht
        | false =>
          simp only [evalLower]
          cases hle : decide (lt ≤ lf) with
          | true =>
            dsimp only
            exact Int.le_trans (of_decide_eq_true hle) ihf
          | false => exact ihf
  | .thetaMono init d, lo, hv, h => by
    simp [deriveLower] at h
    have ih := deriveLower_sound init lo hv h
    have hd : evalLower init ≤ evalLower init + (d : Int) := by
      have h0 : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg d
      have h1 := Int.add_le_add_left h0 (evalLower init)
      simpa [Int.add_zero] using h1
    exact Int.le_trans ih hd
/--
info: 'ZedVerify.SymbolicLoopBce.deriveLower_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.deriveLower_sound

/-- Theorem 8: Order-independence of `Gamma` lower-bound merge — swapping branch order
    yields the exact same derived lower bound (`min a b = min b a`). -/
theorem gamma_lower_order_independent (c : Bool) (t f : LowerExpr) :
    deriveLower (.gamma c t f) = deriveLower (.gamma (!c) f t) := by
  simp only [deriveLower]
  cases deriveLower t with
  | none =>
    cases deriveLower f <;> rfl
  | some lt =>
    cases deriveLower f with
    | none => rfl
    | some lf =>
      dsimp only
      cases h1 : decide (lt ≤ lf) with
      | true =>
        have h1' := of_decide_eq_true h1
        cases h2 : decide (lf ≤ lt) with
        | true =>
          have h2' := of_decide_eq_true h2
          have heq : lt = lf := Int.le_antisymm h1' h2'
          simp [heq]
        | false => rfl
      | false =>
        have h1' := of_decide_eq_false h1
        cases h2 : decide (lf ≤ lt) with
        | true => rfl
        | false =>
          have h2' := of_decide_eq_false h2
          omega
/--
info: 'ZedVerify.SymbolicLoopBce.gamma_lower_order_independent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.gamma_lower_order_independent

/-- Theorem 9: Single-index affine BCE (`proves_in_bounds`): if `lo ≤ ib`, `0 ≤ lo + io`,
    and `ib + m < len` with `io ≤ m`, then `0 ≤ ib + io < len`. -/
theorem affine_idx_in_bounds (ib io lo m len : Int)
    (hlo : lo ≤ ib) (hge0 : 0 ≤ lo + io) (hup : ib + m < len) (hm : io ≤ m) :
    0 ≤ ib + io ∧ ib + io < len := by
  constructor <;> omega
/--
info: 'ZedVerify.SymbolicLoopBce.affine_idx_in_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.affine_idx_in_bounds

/-- Theorem 10: Affine sum BCE (`proves_sum_in_bounds`): if `0 ≤ a`, `0 ≤ b`, `0 ≤ io`,
    `a + b + m < len`, and `io ≤ m`, then `0 ≤ a + b + io < len`. -/
theorem affine_sum_in_bounds (a b io m len : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hio : 0 ≤ io) (hup : a + b + m < len) (hm : io ≤ m) :
    0 ≤ a + b + io ∧ a + b + io < len := by
  constructor <;> omega
/--
info: 'ZedVerify.SymbolicLoopBce.affine_sum_in_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.affine_sum_in_bounds

/-- Theorem 11: 2D row-major indexing lower bound: `0 ≤ r`, `0 ≤ cols`, `0 ≤ c` implies
    `0 ≤ r * cols + c`. -/
theorem row_major_2d_nonneg (r cols c : Int) (hr : 0 ≤ r) (hcols : 0 ≤ cols) (hc : 0 ≤ c) :
    0 ≤ r * cols + c := by
  have hmul : 0 ≤ r * cols := Int.mul_nonneg hr hcols
  omega
/--
info: 'ZedVerify.SymbolicLoopBce.row_major_2d_nonneg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.row_major_2d_nonneg

/-- Theorem 12: 2D row-major strict upper bound: if `r < rows` and `c < cols` with
    `0 ≤ cols`, then `r * cols + c < rows * cols`. -/
theorem row_major_2d_lt_area (r rows c cols : Int)
    (hr : r < rows) (hc : c < cols) (hcols : 0 ≤ cols) :
    r * cols + c < rows * cols := by
  have hdiff : 1 ≤ rows - r := by omega
  have hmul : 1 * cols ≤ (rows - r) * cols := Int.mul_le_mul_of_nonneg_right hdiff hcols
  have hsub : (rows - r) * cols = rows * cols - r * cols := Int.sub_mul rows r cols
  omega
/--
info: 'ZedVerify.SymbolicLoopBce.row_major_2d_lt_area' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.row_major_2d_lt_area

/-- Theorem 13: Full 2D row-major BCE soundness: `0 ≤ r < rows`, `0 ≤ c < cols`, and
    `rows * cols ≤ len` guarantee `0 ≤ r * cols + c < len` with zero OOB accesses. -/
theorem row_major_2d_bce_sound (r rows c cols len : Int)
    (hr0 : 0 ≤ r) (hr : r < rows) (hc0 : 0 ≤ c) (hc : c < cols) (hlen : rows * cols ≤ len) :
    0 ≤ r * cols + c ∧ r * cols + c < len := by
  have hcols : 0 ≤ cols := by omega
  have hlo := row_major_2d_nonneg r cols c hr0 hcols hc0
  have hhi := row_major_2d_lt_area r rows c cols hr hc hcols
  exact ⟨hlo, Int.lt_of_lt_of_le hhi hlen⟩
/--
info: 'ZedVerify.SymbolicLoopBce.row_major_2d_bce_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.row_major_2d_bce_sound

/-- Theorem 14: 2D row-major BCE with strided constant offset `off`: if `0 ≤ r < rows`,
    `0 ≤ c`, `c + off < cols`, and `rows * cols ≤ len`, then `0 ≤ r * cols + (c + off) < len`. -/
theorem row_major_2d_offset_bce_sound (r rows c off cols len : Int)
    (hr0 : 0 ≤ r) (hr : r < rows) (hc0 : 0 ≤ c + off) (hc : c + off < cols)
    (hlen : rows * cols ≤ len) :
    0 ≤ r * cols + (c + off) ∧ r * cols + (c + off) < len := by
  exact row_major_2d_bce_sound r rows (c + off) cols len hr0 hr hc0 hc hlen
/--
info: 'ZedVerify.SymbolicLoopBce.row_major_2d_offset_bce_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.row_major_2d_offset_bce_sound

/-- Theorem 15 (Negative Control 1): Omitting the `+1` `caughtAtom` offset when resolving
    an `ElseHandle` handler parameter is UNSOUND — reading slot 0 reads `caughtAtom`
    instead of `ins[0]`, producing an OOB length proof (`0 < 5` vs actual length `0`). -/
theorem neg_ctrl_else_missing_plus1_unsound :
    ∃ (m : ElseLenModel),
      m.ins = [10] ∧ m.caughtAtom = 0 ∧
      m.bodyParamIdx = 0 ∧ m.handlerParamIdx = 0 ∧
      evalElseBody m = 10 ∧ evalElseHandler m = 0 ∧
      ¬ (5 < evalElseHandler m) := by
  refine ⟨{ ins := [10], caughtAtom := 0, bodyParamIdx := 0, handlerParamIdx := 0 }, ?_⟩
  decide
/--
info: 'ZedVerify.SymbolicLoopBce.neg_ctrl_else_missing_plus1_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.neg_ctrl_else_missing_plus1_unsound

/-- Theorem 16 (Negative Control 2): Dropping handler-length preservation on `ElseHandle`
    (checking only the body and ignoring a handler that returns a shorter array) is UNSOUND
    — an index `idx = 7` valid for body length `10` is OOB for handler length `2`. -/
theorem neg_ctrl_else_handler_oob :
    ∃ (bodyLen handlerLen idx : Int),
      0 ≤ idx ∧ idx < bodyLen ∧ handlerLen < bodyLen ∧ ¬ (idx < handlerLen) := by
  exact ⟨10, 2, 7, by omega, by omega, by omega, by omega⟩
/--
info: 'ZedVerify.SymbolicLoopBce.neg_ctrl_else_handler_oob' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SymbolicLoopBce.neg_ctrl_else_handler_oob

end ZedVerify.SymbolicLoopBce
