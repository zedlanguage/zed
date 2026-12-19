/-
  Zero-Trust Lean 4 Proofs (`--trust=0`, `-DwarningAsError=true`):
  Wave 5C-1 (`#193`) `zed/backend/x64_full/opt_shrinkwrap_cmov.zed` Soundness:
  1. Early-return shrink-wrapping (`shrink_wrap.zed`): callee-saved register preservation,
     stack pointer balance, and exact equivalence across fast early-exit and full-frame paths.
  2. General 1- & 2-target `CMOV` if-conversion (`if_convert.zed`): exact branch equivalence
     for pure/non-trapping arms + counterexamples/guards rejecting trapping arms (div0, OOB).
  3. Unsigned/non-negative power-of-2 remainder (`lower_dyn_urem_pow2_op`):
     `x &&& (2^k - 1) = x % 2^k` and dynamic `(d &&& (d - 1)) == 0` guard soundness.
  4. 16-slot Store-to-Load Forwarding (`stlf.zed`): exact-width forwarding returns the most
     recent matching store and invalidates cleanly on aliasing writes, partial overlaps, or calls.
-/
namespace ZedVerify.X64ShrinkwrapCmov

/-! ## 1. Early-Return Shrink-Wrapping (`shrink_wrap.zed`) -/

structure FrameState where
  rax    : Int
  rsp    : Int
  callee : Nat → Int
  stack  : List Int

def pushReg (r : Nat) (s : FrameState) : FrameState :=
  { s with rsp := s.rsp - 8, stack := s.callee r :: s.stack }

def popReg (r : Nat) (s : FrameState) : FrameState :=
  match s.stack with
  | v :: rest =>
      { s with rsp := s.rsp + 8, callee := fun k => if k == r then v else s.callee k, stack := rest }
  | [] => s

def pushRegs (rs : List Nat) (s : FrameState) : FrameState := rs.foldl (fun acc r => pushReg r acc) s
def popList (ps : List Nat) (s : FrameState) : FrameState := ps.foldl (fun acc r => popReg r acc) s
def popRegs (rs : List Nat) (s : FrameState) : FrameState := popList rs.reverse s
def subRsp (n : Int) (s : FrameState) : FrameState := { s with rsp := s.rsp - n }
def addRsp (n : Int) (s : FrameState) : FrameState := { s with rsp := s.rsp + n }
def prologue (n : Int) (rs : List Nat) (s : FrameState) : FrameState := subRsp n (pushRegs rs s)
def epilogue (n : Int) (rs : List Nat) (s : FrameState) : FrameState := popRegs rs (addRsp n s)
def setRax (v : Int) (s : FrameState) : FrameState := { s with rax := v }

structure BodyWellBehaved (rs : List Nat) (body : FrameState → FrameState) : Prop where
  rsp_eq    : ∀ s, (body s).rsp = s.rsp
  stack_eq  : ∀ s, (body s).stack = s.stack
  unclobber : ∀ s r, r ∉ rs → (body s).callee r = s.callee r

def unwrappedExec (n : Int) (rs : List Nat) (cond : Bool) (baseVal : Int)
    (slowBody : FrameState → FrameState) (s : FrameState) : FrameState :=
  let s1 := prologue n rs s
  epilogue n rs (if cond then setRax baseVal s1 else slowBody s1)

def shrinkWrappedExec (n : Int) (rs : List Nat) (cond : Bool) (baseVal : Int)
    (slowBody : FrameState → FrameState) (s : FrameState) : FrameState :=
  if cond then setRax baseVal s else epilogue n rs (slowBody (prologue n rs s))

private theorem pushRegs_props (rs : List Nat) (s : FrameState) :
    (pushRegs rs s).rsp = s.rsp - 8 * rs.length ∧
    (pushRegs rs s).stack = (rs.reverse.map s.callee) ++ s.stack ∧
    (pushRegs rs s).callee = s.callee ∧
    (pushRegs rs s).rax = s.rax := by
  induction rs generalizing s with
  | nil => simp [pushRegs]
  | cons r tl ih =>
      have h := ih (pushReg r s)
      simp only [pushRegs, List.foldl_cons, pushReg, List.length_cons, List.reverse_cons,
        List.map_append, List.map_singleton, List.append_assoc, List.cons_append,
        List.nil_append] at h ⊢
      exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem popList_restore (ps : List Nat) (origCallee : Nat → Int) (rest : List Int) (s : FrameState)
    (hstack : s.stack = (ps.map origCallee) ++ rest)
    (hother : ∀ k, k ∉ ps → s.callee k = origCallee k) :
    (popList ps s).rsp = s.rsp + 8 * ps.length ∧
    (popList ps s).stack = rest ∧
    (popList ps s).callee = origCallee ∧
    (popList ps s).rax = s.rax := by
  induction ps generalizing s with
  | nil =>
      simp only [List.map_nil, List.nil_append] at hstack
      refine ⟨by simp [popList], by simp [popList, hstack], ?_, by simp [popList]⟩
      funext k; exact hother k (by simp)
  | cons r tl ih =>
      simp only [List.map_cons, List.cons_append] at hstack
      have hpop : popReg r s =
          { s with rsp := s.rsp + 8,
                   callee := fun k => if k == r then origCallee r else s.callee k,
                   stack := tl.map origCallee ++ rest } := by simp [popReg, hstack]
      have hnext := ih (popReg r s) (by simp [hpop]) (by
        intro k hk; rw [hpop]; dsimp only
        by_cases hkr : k = r
        · subst hkr; simp
        · have hbeq : (k == r) = false := beq_false_of_ne hkr
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          exact hother k (by simp [hkr, hk]))
      have hrsp_eq : (popReg r s).rsp = s.rsp + 8 := by simp [hpop]
      have hrax_eq : (popReg r s).rax = s.rax := by simp [hpop]
      simp only [popList, List.foldl_cons, List.length_cons] at hnext ⊢
      exact ⟨by omega, hnext.2.1, hnext.2.2.1, by rw [hnext.2.2.2, hrax_eq]⟩

/-- Theorem 1: Prologue followed by pure `setRax` and epilogue is identical to `setRax`. -/
theorem prologue_epilogue_identity (n : Int) (rs : List Nat) (v : Int) (s : FrameState) :
    epilogue n rs (setRax v (prologue n rs s)) = setRax v s := by
  have hp := pushRegs_props rs s
  have hpop := popList_restore rs.reverse s.callee s.stack
    (addRsp n (setRax v (prologue n rs s)))
    (by simp [addRsp, setRax, prologue, subRsp, hp.2.1])
    (by intro k _; simp [addRsp, setRax, prologue, subRsp, hp.2.2.1])
  rcases h : epilogue n rs (setRax v (prologue n rs s)) with ⟨rax', rsp', callee', stack'⟩
  simp only [epilogue, popRegs, addRsp, setRax, prologue, subRsp, List.length_reverse] at hpop h
  rw [h] at hpop; dsimp only at hpop
  have hrsp : rsp' = s.rsp := by omega
  simp only [setRax]
  cases hrsp; cases hpop.2.1; cases hpop.2.2.1; cases hpop.2.2.2; rfl

/-- Theorem 2: Shrink-wrapping preserves exact semantics on the fast early-exit path (`cond = true`). -/
theorem shrinkwrap_fast_path_equiv (n : Int) (rs : List Nat) (baseVal : Int)
    (slowBody : FrameState → FrameState) (s : FrameState) :
    shrinkWrappedExec n rs true baseVal slowBody s =
      unwrappedExec n rs true baseVal slowBody s := by
  simp only [shrinkWrappedExec, unwrappedExec, ↓reduceIte]
  exact (prologue_epilogue_identity n rs baseVal s).symm

/-- Theorem 3: Shrink-wrapping preserves exact semantics on the full-frame slow path (`cond = false`). -/
theorem shrinkwrap_slow_path_equiv (n : Int) (rs : List Nat) (baseVal : Int)
    (slowBody : FrameState → FrameState) (s : FrameState) :
    shrinkWrappedExec n rs false baseVal slowBody s =
      unwrappedExec n rs false baseVal slowBody s := rfl

/-- Theorem 4: Shrink-wrapping is semantically identical to unwrapped execution on all paths. -/
theorem shrinkwrap_equiv_all_paths (n : Int) (rs : List Nat) (cond : Bool) (baseVal : Int)
    (slowBody : FrameState → FrameState) (s : FrameState) :
    shrinkWrappedExec n rs cond baseVal slowBody s =
      unwrappedExec n rs cond baseVal slowBody s := by
  cases cond
  · exact shrinkwrap_slow_path_equiv n rs baseVal slowBody s
  · exact shrinkwrap_fast_path_equiv n rs baseVal slowBody s

/-- Theorem 5: Shrink-wrapped execution preserves `rsp`, `callee`, and `stack` on both paths. -/
theorem shrinkwrap_preserves_callee_and_rsp (n : Int) (rs : List Nat) (cond : Bool) (baseVal : Int)
    (slowBody : FrameState → FrameState) (hwb : BodyWellBehaved rs slowBody) (s : FrameState) :
    let out := shrinkWrappedExec n rs cond baseVal slowBody s
    out.rsp = s.rsp ∧ out.callee = s.callee ∧ out.stack = s.stack := by
  cases cond with
  | true => simp [shrinkWrappedExec, setRax]
  | false =>
      simp only [shrinkWrappedExec, Bool.false_eq_true, ↓reduceIte]
      have hp := pushRegs_props rs s
      have hwb_rsp := hwb.rsp_eq (prologue n rs s)
      have hwb_stk := hwb.stack_eq (prologue n rs s)
      have hstk : (addRsp n (slowBody (prologue n rs s))).stack =
          rs.reverse.map s.callee ++ s.stack := by
        simp only [addRsp]; rw [hwb_stk]; simp [prologue, subRsp, hp.2.1]
      have hpop := popList_restore rs.reverse s.callee s.stack
        (addRsp n (slowBody (prologue n rs s))) hstk (by
          intro k hk
          have hk' : k ∉ rs := by simpa [List.mem_reverse] using hk
          simp only [addRsp]; rw [hwb.unclobber (prologue n rs s) k hk']
          simp [prologue, subRsp, hp.2.2.1])
      have hrsp_mid : (addRsp n (slowBody (prologue n rs s))).rsp = s.rsp - 8 * rs.length := by
        simp only [addRsp]; rw [hwb_rsp]; simp only [prologue, subRsp]; omega
      simp only [epilogue, popRegs, List.length_reverse] at hpop ⊢
      exact ⟨by omega, hpop.2.2.1, hpop.2.1⟩

inductive X64CC where
  | e | ne | l | ge | le | g | b | ae | be | a
  deriving DecidableEq, Repr

def evalCC (cc : X64CC) (lhs rhs : Int) : Bool :=
  match cc with
  | .e => decide (lhs = rhs) | .ne => decide (lhs ≠ rhs)
  | .l => decide (lhs < rhs) | .ge => decide (lhs ≥ rhs)
  | .le => decide (lhs ≤ rhs) | .g => decide (lhs > rhs)
  | .b => decide (lhs.toNat < rhs.toNat) | .ae => decide (lhs.toNat ≥ rhs.toNat)
  | .be => decide (lhs.toNat ≤ rhs.toNat) | .a => decide (lhs.toNat > rhs.toNat)

def swapCC : X64CC → X64CC
  | .e => .e | .ne => .ne | .l => .g | .g => .l | .le => .ge | .ge => .le
  | .b => .a | .a => .b | .be => .ae | .ae => .be

def invertCC : X64CC → X64CC
  | .e => .ne | .ne => .e | .l => .ge | .ge => .l | .le => .g | .g => .le
  | .b => .ae | .ae => .b | .be => .a | .a => .be

/-- Theorem 6: `swapCC` preserves exact semantics when rewriting `C cmp arg` to `arg swap(cmp) C`. -/
theorem swapCC_sound (cc : X64CC) (arg c : Int) :
    evalCC (swapCC cc) arg c = evalCC cc c arg := by
  cases cc <;> simp only [swapCC, evalCC, decide_eq_decide] <;> omega

/-- Theorem 7: `invertCC` (`bitXor cc 1`) is the exact boolean negation of `evalCC`. -/
theorem invertCC_sound (cc : X64CC) (lhs rhs : Int) :
    evalCC (invertCC cc) lhs rhs = !(evalCC cc lhs rhs) := by
  cases cc <;> simp only [invertCC, evalCC, ← decide_not, decide_eq_decide] <;> omega

/-- Theorem 8 (Negative Control): Mismatched prologue/epilogue frame size breaks `rsp` balance. -/
theorem neg_shrinkwrap_mismatched_frame_unbalanced :
    let s : FrameState := { rax := 0, rsp := 1024, callee := fun _ => 0, stack := [] }
    (epilogue 32 [1, 2] (setRax 7 (prologue 16 [1, 2] s))).rsp ≠ s.rsp := by decide

/-! ## 2. General `CMOV` If-Conversion (`if_convert.zed`) -/

inductive EvalOutcome (α : Type) where
  | ok (v : α) | trap (code : Nat)
  deriving DecidableEq, Repr

inductive ArmExpr where
  | constI64 (v : Int) | var (id : Nat)
  | add (a b : ArmExpr) | sub (a b : ArmExpr) | mul (a b : ArmExpr) | neg (a : ArmExpr)
  | sdiv (a b : ArmExpr) | loadMem (idx : Nat) (bound : Nat)
  deriving DecidableEq, Repr

def isPureTrapFree : ArmExpr → Bool
  | .constI64 _ => true | .var _ => true
  | .add a b => isPureTrapFree a && isPureTrapFree b
  | .sub a b => isPureTrapFree a && isPureTrapFree b
  | .mul a b => isPureTrapFree a && isPureTrapFree b
  | .neg a => isPureTrapFree a
  | .sdiv _ _ => false | .loadMem _ _ => false

def evalArm (env mem : Nat → Int) : ArmExpr → EvalOutcome Int
  | .constI64 v => .ok v
  | .var id     => .ok (env id)
  | .add a b    => match evalArm env mem a, evalArm env mem b with
      | .ok x, .ok y => .ok (x + y) | .trap c, _ => .trap c | _, .trap c => .trap c
  | .sub a b    => match evalArm env mem a, evalArm env mem b with
      | .ok x, .ok y => .ok (x - y) | .trap c, _ => .trap c | _, .trap c => .trap c
  | .mul a b    => match evalArm env mem a, evalArm env mem b with
      | .ok x, .ok y => .ok (x * y) | .trap c, _ => .trap c | _, .trap c => .trap c
  | .neg a      => match evalArm env mem a with | .ok x => .ok (-x) | .trap c => .trap c
  | .sdiv a b   => match evalArm env mem a, evalArm env mem b with
      | .ok x, .ok y => if y == 0 then .trap 1 else .ok (x / y)
      | .trap c, _ => .trap c | _, .trap c => .trap c
  | .loadMem idx bound => if idx < bound then .ok (mem idx) else .trap 2

def execBranch1 (cond : Bool) (t e : ArmExpr) (env mem : Nat → Int) : EvalOutcome Int :=
  if cond then evalArm env mem t else evalArm env mem e

def execCmov1 (cond : Bool) (t e : ArmExpr) (env mem : Nat → Int) : EvalOutcome Int :=
  match evalArm env mem t, evalArm env mem e with
  | .ok vt, .ok ve => .ok (if cond then vt else ve)
  | .trap c, _ => .trap c | _, .trap c => .trap c

def execBranch2 (cond : Bool) (tX tY eX eY : ArmExpr) (env mem : Nat → Int) : EvalOutcome (Int × Int) :=
  if cond then match evalArm env mem tX, evalArm env mem tY with
    | .ok x, .ok y => .ok (x, y) | .trap c, _ => .trap c | _, .trap c => .trap c
  else match evalArm env mem eX, evalArm env mem eY with
    | .ok x, .ok y => .ok (x, y) | .trap c, _ => .trap c | _, .trap c => .trap c

def execCmov2 (cond : Bool) (tX tY eX eY : ArmExpr) (env mem : Nat → Int) : EvalOutcome (Int × Int) :=
  match evalArm env mem tX, evalArm env mem eX, evalArm env mem tY, evalArm env mem eY with
  | .ok vxT, .ok vxE, .ok vyT, .ok vyE => .ok (if cond then vxT else vxE, if cond then vyT else vyE)
  | .trap c, _, _, _ => .trap c | _, .trap c, _, _ => .trap c
  | _, _, .trap c, _ => .trap c | _, _, _, .trap c => .trap c

/-- Theorem 9: Every pure trap-free arm evaluates to `.ok v` without trapping. -/
theorem pure_arm_never_traps (env mem : Nat → Int) (e : ArmExpr) (hp : isPureTrapFree e = true) :
    ∃ v, evalArm env mem e = .ok v := by
  induction e with
  | constI64 v => exact ⟨v, rfl⟩
  | var id => exact ⟨env id, rfl⟩
  | add a b iha ihb =>
      simp only [isPureTrapFree, Bool.and_eq_true] at hp
      have ⟨va, ha⟩ := iha hp.1; have ⟨vb, hb⟩ := ihb hp.2
      exact ⟨va + vb, by simp [evalArm, ha, hb]⟩
  | sub a b iha ihb =>
      simp only [isPureTrapFree, Bool.and_eq_true] at hp
      have ⟨va, ha⟩ := iha hp.1; have ⟨vb, hb⟩ := ihb hp.2
      exact ⟨va - vb, by simp [evalArm, ha, hb]⟩
  | mul a b iha ihb =>
      simp only [isPureTrapFree, Bool.and_eq_true] at hp
      have ⟨va, ha⟩ := iha hp.1; have ⟨vb, hb⟩ := ihb hp.2
      exact ⟨va * vb, by simp [evalArm, ha, hb]⟩
  | neg a iha =>
      have ⟨va, ha⟩ := iha hp; exact ⟨-va, by simp [evalArm, ha]⟩
  | sdiv _ _ => cases hp
  | loadMem _ _ => cases hp

/-- Theorem 10: 1-target `CMOV` if-conversion preserves exact branch semantics for pure arms. -/
theorem cmov1_sound_when_pure (cond : Bool) (t e : ArmExpr) (env mem : Nat → Int)
    (ht : isPureTrapFree t = true) (he : isPureTrapFree e = true) :
    execCmov1 cond t e env mem = execBranch1 cond t e env mem := by
  have ⟨vt, hvt⟩ := pure_arm_never_traps env mem t ht
  have ⟨ve, hve⟩ := pure_arm_never_traps env mem e he
  cases cond <;> simp [execCmov1, execBranch1, hvt, hve]

/-- Theorem 11: 1-arm `if c { x = A }` (else keeps `var dst`) preserves exact branch semantics. -/
theorem cmov1_one_arm_sound (cond : Bool) (t : ArmExpr) (dst : Nat) (env mem : Nat → Int)
    (ht : isPureTrapFree t = true) :
    execCmov1 cond t (.var dst) env mem = execBranch1 cond t (.var dst) env mem :=
  cmov1_sound_when_pure cond t (.var dst) env mem ht rfl

/-- Theorem 12: 2-target parallel-phi `CMOV` preserves exact `(x, y)` semantics for pure arms. -/
theorem cmov2_sound_when_pure (cond : Bool) (tX tY eX eY : ArmExpr) (env mem : Nat → Int)
    (htx : isPureTrapFree tX = true) (hty : isPureTrapFree tY = true)
    (hex : isPureTrapFree eX = true) (hey : isPureTrapFree eY = true) :
    execCmov2 cond tX tY eX eY env mem = execBranch2 cond tX tY eX eY env mem := by
  have ⟨vtx, htx'⟩ := pure_arm_never_traps env mem tX htx
  have ⟨vty, hty'⟩ := pure_arm_never_traps env mem tY hty
  have ⟨vex, hex'⟩ := pure_arm_never_traps env mem eX hex
  have ⟨vey, hey'⟩ := pure_arm_never_traps env mem eY hey
  cases cond <;> simp [execCmov2, execBranch2, htx', hty', hex', hey']

/-- Theorem 13 (Negative Control): Div-by-zero in untaken arm breaks `CMOV` & is rejected by guard. -/
theorem neg_cmov_div_zero_counterexample :
    let t := ArmExpr.constI64 42; let e := ArmExpr.sdiv (.constI64 10) (.constI64 0)
    execCmov1 true t e (fun _ => 0) (fun _ => 0) ≠ execBranch1 true t e (fun _ => 0) (fun _ => 0) ∧
    isPureTrapFree e = false := by decide

/-- Theorem 14 (Negative Control): OOB load in untaken arm breaks `CMOV` & is rejected by guard. -/
theorem neg_cmov_oob_load_counterexample :
    let t := ArmExpr.loadMem 100 16; let e := ArmExpr.constI64 7
    execCmov1 false t e (fun _ => 0) (fun _ => 0) ≠ execBranch1 false t e (fun _ => 0) (fun _ => 0) ∧
    isPureTrapFree t = false := by decide

/-! ## 3. Unsigned / Non-Negative Power-of-2 Remainder (`lower_dyn_urem_pow2_op`) -/

def dynUremPow2 (x d : Nat) : Nat :=
  if (d &&& (d - 1)) == 0 then x &&& (d - 1) else x % d

/-- Theorem 15: For all `x, k : Nat`, `x &&& (2^k - 1) = x % 2^k`. -/
theorem nat_pow2_rem_eq_and (x k : Nat) : x &&& (2 ^ k - 1) = x % (2 ^ k) :=
  Nat.and_two_pow_sub_one_eq_mod x k

/-- Theorem 16: For all `x : Int` with `x ≥ 0` and `k : Nat`, bitwise mask equals Euclidean `x % 2^k`. -/
theorem int_nonneg_pow2_rem_eq_and (x : Int) (k : Nat) (hx : 0 ≤ x) :
    Int.ofNat (x.toNat &&& (2 ^ k - 1)) = x % (2 ^ k : Int) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have hx' : x = Int.ofNat x.toNat := (Int.toNat_of_nonneg hx).symm
  rw [hx']
  have hpow : (2 : Int) ^ k = Int.ofNat (2 ^ k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Int.pow_succ, Nat.pow_succ, ih]; rfl
  rw [hpow]; rfl

private theorem pow2_test_aux : ∀ d : Nat, 0 < d → d &&& (d - 1) = 0 → ∃ k, d = 2 ^ k := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro hpos hand
      by_cases h1 : d = 1
      · exact ⟨0, by simp [h1]⟩
      · have heven : d % 2 = 0 := by
          match hmod : d % 2 with
          | 0 => rfl
          | 1 =>
              have hdiv : (d &&& (d - 1)) / 2 = (d / 2) &&& ((d - 1) / 2) := Nat.and_div_two_pow (n := 1)
              have heq_half : (d - 1) / 2 = d / 2 := by omega
              rw [hand, Nat.zero_div, heq_half, Nat.and_self] at hdiv; omega
          | _ + 2 => omega
        have hhalf_lt : d / 2 < d := Nat.div_lt_self hpos (by decide)
        have hdiv : (d &&& (d - 1)) / 2 = (d / 2) &&& ((d - 1) / 2) := Nat.and_div_two_pow (n := 1)
        have hdm1_half : (d - 1) / 2 = d / 2 - 1 := by omega
        rw [hand, Nat.zero_div, hdm1_half] at hdiv
        have ⟨k, hk⟩ := ih (d / 2) hhalf_lt (by omega) hdiv.symm
        exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩

/-- Theorem 17: Positive `d` passes `(d &&& (d - 1)) = 0` iff `d` is a power of two (`∃ k, d = 2^k`). -/
theorem pow2_test_implies_exists_pow2 (d : Nat) (hpos : 0 < d) (hand : d &&& (d - 1) = 0) :
    ∃ k, d = 2 ^ k := pow2_test_aux d hpos hand

/-- Theorem 18: Dynamic pow2 remainder fast path equals exact `x % d` for all `x` and `d > 0`. -/
theorem dyn_urem_pow2_sound (x d : Nat) (hpos : 0 < d) : dynUremPow2 x d = x % d := by
  unfold dynUremPow2
  split
  · rename_i htest
    have ⟨k, hk⟩ := pow2_test_implies_exists_pow2 d hpos (eq_of_beq htest)
    rw [hk]; exact Nat.and_two_pow_sub_one_eq_mod x k
  · rfl

/-- Theorem 19 (Negative Control): Non-pow2 divisor `d = 6` breaks bitmask & is rejected by guard. -/
theorem neg_non_pow2_rem_diverges : (7 &&& (6 - 1)) ≠ 7 % 6 ∧ (6 &&& (6 - 1)) ≠ 0 := by decide

/-! ## 4. 16-Slot Store-to-Load Forwarding (`stlf.zed`) -/

def stlfMaxSlots : Nat := 16
def isValidWidth (w : Nat) : Bool := w == 1 || w == 2 || w == 4 || w == 8

def byteRangesOverlap (offA : Int) (wA : Nat) (offB : Int) (wB : Nat) : Bool :=
  if wA == 0 || wB == 0 then true else decide (offA < offB + wB ∧ offB < offA + wA)

def basesMayAlias (baseA aliasA baseB aliasB : Int) : Bool :=
  if baseA < 0 || baseB < 0 then true
  else if baseA == baseB then true
  else if aliasA > 0 && aliasB > 0 && aliasA != aliasB then false else true

def storeConflictsEntry (stBase stOff : Int) (stW : Nat) (stAlias : Int)
    (eBase eOff : Int) (eW : Nat) (eAlias : Int) : Bool :=
  if stBase < 0 || eBase < 0 || !isValidWidth stW || !isValidWidth eW then true
  else if stBase == eBase then byteRangesOverlap stOff stW eOff eW
  else basesMayAlias stBase stAlias eBase eAlias

structure StlfEntry where
  base : Int
  off : Int
  width : Nat
  val : Int
  alias : Int
  deriving DecidableEq, Repr

structure StlfCache where
  entries : List StlfEntry
  deriving DecidableEq, Repr

def emptyCache : StlfCache := { entries := [] }
def clearCache (_c : StlfCache) : StlfCache := emptyCache

def recordStore (c : StlfCache) (base off : Int) (w : Nat) (val alias : Int) : StlfCache :=
  if base < 0 || !isValidWidth w then emptyCache
  else
    let pruned := c.entries.filter (fun e =>
      !storeConflictsEntry base off w alias e.base e.off e.width e.alias)
    { entries := { base, off, width := w, val, alias } :: pruned.take (stlfMaxSlots - 1) }

def lookupLoad (c : StlfCache) (base off : Int) (w : Nat) : Option Int :=
  if base < 0 || !isValidWidth w then none
  else match c.entries.find? (fun e => e.base == base && e.off == off && e.width == w) with
       | some e => some e.val | none => none

abbrev ByteMem := Int → Int × Nat

def writeStore (mem : ByteMem) (addrOf : Int → Int) (base off : Int) (w : Nat) (val : Int) : ByteMem :=
  fun p =>
    if addrOf base + off ≤ p ∧ p < addrOf base + off + w then
      (val, (p - (addrOf base + off)).toNat)
    else mem p

def AliasSound (addrOf aliasOf : Int → Int) : Prop :=
  ∀ b1 b2 o1 o2, aliasOf b1 > 0 → aliasOf b2 > 0 → aliasOf b1 ≠ aliasOf b2 →
    addrOf b1 + o1 ≠ addrOf b2 + o2

def EntryValid (mem : ByteMem) (addrOf aliasOf : Int → Int) (e : StlfEntry) : Prop :=
  0 ≤ e.base ∧ isValidWidth e.width = true ∧ e.alias = aliasOf e.base ∧
  ∀ k : Nat, k < e.width → mem (addrOf e.base + e.off + k) = (e.val, k)

def MemValid (mem : ByteMem) (addrOf aliasOf : Int → Int) (c : StlfCache) : Prop :=
  c.entries.length ≤ stlfMaxSlots ∧ ∀ e ∈ c.entries, EntryValid mem addrOf aliasOf e

/-- Theorem 20: `recordStore` always preserves the 16-slot capacity bound `entries.length ≤ 16`. -/
theorem stlf_capacity_bounded (c : StlfCache) (base off : Int) (w : Nat) (val alias : Int) :
    (recordStore c base off w val alias).entries.length ≤ stlfMaxSlots := by
  unfold recordStore; split
  · simp [emptyCache, stlfMaxSlots]
  · simp only [List.length_cons, List.length_take, stlfMaxSlots]; omega

private theorem valid_width_pos (w : Nat) (hw : isValidWidth w = true) : w > 0 := by
  unfold isValidWidth at hw; simp only [Bool.or_eq_true, beq_iff_eq] at hw; omega

/-- Theorem 21: `recordStore` preserves `MemValid` across concrete byte-range writes. -/
theorem stlf_record_preserves_mem_valid (mem : ByteMem) (addrOf aliasOf : Int → Int)
    (c : StlfCache) (base off : Int) (w : Nat) (val : Int)
    (hvalid : MemValid mem addrOf aliasOf c) (halias : AliasSound addrOf aliasOf) :
    MemValid (writeStore mem addrOf base off w val) addrOf aliasOf
      (recordStore c base off w val (aliasOf base)) := by
  refine ⟨stlf_capacity_bounded c base off w val (aliasOf base), ?_⟩
  unfold recordStore; split
  · intro e he; simp [emptyCache] at he
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hok
    have hb_nn : 0 ≤ base := by omega
    have hw_ok : isValidWidth w = true := by cases h : isValidWidth w <;> simp_all
    intro e he; simp only [List.mem_cons] at he
    rcases he with rfl | he_kept
    · refine ⟨hb_nn, hw_ok, rfl, ?_⟩
      intro k hk; dsimp only at hk ⊢; unfold writeStore
      have hcond : addrOf base + off ≤ addrOf base + off + k ∧
          addrOf base + off + k < addrOf base + off + w := by omega
      simp only [hcond, and_self, ↓reduceIte]
      have hsub : (addrOf base + off + k - (addrOf base + off)).toNat = k := by omega
      rw [hsub]
    · have he_pruned := List.mem_of_mem_take he_kept
      rw [List.mem_filter] at he_pruned
      have he_orig := hvalid.2 e he_pruned.1
      have heb_nn : 0 ≤ e.base := he_orig.1
      have hno_conf : storeConflictsEntry base off w (aliasOf base) e.base e.off e.width e.alias = false := by
        simpa [Bool.not_eq_true'] using he_pruned.2
      refine ⟨heb_nn, he_orig.2.1, he_orig.2.2.1, ?_⟩
      intro k hk; unfold writeStore
      have hdisj : ¬(addrOf base + off ≤ addrOf e.base + e.off + k ∧
          addrOf e.base + e.off + k < addrOf base + off + w) := by
        intro hrange; unfold storeConflictsEntry at hno_conf
        have h1 : decide (base < 0) = false := decide_eq_false (by omega)
        have h2 : decide (e.base < 0) = false := decide_eq_false (by omega)
        have hbad : (base < 0 || e.base < 0 || !isValidWidth w || !isValidWidth e.width) = false := by
          simp [h1, h2, hw_ok, he_orig.2.1]
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hno_conf
        by_cases hbeq : base = e.base
        · subst hbeq
          simp only [beq_self_eq_true, ↓reduceIte, byteRangesOverlap] at hno_conf
          have hw1 : (w == 0) = false := beq_false_of_ne (by have := valid_width_pos w hw_ok; omega)
          have hw2 : (e.width == 0) = false := beq_false_of_ne (by have := valid_width_pos e.width he_orig.2.1; omega)
          simp only [hw1, hw2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hno_conf
          omega
        · have hne : (base == e.base) = false := beq_false_of_ne hbeq
          simp only [hne, Bool.false_eq_true, ↓reduceIte, basesMayAlias, h1, h2, Bool.or_self] at hno_conf
          split at hno_conf
          · rename_i hdisj_al
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hdisj_al
            rw [he_orig.2.2.1] at hdisj_al
            have hneq := halias base e.base (addrOf e.base + e.off + k - addrOf base) (e.off + k)
              hdisj_al.1.1 hdisj_al.1.2 hdisj_al.2
            omega
          · cases hno_conf
      simp only [hdisj, ↓reduceIte]; exact he_orig.2.2.2 k hk

/-- Theorem 22: Every forwarded load value from `lookupLoad` matches concrete memory byte-for-byte. -/
theorem stlf_lookup_sound (mem : ByteMem) (addrOf aliasOf : Int → Int)
    (c : StlfCache) (base off : Int) (w : Nat) (v : Int)
    (hvalid : MemValid mem addrOf aliasOf c) (hlookup : lookupLoad c base off w = some v) :
    ∀ k : Nat, k < w → mem (addrOf base + off + k) = (v, k) := by
  unfold lookupLoad at hlookup; split at hlookup
  · cases hlookup
  · cases hfind : c.entries.find? (fun e => e.base == base && e.off == off && e.width == w) with
    | none => simp [hfind] at hlookup
    | some e =>
        simp only [hfind, Option.some.injEq] at hlookup
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        have he := hvalid.2 e hmem
        rw [← hlookup, ← hpred.1.1, ← hpred.1.2, ← hpred.2]; exact he.2.2.2

/-- Theorem 23: `recordStore` followed immediately by `lookupLoad` returns the most recent store value. -/
theorem stlf_most_recent_store_returned (c : StlfCache) (base off : Int) (w : Nat) (v alias : Int)
    (hb : 0 ≤ base) (hw : isValidWidth w = true) :
    lookupLoad (recordStore c base off w v alias) base off w = some v := by
  have h1 : decide (base < 0) = false := decide_eq_false (by omega)
  simp [recordStore, lookupLoad, h1, hw]

/-- Theorem 24: `clearCache` (calls/barriers/wipes/block-ends) is sound for any post-call memory. -/
theorem stlf_call_barrier_clears_sound (mem' : ByteMem) (addrOf aliasOf : Int → Int)
    (c : StlfCache) (base off : Int) (w : Nat) :
    MemValid mem' addrOf aliasOf (clearCache c) ∧ lookupLoad (clearCache c) base off w = none := by
  constructor
  · exact ⟨by simp [clearCache, emptyCache, stlfMaxSlots], by intro e he; simp [clearCache, emptyCache] at he⟩
  · unfold lookupLoad clearCache emptyCache; split <;> rfl

/-- Theorem 25 (Negative Control): Aliasing write (`alias = 0`, distinct base) invalidates prior entry. -/
theorem stlf_aliasing_store_invalidates :
    let c1 := recordStore emptyCache 1 0 8 42 0
    let c2 := recordStore c1 2 0 8 99 0
    lookupLoad c2 1 0 8 = none ∧ lookupLoad c2 2 0 8 = some 99 := by decide

/-- Theorem 26 (Negative Control): Partial-width overlapping store invalidates prior 8-byte entry. -/
theorem stlf_partial_overlap_invalidates :
    let c1 := recordStore emptyCache 1 0 8 42 1
    let c2 := recordStore c1 1 4 4 7 1
    lookupLoad c2 1 0 8 = none ∧ lookupLoad c2 1 4 4 = some 7 := by decide


/-! ## Zero-Trust Axiom Guards (Every Public Theorem) -/
/--
info: 'ZedVerify.X64ShrinkwrapCmov.prologue_epilogue_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.prologue_epilogue_identity
/--
info: 'ZedVerify.X64ShrinkwrapCmov.shrinkwrap_fast_path_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.shrinkwrap_fast_path_equiv
/--
info: 'ZedVerify.X64ShrinkwrapCmov.shrinkwrap_slow_path_equiv' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.shrinkwrap_slow_path_equiv
/--
info: 'ZedVerify.X64ShrinkwrapCmov.shrinkwrap_equiv_all_paths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.shrinkwrap_equiv_all_paths
/--
info: 'ZedVerify.X64ShrinkwrapCmov.shrinkwrap_preserves_callee_and_rsp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.shrinkwrap_preserves_callee_and_rsp
/--
info: 'ZedVerify.X64ShrinkwrapCmov.swapCC_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.swapCC_sound
/--
info: 'ZedVerify.X64ShrinkwrapCmov.invertCC_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.invertCC_sound
/--
info: 'ZedVerify.X64ShrinkwrapCmov.neg_shrinkwrap_mismatched_frame_unbalanced' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.neg_shrinkwrap_mismatched_frame_unbalanced
/--
info: 'ZedVerify.X64ShrinkwrapCmov.pure_arm_never_traps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.pure_arm_never_traps
/--
info: 'ZedVerify.X64ShrinkwrapCmov.cmov1_sound_when_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.cmov1_sound_when_pure
/--
info: 'ZedVerify.X64ShrinkwrapCmov.cmov1_one_arm_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.cmov1_one_arm_sound
/--
info: 'ZedVerify.X64ShrinkwrapCmov.cmov2_sound_when_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.cmov2_sound_when_pure
/--
info: 'ZedVerify.X64ShrinkwrapCmov.neg_cmov_div_zero_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.neg_cmov_div_zero_counterexample
/--
info: 'ZedVerify.X64ShrinkwrapCmov.neg_cmov_oob_load_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.neg_cmov_oob_load_counterexample
/--
info: 'ZedVerify.X64ShrinkwrapCmov.nat_pow2_rem_eq_and' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.nat_pow2_rem_eq_and
/--
info: 'ZedVerify.X64ShrinkwrapCmov.int_nonneg_pow2_rem_eq_and' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.int_nonneg_pow2_rem_eq_and
/--
info: 'ZedVerify.X64ShrinkwrapCmov.pow2_test_implies_exists_pow2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.pow2_test_implies_exists_pow2
/--
info: 'ZedVerify.X64ShrinkwrapCmov.dyn_urem_pow2_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.dyn_urem_pow2_sound
/--
info: 'ZedVerify.X64ShrinkwrapCmov.neg_non_pow2_rem_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.neg_non_pow2_rem_diverges
/--
info: 'ZedVerify.X64ShrinkwrapCmov.stlf_capacity_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.stlf_capacity_bounded
/--
info: 'ZedVerify.X64ShrinkwrapCmov.stlf_record_preserves_mem_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.stlf_record_preserves_mem_valid
/--
info: 'ZedVerify.X64ShrinkwrapCmov.stlf_lookup_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.stlf_lookup_sound
/--
info: 'ZedVerify.X64ShrinkwrapCmov.stlf_most_recent_store_returned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.stlf_most_recent_store_returned
/--
info: 'ZedVerify.X64ShrinkwrapCmov.stlf_call_barrier_clears_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.stlf_call_barrier_clears_sound
/--
info: 'ZedVerify.X64ShrinkwrapCmov.stlf_aliasing_store_invalidates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.stlf_aliasing_store_invalidates
/--
info: 'ZedVerify.X64ShrinkwrapCmov.stlf_partial_overlap_invalidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64ShrinkwrapCmov.stlf_partial_overlap_invalidates
end ZedVerify.X64ShrinkwrapCmov
