/-
  ZedVerify.UnmodeledFp — Machine-checked Lean 4 soundness proofs for
  `docs/TODO.md` §6.2 Opaque Deterministic FP/SIMD `unmodeledStep` Abstraction
  over ISA-Generic `MOp` States:
  * Exact disjoint-memory frame preservation (`unmodeled_step_preserves_disjoint_mem`),
  * Exact PC advancement (`unmodeled_step_advances_pc_exact`),
  * Register-only full memory preservation (`reg_only_unmodeled_preserves_all_mem`),
  * Disjoint register & flag frame preservation,
  * Single-step and multi-step concrete semantics refinement
    (`unmodeled_step_refines_concrete`, `unmodeled_trace_refines_concrete`),
  * DOIT / DIT / `Zkt` `@cryptosafe` trace-obliviousness across `unmodeledStep`,
  * Fail-closed rejection of secret-indexed memory footprints and secret
    variable-latency FP operations.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.UnmodeledFp

/-- Decidable membership test for `Nat` IDs (registers, flags, addresses). -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memNat x ys

theorem memNat_append (x : Nat) (a b : List Nat) :
    memNat x (a ++ b) = (memNat x a || memNat x b) := by
  induction a with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.cons_append, memNat]
      cases (x == y) with
      | true => rfl
      | false => exact ih
/--
info: 'ZedVerify.UnmodeledFp.memNat_append' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.memNat_append

/-- ISA-generic `MOp` machine state (`pc`, register file, flags, memory). -/
structure MOpState where
  pc : Nat
  regs : Nat → Nat
  flags : Nat → Bool
  mem : Nat → Nat

/-- Memory footprint classification of an unmodeled FP/SIMD instruction. -/
inductive MemFootprint where
  | regOnly
  | memWrite (addrs : List Nat)
  deriving Repr, DecidableEq

/-- Written memory addresses extracted from a `MemFootprint`. -/
def MemFootprint.writtenAddrs : MemFootprint → List Nat
  | .regOnly => []
  | .memWrite addrs => addrs

/-- Deterministic footprint descriptor for an unmodeled FP/SIMD step. -/
structure UnmodeledFp where
  writtenRegs : List Nat
  writtenFlags : List Nat
  memFootprint : MemFootprint
  pcDelta : Nat
  readRegs : List Nat
  addrRegs : List Nat
  deriving Repr, DecidableEq

/-- Opaque deterministic `unmodeledStep` abstraction over `MOpState`: applies
    `sem` strictly within `fp`'s declared register, flag, and memory write
    footprints and advances `pc` by `fp.pcDelta`. -/
def unmodeledStep (fp : UnmodeledFp) (sem : MOpState → MOpState) (s : MOpState) : MOpState :=
  let s' := sem s
  { pc := s.pc + fp.pcDelta
    regs := fun r => if memNat r fp.writtenRegs then s'.regs r else s.regs r
    flags := fun f => if memNat f fp.writtenFlags then s'.flags f else s.flags f
    mem := match fp.memFootprint with
      | .regOnly => s.mem
      | .memWrite addrs => fun a => if memNat a addrs then s'.mem a else s.mem a }

/-- Any address outside `fp.memFootprint.writtenAddrs` is bit-identically
    preserved across `unmodeledStep`. -/
theorem unmodeled_step_preserves_disjoint_mem (fp : UnmodeledFp)
    (sem : MOpState → MOpState) (s : MOpState) (a : Nat)
    (hdisj : memNat a fp.memFootprint.writtenAddrs = false) :
    (unmodeledStep fp sem s).mem a = s.mem a := by
  unfold unmodeledStep
  cases hfp : fp.memFootprint with
  | regOnly => rfl
  | memWrite addrs =>
      simp only [MemFootprint.writtenAddrs, hfp] at hdisj
      simp [hdisj]
/--
info: 'ZedVerify.UnmodeledFp.unmodeled_step_preserves_disjoint_mem' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.unmodeled_step_preserves_disjoint_mem

/-- `unmodeledStep` advances `pc` by exactly `fp.pcDelta`. -/
theorem unmodeled_step_advances_pc_exact (fp : UnmodeledFp)
    (sem : MOpState → MOpState) (s : MOpState) :
    (unmodeledStep fp sem s).pc = s.pc + fp.pcDelta := rfl
/--
info: 'ZedVerify.UnmodeledFp.unmodeled_step_advances_pc_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.unmodeled_step_advances_pc_exact

/-- Register-only unmodeled FP/SIMD instructions preserve the entire memory map
    bit-identically. -/
theorem reg_only_unmodeled_preserves_all_mem (fp : UnmodeledFp)
    (sem : MOpState → MOpState) (s : MOpState)
    (hreg : fp.memFootprint = .regOnly) :
    (unmodeledStep fp sem s).mem = s.mem := by
  simp [unmodeledStep, hreg]
/--
info: 'ZedVerify.UnmodeledFp.reg_only_unmodeled_preserves_all_mem' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.reg_only_unmodeled_preserves_all_mem

/-- Disjoint registers and flags are preserved bit-identically across
    `unmodeledStep`. -/
theorem unmodeled_step_preserves_disjoint_regs_flags (fp : UnmodeledFp)
    (sem : MOpState → MOpState) (s : MOpState) (r f : Nat)
    (hr : memNat r fp.writtenRegs = false) (hf : memNat f fp.writtenFlags = false) :
    (unmodeledStep fp sem s).regs r = s.regs r ∧
    (unmodeledStep fp sem s).flags f = s.flags f := by
  simp [unmodeledStep, hr, hf]
/--
info: 'ZedVerify.UnmodeledFp.unmodeled_step_preserves_disjoint_regs_flags' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.unmodeled_step_preserves_disjoint_regs_flags

/-- Concrete instruction refinement contract: `sem` respects `fp`'s declared
    PC delta, register/flag write sets, and memory write footprint. -/
def ConcreteRefines (fp : UnmodeledFp) (sem : MOpState → MOpState) : Prop :=
  ∀ s : MOpState,
    (sem s).pc = s.pc + fp.pcDelta ∧
    (∀ r, memNat r fp.writtenRegs = false → (sem s).regs r = s.regs r) ∧
    (∀ f, memNat f fp.writtenFlags = false → (sem s).flags f = s.flags f) ∧
    (∀ a, memNat a fp.memFootprint.writtenAddrs = false → (sem s).mem a = s.mem a)

/-- Single-step refinement: whenever a concrete instruction obeys `ConcreteRefines`,
    `unmodeledStep fp sem` is extensionally identical to `sem`. -/
theorem unmodeled_step_refines_concrete (fp : UnmodeledFp)
    (sem : MOpState → MOpState) (href : ConcreteRefines fp sem) (s : MOpState) :
    unmodeledStep fp sem s = sem s := by
  have ⟨hpc, hregs, hflags, hmem⟩ := href s
  cases hsem : sem s with
  | mk pc' regs' flags' mem' =>
      simp only [hsem] at hpc hregs hflags hmem
      unfold unmodeledStep
      simp only [hsem]
      congr 1
      · exact hpc.symm
      · funext r
        cases hr : memNat r fp.writtenRegs with
        | true => rfl
        | false => exact (hregs r hr).symm
      · funext f
        cases hf : memNat f fp.writtenFlags with
        | true => rfl
        | false => exact (hflags f hf).symm
      · cases hfp : fp.memFootprint with
        | regOnly =>
            funext a
            exact (hmem a (by simp [MemFootprint.writtenAddrs, hfp, memNat])).symm
        | memWrite addrs =>
            funext a
            dsimp only
            cases ha : memNat a addrs with
            | true => rfl
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact (hmem a (by simp [MemFootprint.writtenAddrs, hfp, ha])).symm
/--
info: 'ZedVerify.UnmodeledFp.unmodeled_step_refines_concrete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.unmodeled_step_refines_concrete

/-- One step in an unmodeled FP/SIMD trace pairing footprint and semantics. -/
structure UnmodeledStepItem where
  fp : UnmodeledFp
  sem : MOpState → MOpState

/-- Executes a trace under the `unmodeledStep` abstraction. -/
def execUnmodeledTrace : List UnmodeledStepItem → MOpState → MOpState
  | [], s => s
  | it :: rest, s => execUnmodeledTrace rest (unmodeledStep it.fp it.sem s)

/-- Executes the same trace directly under concrete semantics. -/
def execConcreteTrace : List UnmodeledStepItem → MOpState → MOpState
  | [], s => s
  | it :: rest, s => execConcreteTrace rest (it.sem s)

/-- Union of all written memory addresses across an unmodeled trace. -/
def traceWrittenMem : List UnmodeledStepItem → List Nat
  | [] => []
  | it :: rest => it.fp.memFootprint.writtenAddrs ++ traceWrittenMem rest

/-- Multi-step refinement: if every item in `trace` obeys `ConcreteRefines`,
    `execUnmodeledTrace` agrees exactly with `execConcreteTrace`. -/
theorem unmodeled_trace_refines_concrete (trace : List UnmodeledStepItem) (s : MOpState)
    (hall : ∀ it ∈ trace, ConcreteRefines it.fp it.sem) :
    execUnmodeledTrace trace s = execConcreteTrace trace s := by
  induction trace generalizing s with
  | nil => rfl
  | cons it rest ih =>
      have hhd : ConcreteRefines it.fp it.sem := hall it (List.mem_cons_self ..)
      have htl : ∀ x ∈ rest, ConcreteRefines x.fp x.sem :=
        fun x hx => hall x (List.mem_cons_of_mem it hx)
      simp only [execUnmodeledTrace, execConcreteTrace]
      rw [unmodeled_step_refines_concrete it.fp it.sem hhd s]
      exact ih (it.sem s) htl
/--
info: 'ZedVerify.UnmodeledFp.unmodeled_trace_refines_concrete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.unmodeled_trace_refines_concrete

/-- Multi-step disjoint memory preservation across an entire unmodeled trace. -/
theorem unmodeled_trace_preserves_disjoint_mem (trace : List UnmodeledStepItem)
    (s : MOpState) (a : Nat) (hdisj : memNat a (traceWrittenMem trace) = false) :
    (execUnmodeledTrace trace s).mem a = s.mem a := by
  induction trace generalizing s with
  | nil => rfl
  | cons it rest ih =>
      simp only [traceWrittenMem, memNat_append, Bool.or_eq_false_iff] at hdisj
      simp only [execUnmodeledTrace]
      rw [ih (unmodeledStep it.fp it.sem s) hdisj.2]
      exact unmodeled_step_preserves_disjoint_mem it.fp it.sem s a hdisj.1
/--
info: 'ZedVerify.UnmodeledFp.unmodeled_trace_preserves_disjoint_mem' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.unmodeled_trace_preserves_disjoint_mem

/-! ### DOIT / DIT / `Zkt` `@cryptosafe` Trace-Obliviousness over `unmodeledStep` -/

/-- Constant-time hardware ISA profiles supported by `@cryptosafe`. -/
inductive IsaProfile where
  | x86Doit
  | armDit
  | riscvZkt
  deriving Repr, DecidableEq

/-- FP/SIMD operation classes for `unmodeledStep` `@cryptosafe` checking. -/
inductive FpSimdClass where
  | ctSimdAdd
  | ctSimdXor
  | ctAesRound
  | ctClmul
  | varFpDiv
  | varFpSqrt
  deriving Repr, DecidableEq

/-- Constant-time hardware whitelist across x86-64 DOIT, AArch64 DIT, and
    RISC-V `Zkt`. -/
def isaFpSimdAllowed : IsaProfile → FpSimdClass → Bool
  | _, .varFpDiv => false
  | _, .varFpSqrt => false
  | _, _ => true

/-- Latency model: whitelisted classes have data-independent cycles; variable
    FP div/sqrt depend on operand values. -/
def fpSimdLatency (cls : FpSimdClass) (opVals : List Nat) : Nat :=
  match cls with
  | .ctSimdAdd | .ctSimdXor => 1
  | .ctAesRound | .ctClmul => 4
  | .varFpDiv => match opVals with | 0 :: _ => 4 | _ => 18
  | .varFpSqrt => match opVals with | 0 :: _ => 3 | _ => 22

theorem isa_whitelists_reject_var_fp_ops (isa : IsaProfile) :
    isaFpSimdAllowed isa .varFpDiv = false ∧
    isaFpSimdAllowed isa .varFpSqrt = false ∧
    isaFpSimdAllowed isa .ctSimdXor = true ∧
    isaFpSimdAllowed isa .ctAesRound = true := by
  cases isa <;> exact ⟨rfl, rfl, rfl, rfl⟩
/--
info: 'ZedVerify.UnmodeledFp.isa_whitelists_reject_var_fp_ops' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.isa_whitelists_reject_var_fp_ops

/-- Register taint map (`true` = secret, `false` = public). -/
abbrev TaintMap := Nat → Bool

def anyTainted (tm : TaintMap) : List Nat → Bool
  | [] => false
  | r :: rs => tm r || anyTainted tm rs

def propagateFpTaint (tm : TaintMap) (fp : UnmodeledFp) : TaintMap :=
  let sec := anyTainted tm fp.readRegs
  fun r => if memNat r fp.writtenRegs then sec else tm r

/-- An annotated unmodeled FP/SIMD operation for `@cryptosafe` trace analysis. -/
structure CryptosafeFpOp where
  cls : FpSimdClass
  fp : UnmodeledFp
  sem : List Nat → Nat → Nat

/-- Observable microarchitectural event: `(pc, addrOperands, cycles)`. -/
structure ObsEvent where
  pc : Nat
  addrVals : List Nat
  cycles : Nat
  deriving Repr, DecidableEq

/-- Decidable `@cryptosafe` check for an unmodeled FP/SIMD op:
    1. All memory address registers must be public (fail-closed on secret-indexed
       memory footprints).
    2. If any read operand is secret, `cls` must be ISA-whitelisted. -/
def verifyCryptosafeFpOp (isa : IsaProfile) (tm : TaintMap) (op : CryptosafeFpOp) : Bool :=
  !(anyTainted tm op.fp.addrRegs) &&
  (if anyTainted tm op.fp.readRegs then isaFpSimdAllowed isa op.cls else true)

def verifyCryptosafeFpProg (isa : IsaProfile) : TaintMap → List CryptosafeFpOp → Bool
  | _, [] => true
  | tm, op :: rest =>
      verifyCryptosafeFpOp isa tm op &&
      verifyCryptosafeFpProg isa (propagateFpTaint tm op.fp) rest

def execFpOp (op : CryptosafeFpOp) (s : MOpState) : MOpState × ObsEvent :=
  let rdVals := op.fp.readRegs.map s.regs
  let addrVals := op.fp.addrRegs.map s.regs
  let outRegs := op.sem rdVals
  let s' := { s with
    pc := s.pc + op.fp.pcDelta
    regs := fun r => if memNat r op.fp.writtenRegs then outRegs r else s.regs r }
  (s', { pc := s.pc, addrVals := addrVals, cycles := fpSimdLatency op.cls rdVals })

def execFpProg : List CryptosafeFpOp → MOpState → MOpState × List ObsEvent
  | [], s => (s, [])
  | op :: rest, s =>
      let (s1, ev) := execFpOp op s
      let (s2, tr) := execFpProg rest s1
      (s2, ev :: tr)

def LowEquiv (tm : TaintMap) (s1 s2 : MOpState) : Prop :=
  s1.pc = s2.pc ∧ ∀ r, tm r = false → s1.regs r = s2.regs r

theorem unmodeled_cryptosafe_preserves_low_equiv (isa : IsaProfile) (tm : TaintMap)
    (op : CryptosafeFpOp) (s1 s2 : MOpState)
    (_hchk : verifyCryptosafeFpOp isa tm op = true) (heq : LowEquiv tm s1 s2) :
    LowEquiv (propagateFpTaint tm op.fp) (execFpOp op s1).1 (execFpOp op s2).1 := by
  have hmap : ∀ rs, anyTainted tm rs = false → rs.map s1.regs = rs.map s2.regs := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons x xs ih =>
        simp only [anyTainted, Bool.or_eq_false_iff] at hrs
        simp only [List.map_cons, heq.2 x hrs.1, ih hrs.2]
  refine ⟨by simp [execFpOp, heq.1], ?_⟩
  intro r hr
  simp only [propagateFpTaint] at hr
  simp only [execFpOp]
  cases hw : memNat r op.fp.writtenRegs with
  | true =>
      rw [hw] at hr
      simp only [↓reduceIte] at hr ⊢
      rw [hmap op.fp.readRegs hr]
  | false =>
      rw [hw] at hr
      simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
      exact heq.2 r hr
/--
info: 'ZedVerify.UnmodeledFp.unmodeled_cryptosafe_preserves_low_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.unmodeled_cryptosafe_preserves_low_equiv

/-- Multi-step `@cryptosafe` trace-obliviousness across `unmodeledStep` FP/SIMD
    programs on x86-64 DOIT, AArch64 DIT, and RISC-V `Zkt`. -/
theorem unmodeled_cryptosafe_trace_oblivious (isa : IsaProfile)
    (prog : List CryptosafeFpOp) (tm : TaintMap) (s1 s2 : MOpState)
    (hchk : verifyCryptosafeFpProg isa tm prog = true) (heq : LowEquiv tm s1 s2) :
    (execFpProg prog s1).2 = (execFpProg prog s2).2 := by
  have hmap : ∀ (t : TaintMap) (a b : MOpState), LowEquiv t a b →
      ∀ rs, anyTainted t rs = false → rs.map a.regs = rs.map b.regs := by
    intro t a b hle rs hrs
    induction rs with
    | nil => rfl
    | cons x xs ih =>
        simp only [anyTainted, Bool.or_eq_false_iff] at hrs
        simp only [List.map_cons, hle.2 x hrs.1, ih hrs.2]
  have hwl : ∀ cls v1 v2, isaFpSimdAllowed isa cls = true →
      fpSimdLatency cls v1 = fpSimdLatency cls v2 := by
    intro cls v1 v2 hw
    cases isa <;> cases cls <;> first | rfl | cases hw
  induction prog generalizing tm s1 s2 with
  | nil => rfl
  | cons op rest ih =>
      simp only [verifyCryptosafeFpProg, Bool.and_eq_true] at hchk
      have hstep := hchk.1
      simp only [verifyCryptosafeFpOp, Bool.and_eq_true, Bool.not_eq_true'] at hstep
      have haddr : op.fp.addrRegs.map s1.regs = op.fp.addrRegs.map s2.regs :=
        hmap tm s1 s2 heq op.fp.addrRegs hstep.1
      have hcyc : fpSimdLatency op.cls (op.fp.readRegs.map s1.regs) =
          fpSimdLatency op.cls (op.fp.readRegs.map s2.regs) := by
        cases hrd : anyTainted tm op.fp.readRegs with
        | true =>
            have hallow : isaFpSimdAllowed isa op.cls = true := by simpa [hrd] using hstep.2
            exact hwl op.cls _ _ hallow
        | false =>
            rw [hmap tm s1 s2 heq op.fp.readRegs hrd]
      have hev : (execFpOp op s1).2 = (execFpOp op s2).2 := by
        simp only [execFpOp, heq.1, haddr, hcyc]
      have hnext := unmodeled_cryptosafe_preserves_low_equiv isa tm op s1 s2 hchk.1 heq
      have hrest := ih (propagateFpTaint tm op.fp) (execFpOp op s1).1 (execFpOp op s2).1 hchk.2 hnext
      simp only [execFpProg, hev, hrest]
/--
info: 'ZedVerify.UnmodeledFp.unmodeled_cryptosafe_trace_oblivious' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.unmodeled_cryptosafe_trace_oblivious

/-- Fail-closed rejection of secret-indexed memory footprints. -/
theorem unmodeled_cryptosafe_rejects_secret_mem_footprint (isa : IsaProfile)
    (tm : TaintMap) (op : CryptosafeFpOp)
    (hsec : anyTainted tm op.fp.addrRegs = true) :
    verifyCryptosafeFpOp isa tm op = false := by
  simp [verifyCryptosafeFpOp, hsec]
/--
info: 'ZedVerify.UnmodeledFp.unmodeled_cryptosafe_rejects_secret_mem_footprint' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.unmodeled_cryptosafe_rejects_secret_mem_footprint

/-- Fail-closed rejection of variable-latency FP ops on secret operands. -/
theorem unmodeled_cryptosafe_rejects_secret_var_fp (isa : IsaProfile)
    (tm : TaintMap) (op : CryptosafeFpOp)
    (hsec : anyTainted tm op.fp.readRegs = true)
    (hvar : op.cls = .varFpDiv ∨ op.cls = .varFpSqrt) :
    verifyCryptosafeFpOp isa tm op = false := by
  rcases hvar with h1 | h2
  · cases isa <;> simp [verifyCryptosafeFpOp, hsec, h1, isaFpSimdAllowed]
  · cases isa <;> simp [verifyCryptosafeFpOp, hsec, h2, isaFpSimdAllowed]
/--
info: 'ZedVerify.UnmodeledFp.unmodeled_cryptosafe_rejects_secret_var_fp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnmodeledFp.unmodeled_cryptosafe_rejects_secret_var_fp

end ZedVerify.UnmodeledFp
