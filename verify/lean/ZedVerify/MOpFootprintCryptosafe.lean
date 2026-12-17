namespace ZedVerify.MOpFootprintCryptosafe

/-!
## §6.2 Machine-Code Verification: `unmodeledStep` Opaque Footprint & Full `MOp` `@cryptosafe`
1. Opaque deterministic register-only FP/SIMD footprint (`unmodeledStep`), exact frame preservation
   (disjoint registers, disjoint flags, and all memory bit-identical), straight-line & cut-point
   segment composition.
2. Concrete x86-64 DOIT, AArch64 DIT, and RISC-V `Zkt` constant-time opcode whitelists and
   data-independent latency soundness.
3. Full `MOp` secret-taint propagation, decidable `@cryptosafe` verification, and multi-step
   observable `(pc, memAddr, cycles)` trace-obliviousness across secret-equivalent states.
-/

/-! ### 1. Opaque Deterministic Footprint (`unmodeledStep`) & Segment Composition -/

abbrev RegId := Nat
abbrev FlagId := Nat
abbrev Addr := Nat

def memId (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match x == y with | true => true | false => memId x ys

theorem memId_append (x : Nat) (a b : List Nat) :
    memId x (a ++ b) = (memId x a || memId x b) := by
  induction a with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.cons_append, memId]
      cases (x == y) with | true => rfl | false => exact ih
/-- info: 'ZedVerify.MOpFootprintCryptosafe.memId_append' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.memId_append

structure MachState where
  pc : Nat
  regs : RegId → Nat
  flags : FlagId → Bool
  mem : Addr → Nat

structure OpaqueFootprint where
  writtenRegs : List RegId
  writtenFlags : List FlagId
  nextPc : Nat

def unmodeledStep (fp : OpaqueFootprint) (sem : MachState → MachState) (s : MachState) : MachState :=
  let s' := sem s
  { pc := fp.nextPc
    regs := fun r => match memId r fp.writtenRegs with | true => s'.regs r | false => s.regs r
    flags := fun f => match memId f fp.writtenFlags with | true => s'.flags f | false => s.flags f
    mem := s.mem }

structure OpaqueInstr where
  fp : OpaqueFootprint
  sem : MachState → MachState

def execOpaqueSeg : List OpaqueInstr → MachState → MachState
  | [], s => s
  | i :: rest, s => execOpaqueSeg rest (unmodeledStep i.fp i.sem s)

def segWrittenRegs : List OpaqueInstr → List RegId
  | [] => []
  | i :: rest => i.fp.writtenRegs ++ segWrittenRegs rest

def segWrittenFlags : List OpaqueInstr → List FlagId
  | [] => []
  | i :: rest => i.fp.writtenFlags ++ segWrittenFlags rest

structure CutPointSeg where
  pre : List OpaqueInstr
  post : List OpaqueInstr

def execCutSeg (c : CutPointSeg) (s : MachState) : MachState :=
  execOpaqueSeg c.post (execOpaqueSeg c.pre s)

theorem unmodeledStep_deterministic (fp : OpaqueFootprint) (sem : MachState → MachState)
    (s1 s2 : MachState) (h : s1 = s2) :
    unmodeledStep fp sem s1 = unmodeledStep fp sem s2 := by rw [h]
/-- info: 'ZedVerify.MOpFootprintCryptosafe.unmodeledStep_deterministic' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.unmodeledStep_deterministic

theorem unmodeledStep_preserves_disjoint_reg (fp : OpaqueFootprint) (sem : MachState → MachState)
    (s : MachState) (r : RegId) (h : memId r fp.writtenRegs = false) :
    (unmodeledStep fp sem s).regs r = s.regs r := by simp only [unmodeledStep, h]
/--
info: 'ZedVerify.MOpFootprintCryptosafe.unmodeledStep_preserves_disjoint_reg' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.unmodeledStep_preserves_disjoint_reg

theorem unmodeledStep_preserves_disjoint_flag (fp : OpaqueFootprint) (sem : MachState → MachState)
    (s : MachState) (f : FlagId) (h : memId f fp.writtenFlags = false) :
    (unmodeledStep fp sem s).flags f = s.flags f := by simp only [unmodeledStep, h]
/--
info: 'ZedVerify.MOpFootprintCryptosafe.unmodeledStep_preserves_disjoint_flag' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.unmodeledStep_preserves_disjoint_flag

theorem unmodeledStep_preserves_all_mem (fp : OpaqueFootprint) (sem : MachState → MachState)
    (s : MachState) : (unmodeledStep fp sem s).mem = s.mem := rfl
/-- info: 'ZedVerify.MOpFootprintCryptosafe.unmodeledStep_preserves_all_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.unmodeledStep_preserves_all_mem

theorem execOpaqueSeg_append (a b : List OpaqueInstr) (s : MachState) :
    execOpaqueSeg (a ++ b) s = execOpaqueSeg b (execOpaqueSeg a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih (unmodeledStep i.fp i.sem s)
/-- info: 'ZedVerify.MOpFootprintCryptosafe.execOpaqueSeg_append' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.execOpaqueSeg_append

theorem execOpaqueSeg_frame_preservation (seg : List OpaqueInstr) (s : MachState) :
    (∀ r, memId r (segWrittenRegs seg) = false → (execOpaqueSeg seg s).regs r = s.regs r) ∧
      (∀ f, memId f (segWrittenFlags seg) = false → (execOpaqueSeg seg s).flags f = s.flags f) ∧
      (execOpaqueSeg seg s).mem = s.mem := by
  induction seg generalizing s with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | cons i rest ih =>
      have hsub := ih (unmodeledStep i.fp i.sem s)
      refine ⟨?_, ?_, hsub.2.2⟩
      · intro r hr
        simp only [segWrittenRegs, memId_append, Bool.or_eq_false_iff] at hr
        dsimp only [execOpaqueSeg]
        rw [hsub.1 r hr.2]
        exact unmodeledStep_preserves_disjoint_reg i.fp i.sem s r hr.1
      · intro f hf
        simp only [segWrittenFlags, memId_append, Bool.or_eq_false_iff] at hf
        dsimp only [execOpaqueSeg]
        rw [hsub.2.1 f hf.2]
        exact unmodeledStep_preserves_disjoint_flag i.fp i.sem s f hf.1
/--
info: 'ZedVerify.MOpFootprintCryptosafe.execOpaqueSeg_frame_preservation' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.execOpaqueSeg_frame_preservation

theorem execCutSeg_compose_frame (c : CutPointSeg) (s : MachState) :
    execCutSeg c s = execOpaqueSeg (c.pre ++ c.post) s ∧
      (∀ r, memId r (segWrittenRegs c.pre) = false → memId r (segWrittenRegs c.post) = false →
            (execCutSeg c s).regs r = s.regs r) ∧
      (∀ f, memId f (segWrittenFlags c.pre) = false → memId f (segWrittenFlags c.post) = false →
            (execCutSeg c s).flags f = s.flags f) ∧
      (execCutSeg c s).mem = s.mem := by
  have hcomp := (execOpaqueSeg_append c.pre c.post s).symm
  have hpre := execOpaqueSeg_frame_preservation c.pre s
  have hpost := execOpaqueSeg_frame_preservation c.post (execOpaqueSeg c.pre s)
  refine ⟨hcomp, ?_, ?_, ?_⟩
  · intro r h1 h2; rw [execCutSeg, hpost.1 r h2, hpre.1 r h1]
  · intro f h1 h2; rw [execCutSeg, hpost.2.1 f h2, hpre.2.1 f h1]
  · rw [execCutSeg, hpost.2.2, hpre.2.2]
/-- info: 'ZedVerify.MOpFootprintCryptosafe.execCutSeg_compose_frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.execCutSeg_compose_frame

/-! ### 2. ISA Constant-Time Whitelists (x86-64 DOIT, AArch64 DIT, RISC-V `Zkt`) -/

inductive IsaTarget where
  | x86_64_doit | aarch64_dit | riscv64_zkt
  deriving DecidableEq

inductive MachOpcode where
  | aluAdd | aluSub | aluXor | aluAnd | aluOr | aluShl | aluShr | aluMul
  | cmovCsel | aesRound | clmulPclmul | simdXor
  | divVar | remVar | bitScanVar | crcVar
  deriving DecidableEq

def x86DoitAllowed : MachOpcode → Bool
  | .divVar | .remVar | .bitScanVar | .crcVar => false | _ => true

def armDitAllowed : MachOpcode → Bool
  | .divVar | .remVar | .bitScanVar | .crcVar => false | _ => true

def riscvZktAllowed : MachOpcode → Bool
  | .divVar | .remVar | .bitScanVar | .crcVar => false | _ => true

def isaCtWhitelist : IsaTarget → MachOpcode → Bool
  | .x86_64_doit, op => x86DoitAllowed op
  | .aarch64_dit, op => armDitAllowed op
  | .riscv64_zkt, op => riscvZktAllowed op

def opLatency (op : MachOpcode) (lhs rhs : Nat) : Nat :=
  match op with
  | .aluAdd | .aluSub | .aluXor | .aluAnd | .aluOr => 1
  | .aluShl | .aluShr | .cmovCsel | .simdXor => 1
  | .aluMul => 3
  | .aesRound | .clmulPclmul => 4
  | .divVar => match rhs == 0 with | true => 1 | false => 24
  | .remVar => match rhs == 0 with | true => 1 | false => 26
  | .bitScanVar => match lhs == 0 with | true => 1 | false => 3
  | .crcVar => match lhs == 0 with | true => 2 | false => 5

theorem x86_doit_forbids_var_latency :
    x86DoitAllowed .divVar = false ∧ x86DoitAllowed .remVar = false ∧
      x86DoitAllowed .bitScanVar = false ∧ x86DoitAllowed .crcVar = false := ⟨rfl, rfl, rfl, rfl⟩
/-- info: 'ZedVerify.MOpFootprintCryptosafe.x86_doit_forbids_var_latency' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.x86_doit_forbids_var_latency

theorem arm_dit_forbids_var_latency :
    armDitAllowed .divVar = false ∧ armDitAllowed .remVar = false ∧
      armDitAllowed .bitScanVar = false ∧ armDitAllowed .crcVar = false := ⟨rfl, rfl, rfl, rfl⟩
/-- info: 'ZedVerify.MOpFootprintCryptosafe.arm_dit_forbids_var_latency' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.arm_dit_forbids_var_latency

theorem riscv_zkt_forbids_var_latency :
    riscvZktAllowed .divVar = false ∧ riscvZktAllowed .remVar = false ∧
      riscvZktAllowed .bitScanVar = false ∧ riscvZktAllowed .crcVar = false := ⟨rfl, rfl, rfl, rfl⟩
/-- info: 'ZedVerify.MOpFootprintCryptosafe.riscv_zkt_forbids_var_latency' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.riscv_zkt_forbids_var_latency

theorem whitelisted_op_constant_latency (isa : IsaTarget) (op : MachOpcode)
    (hw : isaCtWhitelist isa op = true) (a1 b1 a2 b2 : Nat) :
    opLatency op a1 b1 = opLatency op a2 b2 := by
  cases isa <;> cases op <;> first | rfl | cases hw
/--
info: 'ZedVerify.MOpFootprintCryptosafe.whitelisted_op_constant_latency' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.whitelisted_op_constant_latency

/-! ### 3. Full `MOp` `@cryptosafe` Taint Propagation & Trace-Obliviousness -/

structure TaintState where
  regTaint : RegId → Bool

def setRegTaint (ts : TaintState) (dst : RegId) (t : Bool) : TaintState :=
  { regTaint := fun r => match r == dst with | true => t | false => ts.regTaint r }

def setRegsTaint (ts : TaintState) (written : List RegId) (t : Bool) : TaintState :=
  { regTaint := fun r => match memId r written with | true => t | false => ts.regTaint r }

def anyTainted (ts : TaintState) : List RegId → Bool
  | [] => false
  | r :: rs => ts.regTaint r || anyTainted ts rs

inductive MOp where
  | setImm (dst : RegId) (val : Nat)
  | alu (op : MachOpcode) (dst src1 src2 : RegId)
  | load (dst addrReg : RegId)
  | store (addrReg valReg : RegId)
  | branch (condReg : RegId) (targetPc : Nat)
  | opaqueFpSimd (fp : OpaqueFootprint) (readRegs : List RegId)
      (sem : List Nat → RegId → Nat) (cycles : Nat)

structure TraceEvent where
  pc : Nat
  memAddr : Option Addr
  cycles : Nat
  deriving DecidableEq

def evalAlu (op : MachOpcode) (a b : Nat) : Nat :=
  match op with
  | .aluAdd => a + b | .aluSub => a - b | .aluMul => a * b
  | .cmovCsel => match a == 0 with | true => b | false => a
  | _ => a + b

def execMOp (i : MOp) (s : MachState) : MachState × TraceEvent :=
  match i with
  | .setImm dst val =>
      ({ s with pc := s.pc + 1
                regs := fun r => match r == dst with | true => val | false => s.regs r },
       { pc := s.pc, memAddr := none, cycles := 1 })
  | .alu op dst src1 src2 =>
      let v1 := s.regs src1; let v2 := s.regs src2
      ({ s with pc := s.pc + 1
                regs := fun r => match r == dst with | true => evalAlu op v1 v2 | false => s.regs r },
       { pc := s.pc, memAddr := none, cycles := opLatency op v1 v2 })
  | .load dst addrReg =>
      let addr := s.regs addrReg
      ({ s with pc := s.pc + 1
                regs := fun r => match r == dst with | true => s.mem addr | false => s.regs r },
       { pc := s.pc, memAddr := some addr, cycles := 4 })
  | .store addrReg valReg =>
      let addr := s.regs addrReg
      ({ s with pc := s.pc + 1
                mem := fun a => match a == addr with | true => s.regs valReg | false => s.mem a },
       { pc := s.pc, memAddr := some addr, cycles := 4 })
  | .branch condReg targetPc =>
      let nextPc := match s.regs condReg == 0 with | true => s.pc + 1 | false => targetPc
      ({ s with pc := nextPc }, { pc := s.pc, memAddr := none, cycles := 1 })
  | .opaqueFpSimd fp readRegs sem cyc =>
      let outRegs := sem (readRegs.map s.regs)
      ({ s with pc := fp.nextPc
                regs := fun r => match memId r fp.writtenRegs with
                                 | true => outRegs r | false => s.regs r },
       { pc := s.pc, memAddr := none, cycles := cyc })

def execMOpProg : List MOp → MachState → MachState × List TraceEvent
  | [], s => (s, [])
  | i :: rest, s =>
      let (s1, ev) := execMOp i s; let (s2, tr) := execMOpProg rest s1; (s2, ev :: tr)

def propagateTaint (ts : TaintState) : MOp → TaintState
  | .setImm dst _ => setRegTaint ts dst false
  | .alu _ dst src1 src2 => setRegTaint ts dst (ts.regTaint src1 || ts.regTaint src2)
  | .load dst _ => setRegTaint ts dst true
  | .store _ _ => ts
  | .branch _ _ => ts
  | .opaqueFpSimd fp readRegs _ _ => setRegsTaint ts fp.writtenRegs (anyTainted ts readRegs)

def verifyCryptosafeOp (isa : IsaTarget) (ts : TaintState) : MOp → Bool
  | .setImm _ _ => true
  | .alu op _ src1 src2 =>
      match ts.regTaint src1 || ts.regTaint src2 with
      | true => isaCtWhitelist isa op | false => true
  | .load _ addrReg => !(ts.regTaint addrReg)
  | .store addrReg _ => !(ts.regTaint addrReg)
  | .branch condReg _ => !(ts.regTaint condReg)
  | .opaqueFpSimd _ _ _ _ => isaCtWhitelist isa .simdXor

def verifyCryptosafeProg (isa : IsaTarget) : TaintState → List MOp → Bool
  | _, [] => true
  | ts, i :: rest =>
      verifyCryptosafeOp isa ts i && verifyCryptosafeProg isa (propagateTaint ts i) rest

def LowEquiv (ts : TaintState) (s1 s2 : MachState) : Prop :=
  s1.pc = s2.pc ∧ ∀ r, ts.regTaint r = false → s1.regs r = s2.regs r

theorem cryptosafe_forbids_secret_branch (isa : IsaTarget) (ts : TaintState)
    (condReg : RegId) (targetPc : Nat) (hsec : ts.regTaint condReg = true) :
    verifyCryptosafeOp isa ts (.branch condReg targetPc) = false := by
  simp only [verifyCryptosafeOp, hsec, Bool.not_true]
/--
info: 'ZedVerify.MOpFootprintCryptosafe.cryptosafe_forbids_secret_branch' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.cryptosafe_forbids_secret_branch

theorem cryptosafe_forbids_secret_mem_index (isa : IsaTarget) (ts : TaintState)
    (dst addrReg valReg : RegId) (hsec : ts.regTaint addrReg = true) :
    verifyCryptosafeOp isa ts (.load dst addrReg) = false ∧
      verifyCryptosafeOp isa ts (.store addrReg valReg) = false := by
  simp only [verifyCryptosafeOp, hsec, Bool.not_true, and_self]
/--
info: 'ZedVerify.MOpFootprintCryptosafe.cryptosafe_forbids_secret_mem_index' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.cryptosafe_forbids_secret_mem_index

theorem cryptosafe_forbids_secret_var_latency (isa : IsaTarget) (ts : TaintState)
    (op : MachOpcode) (dst src1 src2 : RegId)
    (hsec : ts.regTaint src1 = true ∨ ts.regTaint src2 = true)
    (hforb : isaCtWhitelist isa op = false) :
    verifyCryptosafeOp isa ts (.alu op dst src1 src2) = false := by
  have hor : (ts.regTaint src1 || ts.regTaint src2) = true := by
    cases hsec with
    | inl h1 => simp only [h1, Bool.true_or]
    | inr h2 => simp only [h2, Bool.or_true]
  simp only [verifyCryptosafeOp, hor, hforb]
/--
info: 'ZedVerify.MOpFootprintCryptosafe.cryptosafe_forbids_secret_var_latency' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.cryptosafe_forbids_secret_var_latency

theorem taint_propagation_monotone (ts1 ts2 : TaintState) (i : MOp)
    (hmono : ∀ r, ts1.regTaint r = true → ts2.regTaint r = true) :
    ∀ r, (propagateTaint ts1 i).regTaint r = true → (propagateTaint ts2 i).regTaint r = true := by
  have hany : ∀ rs, anyTainted ts1 rs = true → anyTainted ts2 rs = true := by
    intro rs hrs
    induction rs with
    | nil => cases hrs
    | cons x xs ih =>
        simp only [anyTainted, Bool.or_eq_true] at hrs ⊢
        cases hrs with | inl hx => exact Or.inl (hmono x hx) | inr hxs => exact Or.inr (ih hxs)
  intro r hr
  cases i with
  | setImm dst _ =>
      simp only [propagateTaint, setRegTaint] at hr ⊢
      cases h : (r == dst) with
      | true => rw [h] at hr; cases hr
      | false => rw [h] at hr; exact hmono r hr
  | alu _ dst s1 s2 =>
      simp only [propagateTaint, setRegTaint] at hr ⊢
      cases h : (r == dst) with
      | true =>
          rw [h] at hr; simp only [Bool.or_eq_true] at hr ⊢
          cases hr with | inl h1 => exact Or.inl (hmono s1 h1) | inr h2 => exact Or.inr (hmono s2 h2)
      | false => rw [h] at hr; exact hmono r hr
  | load dst _ =>
      simp only [propagateTaint, setRegTaint] at hr ⊢
      cases h : (r == dst) with | true => rfl | false => rw [h] at hr; exact hmono r hr
  | store _ _ => exact hmono r hr
  | branch _ _ => exact hmono r hr
  | opaqueFpSimd fp rds _ _ =>
      simp only [propagateTaint, setRegsTaint] at hr ⊢
      cases h : (memId r fp.writtenRegs) with
      | true => rw [h] at hr; exact hany rds hr
      | false => rw [h] at hr; exact hmono r hr
/-- info: 'ZedVerify.MOpFootprintCryptosafe.taint_propagation_monotone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.taint_propagation_monotone

theorem cryptosafe_step_preserves_low_equiv (isa : IsaTarget) (ts : TaintState) (i : MOp)
    (s1 s2 : MachState) (hchk : verifyCryptosafeOp isa ts i = true) (heq : LowEquiv ts s1 s2) :
    LowEquiv (propagateTaint ts i) (execMOp i s1).1 (execMOp i s2).1 := by
  have hmap : ∀ rs, anyTainted ts rs = false → rs.map s1.regs = rs.map s2.regs := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons x xs ih =>
        simp only [anyTainted, Bool.or_eq_false_iff] at hrs
        simp only [List.map_cons, heq.2 x hrs.1, ih hrs.2]
  cases i with
  | setImm dst _ =>
      refine ⟨(by dsimp only [execMOp]; rw [heq.1]), ?_⟩
      intro r hr; simp only [propagateTaint, setRegTaint] at hr; dsimp only [execMOp]
      cases h : (r == dst) with | true => rfl | false => rw [h] at hr; exact heq.2 r hr
  | alu _ dst src1 src2 =>
      refine ⟨(by dsimp only [execMOp]; rw [heq.1]), ?_⟩
      intro r hr; simp only [propagateTaint, setRegTaint] at hr; dsimp only [execMOp]
      cases h : (r == dst) with
      | true =>
          rw [h] at hr; simp only [Bool.or_eq_false_iff] at hr
          rw [heq.2 src1 hr.1, heq.2 src2 hr.2]
      | false => rw [h] at hr; exact heq.2 r hr
  | load dst _ =>
      refine ⟨(by dsimp only [execMOp]; rw [heq.1]), ?_⟩
      intro r hr; simp only [propagateTaint, setRegTaint] at hr; dsimp only [execMOp]
      cases h : (r == dst) with
      | true => rw [h] at hr; cases hr | false => rw [h] at hr; exact heq.2 r hr
  | store _ _ => exact ⟨(by dsimp only [execMOp]; rw [heq.1]), fun r hr => heq.2 r hr⟩
  | branch condReg _ =>
      cases hc : ts.regTaint condReg with
      | true => simp only [verifyCryptosafeOp, hc] at hchk; cases hchk
      | false => exact ⟨(by dsimp only [execMOp]; rw [heq.2 condReg hc, heq.1]), fun r hr => heq.2 r hr⟩
  | opaqueFpSimd fp readRegs _ _ =>
      refine ⟨rfl, ?_⟩
      intro r hr; simp only [propagateTaint, setRegsTaint] at hr; dsimp only [execMOp]
      cases h : (memId r fp.writtenRegs) with
      | true => rw [h] at hr; rw [hmap readRegs hr]
      | false => rw [h] at hr; exact heq.2 r hr
/--
info: 'ZedVerify.MOpFootprintCryptosafe.cryptosafe_step_preserves_low_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.cryptosafe_step_preserves_low_equiv

theorem cryptosafe_step_trace_oblivious (isa : IsaTarget) (ts : TaintState) (i : MOp)
    (s1 s2 : MachState) (hchk : verifyCryptosafeOp isa ts i = true) (heq : LowEquiv ts s1 s2) :
    (execMOp i s1).2 = (execMOp i s2).2 := by
  cases i with
  | setImm _ _ => dsimp only [execMOp]; rw [heq.1]
  | alu op _ src1 src2 =>
      dsimp only [execMOp]
      cases ht : (ts.regTaint src1 || ts.regTaint src2) with
      | true =>
          simp only [verifyCryptosafeOp, ht] at hchk
          have hlat := whitelisted_op_constant_latency isa op hchk
            (s1.regs src1) (s1.regs src2) (s2.regs src1) (s2.regs src2)
          rw [heq.1, hlat]
      | false =>
          simp only [Bool.or_eq_false_iff] at ht
          rw [heq.1, heq.2 src1 ht.1, heq.2 src2 ht.2]
  | load _ addrReg =>
      cases ha : ts.regTaint addrReg with
      | true => simp only [verifyCryptosafeOp, ha] at hchk; cases hchk
      | false => dsimp only [execMOp]; rw [heq.1, heq.2 addrReg ha]
  | store addrReg _ =>
      cases ha : ts.regTaint addrReg with
      | true => simp only [verifyCryptosafeOp, ha] at hchk; cases hchk
      | false => dsimp only [execMOp]; rw [heq.1, heq.2 addrReg ha]
  | branch _ _ => dsimp only [execMOp]; rw [heq.1]
  | opaqueFpSimd _ _ _ _ => dsimp only [execMOp]; rw [heq.1]
/--
info: 'ZedVerify.MOpFootprintCryptosafe.cryptosafe_step_trace_oblivious' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.cryptosafe_step_trace_oblivious

theorem cryptosafe_prog_trace_oblivious (isa : IsaTarget) (prog : List MOp) (ts : TaintState)
    (s1 s2 : MachState) (hchk : verifyCryptosafeProg isa ts prog = true) (heq : LowEquiv ts s1 s2) :
    (execMOpProg prog s1).2 = (execMOpProg prog s2).2 := by
  induction prog generalizing ts s1 s2 with
  | nil => rfl
  | cons i rest ih =>
      simp only [verifyCryptosafeProg, Bool.and_eq_true] at hchk
      have hev := cryptosafe_step_trace_oblivious isa ts i s1 s2 hchk.1 heq
      have hnext := cryptosafe_step_preserves_low_equiv isa ts i s1 s2 hchk.1 heq
      have hrest := ih (propagateTaint ts i) (execMOp i s1).1 (execMOp i s2).1 hchk.2 hnext
      simp only [execMOpProg, hev, hrest]
/--
info: 'ZedVerify.MOpFootprintCryptosafe.cryptosafe_prog_trace_oblivious' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MOpFootprintCryptosafe.cryptosafe_prog_trace_oblivious

end ZedVerify.MOpFootprintCryptosafe
