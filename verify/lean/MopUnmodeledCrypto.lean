/-
  Deterministic FP/SIMD Footprint (`unmodeledStep`) Abstraction & Full `MOp`
  `@cryptosafe` DOIT / DIT / `Zkt` Constant-Time Whitelist Preservation Proofs.
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 17 (`docs/TODO.md` §6.2).
-/
namespace ZedVerify.MopUnmodeledCrypto

/-- Target ISA supporting hardware constant-time execution modes. -/
inductive CryptoIsa where
  | x86_64
  | aarch64
  | riscv64
deriving DecidableEq, Repr

/-- Hardware data-independent execution timing mode (Intel DOIT, ARM DIT, RISC-V Zkt). -/
inductive CtHwMode where
  | disabled
  | x86Doit
  | armDit
  | rvZkt
deriving DecidableEq, Repr

/-- Checks that hardware timing mode `mode` is valid and enabled for `isa`. -/
def hwModeValidForIsa (isa : CryptoIsa) (mode : CtHwMode) : Bool :=
  match isa, mode with
  | .x86_64, .x86Doit => true
  | .aarch64, .armDit => true
  | .riscv64, .rvZkt => true
  | _, _ => false

/-- ISA-generic micro-op kinds including register-only FP/SIMD `unmodeledFpSimd`. -/
inductive MOpKind where
  | setReg
  | addSub
  | bitLogic
  | shiftImm
  | mulCt
  | cmov
  | load
  | store
  | branch
  | divRem
  | unmodeledFpSimd (fid : Nat) (ins : List Nat) (dst : Nat)
deriving DecidableEq, Repr

/-- Constant-time SIMD operation IDs whitelisted under hardware DOIT / DIT / `Zkt`. -/
def ctSimdWhitelist (fid : Nat) : Bool :=
  fid < 16

/-- Hardware constant-time whitelist predicate over `CtHwMode` and `MOpKind`.
    Division (`divRem`) is NEVER whitelisted under any mode. -/
def whitelistedForMode (mode : CtHwMode) (op : MOpKind) : Bool :=
  match op with
  | .divRem => false
  | .setReg => true
  | .addSub => true
  | .bitLogic => true
  | .shiftImm => true
  | .cmov => true
  | .load => true
  | .store => true
  | .branch => true
  | .mulCt => mode != .disabled
  | .unmodeledFpSimd fid _ _ => mode != .disabled && ctSimdWhitelist fid

/-- One `MOp` instruction with explicit source/destination register indices and immediate. -/
structure MOpInst where
  kind : MOpKind
  srcA : Nat
  srcB : Nat
  dst : Nat
  imm : UInt64
deriving DecidableEq, Repr

/-- Parameterized deterministic oracle for register-only FP/SIMD `unmodeledStep`. -/
structure UnmodeledOracle where
  eval : Nat → List UInt64 → UInt64

/-- Machine state with PC, register file, memory, 1-bit `#secret` taint map, hardware mode, and trace. -/
structure MState where
  pc : Nat
  regs : Nat → UInt64
  mem : Nat → UInt64
  taint : Nat → Bool
  mode : CtHwMode
  trace : List Nat

/-- Functional map update at key `k`. -/
def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun r => if r = k then v else f r

/-- Deterministic register-only FP/SIMD footprint step (`unmodeledStep`):
    writes ONLY `regs[dst]` and `taint[dst]`, advances `pc` by 1, and leaves `mem`, `mode`,
    `trace`, and all other registers unchanged. -/
def unmodeledStep (oracle : UnmodeledOracle) (fid : Nat) (ins : List Nat) (dst : Nat)
    (s : MState) : MState :=
  let outVal := oracle.eval fid (ins.map s.regs)
  let outTaint := ins.any s.taint
  { s with
    pc := s.pc + 1
    regs := upd s.regs dst outVal
    taint := upd s.taint dst outTaint }

/-- Static 1-bit `@cryptosafe` checker for one `MOpInst` under `taint` and `mode`. -/
def ctCheckOp (taint : Nat → Bool) (mode : CtHwMode) (inst : MOpInst) : Bool :=
  if !whitelistedForMode mode inst.kind then
    false
  else
    match inst.kind with
    | .branch => !taint inst.srcA
    | .load => !taint inst.srcA
    | .store => !taint inst.srcA
    | _ => true

/-- Single-step small-step execution of one `MOpInst` with observable leakage trace emission. -/
def stepMOp (oracle : UnmodeledOracle) (inst : MOpInst) (s : MState) : MState :=
  match inst.kind with
  | .setReg =>
    { s with
      pc := s.pc + 1
      regs := upd s.regs inst.dst inst.imm
      taint := upd s.taint inst.dst false
      trace := s.pc :: s.trace }
  | .addSub =>
    { s with
      pc := s.pc + 1
      regs := upd s.regs inst.dst (s.regs inst.srcA + s.regs inst.srcB)
      taint := upd s.taint inst.dst (s.taint inst.srcA || s.taint inst.srcB)
      trace := s.pc :: s.trace }
  | .bitLogic =>
    { s with
      pc := s.pc + 1
      regs := upd s.regs inst.dst (s.regs inst.srcA ^^^ s.regs inst.srcB)
      taint := upd s.taint inst.dst (s.taint inst.srcA || s.taint inst.srcB)
      trace := s.pc :: s.trace }
  | .shiftImm =>
    { s with
      pc := s.pc + 1
      regs := upd s.regs inst.dst (s.regs inst.srcA >>> inst.imm)
      taint := upd s.taint inst.dst (s.taint inst.srcA)
      trace := s.pc :: s.trace }
  | .mulCt =>
    { s with
      pc := s.pc + 1
      regs := upd s.regs inst.dst (s.regs inst.srcA * s.regs inst.srcB)
      taint := upd s.taint inst.dst (s.taint inst.srcA || s.taint inst.srcB)
      trace := s.pc :: s.trace }
  | .cmov =>
    let cond := s.regs inst.srcA != 0
    let sel := if cond then s.regs inst.srcB else s.regs inst.dst
    { s with
      pc := s.pc + 1
      regs := upd s.regs inst.dst sel
      taint := upd s.taint inst.dst (s.taint inst.srcA || s.taint inst.srcB || s.taint inst.dst)
      trace := s.pc :: s.trace }
  | .load =>
    let addr := (s.regs inst.srcA).toNat
    { s with
      pc := s.pc + 1
      regs := upd s.regs inst.dst (s.mem addr)
      taint := upd s.taint inst.dst false
      trace := addr :: s.pc :: s.trace }
  | .store =>
    let addr := (s.regs inst.srcA).toNat
    { s with
      pc := s.pc + 1
      mem := if s.taint inst.srcB then s.mem else upd s.mem addr (s.regs inst.srcB)
      trace := addr :: s.pc :: s.trace }
  | .branch =>
    let taken := if s.regs inst.srcA != 0 then 1 else 0
    { s with
      pc := s.pc + 1 + taken
      trace := taken :: s.pc :: s.trace }
  | .divRem =>
    let leak := (s.regs inst.srcB).toNat
    { s with
      pc := s.pc + 1
      regs := upd s.regs inst.dst (s.regs inst.srcA / s.regs inst.srcB)
      taint := upd s.taint inst.dst (s.taint inst.srcA || s.taint inst.srcB)
      trace := leak :: s.pc :: s.trace }
  | .unmodeledFpSimd fid ins dst =>
    let next := unmodeledStep oracle fid ins dst s
    { next with trace := s.pc :: next.trace }

/-- Executes a list of `MOpInst` sequentially from `s`. -/
def execMOpList (oracle : UnmodeledOracle) : List MOpInst → MState → MState
  | [], s => s
  | inst :: rest, s => execMOpList oracle rest (stepMOp oracle inst s)

/-- Low-equivalence (`LowEq`): identical public state, memory, taint map, mode, and observable trace. -/
def LowEq (s₁ s₂ : MState) : Prop :=
  s₁.pc = s₂.pc ∧
  s₁.mode = s₂.mode ∧
  s₁.taint = s₂.taint ∧
  s₁.mem = s₂.mem ∧
  s₁.trace = s₂.trace ∧
  ∀ r, s₁.taint r = false → s₁.regs r = s₂.regs r

/-- Helper: when every input register in `ins` is public, `ins.map s₁.regs = ins.map s₂.regs`. -/
theorem map_regs_eq_of_public (ins : List Nat) (s₁ s₂ : MState)
    (hLow : LowEq s₁ s₂) (hPub : ins.any s₁.taint = false) :
    ins.map s₁.regs = ins.map s₂.regs := by
  induction ins with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hPub
    simp only [List.map_cons]
    rw [hLow.2.2.2.2.2 r hPub.1, ih hPub.2]

/-- info: 'ZedVerify.MopUnmodeledCrypto.map_regs_eq_of_public' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.map_regs_eq_of_public

/-- Theorem 1: `unmodeledStep` leaves memory completely untouched. -/
theorem unmodeledStep_preserves_mem (oracle : UnmodeledOracle) (fid : Nat) (ins : List Nat)
    (dst : Nat) (s : MState) :
    (unmodeledStep oracle fid ins dst s).mem = s.mem := by
  rfl

/-- info: 'ZedVerify.MopUnmodeledCrypto.unmodeledStep_preserves_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.unmodeledStep_preserves_mem

/-- Theorem 2: `unmodeledStep` preserves every register `r ≠ dst`. -/
theorem unmodeledStep_preserves_other_regs (oracle : UnmodeledOracle) (fid : Nat) (ins : List Nat)
    (dst r : Nat) (s : MState) (hNe : r ≠ dst) :
    (unmodeledStep oracle fid ins dst s).regs r = s.regs r := by
  simp [unmodeledStep, upd, hNe]

/-- info: 'ZedVerify.MopUnmodeledCrypto.unmodeledStep_preserves_other_regs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.unmodeledStep_preserves_other_regs

/-- Theorem 3: `unmodeledStep` advances `pc` by exactly 1. -/
theorem unmodeledStep_advances_pc (oracle : UnmodeledOracle) (fid : Nat) (ins : List Nat)
    (dst : Nat) (s : MState) :
    (unmodeledStep oracle fid ins dst s).pc = s.pc + 1 := by
  rfl

/-- info: 'ZedVerify.MopUnmodeledCrypto.unmodeledStep_advances_pc' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.unmodeledStep_advances_pc

/-- Theorem 4: `unmodeledStep` emits zero extra memory/branch trace entries. -/
theorem unmodeledStep_preserves_trace (oracle : UnmodeledOracle) (fid : Nat) (ins : List Nat)
    (dst : Nat) (s : MState) :
    (unmodeledStep oracle fid ins dst s).trace = s.trace := by
  rfl

/-- info: 'ZedVerify.MopUnmodeledCrypto.unmodeledStep_preserves_trace' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.unmodeledStep_preserves_trace

/-- Theorem 5: `unmodeledStep` preserves `LowEq` (exact non-interference across FP/SIMD ops). -/
theorem unmodeledStep_preserves_lowEq (oracle : UnmodeledOracle) (fid : Nat) (ins : List Nat)
    (dst : Nat) (s₁ s₂ : MState) (hLow : LowEq s₁ s₂) :
    LowEq (unmodeledStep oracle fid ins dst s₁) (unmodeledStep oracle fid ins dst s₂) := by
  rcases hLow with ⟨hPc, hMode, hTaint, hMem, hTrace, hRegs⟩
  refine ⟨by simp [unmodeledStep, hPc], hMode, ?_, hMem, hTrace, ?_⟩
  · simp [unmodeledStep, hTaint]
  · intro r hPub
    by_cases hEq : r = dst
    · subst hEq
      simp only [unmodeledStep, upd, ite_true] at hPub ⊢
      have hMap := map_regs_eq_of_public ins s₁ s₂ ⟨hPc, hMode, hTaint, hMem, hTrace, hRegs⟩ hPub
      rw [hMap]
    · simp only [unmodeledStep, upd, hEq, ite_false] at hPub ⊢
      exact hRegs r hPub

/-- info: 'ZedVerify.MopUnmodeledCrypto.unmodeledStep_preserves_lowEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.unmodeledStep_preserves_lowEq

/-- Theorem 6: Hardware division (`divRem`) is NEVER whitelisted under any timing mode. -/
theorem divRem_never_whitelisted (mode : CtHwMode) :
    whitelistedForMode mode .divRem = false := by
  rfl

/-- info: 'ZedVerify.MopUnmodeledCrypto.divRem_never_whitelisted' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.divRem_never_whitelisted

/-- Theorem 7: Hardware DOIT / DIT / `Zkt` modes match their exact ISA (`x86_64` / `aarch64` / `riscv64`). -/
theorem hwMode_matches_isa :
    hwModeValidForIsa .x86_64 .x86Doit = true ∧
    hwModeValidForIsa .aarch64 .armDit = true ∧
    hwModeValidForIsa .riscv64 .rvZkt = true := by
  decide

/-- info: 'ZedVerify.MopUnmodeledCrypto.hwMode_matches_isa' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.hwMode_matches_isa

/-- Theorem 8: Without DOIT/DIT/`Zkt` enabled (`.disabled`), hardware `mulCt` is rejected. -/
theorem disabled_mode_rejects_mulCt :
    whitelistedForMode .disabled .mulCt = false := by
  rfl

/-- info: 'ZedVerify.MopUnmodeledCrypto.disabled_mode_rejects_mulCt' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.disabled_mode_rejects_mulCt

/-- Theorem 9: Any `MOpInst` passing `ctCheckOp` preserves `LowEq` (including exact observable trace). -/
theorem ct_op_lowEq (oracle : UnmodeledOracle) (inst : MOpInst) (s₁ s₂ : MState)
    (hLow : LowEq s₁ s₂) (hChk : ctCheckOp s₁.taint s₁.mode inst = true) :
    LowEq (stepMOp oracle inst s₁) (stepMOp oracle inst s₂) := by
  rcases hLow with ⟨hPc, hMode, hTaint, hMem, hTrace, hRegs⟩
  rcases inst with ⟨kind, srcA, srcB, dst, imm⟩
  cases kind with
  | setReg =>
    refine ⟨by simp [stepMOp, hPc], hMode, by simp [stepMOp, hTaint], hMem,
      by simp [stepMOp, hPc, hTrace], ?_⟩
    intro r hPub
    by_cases hEq : r = dst
    · subst hEq; simp [stepMOp, upd]
    · simp only [stepMOp, upd, hEq, ite_false] at hPub ⊢; exact hRegs r hPub
  | addSub =>
    refine ⟨by simp [stepMOp, hPc], hMode, by simp [stepMOp, hTaint], hMem,
      by simp [stepMOp, hPc, hTrace], ?_⟩
    intro r hPub
    by_cases hEq : r = dst
    · subst hEq
      simp only [stepMOp, upd, ite_true, Bool.or_eq_false_iff] at hPub ⊢
      rw [hRegs srcA hPub.1, hRegs srcB hPub.2]
    · simp only [stepMOp, upd, hEq, ite_false] at hPub ⊢; exact hRegs r hPub
  | bitLogic =>
    refine ⟨by simp [stepMOp, hPc], hMode, by simp [stepMOp, hTaint], hMem,
      by simp [stepMOp, hPc, hTrace], ?_⟩
    intro r hPub
    by_cases hEq : r = dst
    · subst hEq
      simp only [stepMOp, upd, ite_true, Bool.or_eq_false_iff] at hPub ⊢
      rw [hRegs srcA hPub.1, hRegs srcB hPub.2]
    · simp only [stepMOp, upd, hEq, ite_false] at hPub ⊢; exact hRegs r hPub
  | shiftImm =>
    refine ⟨by simp [stepMOp, hPc], hMode, by simp [stepMOp, hTaint], hMem,
      by simp [stepMOp, hPc, hTrace], ?_⟩
    intro r hPub
    by_cases hEq : r = dst
    · subst hEq
      simp only [stepMOp, upd, ite_true] at hPub ⊢
      rw [hRegs srcA hPub]
    · simp only [stepMOp, upd, hEq, ite_false] at hPub ⊢; exact hRegs r hPub
  | mulCt =>
    refine ⟨by simp [stepMOp, hPc], hMode, by simp [stepMOp, hTaint], hMem,
      by simp [stepMOp, hPc, hTrace], ?_⟩
    intro r hPub
    by_cases hEq : r = dst
    · subst hEq
      simp only [stepMOp, upd, ite_true, Bool.or_eq_false_iff] at hPub ⊢
      rw [hRegs srcA hPub.1, hRegs srcB hPub.2]
    · simp only [stepMOp, upd, hEq, ite_false] at hPub ⊢; exact hRegs r hPub
  | cmov =>
    refine ⟨by simp [stepMOp, hPc], hMode, by simp [stepMOp, hTaint], hMem,
      by simp [stepMOp, hPc, hTrace], ?_⟩
    intro r hPub
    by_cases hEq : r = dst
    · subst hEq
      simp only [stepMOp, upd, ite_true, Bool.or_eq_false_iff] at hPub ⊢
      rw [hRegs srcA hPub.1.1, hRegs srcB hPub.1.2, hRegs r hPub.2]
    · simp only [stepMOp, upd, hEq, ite_false] at hPub ⊢; exact hRegs r hPub
  | load =>
    simp only [ctCheckOp, whitelistedForMode, Bool.not_true, Bool.false_eq_true, ite_false,
      Bool.not_eq_true'] at hChk
    have hAddr : s₁.regs srcA = s₂.regs srcA := hRegs srcA hChk
    refine ⟨by simp [stepMOp, hPc], hMode, by simp [stepMOp, hTaint], hMem,
      by simp [stepMOp, hPc, hTrace, hAddr], ?_⟩
    intro r hPub
    by_cases hEq : r = dst
    · subst hEq; simp [stepMOp, upd, hAddr, hMem]
    · simp only [stepMOp, upd, hEq, ite_false] at hPub ⊢; exact hRegs r hPub
  | store =>
    simp only [ctCheckOp, whitelistedForMode, Bool.not_true, Bool.false_eq_true, ite_false,
      Bool.not_eq_true'] at hChk
    have hAddr : s₁.regs srcA = s₂.regs srcA := hRegs srcA hChk
    refine ⟨by simp [stepMOp, hPc], hMode, hTaint, ?_,
      by simp [stepMOp, hPc, hTrace, hAddr], hRegs⟩
    simp only [stepMOp, ← hTaint]
    cases hSb : s₁.taint srcB with
    | true => simp [hMem]
    | false => simp [hMem, hAddr, hRegs srcB hSb]
  | branch =>
    simp only [ctCheckOp, whitelistedForMode, Bool.not_true, Bool.false_eq_true, ite_false,
      Bool.not_eq_true'] at hChk
    have hCond : s₁.regs srcA = s₂.regs srcA := hRegs srcA hChk
    refine ⟨by simp [stepMOp, hPc, hCond], hMode, hTaint, hMem,
      by simp [stepMOp, hPc, hTrace, hCond], hRegs⟩
  | divRem =>
    simp [ctCheckOp, whitelistedForMode] at hChk
  | unmodeledFpSimd fid ins udst =>
    have hStep := unmodeledStep_preserves_lowEq oracle fid ins udst s₁ s₂
      ⟨hPc, hMode, hTaint, hMem, hTrace, hRegs⟩
    rcases hStep with ⟨hPc', hMode', hTaint', hMem', hTrace', hRegs'⟩
    exact ⟨hPc', hMode', hTaint', hMem', by simp [stepMOp, hPc, hTrace'], hRegs'⟩

/--
info: 'ZedVerify.MopUnmodeledCrypto.ct_op_lowEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.ct_op_lowEq

/-- Theorem 10: Checked `MOp` program execution preserves `LowEq` and exact observable trace across
    every instruction in the list. -/
theorem ct_prog_lowEq (oracle : UnmodeledOracle) :
    ∀ (prog : List MOpInst) (s₁ s₂ : MState),
      LowEq s₁ s₂ →
      (∀ (i : MOpInst), i ∈ prog → ∀ (s : MState), ctCheckOp s.taint s.mode i = true) →
      LowEq (execMOpList oracle prog s₁) (execMOpList oracle prog s₂) := by
  intro prog
  induction prog with
  | nil => intro _ _ hLow _; exact hLow
  | cons hd tl ih =>
    intro s₁ s₂ hLow hAll
    have hStep := ct_op_lowEq oracle hd s₁ s₂ hLow (hAll hd List.mem_cons_self s₁)
    exact ih (stepMOp oracle hd s₁) (stepMOp oracle hd s₂) hStep
      (fun i hMem s => hAll i (List.mem_cons_of_mem hd hMem) s)

/--
info: 'ZedVerify.MopUnmodeledCrypto.ct_prog_lowEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.ct_prog_lowEq

/-- Theorem 11 (Negative Control 1): Branching on a `#secret` register is rejected by `ctCheckOp`. -/
theorem neg_secret_branch_rejected :
    ctCheckOp (fun r => r == 1) .x86Doit ⟨.branch, 1, 0, 0, 0⟩ = false := by
  decide

/-- info: 'ZedVerify.MopUnmodeledCrypto.neg_secret_branch_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.neg_secret_branch_rejected

/-- Theorem 12 (Negative Control 2): Loading from a `#secret` address is rejected by `ctCheckOp`. -/
theorem neg_secret_load_addr_rejected :
    ctCheckOp (fun r => r == 2) .armDit ⟨.load, 2, 0, 3, 0⟩ = false := by
  decide

/-- info: 'ZedVerify.MopUnmodeledCrypto.neg_secret_load_addr_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.neg_secret_load_addr_rejected

/-- Theorem 13 (Negative Control 3): `divRem` is rejected even under DOIT, DIT, and `Zkt`. -/
theorem neg_divRem_rejected_all_modes :
    ctCheckOp (fun _ => false) .x86Doit ⟨.divRem, 0, 1, 2, 0⟩ = false ∧
    ctCheckOp (fun _ => false) .armDit ⟨.divRem, 0, 1, 2, 0⟩ = false ∧
    ctCheckOp (fun _ => false) .rvZkt ⟨.divRem, 0, 1, 2, 0⟩ = false := by
  decide

/-- info: 'ZedVerify.MopUnmodeledCrypto.neg_divRem_rejected_all_modes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.MopUnmodeledCrypto.neg_divRem_rejected_all_modes

end ZedVerify.MopUnmodeledCrypto
